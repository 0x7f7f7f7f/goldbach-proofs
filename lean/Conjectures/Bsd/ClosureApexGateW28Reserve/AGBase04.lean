import Mathlib.Basic.Finite.Sum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Group.TransferInstance
import Conjectures.Bsd.ClosureDotPort02.HwGeoQPriceDefs
import Conjectures.Bsd.ClosureDotPort02.HwGeoPriceCore
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase01
import Conjectures.Bsd.ClosureOaiPort02.OAI_Logic_Equiv_ApplyEq
import Conjectures.Bsd.ClosureDotPort02.HwGeoWordTypes
import Conjectures.Bsd.ClosureDotPort02.HwGeoFlatDefs

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_Gems_Shape -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems

/-- Fixed parameters. -/
structure Grid where
  C : Type
  [finite : Finite C]
  mass : C → ℝ
  mass_nonneg (c) : 0 ≤ mass c
  m : ℕ
  m_big : 1 < m
  /-- Hidden repetitions: shapes and linear maps describe one layer. -/
  Rep : Type
  [repFin : Finite Rep]

instance (x : Grid) : Finite x.C := x.finite
instance (x : Grid) : Finite x.Rep := x.repFin

instance (g : Grid) : NeZero g.m := ⟨ne_of_gt (lt_trans Nat.zero_lt_one g.m_big)⟩

abbrev Grid.R (g : Grid) := ZMod g.m
abbrev Grid.𝕜 (g : Grid) := g.C → ℤ

/-- A finite family of slots, each with a cell. The (single-layer)
signal group is abstract so finite products can use literal tuples;
it is equipped with coordinates indexed by slots.
Shape mappings are plain linear maps for the ring of integer-valued
functions on cells, i.e. additive maps respecting the cells. -/
structure Shape (g : Grid) where
  slot : Type
  [finite : Finite slot]
  cell : slot → g.C
  Sig : Type
  [add : AddCommGroup Sig]
  [mod : Module g.𝕜 Sig]
  coord : Sig ≃+ (slot → g.R)
  coord_smul (r : g.𝕜) (x : Sig) (s : slot) : coord (r • x) s = r (cell s) • coord x s

instance {g : Grid} (x : Shape g) : Finite x.slot := x.finite
instance {g : Grid} (x : Shape g) : AddCommGroup x.Sig := x.add
instance {g : Grid} (x : Shape g) : Module g.𝕜 x.Sig := x.mod

variable {g : Grid}

/-- Tag a group by a cell (for coherent instance search). -/
structure Layer {C : Type} (c : C) (A : Type) where
  val : A

theorem Layer.ext {C : Type} {c : C} {A : Type} {x y : Layer c A}
    (h1 : x.val = y.val) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

namespace Layer

variable {C : Type} (c : C) (A : Type)

def equiv : Layer c A ≃ A := ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

instance [Finite A] : Finite (Layer c A) := .of_equiv A (equiv c A).symm

variable [AddCommGroup A]

instance : AddCommGroup (Layer c A) := (equiv c A).addCommGroup
def get : Layer c A ≃+ A := (equiv c A).addEquiv

instance : Module (C → ℤ) (Layer c A) := Module.compHom _ (Pi.evalRingHom _ c)

variable {c A}
theorem smul_def (r : C → ℤ) (x : Layer c A) : r • x = r c • x := rfl

@[simp] theorem get_smul (r : C → ℤ) (x : Layer c A) :
    get c A (r • x) = r c • get c A x := by
  rw [smul_def, map_zsmul]

/-- Any additive map works within a cell. -/
def lin {B : Type} [AddCommGroup B] (f : A →+ B) (c : C) :
    Layer c A →ₗ[C → ℤ] Layer c B where
  __ := (get c _).symm.toAddMonoidHom.comp (f.comp (get c _).toAddMonoidHom)
  map_smul' := by
    intro r x
    rw [smul_def, RingHom.id_apply, smul_def]
    exact map_zsmul ((get c _).symm.toAddMonoidHom.comp (f.comp (get c _).toAddMonoidHom)) _ _

end Layer

namespace Shape

instance (α : Shape g) : Finite α.Sig := .of_equiv _ α.coord.symm.toEquiv

/-- Action on labels of `f : α.Hom β`: `f.compLeft g.Rep` -/
abbrev Label (α : Shape g) := g.Rep → α.Sig

abbrev Hom (α β : Shape g) := α.Sig →ₗ[g.𝕜] β.Sig
abbrev Iso (α β : Shape g) := α.Sig ≃ₗ[g.𝕜] β.Sig

abbrev of (g : Grid) {S : Type} [Finite S] (cell : S → g.C) : Shape g where
  slot := S
  cell := cell
  Sig := (s : S) → Layer (cell s) g.R
  coord := .piCongrRight fun s => Layer.get (cell s) _
  coord_smul r x s := Layer.get_smul r (x s)

theorem of_coord {S : Type} [Finite S] (cell : S → g.C)
    (x : (of g cell).Sig) (s : S) :
    (of g cell).coord x s = Layer.get (cell s) g.R (x s) := rfl

abbrev empty (g : Grid) := of g (S := Empty) Empty.elim

instance : Inhabited (Shape g) := ⟨empty g⟩

/-- Shape product; signals are literal pairs. -/
abbrev prod (α β : Shape g) : Shape g where
  slot := α.slot ⊕ β.slot
  cell := Sum.elim α.cell β.cell
  Sig := α.Sig × β.Sig
  coord := (α.coord.prodCongr β.coord).trans
    (LinearEquiv.sumPiEquivProdPi ℤ _ _ (fun _ => g.R)).symm.toAddEquiv
  coord_smul r x s := by
    cases s with
    | inl t => exact α.coord_smul r x.1 t
    | inr t => exact β.coord_smul r x.2 t

theorem prod_coord_inl {α β : Shape g} (x : (α.prod β).Sig) (s : α.slot) :
    (α.prod β).coord x (.inl s) = α.coord x.1 s := rfl
theorem prod_coord_inr {α β : Shape g} (x : (α.prod β).Sig) (s : β.slot) :
    (α.prod β).coord x (.inr s) = β.coord x.2 s := rfl

/-- Shape product; signals are literal tuples. -/
abbrev pi {ι : Type} [Finite ι] (α : ι → Shape g) : Shape g where
  slot := (i : ι) × (α i).slot
  cell s := (α s.1).cell s.2
  Sig := (i : ι) → (α i).Sig
  coord := (AddEquiv.piCongrRight fun i => (α i).coord).trans
    (LinearEquiv.piCurry ℤ (fun _ _ => g.R)).symm.toAddEquiv
  coord_smul r x s := (α s.1).coord_smul r (x s.1) s.2

theorem pi_coord {ι : Type} [Finite ι] (α : ι → Shape g)
    (x : (pi α).Sig) (s) :
    (pi α).coord x s = (α s.1).coord (x s.1) s.2 := rfl

/-- Shape volume. -/
def vol (α : Shape g) : ℝ := ∑ᶠ s, g.mass (α.cell s)

theorem vol_nonneg (α : Shape g) : 0 ≤ α.vol := finsum_nonneg fun _ => g.mass_nonneg _

@[simp] theorem vol_empty : (empty g).vol = 0 := by
  simp [vol, finsum_eq_sum_of_fintype]

@[simp] theorem vol_prod (α β : Shape g) : (α.prod β).vol = α.vol + β.vol := by
  let := Fintype.ofFinite α.slot
  let := Fintype.ofFinite β.slot
  simp only [vol, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sum_type _

@[simp] theorem vol_pi {ι : Type} [Finite ι] (α : ι → Shape g) :
    (pi α).vol = ∑ᶠ i, (α i).vol := by
  let := Fintype.ofFinite ι
  let := fun i => Fintype.ofFinite (α i).slot
  simp only [vol, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sigma _

variable {α β : Shape g}

theorem vol_eq (e : α.slot ≃ β.slot) (h : ∀ s, β.cell (e s) = α.cell s) :
    α.vol = β.vol := by
  let := Fintype.ofFinite α.slot
  let := Fintype.ofFinite β.slot
  simp only [vol, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv e _ _ fun s => congrArg g.mass (h s).symm

/-- Relabeling slots gives a signal isomorphism. -/
def iso (e : α.slot ≃ β.slot) (h : ∀ s, β.cell (e s) = α.cell s) : α.Iso β where
  __ := (α.coord.trans (AddEquiv.arrowCongr e (AddEquiv.refl _))).trans β.coord.symm
  map_smul' := by
    intro r x
    apply β.coord.injective
    funext s
    obtain ⟨s, rfl⟩ := e.surjective s
    simp [coord_smul, h]

@[simp] theorem coord_iso (e : α.slot ≃ β.slot) (h : ∀ s, β.cell (e s) = α.cell s)
    (x : α.Sig) (s) :
    β.coord (iso e h x) s = α.coord x (e.symm s) := by
  simp [iso]

/-- Small normalized shapes. -/
structure Code (g : Grid) where
  n : ℕ
  cell : Fin n → g.C

def Code.shape (c : Code g) : Shape g := of g c.cell

def code (α : Shape g) : Code g :=
  ⟨_, fun i => α.cell ((Finite.equivFin _).symm i)⟩

def codeIso (α : Shape g) : α.Iso α.code.shape :=
  (iso (Finite.equivFin _).symm (fun _ => rfl)).symm

@[simp] theorem vol_code (α : Shape g) : α.code.shape.vol = α.vol :=
  vol_eq (Finite.equivFin _).symm (fun _ => rfl)

theorem card_le (f : α.Hom β) (hf : Function.Injective f) (c : g.C) :
    Nat.card {s // α.cell s = c} ≤ Nat.card {s // β.cell s = c} := by
  classical
  let X := {s // α.cell s = c} → g.R
  let Y := {s // β.cell s = c} → g.R
  let input (x : X) : α.Sig := α.coord.symm fun s =>
    if h : α.cell s = c then x ⟨s, h⟩ else 0
  have recov (x : X) (s : {s // α.cell s = c}) :
      α.coord (input x) s.val = x s := by simp [input, s.2]
  let send (x : X) : Y := fun s => β.coord (f (input x)) s
  let r : g.𝕜 := fun c' => if c' = c then 1 else 0
  have cut (x : X) : r • input x = input x := by
    apply α.coord.injective
    funext s
    by_cases h : α.cell s = c <;> simp [coord_smul, input, r, h]
  have key : Function.Injective send := by
    intro x y h
    have H : input x = input y := by
      apply hf
      rw [← cut x, ← cut y, map_smul, map_smul]
      apply β.coord.injective
      funext s
      rw [coord_smul, coord_smul]
      by_cases hs : β.cell s = c
      · exact congrArg (_ • ·) (congrFun h ⟨s,hs⟩)
      · simp [r, hs]
    funext s
    rw [← recov x s, ← recov y s, H]
  apply (Nat.pow_le_pow_iff_right g.m_big).mp
  simpa only [X, Y, Grid.R, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card]
    using Nat.card_le_card_of_injective send key

/-- Isomorphic shapes have the same number of slots of each color. -/
theorem relabel_of_iso (e : α.Iso β) :
    ∃ i : α.slot ≃ β.slot, ∀ s, β.cell (i s) = α.cell s := by
  let r (c : g.C) : {s // α.cell s = c} ≃ {s // β.cell s = c} :=
    (Finite.equivFin _).trans <| (finCongr (le_antisymm
      (card_le e.toLinearMap e.injective c)
      (card_le e.symm.toLinearMap e.symm.injective c))).trans (Finite.equivFin _).symm
  exact ⟨_, Equiv.ofFiberEquiv_map r⟩

theorem vol_eq_of_iso (e : α.Iso β) : α.vol = β.vol := by
  obtain ⟨i, hi⟩ := relabel_of_iso e
  exact vol_eq i hi

end Shape
end OAI.NumberTheory.EllipticRank.Gems
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Move_Slot -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems
open scoped Classical
variable {g : Grid} {a b : Shape g} (f : a.Hom b)

def basis (a : Shape g) (x : a.slot) : a.Sig :=
  a.coord.symm fun z => if x = z then 1 else 0

lemma basis_same {r : g.𝕜} {x : a.slot} (h : r (a.cell x) = 1) :
    r • basis a x = basis a x := by
  apply a.coord.injective
  funext y
  rw [a.coord_smul, basis, AddEquiv.apply_symm_apply]
  obtain rfl|e := eq_or_ne x y <;> simp [*]

lemma basis_expand (s : a.Sig) :
    (∑ᶠ x, (a.coord s x).val • basis a x) = s := by
  let := Fintype.ofFinite a.slot
  apply a.coord.injective
  funext y
  rw [finsum_eq_sum_of_fintype]
  simp only [map_sum,Finset.sum_apply,map_nsmul,Pi.smul_apply]
  simp [basis,nsmul_eq_mul]

def cf (z : b.slot) (x : a.slot) := b.coord (f (basis a x)) z

lemma cf_zero {z x} (h : a.cell x ≠ b.cell z) : cf f z x = 0 := by
  let r : g.𝕜 := fun c => if c = b.cell z then 0 else 1
  rw [cf, ← basis_same (r := r) (by simp [r,h]), map_smul, b.coord_smul]
  simp [r]

lemma cf_sum (s : a.Sig) (z) :
    b.coord (f s) z = ∑ᶠ x, cf f z x * a.coord s x := by
  let := Fintype.ofFinite a.slot
  conv_lhs => rw [← basis_expand s]
  simp only [finsum_eq_sum_of_fintype,map_sum,Finset.sum_apply,map_nsmul,Pi.smul_apply]
  simp [cf,nsmul_eq_mul,mul_comm]

abbrev Fiber (a : Shape g) (c : g.C) := {x : a.slot // a.cell x = c}

lemma cf_fiber (s : a.Sig) (z) :
    b.coord (f s) z = ∑ᶠ x : Fiber a (b.cell z), cf f z x * a.coord s x := by
  let := Fintype.ofFinite a.slot
  rw [cf_sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  symm
  apply Fintype.sum_of_injective _ Subtype.val_injective
  · intro x hx
    rw [cf_zero f (fun h => hx ⟨⟨x,h⟩,rfl⟩), zero_mul]
  · exact fun _ => rfl
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Basic -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

namespace ColumnBound

variable [Fintype Y] {c d : ℝ} {f : Y → K}

@[simp] lemma true_iff : ColumnBound v true c f ↔ ∀ y, v (f y) ≤ c := Iff.rfl

@[simp] lemma false_iff : ColumnBound v false c f ↔ ∑ y, v (f y) ≤ c := Iff.rfl

lemma mono (h : ColumnBound v na c f) (hle : c ≤ d) : ColumnBound v na d f := by
  cases na with
  | false => exact false_iff.mpr ((false_iff.mp h).trans hle)
  | true => exact true_iff.mpr fun y => (true_iff.mp h y).trans hle

lemma of_sum (h : ∑ y, v (f y) ≤ c) : ColumnBound v na c f := by
  cases na with
  | false => exact false_iff.mpr h
  | true =>
    exact true_iff.mpr fun y =>
      (Finset.single_le_sum (f := fun y => v (f y))
        (fun _ _ => v.nonneg _) (Finset.mem_univ y)).trans h

lemma of_single (hc : 0 ≤ c) (h : ∀ y, v (f y) ≤ c)
    (hu : ∀ y z, f y ≠ 0 → f z ≠ 0 → y = z) :
    ColumnBound v na c f := by
  apply of_sum
  by_cases hall : ∀ y, f y = 0
  · simpa [hall]
  push Not at hall
  obtain ⟨y,hy⟩ := hall
  rw [Finset.sum_eq_single y]
  · exact h y
  · intro z _ ne
    rw [show f z = 0 by by_contra hz; exact ne (hu z y hz hy), map_zero]
  · simp

end ColumnBound

namespace QPrice

open scoped Classical

variable (P : QPrice S v na k)

section

variable [Finite X] [Finite Y]

@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hinj : Function.Injective f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro x
    refine ColumnBound.of_single zero_le_one ?_ ?_
    · intro y
      by_cases hxy : x = f y <;> simp [hxy, hi]
    · intro y z hy hz
      have ey : x = f y := by by_contra hn; simp [hn] at hy
      have ez : x = f z := by by_contra hn; simp [hn] at hz
      exact hinj (ey.symm.trans ez)
  · intro y
    simp [h]

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f) (hinj : Function.Injective f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf hinj (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) (hinj : Function.Injective f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf hinj fun _ => rfl

lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he e.injective h)
    (P.val_le_of_pull he.symm e.symm.injective fun y => by rw [h, e.apply_symm_apply])

lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)

lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl

end

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite Y
  exact P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro x; apply ColumnBound.of_sum; simp) (by simp [h])

lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp

/-- A general contraction principle. Pull back along a local injection `f`,
multiply pointwise by an bounded pure tensor `g`, sum out `Z`. -/
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hinj : Function.Injective f)
    (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hinj hg hi fun _ => rfl)

section
variable [Finite X]

lemma val_one (L : Layout S X) [Nonempty X] [Subsingleton X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) (fun _ _ _ => Subsingleton.elim ..) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id)
        (fun _ _ _ => Subsingleton.elim ..) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] [Subsingleton X] :
    P.val L (fun _ => c) = scaleBot k (logBot (v c)) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    scaleBot k (logBot (v (T x))) ≤ P.val L T := by
  rw [← P.val_const (Layout.subsingle S Unit)]
  exact P.val_pull_le T ((Layout.subsingle S Unit).local_const L x)
    (fun _ _ _ => Subsingleton.elim ..)

lemma val_delta_mul [DecidableEq X] (L : Layout S X) (x : X) (c : K) :
    P.val L (fun y => if y = x then c else 0) = scaleBot k (logBot (v c)) :=
  le_antisymm (by
    let U := Layout.subsingle S Unit
    rw [← P.val_const U]
    exact P.val_le_of_push (U.local_const L x) (by simp [eq_comm]))
    (by simpa using P.entry_le_val L (fun y => if y = x then c else 0) x)

lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  rw [P.val_delta_mul]
  simp [scaleBot, logBot]

end

lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]

lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))

end QPrice
end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Width -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

section
variable {I : Type} [Finite I] (a : I → S) (X Y : Type) [Nonempty X] [Nonempty Y]

lemma shared_nonneg [Finite X] :
    0 ≤ p.val (Layout.shared a X) (shared I X K) := by
  simpa [shared, logBot, scaleBot] using p.entry_le_val (Layout.shared a X) (shared I X K)
    (fun _ => Classical.arbitrary X)

lemma shared_real [Finite X] :
    p.val (Layout.shared a X) (shared I X K) =
      ↑(p.real (Layout.shared a X) (shared I X K)) := by
  apply p.val_eq_real
  exact mt p.val_eq_bot.mpr (ne_bot_of_le_ne_bot (by simp) (shared_nonneg p a X))

variable [Fintype X] [Fintype Y]

private lemma compr (m n : ℕ)
    (h : ↑m * Real.log (Fintype.card X) ≤ ↑n * Real.log (Fintype.card Y)) :
    ↑m * p.real (Layout.shared a X) (shared I X K) ≤
      ↑n * p.real (Layout.shared a Y) (shared I Y K) := by
  classical
  rw [← Real.log_pow, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)] at h
  obtain ⟨e⟩ : Nonempty ((Fin m → X) ↪ (Fin n → Y)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
    WithBot.coe_nsmul, ← shared_real, ← shared_real, ← p.val_tpow, ← p.val_tpow]
  let f (x : Fin m → I → X) j i := e (fun k => x k i) j
  refine p.val_le_of_pull (f := f) ?_ ?_ ?_
  · intro s x y h j i he
    exact congrFun (congrArg e (funext (fun k => h k i he))) j
  · intro x y h
    exact funext fun k => funext fun i => congrFun (e.injective (funext fun j =>
      congrFun (congrFun h j) i)) k
  · intro x
    simp only [tpow_apply, shared, Finset.prod_boole, Finset.mem_univ, forall_true_left]
    exact if_congr
      ⟨fun h j i i' => congrFun (congrArg e (funext (fun k => h k i i'))) j,
       fun h k i i' => congrFun (e.injective (funext (fun j => h j i i'))) k⟩ rfl rfl

private lemma lin {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hb : 0 ≤ b)
    (h : ∀ m n : ℕ, m*x ≤ n*y → m*a ≤ n*b)
    (h' : ∀ n m : ℕ, n*y ≤ m*x → n*b ≤ m*a) :
    a = b / y * x := by
  by_contra hn
  obtain ⟨m,hm⟩ := exists_nat_gt (b / |a - b / y * x|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),
    ← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m), ← abs_mul] at hm
  let n := ⌊(m : ℝ) * x / y⌋₊
  have lo : ↑n ≤ (m : ℝ) * x / y := Nat.floor_le (by positivity)
  have hi : (m : ℝ) * x / y ≤ ↑n.succ := by
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have l := h' n m ((le_div_iff₀ hy).mp lo)
  have u := h m n.succ ((div_le_iff₀ hy).mp hi)
  rw [Nat.cast_succ] at u hi
  apply not_le_of_gt hm
  rw [abs_le]
  rw [div_eq_mul_inv] at hi lo ⊢
  constructor
  · linarith only [l, mul_le_mul_of_nonneg_right hi hb]
  · linarith only [u, mul_le_mul_of_nonneg_right lo hb]

end

lemma width_nonneg (s : Finset S) : 0 ≤ p.width s := by
  have h := p.shared_nonneg (Subtype.val : s → S) Bool
  rw [shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact div_nonneg h (Real.log_pos one_lt_two).le

lemma width_empty : p.width ∅ = 0 := by
  let a := (Subtype.val : (∅ : Finset S) → S)
  have e := p.shared_real a Bool
  have h : shared (∅ : Finset S) Bool K = fun _ => 1 :=
    funext fun _ => ite_eq_left (fun i => isEmptyElim i)
  rw [h, p.val_one, ← WithBot.coe_zero] at e
  rw [width, h, ← WithBot.coe_eq_coe.mp e, zero_div]

lemma val_shared (s : Finset S) (X : Type) [Fintype X] [Nonempty X] :
    p.val (Layout.shared (Subtype.val : s → S) X) (shared s X K) =
      ↑(p.width s * Real.log (Fintype.card X)) := by
  let a := (Subtype.val : s → S)
  rw [shared_real, width]
  have h := shared_nonneg p a Bool
  rw [shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact congrArg _ (lin
    (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := X))))
    (Real.log_pos one_lt_two) h
    (by simpa using compr p a X Bool) (by simpa using compr p a Bool X))

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Push -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Relabeling sparse presentations
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)

variable {X Y I : Type} {L : Layout S X} {M : Layout S Y}

lemma local_extend [Nonempty Y] (P : I → Prop) (f : I → X) (g : I → Y)
    (h : ∀ s i j, P i → P j → L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    ∃ k : X → Y, L.Local M k ∧ ∀ i, P i → k (f i) = g i := by
  classical
  let y := Classical.arbitrary Y
  have hh (s) (l : L.Leg s) :
      ∃ z, ∀ i, P i → L.coord s (f i) = l → M.rel s z (g i) := by
    by_cases hex : ∃ i, P i ∧ L.coord s (f i) = l
    · obtain ⟨i,hi,e⟩ := hex
      exact ⟨g i, fun j hj e' => h s i j hi hj ((L.coord_eq_iff ..).mp (e.trans e'.symm))⟩
    · exact ⟨y, fun i hi e => (hex ⟨i,hi,e⟩).elim⟩
  choose z hz using hh
  choose k hk using fun x => M.glue y (fun s => z s (L.coord s x))
  refine ⟨k, fun s a b h => ?_, fun i hi => ?_⟩
  · refine M.trans (hk a s) ?_
    rw [(L.coord_eq_iff ..).mpr h]
    exact M.symm (hk b s)
  · exact M.separate fun s => M.trans (hk _ s) (hz s _ i hi rfl)

lemma push_shared {I J : Type} [Nonempty J] (K : Type) [Field K] :
    push (fun i (_ : J) => i) (fun _ => 1) = shared J I K := by
  classical
  let j := Classical.arbitrary J
  funext x
  unfold shared
  split
  · rename_i h
    have hef : Function.Injective (fun i : I => fun _ : J => i) :=
      fun _ _ e => congrFun e j
    have e : x = fun _ => x j := funext fun _ => h _ _
    rw [e]
    exact View.push_injective _ hef _ _
  · rename_i h
    apply View.push_of_notMem
    rintro ⟨i,rfl⟩
    exact h (fun _ _ => rfl)

variable [Finite X] [Finite Y] [Finite I]

lemma val_push_le {f : X → Y} (hf : L.Local M f) (T : X → K) :
    p.val M (push f T) ≤ p.val L T := by
  classical
  let := Fintype.ofFinite X
  exact p.val_le_of_push hf (View.push_apply _ _)

/-- A comparison principle for sparse presentations. If, on nonzero-weight
records, site information in the first labeling determines that in the second,
the price can only decrease in passing to the second. -/
lemma val_push_le_push (t : I → K) (f : I → X) (g : I → Y)
    (h : ∀ s i j, t i ≠ 0 → t j ≠ 0 →
      L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    p.val M (push g t) ≤ p.val L (push f t) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [show push g t = 0 from funext fun y => isEmptyElim y, p.val_zero]
    exact bot_le
  obtain ⟨k,hk,e⟩ := local_extend _ f g h
  have eq : push g t = push k (push f t) := by
    let := Fintype.ofFinite I
    rw [View.push_push]
    funext y
    rw [View.push_apply, View.push_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t i = 0
    · simp [h]
    · rw [Function.comp_apply, e i h]
  rw [eq]
  exact p.val_push_le hk _

lemma val_push_eq_push (t : I → K) (f : I → X) (g : I → Y)
    (h : ∀ s i j, t i ≠ 0 → t j ≠ 0 →
      (L.rel s (f i) (f j) ↔ M.rel s (g i) (g j))) :
    p.val L (push f t) = p.val M (push g t) :=
  le_antisymm
    (p.val_push_le_push _ _ _ fun s i j hi hj => (h s i j hi hj).mpr)
    (p.val_push_le_push _ _ _ fun s i j hi hj => (h s i j hi hj).mp)

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Block -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Summing equivalent copies
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)

variable {X I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
  {T : I → X → K}

lemma val_copies (hs : s.Nonempty) (hL : L.supp ⊆ s) [Nonempty I] (R : X → K)
    (copies : ∀ i, ∃ e : X ≃ X, L.Local L e ∧ ∀ x, T i (e x) = R x) :
    let y := p.val L R + ↑(p.width s * Real.log (Fintype.card I))
    p.val L (∑ i, T i) ≤ y ∧
      (IsBlock s L T → y ≤ p.val L (∑ i, T i)) := by
  classical
  dsimp only
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  choose e loc eq using copies
  let r := tmul R (fun _ : I => 1)
  have h : (∑ i, T i) = push (fun q => e q.2 q.1) r := by
    funext x
    rw [Finset.sum_apply, View.push_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r, tmul_apply, mul_one, Equiv.apply_eq_iff_eq_symm,
      Fintype.sum_ite_eq']
    rw [← eq i, Equiv.apply_symm_apply]
  have h' : tmul R (shared s I K) =
      push (Prod.map id (fun i (_ : s) => i)) r := by
    rw [View.push_tmul, View.push_id, push_shared]
  rw [h, ← p.val_shared s I, ← p.val_tmul, h']
  constructor
  · apply p.val_push_le_push
    rintro a ⟨x,i⟩ ⟨y,j⟩ _ _ hr
    by_cases ha : a ∈ s
    · obtain rfl : i = j := hr.2 ⟨a,ha⟩ rfl
      exact loc i a hr.1
    · exact L.rel_of_notMem (fun h => ha (hL h)) _ _
  · intro hb
    apply p.val_push_le_push
    rintro a ⟨x,i⟩ ⟨y,j⟩ hi hj hr
    by_cases ha : a ∈ s
    · have he := hb a ha i j _ _ hr
      rw [eq, eq] at he
      simp only [r, tmul_apply, mul_one] at hi hj
      obtain rfl := he hi hj
      exact ⟨by simpa using (loc i).symm a hr, fun _ _ => rfl⟩
    · exact ⟨L.rel_of_notMem (fun h => ha (hL h)) _ _,
        fun b e => (ha (e ▸ b.property)).elim⟩

lemma val_block_subtype (hs : s.Nonempty) (hb : IsBlock s L T)
    (P : I → Prop) [DecidablePred P] :
    p.val L (∑ i : {i // P i}, T i) ≤ p.val L (∑ i, T i) := by
  classical
  obtain ⟨a,ha⟩ := hs
  let keep (l : L.Leg a) := ∃ i, P i ∧ ∃ x, T i x ≠ 0 ∧ L.coord a x = l
  let f x : K := if keep (L.coord a x) then 1 else 0
  have hf : L.At a f := (L.at_coord a).then_apply (fun l => if keep l then 1 else 0)
  refine p.val_le_of_pull_mul L.local_id Function.injective_id hf.pure ?_ ?_
  · intro x; dsimp only [f]; split <;> simp
  · intro x
    rw [id_eq, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul,
      ← Finset.sum_subtype (p := P) (Finset.univ.filter P) (by simp) (fun i => T i x),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : T i x = 0
    · simp [h]
    have he : keep (L.coord a x) ↔ P i := by
      refine ⟨?_, fun hp => ⟨i,hp,x,h,rfl⟩⟩
      rintro ⟨j,hj,y,hy,e⟩
      obtain rfl := hb a ha j i y x ((L.coord_eq_iff ..).mp e) hy h
      exact hj
    simp [f, he, mul_ite]

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Crude -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Binary sum inequality implies crude sum inequality

Conclusion as in `OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.Crude`.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

private def Binary (s : Finset S) (c : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
    ∀ t u, p.val L (t+u) ≤ max (p.val L t) (p.val L u) + ↑c

variable {I : Type} {p} {s : Finset S} {c : ℝ}

private lemma Binary.pow (h : Binary p s c) {X : Type} [Finite X] (L : Layout S X)
    (hL : L.supp ⊆ s) (t : I → X → K) {b : WithBot ℝ}
    (ht : ∀ i, p.val L (t i) ≤ b) {n : ℕ} {A : Finset I} (hA : A.card ≤ 2^n) :
    p.val L (∑ i ∈ A, t i) ≤ b + ↑(n * c) := by
  classical
  induction n generalizing A with
  | zero =>
    rw [pow_zero] at hA
    simp only [Nat.cast_zero, zero_mul, WithBot.coe_zero, add_zero]
    rcases Nat.eq_zero_or_pos A.card with he | hp
    · rw [Finset.card_eq_zero.mp he, Finset.sum_empty, p.val_zero]
      exact bot_le
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    simpa using ht i
  | succ n ih =>
    obtain ⟨B,_,hB,eB⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset A) (by simp) (min_le_right (2^n) A.card)
    rw [pow_succ] at hA
    rw [← Finset.sum_sdiff hB, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add,
      ← add_assoc]
    apply (h L hL ..).trans
    exact add_le_add
      (max_le (ih (by rw [Finset.card_sdiff_of_subset hB]; omega)) (ih (by omega)))
      le_rfl

lemma crude (p : QPrice S v na k) (s : Finset S) (hs : s.Nonempty) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
        L.supp ⊆ s →
        ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, p.val L (T i) ≤ b) →
          p.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I)) := by
  obtain ⟨c₀,h₀⟩ := p.binary s hs
  let c := max 0 c₀
  have hc : 0 ≤ c := le_max_left ..
  have h : Binary p s c :=
    fun L hL t u => (h₀ L hL t u).trans
      (add_le_add le_rfl (WithBot.coe_le_coe.mpr (le_max_right ..)))
  have pos := Real.log_pos one_lt_two
  refine ⟨2*c / Real.log 2, by positivity, ?_⟩
  intro X I _ _ L hL t b ht
  suffices ∃ n : ℕ, Fintype.card I ≤ 2^n ∧
      ↑n * Real.log 2 ≤ 2 * Real.log (Fintype.card I) by
    obtain ⟨n,hn,en⟩ := this
    apply (h.pow L hL t ht (n := n) (by simpa)).trans
    refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_right_comm _ c, mul_right_comm 2 c]
    exact mul_le_mul_of_nonneg_right en hc
  rcases lt_or_ge (Fintype.card I) 2 with hI | hI
  · refine ⟨0, by rw [pow_zero]; omega, ?_⟩
    rcases (show Fintype.card I = 0 ∨ Fintype.card I = 1 by omega) with e | e <;> simp [e]
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ Fintype.card I by omega) one_lt_two
  refine ⟨n+1,hi.le,?_⟩
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← Real.log_pow, two_mul]
  exact add_le_add (Real.log_le_log (by positivity) (by exact_mod_cast lo))
    (Real.log_le_log (by positivity) (by exact_mod_cast hI))

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_Transcendence_Tensor_Price_Basic -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]

theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]

theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]

theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

/-! ## Wires -/

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]

theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)

def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit

def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X

def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty

theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))

def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2

theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))

theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

/-! ## Exact supply -/

theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩

theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩

theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩

theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)

theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f

theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)

theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z

theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha

theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)

/-! ## Short sums -/

theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

namespace ShortSupply

theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩

theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩

theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩

theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)

theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

end ShortSupply

/-! ## Tensor price upper bounds -/

theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))

theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp

theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp

theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp

theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp

namespace TP

theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h

theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..

theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp

theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)

theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)

theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])

theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)

/-- Sum out a whole index, at no extra cost. -/
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)

/-- Contract a wire. -/
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]

/-- Send an index computed locally at s as a parameter to t. -/
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]

/-- Move one leg from t to s, paying for a wire s-to-t. -/
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg

end TP

namespace Width

variable {A B : Set S}

theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))

theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X

end Width

/-- If all summands are restrictions of a common resource, add them by
sharing a control index. -/
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)

end OAI.NumberTheory.Transcendence.Tensor

end
end

/- OAI_NumberTheory_Transcendence_Tensor_Price_Power -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Taking roots of price upper bounds

If a block (tensor power) is a sum of terms with price bounds, the
`ShortSupply` witnesses for those terms combine over repetitions of the
block. In the log-cardinality rate we need only pay an additional
`bits`(index set) per block. In particular we have a price upper bound
if blocks give arbitrarily good rates with o(block length) additional
bits.

The bookkeeping uses `Rate`: supplies along affine lines with arbitrary
fixed overhead in cost and log-cardinality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}

namespace ShortSupply

theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]

theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]

theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)

theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))

end ShortSupply

def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)

theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩

/-- Supply along any slope pair on a finite initial segment. -/
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)

theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)

theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)

theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl

/-- Pool equal letters of a word together for supply estimates. -/
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))

theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)

/-- An upper bound from arbitrarily good growing blocks. -/
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

/- OAI_NumberTheory_Transcendence_Tensor_Price_Sums -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Adding price bounds

Expand a block power of a sum and group the words by type. Within one type
the terms are restrictions of a common resource (in fact permutations), so
we can use `TP.sum_res`. This charges width times the log of the type class
size. There are just subexponentially many types, so the block criterion lets
us combine without further loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

/-- Kraft length of a word is at least log size of its type class. -/
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha

variable {S X : Type} [Dist S] {L : Layout S X}

omit [Dist S] in
/-- Products of the same type are mutual restrictions by local permutation. -/
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha

variable [Finite X] {w p q : ℝ}

/-- Assign each summand a length. Pay width times length. -/
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm

/-- Uniform sum bound. -/
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)

/-- Sharp sum bound, in exponential form. -/
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)

theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)

theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])

theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)

theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

/- OAI_NumberTheory_Transcendence_Tensor_Flat_Profile -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

abbrev sh (s : Finset Plane) (I : Type) := Layout.shared (fun x : s => x.val) I

/-- Exponential units (base two). We test only nonempty finite formats. -/
structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)

namespace Profile

variable (v : Profile) {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

lemma pull {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)

lemma equiv (e : Y ≃ X) (hf : M.Local L e) (h : ∀ y, U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h, e.apply_symm_apply]))

lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let t (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  rw [← v.equiv e (M := Layout.pi l) (U := tpi t), v.prod]

  · rw [Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl

lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)

lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))

lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h

lemma le_one (h : L.Pure T) : v.ρ L T ≤ 1 := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  apply v.pure_le h
  intro hz
  simpa using congrFun hz (Classical.arbitrary _)

lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))

def log (L : Layout Plane X) (T : X → ℂ) := Real.logb 2 (v.ρ L T)

lemma log_nn (L : Layout Plane X) (T : X → ℂ) : 0 ≤ v.log L T := by
  by_cases h : T = 0
  · simp [log, h, v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)

lemma rpow_log (L : Layout Plane X) (h : T ≠ 0) : (2:ℝ) ^ v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))

/-! ### Selector scaling -/

def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)

def overhead (s : Finset Plane) := v.shPrice s Bool

lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..

lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)

lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared, Finset.prod_boole, funext_iff]

  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl

lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]

lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]

  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]

lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}

abbrev word (t : I → X → ℂ) (f : Fin n → I) := tpi (fun j => t (f j))

def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))

omit [Finite X] [Nonempty X] in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [word, Fintype.prod_sum]

lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)

lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod₀
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h

def group (L : Layout Plane X) (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : ℝ :=
  ∑ f : {f // wordType f = a}, v.ρ (L.pow n) (word t f) ^ p

lemma group_nn (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : 0 ≤ v.group L t p a :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)

lemma group_eq (t : I → X → ℂ) (f : Fin n → I) (hd : 0 < v.overhead s) :
    v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f ^ (v.overhead s)⁻¹ := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [weight, Real.mul_rpow (v.nonneg ..) (by positivity),
    mul_comm (v.overhead s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_rpow_inv (by positivity) hd.ne', rpow_bits, mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun g _ => congrArg (· ^ (v.overhead s)⁻¹)
    (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
      (v.mono (res_of_wordType_eq g.property L t))))

lemma pow_sum (t : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, v.ρ L (t i) ^ p) ^ n = ∑ a : I → Fin (n + 1), v.group L t p a := by
  unfold group
  rw [Fintype.sum_fiberwise wordType (fun f => v.ρ (L.pow n) (word t f) ^ p)]
  have h (f : Fin n → I) : ∏ j, v.ρ L (t (f j)) ^ p = v.ρ (L.pow n) (word t f) ^ p :=
    (Real.finsetProd_rpow _ _ (fun _ _ => v.nonneg ..) p).trans
      (congrArg (· ^ p) (v.prod _ _).symm)
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm), ← Fintype.prod_sum (fun (_ : Fin n) i => v.ρ L (t i) ^ p)]
  simp

lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]

lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)

  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le

/-! ### Direct sum -/

def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j

omit [Nonempty X] [Finite Y] [Nonempty Y] in
/-- If several disjoint summands yield a common resource, the direct sum
yields it tensored with a selector: at each site use block membership to
multiplex restrictions. -/
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0

  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine ite_eq_right ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [ite_eq_left (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]

lemma weight_le {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (f : Fin n → I) :
    v.weight s L t f ≤ v.ρ L (∑ i, t i) ^ n := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [← v.pow, pow_words, weight, ← v.sh_eq_exp, ← v.mul]
  have hL' := (L.supp_pow n).trans hL
  refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
    (fun g => res_of_wordType_eq g.property L t))
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => ht a ha _ _ _ _ (r k) (hx k) (hy k))

lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)

end Profile

lemma sh_supp (s : Finset Plane) (I : Type) : (sh s I).supp ⊆ s :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))

/-! ### Dropping labels -/

section

variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}

/-- A special restriction by pushforward, useful also for integral
kernels with controlled error amplification. -/
def Push {X Y : Type} [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K) : Prop :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y

namespace Push

variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}

lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩

lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩

lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]

lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]

lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have : Nonempty (↥s) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (x ⟨_, ha⟩, x ⟨_, hb⟩)), wire_mul]

lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split

    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp

end Push
end

namespace Profile

variable (v : Profile) {s t : Finset Plane}

lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (ite_eq_left
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]

lemma overhead_mono (h : s ⊆ t) : v.overhead s ≤ v.overhead t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    exact v.overhead_nn _
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))) (v.mono (Push.sh_drop h hs).res)

lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)

/-! ### TP upper bound -/

/-- Paying at most the cost of wires. -/
def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b

/-- Paying the cost of wires. -/
def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b

lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))

variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}

lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le

lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]

  refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))

lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h

lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring

/-! ### FlatTest : exactly the tight profiles -/

open SensorTwo

lemma Tight.pos (hv : v.Tight) (hs : 2 ≤ s.card) : 0 < v.overhead s := by
  obtain ⟨a, ha, b, hb, h⟩ := Finset.one_lt_card.mp hs
  have h' : ({a, b} : Finset Plane) ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact (show 0 < v.overhead {a, b} from (hv _ _).symm ▸ dist_pos.mpr h).trans_le
    (v.overhead_mono h')

lemma directSum (hs : s.Nonempty) (hL : L.supp ⊆ s) (hd : 0 < v.overhead s)
    {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ) :
    v.ρ (L.prod (sh s I)) (blockTensor s t) ^ (v.overhead s)⁻¹ =
      ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  let d (i : I) (z : s → I) := if z = (fun _ => i) then (1:ℂ) else 0
  have he : blockTensor s t = ∑ i, tmul (t i) (d i) := by funext; simp [blockTensor, d]
  have hb : Block s (L.prod (sh s I)) (fun i => tmul (t i) (d i)) := by
    intro a ha i j x y r hx hy
    simp [d] at hx hy
    have hr := r.2 ⟨a, ha⟩ rfl
    rwa [hx.1, hy.1] at hr
  rw [he, v.direct hb hs ((L.supp_prod _).trans
    (Set.union_subset hL (sh_supp _ _))) hd]

  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (sh s I).Pure (d i) :=
    Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ (fun _ => i))
  have hn : d i ≠ 0 := fun h => by simpa [d] using congrFun h (fun _ => i)
  rw [v.mul, le_antisymm (v.le_one hp) (v.one_le _ hn), mul_one]

def Tight.test (hv : v.Tight) : FlatTest where
  ρ := v.ρ
  nonneg := v.nonneg
  zero := v.zero
  mono := v.mono
  prod := v.prod
  directSum _ hs := ⟨_, hv.pos hs, fun _ hL =>
    directSum (Finset.card_pos.mp (by omega)) hL (hv.pos hs)⟩
  bit a b := by rw [v.wire_eq, hv, bits_bool, mul_one]

omit [Nonempty X] in
lemma block_res {I : Type} [Fintype I] (t : I → X → ℂ) :
    (L.prod (sh s I)).Res (blockTensor s t) L (∑ i, t i) := by
  -- Same contraction as SensorTwo.FlatPrices.
  have eq : ∑ i, t i = fun x => ∑ y, blockTensor s t (x, y) := by
    funext
    unfold blockTensor
    rw [Finset.sum_comm]
    simp
  rw [eq]
  exact Layout.res_contract ..

def ofTest (w : FlatTest) : Profile where
  ρ := w.ρ
  nonneg := w.nonneg
  zero := w.zero
  mono := w.mono
  prod := w.prod
  weak s := by
    obtain ⟨a, b, h⟩ := exists_pair_ne Plane
    let s' := insert a (insert b s)
    obtain ⟨c, hc, he⟩ := w.directSum s' (Finset.one_lt_card.mpr
      ⟨a, by simp [s'], b, by simp [s'], h⟩)
    refine ⟨c, hc.le, ?_⟩
    intro X _ _ L hL I _ _ T
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => w.ρ L (T i)) Finset.univ_nonempty
    refine ⟨i, (w.mono (block_res (s := s') T)).trans ?_⟩
    have sub : L.supp ⊆ s' := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hL hx))
    unfold sh
    rw [← Real.rpow_le_rpow_iff (w.nonneg ..) (mul_nonneg (w.nonneg ..) (by positivity))
        (inv_pos.mpr hc), he L sub,
      Real.mul_rpow (w.nonneg ..) (by positivity), mul_comm c,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_rpow_inv (by positivity) hc.ne',
      rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun j hj => Real.rpow_le_rpow (w.nonneg ..) (hi j hj) (by positivity))

lemma tight_ofTest (w : FlatTest) : (ofTest w).Tight := by
  intro a b
  have h := (ofTest w).wire_eq a b Bool
  rw [bits_bool, mul_one] at h
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective (h.symm.trans (w.bit ..))

omit [Finite X] [Nonempty X] in
lemma ftp_iff : FTP L T p ↔ ∀ v : Profile, v.Tight → v.ρ L T ≤ 2 ^ p :=
  ⟨fun h _ hv => h hv.test, fun h w => h _ (tight_ofTest w)⟩

end Profile

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Direct -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}

private lemma expBot_nsmul (x) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  simpa using expBot_sum (Finset.range n) (fun _ => x)

open scoped Classical in
private lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n

private abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))

omit [Finite X] in
private lemma pow_expand (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]

omit [Finite X] [Fintype I] in
private lemma word_copy (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ b : (Fin n → X) ≃ (Fin n → X), (L.pow n).Local (L.pow n) b ∧
      ∀ x, word T g (b x) = word T f x := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h.symm
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl X),
    fun _ _ _ h j => h _, fun x => ?_⟩
  change (∏ j, T (g j) (x (e j))) = ∏ j, T (f j) (x j)
  exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])

private abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}

-- Total soft budget for words of type a.
private def pot (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => p.val (L.pow n) (word T f.val)

open scoped Classical in
private lemma soft_expand (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => p.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot p w L T a) := by
  rw [nsmul_soft]
  simp only [pot, word, Layout.pow, p.val_tpi]
  exact soft_fiberwise w wordType _

private lemma pot_eq (w : ℝ) (L : Layout S X) (T : I → X → K)
    {a : I → Fin (n + 1)} (f : Fiber a) :
    pot p w L T a = p.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card (Fiber a))) := by
  have : Nonempty (Fiber a) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  have h := f.property.trans g.property.symm
  obtain ⟨e,he,eq⟩ := word_copy L T h
  exact (p.val_equiv e he (fun x => (eq x).symm)).symm

omit [Finite X] [Fintype I] in
private lemma word_block {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) (n : ℕ) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))

lemma fold {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    p.val L (∑ i, T i) ≤ soft (p.width s) (fun i => p.val L (T i)) := by
  classical
  obtain ⟨c, hc, h⟩ := p.crude s hs
  have hw := p.width_nonneg s
  refine le_of_log_types I hc fun n => ?_
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have hLn := (L.supp_pow n).trans hL
  -- By crude inequality it suffices to bound each type. A single
  -- representative plus corresponding shared label can produce its sum.
  refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [Fintype.sum_empty, p.val_zero]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  exact (p.val_copies hs hLn _ (fun g : Fiber a =>
    word_copy L T (f.property.trans g.property.symm))).1

lemma direct {L : Layout S X} {T : I → X → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hb : IsBlock s L T) :
    p.val L (∑ i, T i) = soft (p.width s) (fun i => p.val L (T i)) := by
  apply le_antisymm (p.fold hs hL T)
  classical
  have hw := p.width_nonneg s
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  -- Conversely in the direct-sum case the power can produce any word
  -- plus corresponding shared label, so covers each type budget.
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [pot, soft_empty]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  have hLn := (L.supp_pow n).trans hL
  have hbn := word_block hb n
  refine le_trans ?_ (p.val_block_subtype hs hbn (fun g => wordType g = a))
  exact (p.val_copies hs hLn _ (fun g : Fiber a =>
    word_copy L T (f.property.trans g.property.symm))).2
    (fun b h i j x y r hx hy => Subtype.ext (hbn b h i j x y r hx hy))

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Diagonal -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)

variable {X I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}

lemma diagonal (hs : s.Nonempty) (t : I → K) :
    p.val (Layout.shared (Subtype.val : s → S) I) (push (fun i _ => i) t) =
      soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  classical
  have eq : push (fun i (_ : s) => i) t =
      ∑ i, fun x => if x = fun _ => i then t i else 0 := by
    funext x
    simp [View.push_apply, eq_comm]
  rw [eq, p.direct hs]
  · simp only [p.val_delta_mul]
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
  · intro a ha i j x y h hx hy
    have ex : x = fun _ => i := by by_contra n; exact hx (ite_eq_right n)
    have ey : y = fun _ => j := by by_contra n; exact hy (ite_eq_right n)
    subst x y
    exact h ⟨a,ha⟩ rfl

lemma le_diagonal (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a, a ∉ s → ∀ i j, t i ≠ 0 → t j ≠ 0 → L.rel a (f i) (f j)) :
    p.val L (push f t) ≤ soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) := by
  rw [← p.diagonal hs]
  apply p.val_push_le_push
  intro a i j hi hj hr
  by_cases ha : a ∈ s
  · obtain rfl : i = j := hr ⟨a,ha⟩ rfl
    exact L.refl ..
  · exact h a ha i j hi hj

lemma diagonal_le (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a ∈ s, ∀ i j, t i ≠ 0 → t j ≠ 0 → L.rel a (f i) (f j) → i = j) :
    soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) ≤ p.val L (push f t) := by
  rw [← p.diagonal hs]
  apply p.val_push_le_push
  intro a i j hi hj hr b e
  subst a
  exact h b b.property i j hi hj hr

lemma val_label (hs : s.Nonempty) (f : I → X) (t : I → K)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    p.val L (push f t) = soft (p.width s) (fun i => scaleBot k (logBot (v (t i)))) :=
  le_antisymm
    (p.le_diagonal hs _ _ fun a na i j _ _ => (h a i j).mpr (fun ha => (na ha).elim))
    (p.diagonal_le hs _ _ fun a ha i j _ _ r => (h a i j).mp r ha)

lemma val_uniform [Nonempty I] (hs : s.Nonempty) (f : I → X)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    p.val L (push f (fun _ => 1)) = ↑(p.width s * Real.log (Fintype.card I)) := by
  rw [p.val_label hs f _ h, soft_const]
  simp [scaleBot]

lemma val_atom (a : S) (T : I → K) :
    p.val (Layout.atom a I) T =
      soft (p.width {a}) (fun i => scaleBot k (logBot (v (T i)))) := by
  simpa using p.val_label (L := Layout.atom a I) (s := {a}) (by simp) id T (by simp)

lemma val_wire (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p.val (Layout.wire a b X) (wire X K) = ↑(p.dist a b * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  have h : wire X K = push (fun x => (x,x)) (fun _ => 1) := by
    funext ⟨x,y⟩
    simp [View.push_apply, wire, ite_and]
  rw [h, dist_eq, Nat.card_eq_fintype_card]
  exact p.val_uniform (by simp) _ (by simp [Layout.wire, or_imp])

lemma width_mono {s t : Finset S} (h : s ⊆ t) : p.width s ≤ p.width t := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [p.width_empty]
    exact p.width_nonneg _
  have : Nonempty (↥s) := hs.to_subtype
  have : Nonempty (↥t) := (hs.mono h).to_subtype
  rw [← mul_le_mul_iff_of_pos_right (Real.log_pos (show (1:ℝ) < Fintype.card Bool by simp)),
    ← WithBot.coe_le_coe, ← p.val_shared s Bool, ← p.val_shared t Bool,
    ← push_shared, ← push_shared]
  apply p.val_push_le_push
  intro a i j _ _ hr b e
  exact hr ⟨b,h b.property⟩ e

lemma dist_nonneg (a b : S) : 0 ≤ p.dist a b := p.width_nonneg _

lemma dist_comm (a b : S) : p.dist a b = p.dist b a := by
  classical
  rw [dist_eq, dist_eq, Finset.pair_comm]

lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, p.val L (T i) ≤ b) :
    p.val L (∑ i, T i) ≤ b + ↑(p.width s * Real.log (Fintype.card I)) :=
  (p.fold hs hL T).trans (soft_le_add_log_card (p.width_nonneg _) h)

lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    p.val L (T + U) ≤ max (p.val L T) (p.val L U) + ↑(p.width s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    p.val_sum_le hs hL (T := ![T,U]) (b := max (p.val L T) (p.val L U))
      (by intro i; fin_cases i <;> simp)

lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, scaleBot k (logBot (v (T x))) ≤ b) :
    p.val L T ≤ b + ↑(p.width s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  have h₁ := p.le_diagonal (L := L) hs id T fun a ha _ _ _ _ =>
    L.rel_of_notMem (fun h => ha (hL h)) ..
  rw [View.push_id] at h₁
  exact h₁.trans (soft_le_add_log_card (p.width_nonneg _) h)

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Movement -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open Layout (atom)

variable {I X Y : Type} [Finite X] [Finite Y]

lemma via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩)
    (by rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩; simp; aesop) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])

lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e

private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      p.dist a b * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.dist_nonneg ..) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      p.dist c d * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact p.via_wire L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [p.dist_comm]; exact h .., h ..⟩

lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      p.dist a b * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) := by
    apply Layout.ext
    intro s x y
    exact and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..

lemma move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      p.dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.dist_nonneg ..) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact p.move_leg_left ..

lemma move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, p.dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact p.move_one L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])

/-- Movement cost over all legs. -/
lemma move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, p.dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim

/-- Uniform movement cost. -/
lemma move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, p.dist (f i) (g i) ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  exact (p.move ..).trans <| Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)

open View (push)

variable [DecidableEq S]

lemma width_insert (s : Finset S) {a : S} (ha : a ∈ s) (b : S) :
    p.width (insert b s) ≤ p.width s + p.dist a b := by
  let L := Layout.shared (Subtype.val : s → S) Bool
  let f (i : Bool) := (i, fun _ : s => i)
  have h x : p.val ((atom x Bool).prod L) (push f (fun _ => 1)) =
      ↑(p.width (insert x s) * Real.log (Fintype.card Bool)) := by
    refine p.val_uniform (by simp) f ?_
    intro y i j
    constructor
    · intro r hy
      rcases Finset.mem_insert.mp hy with e | hs
      · exact r.1 e
      · exact r.2 ⟨y,hs⟩ rfl
    · intro e
      exact ⟨fun hy => e (Finset.mem_insert.mpr (.inl hy)), fun i h =>
        e (Finset.mem_insert.mpr (.inr (h.symm ▸ i.property)))⟩
  have w := p.via_wire L (push f (fun _ => 1)) a b
  rw [h, h, Finset.insert_eq_of_mem ha, p.val_wire, Nat.card_eq_fintype_card,
    ← WithBot.coe_add, WithBot.coe_le_coe, ← add_mul,
    mul_le_mul_iff_of_pos_right (Real.log_pos (by simp))] at w
  exact w

omit [DecidableEq S] in
lemma dist_triangle (a b c : S) : p.dist a c ≤ p.dist a b + p.dist b c := by
  classical
  rw [dist_eq _ a c, dist_eq _ a b]
  refine (p.width_mono ?_).trans (p.width_insert {a,b} (by simp : b ∈ _) c)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  tauto

omit [DecidableEq S] in
lemma width_le_star (a : S) (s : Finset S) :
    p.width s ≤ p.dist a a + ∑ b ∈ s, p.dist a b := by
  classical
  refine (p.width_mono (Finset.subset_insert a s)).trans ?_
  induction s using Finset.induction_on with
  | empty => simp [dist_eq]
  | insert b s hb ih =>
    rw [Finset.insert_comm, Finset.sum_insert hb, add_comm (p.dist a b), ← add_assoc]
    exact (p.width_insert _ (Finset.mem_insert_self ..) _).trans (add_le_add ih le_rfl)

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Bounds -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Kernel bounds
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

variable {X Y : Type} [Fintype X] [Fintype Y]
  {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
  {f : X × Y → K}

lemma column_entry {g : Y → K} {c : ℝ} (h : ColumnBound v na c g) (y) :
    v (g y) ≤ c := by
  cases na
  · exact (Finset.single_le_sum (f := fun y => v (g y))
      (fun _ _ => v.nonneg _) (Finset.mem_univ y)).trans (ColumnBound.false_iff.mp h)
  · exact ColumnBound.true_iff.mp h y

lemma bounded_kernel (c : K) (hf : (L.prod M).Pure f)
    (hi : ∀ x, ColumnBound v na (v c) (fun y => f (x,y)))
    (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    p.val M U ≤ scaleBot k (logBot (v c)) + p.val L T := by
  by_cases hc : c = 0
  · have h0 x y : f (x,y) = 0 := by
      have := column_entry (hi x) y
      rw [hc, map_zero] at this
      exact v.eq_zero.mp (le_antisymm this (v.nonneg _))
    rw [show U = 0 from funext fun y => by simp [h, h0], p.val_zero]
    exact bot_le
  rw [← p.val_smul]
  refine p.mono_kernel (((L.prod M).pure_const c⁻¹).mul hf) ?_ ?_
  · intro x
    cases na
    · rw [ColumnBound.false_iff]
      simp only [map_mul, map_inv₀, ← Finset.mul_sum]
      rw [inv_mul_le_iff₀ (v.pos hc), mul_one]
      exact ColumnBound.false_iff.mp (hi x)
    · rw [ColumnBound.true_iff]
      intro y
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (v.pos hc), mul_one]
      exact ColumnBound.true_iff.mp (hi x) y
  · intro y
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]

lemma na_kernel (p : QPrice S v true k) {b : WithBot ℝ} (hf : (L.prod M).Pure f)
    (hi : ∀ i, scaleBot k (logBot (v (f i))) ≤ b)
    (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    p.val M U ≤ b + p.val L T := by
  rcases isEmpty_or_nonempty (X × Y) with hem | hn
  · rw [show U = 0 from funext fun y => by
      rw [h, Finset.sum_eq_zero (fun x _ => isEmptyElim (x,y))]
      rfl, p.val_zero]
    exact bot_le
  · obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (f i))
      Finset.univ_nonempty
    exact (p.bounded_kernel (f i) hf (fun x => ColumnBound.true_iff.mpr
      (fun y => hmax (x,y) (Finset.mem_univ _))) h).trans (add_le_add (hi i) le_rfl)

private lemma pair_value (a : S) :
    p.val (Layout.atom a Bool) (fun _ => 1) = ↑(p.width {a} * Real.log 2) := by
  rw [p.val_atom, soft_const]
  simp

private lemma singleton_upper (a : S) (c : K)
    (h : ColumnBound v na (v c) (fun _ : Bool => (1:K))) :
    ↑(p.width {a} * Real.log 2) ≤ scaleBot k (logBot (v c)) := by
  let L := Layout.subsingle S Unit
  rw [← pair_value, ← add_zero (scaleBot ..), ← p.val_one L]
  exact p.bounded_kernel c ((L.prod (Layout.atom a Bool)).pure_const 1)
    (fun _ => h) (by simp)

lemma width_singleton_na (p : QPrice S v true k) (a : S) : p.width {a} = 0 := by
  apply le_antisymm _ (p.width_nonneg _)
  rw [← mul_le_mul_iff_of_pos_right (Real.log_pos one_lt_two), zero_mul]
  have h := p.singleton_upper a 1 (by simp)
  rw [map_one, logBot_one, scaleBot_zero, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact h

lemma width_singleton_arch (p : QPrice S v false k) (hv : v 2 = 2) (a : S) :
    p.width {a} = k := by
  have e : scaleBot k (logBot (v 2)) = ↑(k * Real.log 2) := by
    rw [hv, logBot_of_ne_zero (by norm_num), scaleBot_coe]
  rw [← mul_left_inj' (Real.log_pos one_lt_two).ne', ← WithBot.coe_eq_coe, ← e]
  apply le_antisymm
  · exact p.singleton_upper a 2 (by simp [hv])
  · rw [← p.pair_value, ← p.val_const (Layout.subsingle S Unit)]
    exact p.val_le_of_push ((Layout.atom a Bool).local_const _ ())
      (by simp)

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Nonarch -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Bridge to OAI.NumberTheory.ExtendedRiemannHypothesis prices
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

variable {w : AbsoluteValue K ℝ} {W : Finset S → ℝ}

/-- Conversion to an OAI.NumberTheory.ExtendedRiemannHypothesis price for a target absolute value giving
the scaled charges. -/
def toPrice (p : QPrice S v true k) (hw : IsNonarchimedean w)
    (e : ∀ c, scaleBot k (logBot (v c)) = logBot (w c)) :
    Price p.width w where
  val := p.val
  ultra := hw
  val_eq_bot := p.val_eq_bot
  val_tmul := p.val_tmul
  val_smul L c T := by rw [p.val_smul, e]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hi h
    let := Fintype.ofFinite Y
    refine (p.na_kernel (b := 0) hf ?_ h).trans (zero_add _).le
    intro i
    rw [e, ← logBot_one]
    exact logBot_mono (w.nonneg _) (hi i)
  width_nonneg s _ := p.width_nonneg s
  width_singleton := p.width_singleton_na
  direct := p.direct

/-- Conversely. Requires nonnegative scaling. -/
def ofPrice (q : Price W w) (hk : 0 ≤ k)
    (e : ∀ c, scaleBot k (logBot (v c)) = logBot (w c)) :
    QPrice S v true k where
  val := q.val
  val_eq_bot := q.val_eq_bot
  val_tmul := q.val_tmul
  val_smul L c T := by rw [q.val_smul, e]
  mono_kernel hf hi h := by
    refine q.mono_kernel hf ?_ h
    rintro ⟨x,y⟩
    rw [← logBot_le_logBot (w.nonneg _) zero_le_one, ← e]
    simpa using scaleBot_mono hk
      (logBot_mono (v.nonneg _) (ColumnBound.true_iff.mp (hi x) y))
  binary s hs := ⟨_, fun _ hL => q.val_add_le hs hL⟩

lemma ofPrice_width (q : Price W w) (hk : 0 ≤ k)
    (e : ∀ c, scaleBot k (logBot (v c)) = logBot (w c))
    {s : Finset S} (hs : s.Nonempty) : (ofPrice q hk e).width s = W s := by
  classical
  have : Nonempty (↥s) := hs.to_subtype
  rw [← mul_left_inj' (Real.log_pos (show (1:ℝ) < Fintype.card Bool by simp)).ne',
    ← WithBot.coe_eq_coe, ← val_shared]
  simpa [ofPrice, Nat.card_eq_fintype_card] using
    q.val_shared (Subtype.val : s → S) Bool

def toUnitPrice (p : QPrice S v true 1) (hv : IsNonarchimedean v) :
    Price p.width v := toPrice p hv (by simp)

def ofUnitPrice (q : Price W v) : QPrice S v true 1 :=
  ofPrice q zero_le_one (by simp)

lemma exists_target (hv : IsNonarchimedean v) (hk : 0 ≤ k) :
    ∃ w : AbsoluteValue K ℝ, IsNonarchimedean w ∧
      ∀ c, scaleBot k (logBot (v c)) = logBot (w c) := by
  let f x := expBot (scaleBot k (logBot (v x)))
  have m {x y} (h : v x ≤ v y) : f x ≤ f y :=
    expBot_le_expBot.mpr (scaleBot_mono hk (logBot_mono (v.nonneg _) h))
  have hu : IsNonarchimedean f := fun x y =>
    le_max_iff.mpr ((le_max_iff.mp (hv x y)).imp m m)
  have hpos x : 0 ≤ f x := expBot_nonneg _
  let w : AbsoluteValue K ℝ := {
    toFun := f
    map_mul' := by intros; simp only [f, map_mul, logBot_mul, scaleBot_add, expBot_add]
    nonneg' := hpos
    eq_zero' := by intro x; simp [f]
    , add_le' := fun x y => (hu x y).trans
      (max_le (le_add_of_nonneg_right (hpos y)) (le_add_of_nonneg_left (hpos x)))
  }
  exact ⟨w, hu, fun _ => (logBot_expBot _).symm⟩

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Complex -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Archimedean specializations
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

lemma width_ge_arch (p : QPrice S v false k) (hv : v 2 = 2)
    {s : Finset S} (hs : s.Nonempty) : k ≤ p.width s := by
  obtain ⟨a,ha⟩ := hs
  exact (p.width_singleton_arch hv a).ge.trans (p.width_mono (by simpa))

lemma soft_charge {I : Type} [Fintype I] (hk : 0 < k) {w : ℝ} (hw : 0 < w)
    (t : I → K) :
    soft w (fun i => scaleBot k (logBot (v (t i)))) =
      scaleBot w (logBot (∑ i, v (t i) ^ (k/w))) := by
  rw [soft, ite_eq_right hw.ne']
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl (fun i _ => ?_)))
  rw [scaleBot_scaleBot]
  rcases (v.nonneg (t i)).eq_or_lt with h | h
  · rw [← h, logBot_zero, scaleBot_bot, Real.zero_rpow (by positivity)]
    rfl
  · rw [Real.rpow_def_of_pos h, logBot_of_ne_zero h.ne', scaleBot_coe, expBot_coe,
      div_eq_inv_mul, mul_comm (Real.log _)]

lemma atom_arch {X : Type} [Fintype X] (p : QPrice S v false k)
    (hk : 0 < k) (hv : v 2 = 2) (a : S) (T : X → K) :
    p.val (Layout.atom a X) T = scaleBot k (logBot (∑ x, v (T x))) := by
  rw [p.val_atom, p.width_singleton_arch hv, soft_charge hk hk, div_self hk.ne']
  simp

lemma complex_kernel {X Y : Type} [Fintype X] [Fintype Y]
    {L : Layout S X} {M : Layout S Y} {T : X → ℂ} {U : Y → ℂ}
    (p : QPrice S (NormedField.toAbsoluteValue ℂ) false k)
    {c : ℝ} (hc : 0 ≤ c) {f : X × Y → ℂ} (hf : (L.prod M).Pure f)
    (hi : ∀ x, ∑ y, ‖f (x,y)‖ ≤ c)
    (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    p.val M U ≤ scaleBot k (logBot c) + p.val L T := by
  have e : NormedField.toAbsoluteValue ℂ (c : ℂ) = c := by
    change ‖(c : ℂ)‖ = _
    simp [abs_of_nonneg hc]
  rw [← e]
  refine p.bounded_kernel _ hf (fun x => ?_) h
  rw [e, ColumnBound.false_iff]
  exact hi x

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end
