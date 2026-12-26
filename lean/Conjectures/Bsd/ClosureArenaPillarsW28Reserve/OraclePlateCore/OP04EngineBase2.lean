import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP03EngineBase1

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP04EngineBase2

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.B03HxCore`
- `Conjectures.Bsd.OraclePlateProof.B03bHxObjSub`
- `Conjectures.Bsd.OraclePlateProof.B03cHxHomIso`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.B03HxCore =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim standalone `RankCircuits.HX` core (`Obs`, `ObsOrder`, `Knobs`, `Sig`,
`HXSys`, `Zone`, `ZoneDim`, `IsModularLattice`, `Obj`, `El`, `Sub`, `Hom`)
for `PlateBuild.build`, anchored directly onto `B01aScaleField`/`B01bLawCore`/`B02InternalTools`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/HX/{Obs,ObsOrder,Signature,Basic,Zone,ZoneDim,Object,Sub,Hom}.lean
-/

noncomputable section B03HxCore

namespace Conjectures.Bsd.OraclePlateProof.HX

universe u v

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof.Bridge

/-! ## 0. Strict Ordered Ring Structure on `Scale.R` -/

private theorem neg_to_mod {G : Scale} {x : Hy ℝ} (hx : G.Negligible x) : G.Mod x :=
  ⟨0, by
    by_contra h
    exact hx ⟨0, by simpa only [pow_zero, one_mul, abs_one] using le_of_not_ge h⟩⟩

private theorem scale_add_le_add_left (G : Scale) (a b c : G.R) :
    a ≤ b → c + a ≤ c + b :=
  Quotient.inductionOn₃ a b c fun x y z h => by
    change G.Negligible (max ((z.1 + x.1) - (z.1 + y.1)) 0)
    have h' : G.Negligible (max (x.1 - y.1) 0) := h
    simpa only [add_sub_add_left_eq_sub] using h'

private theorem scale_zero_le_one (G : Scale) : (0 : G.R) ≤ 1 := by
  change G.Negligible (max ((0 : Hy ℝ) - 1) 0)
  have h : max ((0 : Hy ℝ) - 1) 0 = 0 := max_eq_right (by linarith)
  rw [h]; exact G.negligible_zero

private theorem scale_mul_nonneg (G : Scale) (a b : G.R) :
    0 ≤ a → 0 ≤ b → 0 ≤ a * b :=
  Quotient.inductionOn₂ a b fun x y hx hy => by
    change G.Negligible (max (0 - x.1 * y.1) 0)
    have hx' : G.Negligible (max (0 - x.1) 0) := hx
    have hy' : G.Negligible (max (0 - y.1) 0) := hy
    have hx_neg : G.Negligible (max (-x.1) 0) := by simpa only [zero_sub] using hx'
    have hy_neg : G.Negligible (max (-y.1) 0) := by simpa only [zero_sub] using hy'
    have hx_pos_mod : G.Mod (max x.1 0) := by
      have : max x.1 0 = x.1 + max (-x.1) 0 := by
        rcases le_or_gt 0 x.1 with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
        · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
      rw [this]
      exact G.mod_add x.2 (neg_to_mod hx_neg)
    have hy_pos_mod : G.Mod (max y.1 0) := by
      have : max y.1 0 = y.1 + max (-y.1) 0 := by
        rcases le_or_gt 0 y.1 with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), add_zero]
        · rw [max_eq_right h.le, max_eq_left (by linarith)]; ring
      rw [this]
      exact G.mod_add y.2 (neg_to_mod hy_neg)
    have hbd : max (0 - x.1 * y.1) 0 ≤ max (-x.1) 0 * max y.1 0 + max x.1 0 * max (-y.1) 0 := by
      refine max_le ?_ ?_
      · rcases le_or_gt 0 x.1 with hx0 | hx0
        · rcases le_or_gt 0 y.1 with hy0 | hy0
          · have h1 : 0 ≤ max (-x.1) 0 * max y.1 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
            have h2 : 0 ≤ max x.1 0 * max (-y.1) 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
            nlinarith
          · rw [max_eq_left hx0, max_eq_left (by linarith : 0 ≤ -y.1),
              max_eq_right (by linarith : -x.1 ≤ 0), zero_mul, zero_add]
            linarith
        · rcases le_or_gt 0 y.1 with hy0 | hy0
          · rw [max_eq_left (by linarith : 0 ≤ -x.1), max_eq_left hy0,
              max_eq_right (by linarith : -y.1 ≤ 0), mul_zero, add_zero]
            linarith
          · have h1 : 0 ≤ max (-x.1) 0 * max y.1 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
            have h2 : 0 ≤ max x.1 0 * max (-y.1) 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
            nlinarith
      · exact add_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
          (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    exact Scale.negligible_of_abs_le (le_max_right _ _) hbd
      (Scale.negligible_add
        (Scale.negligible_mul_mod hx_neg hy_pos_mod)
        (by rw [mul_comm]; exact Scale.negligible_mul_mod hy_neg hx_pos_mod))

instance instIsOrderedAddMonoidR (G : Scale) : IsOrderedAddMonoid G.R :=
  ⟨fun a b h c => by
    rw [add_comm a c, add_comm b c]
    exact scale_add_le_add_left G a b c h,
   fun a b h c => scale_add_le_add_left G a b c h⟩

instance instZeroLEOneClassR (G : Scale) : ZeroLEOneClass G.R :=
  ⟨scale_zero_le_one G⟩

instance instIsOrderedRingR (G : Scale) : IsOrderedRing G.R :=
  IsOrderedRing.of_mul_nonneg (fun a b ha hb => scale_mul_nonneg G a b ha hb)

instance instIsStrictOrderedRingR (G : Scale) : IsStrictOrderedRing G.R :=
  IsStrictOrderedRing.of_mul_pos (fun a b ha hb =>
    lt_of_le_of_ne (scale_mul_nonneg G a b ha.le hb.le) (mul_ne_zero ha.ne' hb.ne').symm)

/-! ## 1. Observation Precisions & Orders (`HX/{Obs,ObsOrder}.lean`) -/

/-- Observation precision: a scale and a unit for measuring loss (verbatim `HX.Obs`). -/
structure Obs (G : Scale) where
  q : Scale
  le : q ≤ G
  unit : G.R := 1
  pos : 0 < unit := by exact zero_lt_one

instance {G : Scale} : Top (Obs G) :=
  ⟨{ q := G, le := le_rfl, unit := 1, pos := zero_lt_one }⟩

/-- Chosen representative of `x : G.R` in `Hy ℝ`. -/
def rVal {G : Scale} (x : G.R) : Hy ℝ := (Quotient.out x).1

theorem rVal_mod {G : Scale} (x : G.R) : G.Mod (rVal x) := (Quotient.out x).2

theorem mkR_rVal {G : Scale} (x : G.R) : G.mkR (rVal x) (rVal_mod x) = x :=
  Quotient.out_eq x

/-- Vanishing test at observation precision `s` (verbatim `HX.Obs.Vanish`). -/
def Obs.Vanish {G : Scale} (s : Obs G) (x : G.R) : Prop :=
  Much s.q.v (rVal x) (rVal s.unit)

theorem vanish_top {G : Scale} {x : G.R} : (⊤ : Obs G).Vanish x ↔ x = 0 := by
  have h1 : G.Negligible (rVal (1 : G.R) - 1) := by
    have he : G.mkR (rVal (1 : G.R)) (rVal_mod 1) = G.mkR 1 G.mod_one := mkR_rVal 1
    exact (Scale.mkR_eq_iff _ _).mp he
  have hunit_nn : ¬ G.Negligible (rVal (1 : G.R)) := fun hn => by
    have h0 : G.Negligible (1 : Hy ℝ) := by
      have he : (1 : Hy ℝ) = rVal (1 : G.R) - (rVal (1 : G.R) - 1) := by ring
      rw [he, sub_eq_add_neg]; exact Scale.negligible_add hn (Scale.negligible_neg h1)
    exact h0 ⟨0, by simp⟩
  have hunit_mod : G.Mod (rVal (1 : G.R)) := rVal_mod 1
  have hunit_inv : G.Mod (rVal (1 : G.R))⁻¹ := Scale.mod_inv_of_not_neg hunit_nn
  have h_eq : Much G.v (rVal x) (rVal (1 : G.R)) ↔ G.Negligible (rVal x) := by
    constructor
    · intro h hg
      obtain ⟨n, hn⟩ := hg
      obtain ⟨m, hm⟩ := not_not.mp hunit_nn
      change |1| ≤ max 2 |G.v| ^ m * |rVal (1 : G.R)| at hm
      change |1| ≤ max 2 |G.v| ^ n * |rVal x| at hn
      rw [abs_one] at hn hm
      have hB : 0 ≤ max 2 |G.v| := le_trans (by norm_num) (le_max_left _ _)
      obtain ⟨k, hk⟩ := hunit_mod
      change |rVal (1 : G.R)| ≤ max 2 |G.v| ^ k * |1| at hk
      rw [abs_one, mul_one] at hk
      refine h ⟨k + n, ?_⟩
      change |rVal (1 : G.R)| ≤ max 2 |G.v| ^ (k + n) * |rVal x|
      rw [pow_add, mul_assoc]
      exact hk.trans (by
        have := mul_le_mul_of_nonneg_left hn (pow_nonneg hB k)
        simpa only [mul_one] using this)
    · intro hn hg
      obtain ⟨n, hn'⟩ := hg
      obtain ⟨m, hm⟩ := not_not.mp hunit_nn
      change |rVal (1 : G.R)| ≤ max 2 |G.v| ^ n * |rVal x| at hn'
      change |1| ≤ max 2 |G.v| ^ m * |rVal (1 : G.R)| at hm
      rw [abs_one] at hm
      have hB : 0 ≤ max 2 |G.v| := le_trans (by norm_num) (le_max_left _ _)
      refine hn ⟨m + n, ?_⟩
      change |1| ≤ max 2 |G.v| ^ (m + n) * |rVal x|
      rw [abs_one, pow_add, mul_assoc]
      exact hm.trans (mul_le_mul_of_nonneg_left hn' (pow_nonneg hB m))
  change Much G.v (rVal x) (rVal (1 : G.R)) ↔ x = 0
  rw [h_eq]
  constructor
  · intro hn
    rw [← mkR_rVal x]
    exact (Scale.mkR_eq_iff (rVal_mod x) G.mod_zero).mpr (by simpa only [sub_zero] using hn)
  · rintro rfl
    have he : G.mkR (rVal (0 : G.R)) (rVal_mod 0) = G.mkR 0 G.mod_zero := mkR_rVal 0
    simpa only [sub_zero] using (Scale.mkR_eq_iff _ _).mp he

/-- Inclusion tested at observation precision `s` (verbatim `HX.ObsOrder`). -/
class ObsOrder (L : Type*) (G : outParam Scale) [LE L] where
  holds : Obs G → L → L → Prop
  holdsTop (u v) : holds ⊤ u v ↔ u ≤ v
  spec (s) {u v} : u ≤ v → holds s u v
  transitive (s) {u v w} : holds s u v → holds s v w → holds s u w

def LeAt {L : Type*} {G : Scale} [LE L] [ObsOrder L G] (s : Obs G) (u v : L) : Prop :=
  ObsOrder.holds s u v

def EqAt {L : Type*} {G : Scale} [LE L] [ObsOrder L G] (s : Obs G) (u v : L) : Prop :=
  LeAt s u v ∧ LeAt s v u

/-! ## 2. Wire Signatures (`HX/Signature.lean`) -/

/-- Wire signature knobs (verbatim `HX.Knobs`). -/
structure Knobs where
  Wire : Type 1
  Arr : Wire → Wire → Type
  ar : NSA.Obj.{0} → Prop
  wireSpace : Space.{2}
  arrSpace : Space.{1}
  wireLaw : Law Wire wireSpace
  arrLaw : ∀ A B, Law (Arr A B) arrSpace
  allWire : AllLegal Wire
  allArr : ∀ A B, AllLegal (Arr A B)
  group : ∀ A B, AddCommGroup (Arr A B)
  prodCore : Wire → Wire → Wire
  idCore : ∀ A, Arr A A
  compCore : ∀ {A B D}, Arr B D → Arr A B → Arr A D
  pairCore : ∀ {A B D}, Arr D A → Arr D B → Arr D (prodCore A B)
  fstCore : ∀ A B, Arr (prodCore A B) A
  sndCore : ∀ A B, Arr (prodCore A B) B
  inlCore : ∀ A B, Arr A (prodCore A B)
  inrCore : ∀ A B, Arr B (prodCore A B)
  piCore : ∀ {I : NSA.Obj.{0}}, (I → Wire) → Wire
  tupleCore : ∀ {A} {I : NSA.Obj.{0}} {W : I → Wire}, (∀ i, Arr A (W i)) → Arr A (piCore W)
  evalCore : ∀ {I : NSA.Obj.{0}} (W : I → Wire) (i : I), Arr (piCore W) (W i)
  diagCore : ∀ (I : NSA.Obj.{0}) (A : Wire), Arr A (piCore (fun _ : I => A))
  singleCore : ∀ {I : NSA.Obj.{0}} (W : I → Wire) (i : I), Arr (W i) (piCore W)
  subtotalCore : ∀ {I : NSA.Obj.{0}} (A : Wire), IPred I → Arr (piCore (fun _ : I => A)) A

namespace Knobs

instance instWireLaw (K : Knobs) : Law K.Wire K.wireSpace := K.wireLaw
instance instArrLaw (K : Knobs) (A B : K.Wire) : Law (K.Arr A B) K.arrSpace := K.arrLaw A B
instance instAllWire (K : Knobs) : AllLegal K.Wire := K.allWire
instance instAllArr (K : Knobs) (A B : K.Wire) : AllLegal (K.Arr A B) := K.allArr A B
instance instGroup (K : Knobs) (A B : K.Wire) : AddCommGroup (K.Arr A B) := K.group A B

class Ar (K : Knobs) (I : NSA.Obj.{0}) : Prop where
  size : K.ar I

def prod {K : Knobs} : K.Wire → K.Wire → K.Wire := @prodCore K
def id {K : Knobs} : ∀ A, K.Arr A A := @idCore K
def Arr.comp {K : Knobs} : ∀ {A B D}, K.Arr B D → K.Arr A B → K.Arr A D := @compCore K
def Arr.pair {K : Knobs} : ∀ {A B D}, K.Arr D A → K.Arr D B → K.Arr D (prod A B) := @pairCore K
def fst {K : Knobs} : ∀ A B, K.Arr (prod A B) A := @fstCore K
def snd {K : Knobs} : ∀ A B, K.Arr (prod A B) B := @sndCore K
def inl {K : Knobs} : ∀ A B, K.Arr A (prod A B) := @inlCore K
def inr {K : Knobs} : ∀ A B, K.Arr B (prod A B) := @inrCore K
def pi {K : Knobs} : ∀ {I : NSA.Obj.{0}}, (I → K.Wire) → K.Wire := @piCore K
def tuple {K : Knobs} : ∀ {A} {I : NSA.Obj.{0}} {W : I → K.Wire},
    (∀ i, K.Arr A (W i)) → K.Arr A (pi W) := @tupleCore K
def eval {K : Knobs} : ∀ {I : NSA.Obj.{0}} (W : I → K.Wire) (i : I),
    K.Arr (pi W) (W i) := @evalCore K
def diag {K : Knobs} : ∀ (I : NSA.Obj.{0}) (A : K.Wire),
    K.Arr A (pi (fun _ : I => A)) := @diagCore K
def single {K : Knobs} : ∀ {I : NSA.Obj.{0}} (W : I → K.Wire) (i : I),
    K.Arr (W i) (pi W) := @singleCore K
def subtotal {K : Knobs} : ∀ {I : NSA.Obj.{0}} (A : K.Wire),
    IPred I → K.Arr (pi (fun _ : I => A)) A := @subtotalCore K

def add {K : Knobs} (A : K.Wire) : K.Arr (prod A A) A := fst A A + snd A A
def sub {K : Knobs} (A : K.Wire) : K.Arr (prod A A) A := fst A A - snd A A

def block {K : Knobs} {I : NSA.Obj.{0}} {W Z : I → K.Wire}
    (f : ∀ i, K.Arr (W i) (Z i)) : K.Arr (pi W) (pi Z) :=
  tuple (fun i => Arr.comp (f i) (eval W i))

def codiag {K : Knobs} (I : NSA.Obj.{0}) (A : K.Wire) :
    K.Arr (pi (fun _ : I => A)) A :=
  subtotal A IPred.fullP

class Coherent (K : Knobs) : Prop where
  fst_inl (A B : K.Wire) : Arr.comp (fst A B) (inl A B) = id A
  fst_inr (A B : K.Wire) : Arr.comp (fst A B) (inr A B) = 0
  snd_inl (A B : K.Wire) : Arr.comp (snd A B) (inl A B) = 0
  snd_inr (A B : K.Wire) : Arr.comp (snd A B) (inr A B) = id B
  sum_id (A B : K.Wire) :
    Arr.comp (inl A B) (fst A B) + Arr.comp (inr A B) (snd A B) = id (prod A B)
  fst_pair {A B D : K.Wire} (f : K.Arr D A) (g : K.Arr D B) :
    Arr.comp (fst A B) (Arr.pair f g) = f
  snd_pair {A B D : K.Wire} (f : K.Arr D A) (g : K.Arr D B) :
    Arr.comp (snd A B) (Arr.pair f g) = g
  eval_diag {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) (i : I) :
    Arr.comp (eval (fun _ : I => A) i) (diag I A) = id A
  subtotal_empty {I : NSA.Obj.{0}} [K.Ar I] {A : K.Wire} :
    subtotal (I := I) A IPred.emptyP = 0
  codiag_single {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) (i : I) :
    Arr.comp (codiag I A) (single (fun _ : I => A) i) = id A
  comp_codiag {I : NSA.Obj.{0}} [K.Ar I] {A B : K.Wire} (f : K.Arr A B) :
    Arr.comp f (codiag I A) =
      Arr.comp (codiag I B) (block (fun _ : I => f))

end Knobs

/-- Signature at scale `G` (verbatim `HX.Sig`). -/
structure Sig (G : Scale) extends Knobs where
  coherent : toKnobs.Coherent
  arity {I : NSA.Obj.{0}} : G.Small I → toKnobs.Ar I

/-! ## 3. Core `HXSys`, `Zone`, and `ZoneDim` -/

structure HXSys (G : Scale) (kx : Sig G) where
  Pin : Obs G → kx.Wire → Type 1
  group : ∀ s A, AddCommGroup (Pin s A)
  Zone : kx.Wire → Type 1
  repr : ∀ {A} (s : Obs G), Zone A → AddSubgroup (Pin s A)
  length : ∀ {A}, Zone A → G.R
  act : ∀ {s A B}, kx.Arr A B → Pin s A → Pin s B
  act_add {s A B} (f : kx.Arr A B) (x y : Pin s A) :
    act f (x + y) = act f x + act f y
  act_id {s A} (x : Pin s A) : act (Knobs.id A) x = x
  act_comp {s A B D} (g : kx.Arr B D) (f : kx.Arr A B) (x : Pin s A) :
    act (Knobs.Arr.comp g f) x = act g (act f x)
  act_add_map {s A B} (f g : kx.Arr A B) (x : Pin s A) :
    act (f + g) x = act f x + act g x
  ext {A} (U V : Zone A) : repr ⊤ U = repr ⊤ V → U = V
  length_mono {A} (U V : Zone A) : repr ⊤ U ≤ repr ⊤ V → length U ≤ length V
  detect {A} (s) (U V : Zone A) :
    repr ⊤ U ≤ repr ⊤ V → (repr s V ≤ repr s U ↔ s.Vanish (length V - length U))
  botZone : ∀ A, Zone A
  imageZone : ∀ {A B}, Zone A → kx.Arr A B → Zone B
  cutZone : ∀ {A B}, Zone A → kx.Arr A B → Zone A
  prodZone : ∀ {A B}, Zone A → Zone B → Zone (Knobs.prod A B)
  repr_bot (A s) : repr s (botZone A) = ⊥
  repr_image {A B} (U : Zone A) (f : kx.Arr A B) {s} (y : Pin s B) :
    y ∈ repr s (imageZone U f) ↔ ∃ x ∈ repr s U, act f x = y
  repr_cut {A B} (U : Zone A) (f : kx.Arr A B) {s} (x : Pin s A) :
    x ∈ repr s (cutZone U f) ↔ x ∈ repr s U ∧ act f x = 0
  repr_prod {A B} (U : Zone A) (V : Zone B) {s} (z : Pin s (Knobs.prod A B)) :
    z ∈ repr s (prodZone U V) ↔
      act (Knobs.fst A B) z ∈ repr s U ∧ act (Knobs.snd A B) z ∈ repr s V
  rank_length {A B} (U : Zone A) (f : kx.Arr A B) :
    length (cutZone U f) + length (imageZone U f) = length U
  pinSpace : Obs G → Space.{2}
  zoneSpace : Space.{2}
  pinLaw : ∀ s A, Law (Pin s A) (pinSpace s)
  zoneLaw : ∀ A, Law (Zone A) zoneSpace
  pinAll : ∀ s A, AllLegal (Pin s A)
  zoneAll : ∀ A, AllLegal (Zone A)
  lift_image {s} {I : Probe} {A B : I → kx.Wire} {U : ∀ i, Zone (A i)}
      {f : ∀ i, kx.Arr (A i) (B i)} {y : ∀ i, Pin s (B i)} :
    Plot A → Plot B → Plot U → Plot f → Plot y →
    (∀ i, y i ∈ repr s (imageZone (U i) (f i))) →
    ∃ x : ∀ i, Pin s (A i), Plot x ∧ ∀ i, x i ∈ repr s (U i) ∧ act (f i) (x i) = y i
  tuple : ∀ {s : Obs G} {I : NSA.Obj.{0}}, s.q.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Pin s (A i)) → Pin s (Knobs.pi A)
  piZone : ∀ {I : NSA.Obj.{0}}, G.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Zone (A i)) → Zone (Knobs.pi A)
  tuple_eval {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) {A : I → kx.Wire}
    {x : ∀ i, Pin s (A i)} (i : I) :
    act (Knobs.eval A i) (tuple hs x) = x i
  tuple_ext {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) {A : I → kx.Wire}
    (x y : Pin s (Knobs.pi A)) :
    (∀ i, act (Knobs.eval A i) x = act (Knobs.eval A i) y) → x = y
  repr_pi {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) (hG : G.Small I) {A : I → kx.Wire}
    {U : ∀ i, Zone (A i)} (x : Pin s (Knobs.pi A)) :
    x ∈ repr s (piZone hG U) ↔ ∀ i, act (Knobs.eval A i) x ∈ repr s (U i)

instance instGroupHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (s : Obs G) (A : kx.Wire) :
    AddCommGroup (C.Pin s A) := C.group s A
instance instPinLawHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (s : Obs G) (A : kx.Wire) :
    Law (C.Pin s A) (C.pinSpace s) := C.pinLaw s A
instance instZoneLawHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (A : kx.Wire) :
    Law (C.Zone A) C.zoneSpace := C.zoneLaw A
instance instPinAllHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (s : Obs G) (A : kx.Wire) :
    AllLegal (C.Pin s A) := C.pinAll s A
instance instZoneAllHX {G : Scale} {kx : Sig G} (C : HXSys G kx) (A : kx.Wire) :
    AllLegal (C.Zone A) := C.zoneAll A

namespace HXSys

variable {G : Scale} {kx : Sig G} (C : HXSys G kx)

instance zonePartialOrder (A : kx.Wire) : PartialOrder (C.Zone A) where
  le U V := ∀ s : Obs G, C.repr s U ≤ C.repr s V
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 s := (h1 s).trans (h2 s)
  le_antisymm U V h1 h2 := C.ext U V (le_antisymm (h1 ⊤) (h2 ⊤))

theorem act_zero_map {s : Obs G} {A B : kx.Wire} (x : C.Pin s A) :
    C.act (0 : kx.Arr A B) x = 0 := by
  have h := C.act_add_map (0 : kx.Arr A B) 0 x
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act (0 : kx.Arr A B) x) h
  simpa only [sub_self, add_sub_cancel_right] using this.symm

theorem act_neg_map {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act (-f) x = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add_map, neg_add_cancel, C.act_zero_map])

theorem act_sub_map {s : Obs G} {A B : kx.Wire} (f g : kx.Arr A B) (x : C.Pin s A) :
    C.act (f - g) x = C.act f x - C.act g x := by
  rw [sub_eq_add_neg, C.act_add_map, C.act_neg_map, sub_eq_add_neg]

theorem act_zero {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) :
    C.act f (0 : C.Pin s A) = 0 := by
  have h := C.act_add (s := s) f 0 0
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act f (0 : C.Pin s A)) h
  simpa only [sub_self, add_sub_cancel_right] using this.symm

theorem act_neg {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act f (-x) = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add, neg_add_cancel, C.act_zero])

theorem act_sub {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x y : C.Pin s A) :
    C.act f (x - y) = C.act f x - C.act f y := by
  rw [sub_eq_add_neg, C.act_add, C.act_neg, sub_eq_add_neg]

def pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.Pin s (Knobs.prod A B) :=
  C.act (Knobs.inl A B) x + C.act (Knobs.inr A B) y

theorem fst_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.fst A B) (C.pairPin x y) = x := by
  have hc := kx.coherent
  simp only [pairPin, C.act_add, ← C.act_comp, hc.fst_inl, hc.fst_inr, C.act_id, C.act_zero_map, add_zero]

theorem snd_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.snd A B) (C.pairPin x y) = y := by
  have hc := kx.coherent
  simp only [pairPin, C.act_add, ← C.act_comp, hc.snd_inl, hc.snd_inr, C.act_id, C.act_zero_map, zero_add]

def zoneInf {A : kx.Wire} (U V : C.Zone A) : C.Zone A :=
  C.imageZone (C.cutZone (C.prodZone U V) (Knobs.sub A)) (Knobs.fst A A)

def zoneSup {A : kx.Wire} (U V : C.Zone A) : C.Zone A :=
  C.imageZone (C.prodZone U V) (Knobs.add A)

theorem repr_zoneInf {A : kx.Wire} (U V : C.Zone A) (s : Obs G) (x : C.Pin s A) :
    x ∈ C.repr s (C.zoneInf U V) ↔ x ∈ C.repr s U ∧ x ∈ C.repr s V := by
  rw [zoneInf, C.repr_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [C.repr_cut, C.repr_prod] at hz
    have heq : C.act (Knobs.fst A A) z = C.act (Knobs.snd A A) z := by
      have hsub := hz.2; rw [Knobs.sub, C.act_sub_map] at hsub
      exact sub_eq_zero.mp hsub
    exact ⟨hz.1.1, heq ▸ hz.1.2⟩
  · rintro ⟨hxU, hxV⟩
    refine ⟨C.pairPin x x, ?_, C.fst_pairPin x x⟩
    rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin, Knobs.sub,
      C.act_sub_map, C.fst_pairPin, C.snd_pairPin, sub_self]
    exact ⟨⟨hxU, hxV⟩, rfl⟩

theorem repr_zoneSup {A : kx.Wire} (U V : C.Zone A) (s : Obs G) (x : C.Pin s A) :
    x ∈ C.repr s (C.zoneSup U V) ↔ ∃ u ∈ C.repr s U, ∃ v ∈ C.repr s V, u + v = x := by
  rw [zoneSup, C.repr_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [C.repr_prod] at hz
    exact ⟨_, hz.1, _, hz.2, by rw [Knobs.add, C.act_add_map]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨C.pairPin u v, (C.repr_prod U V _).mpr ⟨by simpa [C.fst_pairPin] using hu,
      by simpa [C.snd_pairPin] using hv⟩,
      by rw [Knobs.add, C.act_add_map, C.fst_pairPin, C.snd_pairPin]⟩

theorem zone_dim_bot (A : kx.Wire) : C.length (C.botZone A) = 0 := by
  have h := C.rank_length (C.botZone A) (Knobs.id A)
  have hc : C.cutZone (C.botZone A) (Knobs.id A) = C.botZone A :=
    C.ext _ _ (by ext x; simp [C.repr_cut, C.repr_bot, C.act_id])
  have hi : C.imageZone (C.botZone A) (Knobs.id A) = C.botZone A :=
    C.ext _ _ (by ext x; simp [C.repr_image, C.repr_bot, C.act_id, eq_comm])
  rw [hc, hi] at h
  have h0 : C.length (C.botZone A) + 0 = C.length (C.botZone A) + C.length (C.botZone A) := by
    rw [add_zero]; exact h.symm
  exact (add_left_cancel h0).symm

theorem zone_dim_nonneg {A : kx.Wire} (U : C.Zone A) : 0 ≤ C.length U := by
  rw [← C.zone_dim_bot A]
  exact C.length_mono _ _ (by rw [C.repr_bot]; exact bot_le)

end HXSys
end Conjectures.Bsd.OraclePlateProof.HX

end B03HxCore
-- ===== end Conjectures.Bsd.OraclePlateProof.B03HxCore =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.B03bHxObjSub =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim standalone `RankCircuits.HX.{Zone,ZoneDim,Object,Sub,External,Prod}`
for `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/HX/{Zone,ZoneDim,Object,Sub,External,Prod}.lean
-/

noncomputable section B03bHxObjSub

namespace Conjectures.Bsd.OraclePlateProof.HX

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof.Bridge

variable {G : Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

/-! ## 1. Zone Lattice, `ObsOrder`, `ZoneDim`, `IsModularLattice` -/

namespace HXSys

variable (C)

theorem le_zone_iff {A : kx.Wire} {U V : C.Zone A} :
    U ≤ V ↔ ∀ ⦃s : Obs G⦄ ⦃x : C.Pin s A⦄, x ∈ C.repr s U → x ∈ C.repr s V := Iff.rfl

theorem zone_ext {A : kx.Wire} {U V : C.Zone A}
    (h : ∀ x : C.Pin ⊤ A, x ∈ C.repr ⊤ U ↔ x ∈ C.repr ⊤ V) : U = V :=
  C.ext U V (AddSubgroup.ext h)

instance zoneBot (A : kx.Wire) : Bot (C.Zone A) := ⟨C.botZone A⟩
instance zoneMin (A : kx.Wire) : Min (C.Zone A) := ⟨C.zoneInf⟩
instance zoneMax (A : kx.Wire) : Max (C.Zone A) := ⟨C.zoneSup⟩

instance zoneOrderBot (A : kx.Wire) : OrderBot (C.Zone A) where
  bot_le U s x hx := by
    change x ∈ C.repr s (C.botZone A) at hx
    rw [C.repr_bot] at hx
    rw [hx]; exact (C.repr s U).zero_mem

instance zoneSemilatticeInf (A : kx.Wire) : SemilatticeInf (C.Zone A) where
  inf := C.zoneInf
  inf_le_left _ _ _ _ hx := ((C.repr_zoneInf _ _ _ _).mp hx).1
  inf_le_right _ _ _ _ hx := ((C.repr_zoneInf _ _ _ _).mp hx).2
  le_inf _ _ _ h1 h2 _ _ hx := (C.repr_zoneInf _ _ _ _).mpr ⟨h1 _ hx, h2 _ hx⟩

instance zoneSemilatticeSup (A : kx.Wire) : SemilatticeSup (C.Zone A) where
  sup := C.zoneSup
  le_sup_left U V s x hx := (C.repr_zoneSup U V s x).mpr ⟨x, hx, 0, (C.repr s V).zero_mem, add_zero x⟩
  le_sup_right U V s x hx := (C.repr_zoneSup U V s x).mpr ⟨0, (C.repr s U).zero_mem, x, hx, zero_add x⟩
  sup_le U V W h1 h2 s x hx := by
    obtain ⟨u, hu, v, hv, rfl⟩ := (C.repr_zoneSup U V s x).mp hx
    exact (C.repr s W).add_mem (h1 s hu) (h2 s hv)

instance zoneLattice (A : kx.Wire) : Lattice (C.Zone A) :=
  { C.zoneSemilatticeSup A, C.zoneSemilatticeInf A with }

instance zoneObsOrder (A : kx.Wire) : ObsOrder (C.Zone A) G where
  holds s U V := C.repr s U ≤ C.repr s V
  holdsTop U V := by
    constructor
    · intro h
      have hi : U ⊓ V = U := C.zone_ext fun x => by
        change x ∈ C.repr ⊤ (C.zoneInf U V) ↔ x ∈ C.repr ⊤ U
        rw [C.repr_zoneInf]
        exact ⟨And.left, fun hx => ⟨hx, h hx⟩⟩
      intro s x hx
      have hx' : x ∈ C.repr s (U ⊓ V) := by rwa [hi]
      exact ((C.repr_zoneInf U V s x).mp hx').2
    · intro h; exact h ⊤
  spec s _ _ h := h s
  transitive _ _ _ _ h1 h2 := h1.trans h2

def zoneDim {A : kx.Wire} (U : C.Zone A) : G.R := C.length U
def zoneLeak {A : kx.Wire} (U V : C.Zone A) : G.R := C.zoneDim U - C.zoneDim (U ⊓ V)

theorem zone_leAt_iff_vanish {A : kx.Wire} {U V : C.Zone A} :
    LeAt s U V ↔ s.Vanish (C.zoneLeak U V) := by
  have hsub : C.repr ⊤ (U ⊓ V) ≤ C.repr ⊤ U := fun _ hx => ((C.repr_zoneInf U V ⊤ _).mp hx).1
  refine Iff.trans ?_ (C.detect s (U ⊓ V) U hsub)
  constructor
  · intro g x hx; exact (C.repr_zoneInf U V s x).mpr ⟨hx, g hx⟩
  · intro g x hx; exact ((C.repr_zoneInf U V s x).mp (g hx)).2

theorem zone_leak_eq_zero {A : kx.Wire} {U V : C.Zone A} :
    C.zoneLeak U V = 0 ↔ U ≤ V := by
  rw [← vanish_top, ← C.zone_leAt_iff_vanish]
  exact ObsOrder.holdsTop U V

theorem zone_dim_mono {A : kx.Wire} {U V : C.Zone A} (h : U ≤ V) :
    C.zoneDim U ≤ C.zoneDim V := C.length_mono U V (h ⊤)

theorem zone_eq_of_le_of_dim_ge {A : kx.Wire} {U V : C.Zone A}
    (h : U ≤ V) (d : C.zoneDim V ≤ C.zoneDim U) : U = V :=
  le_antisymm h (C.zone_leak_eq_zero.mp (by
    change C.zoneDim V - C.zoneDim (V ⊓ U) = 0
    rw [inf_eq_right.mpr h, sub_eq_zero]
    exact le_antisymm d (C.zone_dim_mono h)))

theorem zone_leak_nonneg {A : kx.Wire} (U V : C.Zone A) : 0 ≤ C.zoneLeak U V :=
  sub_nonneg.mpr (C.zone_dim_mono inf_le_left)

theorem zone_dim_ker_add_image {A B : kx.Wire} (U : C.Zone A) (f : kx.Arr A B) :
    C.zoneDim (C.cutZone U f) + C.zoneDim (C.imageZone U f) = C.zoneDim U :=
  C.rank_length U f

theorem zone_image_bot {A B : kx.Wire} (f : kx.Arr A B) :
    C.imageZone (⊥ : C.Zone A) f = ⊥ :=
  C.zone_ext fun y => by
    change y ∈ C.repr ⊤ (C.imageZone (C.botZone A) f) ↔ y ∈ C.repr ⊤ (C.botZone B)
    rw [C.repr_image, C.repr_bot, C.repr_bot]
    exact ⟨fun ⟨x, hx, he⟩ => by
        have hx0 : x = 0 := hx
        subst hx0
        rw [← he, C.act_zero]
        exact rfl,
      fun hy => ⟨0, rfl, by
        have hy0 : y = 0 := hy
        rw [hy0, C.act_zero]⟩⟩

theorem zone_cut_bot {A B : kx.Wire} (f : kx.Arr A B) :
    C.cutZone (⊥ : C.Zone A) f = ⊥ :=
  C.zone_ext fun x => by
    change x ∈ C.repr ⊤ (C.cutZone (C.botZone A) f) ↔ x ∈ C.repr ⊤ (C.botZone A)
    rw [C.repr_cut, C.repr_bot]
    exact ⟨And.left, fun hx => ⟨hx, by
      have hx0 : x = 0 := hx
      rw [hx0, C.act_zero]⟩⟩

theorem zone_dim_eq_zero {A : kx.Wire} {U : C.Zone A} : C.zoneDim U = 0 ↔ U = ⊥ :=
  ⟨fun h => (C.zone_eq_of_le_of_dim_ge bot_le (by
      change C.length U ≤ C.length (C.botZone A)
      rw [C.zone_dim_bot A]; exact h.le)).symm,
    by rintro rfl; exact C.zone_dim_bot A⟩

theorem zone_dim_image_le {A B : kx.Wire} (U : C.Zone A) (f : kx.Arr A B) :
    C.zoneDim (C.imageZone U f) ≤ C.zoneDim U :=
  (le_add_of_nonneg_left (C.zone_dim_nonneg _)).trans_eq (C.zone_dim_ker_add_image U f)

theorem zone_dim_image_of_inj {A B : kx.Wire} {U : C.Zone A} {f : kx.Arr A B}
    (h : ∀ ⦃x : C.Pin ⊤ A⦄, x ∈ C.repr ⊤ U → C.act f x = 0 → x = 0) :
    C.zoneDim (C.imageZone U f) = C.zoneDim U := by
  have g : C.cutZone U f = ⊥ := C.zone_ext fun x => by
    change x ∈ C.repr ⊤ (C.cutZone U f) ↔ x ∈ C.repr ⊤ (C.botZone A)
    rw [C.repr_cut, C.repr_bot]
    exact ⟨fun ⟨hx, hf⟩ => h hx hf, fun hx => by
      subst hx; exact ⟨(C.repr ⊤ U).zero_mem, C.act_zero f⟩⟩
  have hrl := C.zone_dim_ker_add_image U f
  rw [g] at hrl
  change C.length (C.botZone A) + C.zoneDim (C.imageZone U f) = C.zoneDim U at hrl
  rwa [C.zone_dim_bot A, zero_add] at hrl

theorem zone_dim_eq_of_image {A B : kx.Wire} {U : C.Zone A} (V : C.Zone B) (f : kx.Arr A B)
    (he : C.imageZone U f = V)
    (hinj : ∀ ⦃x : C.Pin ⊤ A⦄, x ∈ C.repr ⊤ U → C.act f x = 0 → x = 0) :
    C.zoneDim U = C.zoneDim V := by
  rw [← he, C.zone_dim_image_of_inj hinj]

theorem zone_prod_image_fst {A B : kx.Wire} (U : C.Zone A) (V : C.Zone B) :
    C.imageZone (C.prodZone U V) (Knobs.fst A B) = U :=
  C.zone_ext fun x => by
    rw [C.repr_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ((C.repr_prod U V z).mp hz).1
    · intro hx
      exact ⟨C.pairPin x 0, (C.repr_prod U V _).mpr
        ⟨by rw [C.fst_pairPin]; exact hx, by rw [C.snd_pairPin]; exact (C.repr ⊤ V).zero_mem⟩,
        C.fst_pairPin x 0⟩

theorem zone_prod_image_snd {A B : kx.Wire} (U : C.Zone A) (V : C.Zone B) :
    C.imageZone (C.prodZone U V) (Knobs.snd A B) = V :=
  C.zone_ext fun y => by
    rw [C.repr_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ((C.repr_prod U V z).mp hz).2
    · intro hy
      exact ⟨C.pairPin 0 y, (C.repr_prod U V _).mpr
        ⟨by rw [C.fst_pairPin]; exact (C.repr ⊤ U).zero_mem, by rw [C.snd_pairPin]; exact hy⟩,
        C.snd_pairPin 0 y⟩

theorem pairPin_eq {A B : kx.Wire} {s : Obs G} (z : C.Pin s (Knobs.prod A B)) :
    C.pairPin (C.act (Knobs.fst A B) z) (C.act (Knobs.snd A B) z) = z := by
  have hsum := kx.coherent.sum_id A B
  change C.act (Knobs.inl A B) (C.act (Knobs.fst A B) z) +
    C.act (Knobs.inr A B) (C.act (Knobs.snd A B) z) = z
  rw [← C.act_comp, ← C.act_comp, ← C.act_add_map, hsum, C.act_id]

theorem zone_dim_prod {A B : kx.Wire} (U : C.Zone A) (V : C.Zone B) :
    C.zoneDim (C.prodZone U V) = C.zoneDim U + C.zoneDim V := by
  have hrl := C.zone_dim_ker_add_image (C.prodZone U V) (Knobs.snd A B)
  rw [C.zone_prod_image_snd] at hrl
  have hker : C.zoneDim (C.cutZone (C.prodZone U V) (Knobs.snd A B)) = C.zoneDim U := by
    apply C.zone_dim_eq_of_image U (Knobs.fst A B)
    · apply C.zone_ext; intro x; rw [C.repr_image]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ((C.repr_prod U V z).mp ((C.repr_cut _ _ z).mp hz).1).1
      · intro hx
        refine ⟨C.pairPin x 0, ?_, C.fst_pairPin x 0⟩
        rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin]
        exact ⟨⟨hx, (C.repr ⊤ V).zero_mem⟩, rfl⟩
    · intro z hz hf
      have hs : C.act (Knobs.snd A B) z = 0 := ((C.repr_cut _ _ z).mp hz).2
      rw [← C.pairPin_eq z, hf, hs]
      change C.act (Knobs.inl A B) 0 + C.act (Knobs.inr A B) 0 = 0
      simp [C.act_zero]
  linarith

theorem zone_dim_inf_add_sup {A : kx.Wire} (U V : C.Zone A) :
    C.zoneDim (U ⊓ V) + C.zoneDim (U ⊔ V) = C.zoneDim U + C.zoneDim V := by
  have hrl := C.zone_dim_ker_add_image (C.prodZone U V) (Knobs.add A)
  have hprod := C.zone_dim_prod U V
  have hker : C.zoneDim (C.cutZone (C.prodZone U V) (Knobs.add A)) = C.zoneDim (U ⊓ V) := by
    apply C.zone_dim_eq_of_image (U ⊓ V) (Knobs.fst A A)
    · apply C.zone_ext; intro x; rw [C.repr_image]
      change _ ↔ x ∈ C.repr ⊤ (C.zoneInf U V)
      rw [C.repr_zoneInf]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [C.repr_cut, C.repr_prod] at hz
        have hadd := hz.2; rw [Knobs.add, C.act_add_map] at hadd
        have heq : C.act (Knobs.snd A A) z = -C.act (Knobs.fst A A) z :=
          eq_neg_of_add_eq_zero_right hadd
        exact ⟨hz.1.1, by have := (C.repr ⊤ V).neg_mem (heq ▸ hz.1.2); rwa [neg_neg] at this⟩
      · rintro ⟨hxU, hxV⟩
        refine ⟨C.pairPin x (-x), ?_, C.fst_pairPin x (-x)⟩
        rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin, Knobs.add,
          C.act_add_map, C.fst_pairPin, C.snd_pairPin, add_neg_cancel]
        exact ⟨⟨hxU, (C.repr ⊤ V).neg_mem hxV⟩, rfl⟩
    · intro z hz hf
      have ha := ((C.repr_cut _ _ z).mp hz).2
      rw [Knobs.add, C.act_add_map, hf, zero_add] at ha
      rw [← C.pairPin_eq z, hf, ha]
      change C.act (Knobs.inl A A) 0 + C.act (Knobs.inr A A) 0 = 0
      simp [C.act_zero]
  change C.zoneDim (C.cutZone (C.prodZone U V) (Knobs.add A)) + C.zoneDim (U ⊔ V) = _ at hrl
  linarith

theorem zone_leak_eq {A : kx.Wire} (U V : C.Zone A) :
    C.zoneLeak U V = C.zoneDim (U ⊔ V) - C.zoneDim V := by
  unfold zoneLeak; linarith [C.zone_dim_inf_add_sup U V]

instance zoneModular (A : kx.Wire) : IsModularLattice (C.Zone A) where
  sup_inf_le_assoc_of_le := fun {U} V {W} h s a ha => by
    obtain ⟨z, g⟩ := (C.repr_zoneInf (U ⊔ V) W s a).mp ha
    obtain ⟨x, hx, y, hy, rfl⟩ := (C.repr_zoneSup U V s a).mp z
    exact (C.repr_zoneSup U (V ⊓ W) s _).mpr
      ⟨x, hx, y, (C.repr_zoneInf V W s y).mpr
        ⟨hy, by
          have := (C.repr s W).sub_mem g (h s hx)
          simpa only [add_sub_cancel_left] using this⟩, rfl⟩

def zoneWhereIn {A B : kx.Wire} (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) : C.Zone A :=
  C.imageZone (C.cutZone (C.prodZone U V) (Knobs.Arr.comp f (Knobs.fst A B) - Knobs.snd A B))
    (Knobs.fst A B)

theorem repr_zoneWhereIn {A B : kx.Wire} (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B)
    (s : Obs G) (x : C.Pin s A) :
    x ∈ C.repr s (C.zoneWhereIn U f V) ↔ x ∈ C.repr s U ∧ C.act f x ∈ C.repr s V := by
  rw [zoneWhereIn, C.repr_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [C.repr_cut, C.repr_prod] at hz
    have heq := hz.2
    rw [C.act_sub_map, C.act_comp] at heq
    exact ⟨hz.1.1, (sub_eq_zero.mp heq) ▸ hz.1.2⟩
  · rintro ⟨hx, hfx⟩
    refine ⟨C.pairPin x (C.act f x), ?_, C.fst_pairPin x _⟩
    rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin, C.act_sub_map,
      C.act_comp, C.fst_pairPin, C.snd_pairPin, sub_self]
    exact ⟨⟨hx, hfx⟩, rfl⟩

theorem zone_dim_whereIn {A B : kx.Wire} (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    C.zoneDim (C.zoneWhereIn U f V) = C.zoneDim U - C.zoneLeak (C.imageZone U f) V := by
  have him : C.imageZone (C.zoneWhereIn U f V) f = C.imageZone U f ⊓ V := C.zone_ext fun y => by
    rw [C.repr_image]
    change _ ↔ y ∈ C.repr ⊤ (C.zoneInf (C.imageZone U f) V)
    rw [C.repr_zoneInf]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [C.repr_zoneWhereIn] at hx
      exact ⟨(C.repr_image U f _).mpr ⟨x, hx.1, rfl⟩, hx.2⟩
    · rintro ⟨hy, hV⟩
      obtain ⟨x, hx, rfl⟩ := (C.repr_image U f y).mp hy
      exact ⟨x, (C.repr_zoneWhereIn U f V ⊤ x).mpr ⟨hx, hV⟩, rfl⟩
  have hker : C.cutZone (C.zoneWhereIn U f V) f = C.cutZone U f := C.zone_ext fun x => by
    simp only [C.repr_cut, C.repr_zoneWhereIn]
    exact ⟨fun ⟨⟨hx, _⟩, hf⟩ => ⟨hx, hf⟩,
      fun ⟨hx, hf⟩ => ⟨⟨hx, hf ▸ (C.repr ⊤ V).zero_mem⟩, hf⟩⟩
  have h1 := C.zone_dim_ker_add_image (C.zoneWhereIn U f V) f
  rw [hker, him] at h1
  unfold zoneLeak; linarith [C.zone_dim_ker_add_image U f]

end HXSys

/-! ## 2. Subquotient Objects (`HX/Object.lean`) -/

structure HObj (C : HXSys G kx) where
  wire : kx.Wire
  num : C.Zone wire
  den : C.Zone wire
  le : den ≤ num

namespace HObj

variable {X Y Z : HObj C}

def El (X : HObj C) (s : Obs G) : Type 1 :=
  (C.repr s X.num) ⧸ (C.repr s X.den).addSubgroupOf (C.repr s X.num)

instance (X : HObj C) : AddCommGroup (X.El s) :=
  inferInstanceAs (AddCommGroup ((C.repr s X.num) ⧸
    (C.repr s X.den).addSubgroupOf (C.repr s X.num)))

def view (X : HObj C) (p : C.Pin s X.wire) (h : p ∈ C.repr s X.num) : X.El s :=
  QuotientAddGroup.mk (⟨p, h⟩ : C.repr s X.num)

theorem el_ind {motive : X.El s → Prop} (x : X.El s)
    (hview : ∀ p h, motive (X.view p h)) : motive x :=
  QuotientAddGroup.induction_on x (fun p => hview p.1 p.2)

theorem view_eq {p q : C.Pin s X.wire} {h : p ∈ C.repr s X.num} {k : q ∈ C.repr s X.num} :
    X.view p h = X.view q k ↔ p - q ∈ C.repr s X.den :=
  QuotientAddGroup.eq_iff_sub_mem

theorem view_zero (X : HObj C) : X.view 0 (C.repr s X.num).zero_mem = (0 : X.El s) := rfl

theorem view_eq_zero {p : C.Pin s X.wire} {h : p ∈ C.repr s X.num} :
    X.view p h = 0 ↔ p ∈ C.repr s X.den := by
  rw [← view_zero, view_eq, sub_zero]

theorem add_view {p q : C.Pin s X.wire} {h : p ∈ C.repr s X.num} {k : q ∈ C.repr s X.num} :
    X.view p h + X.view q k = X.view (p + q) ((C.repr s X.num).add_mem h k) := rfl

theorem neg_view {p : C.Pin s X.wire} {h : p ∈ C.repr s X.num} :
    -X.view p h = X.view (-p) ((C.repr s X.num).neg_mem h) := rfl

theorem sub_view {p q : C.Pin s X.wire} {h : p ∈ C.repr s X.num} {k : q ∈ C.repr s X.num} :
    X.view p h - X.view q k = X.view (p - q) ((C.repr s X.num).sub_mem h k) := rfl

/-! ## 3. Subspaces (`HX/Sub.lean`) -/

protected structure HSub (X : HObj C) where
  zone : C.Zone X.wire
  lo : X.den ≤ zone
  hi : zone ≤ X.num

namespace HSub

variable {U V : X.HSub} {x y : X.El s}

theorem zone_injective : Function.Injective (@zone G kx C X) := by
  rintro ⟨z, _, _⟩ ⟨z', _, _⟩ h
  change z = z' at h; subst z; rfl

def contains (U : X.HSub) (x : X.El s) : Prop :=
  ∃ p, ∃ h : p ∈ C.repr s U.zone, x = X.view p (U.hi s h)

theorem view_mem {p : C.Pin s X.wire} {h : p ∈ C.repr s X.num} :
    U.contains (X.view p h) ↔ p ∈ C.repr s U.zone := by
  constructor
  · rintro ⟨q, k, e⟩
    have := (C.repr s U.zone).add_mem (U.lo s (view_eq.mp e)) k
    simpa only [sub_add_cancel] using this
  · intro hp; exact ⟨p, hp, rfl⟩

theorem zero_mem (U : X.HSub) : U.contains (0 : X.El s) :=
  ⟨0, (C.repr s U.zone).zero_mem, rfl⟩

theorem mem_add (U : X.HSub) (hx : U.contains x) (hy : U.contains y) :
    U.contains (x + y) := by
  obtain ⟨p, h, rfl⟩ := hx
  obtain ⟨q, k, rfl⟩ := hy
  exact ⟨p + q, (C.repr s U.zone).add_mem h k, rfl⟩

theorem neg_mem (U : X.HSub) (hx : U.contains x) : U.contains (-x) := by
  obtain ⟨p, h, rfl⟩ := hx
  exact ⟨-p, (C.repr s U.zone).neg_mem h, rfl⟩

theorem sub_mem (U : X.HSub) (hx : U.contains x) (hy : U.contains y) :
    U.contains (x - y) := by
  rw [sub_eq_add_neg]; exact U.mem_add hx (U.neg_mem hy)

theorem ext (h : ∀ x : X.El ⊤, U.contains x ↔ V.contains x) : U = V := by
  apply zone_injective; apply C.zone_ext; intro p
  constructor
  · intro hp; exact view_mem.mp ((h (X.view p (U.hi ⊤ hp))).mp (view_mem.mpr hp))
  · intro hp; exact view_mem.mp ((h (X.view p (V.hi ⊤ hp))).mpr (view_mem.mpr hp))

instance : PartialOrder X.HSub where
  le U V := ∀ ⦃s⦄ ⦃x : X.El s⦄, U.contains x → V.contains x
  le_refl _ _ _ := id
  le_trans _ _ _ h1 h2 _ _ hx := h2 (h1 hx)
  le_antisymm _ _ h1 h2 := ext fun _ => ⟨fun x => h1 x, fun x => h2 x⟩

instance : Bot X.HSub := ⟨⟨X.den, le_rfl, X.le⟩⟩
instance : Top X.HSub := ⟨⟨X.num, X.le, le_rfl⟩⟩

theorem mem_bot : (⊥ : X.HSub).contains x ↔ x = 0 := by
  induction x using el_ind with
  | hview p h => exact view_mem.trans view_eq_zero.symm

theorem mem_top : (⊤ : X.HSub).contains x := by
  induction x using el_ind with
  | hview p h => exact view_mem.mpr h

instance : BoundedOrder X.HSub where
  bot_le U _ _ hx := by rw [mem_bot.mp hx]; exact U.zero_mem
  le_top _ _ _ _ := mem_top

instance : Min X.HSub := ⟨fun U V => ⟨U.zone ⊓ V.zone, le_inf U.lo V.lo, inf_le_left.trans U.hi⟩⟩
instance : Max X.HSub := ⟨fun U V => ⟨U.zone ⊔ V.zone, U.lo.trans le_sup_left, sup_le U.hi V.hi⟩⟩

theorem mem_inf : (U ⊓ V).contains x ↔ U.contains x ∧ V.contains x := by
  induction x using el_ind with
  | hview p h =>
    simp only [view_mem]
    exact C.repr_zoneInf U.zone V.zone s p

theorem mem_sup : (U ⊔ V).contains x ↔ ∃ y, U.contains y ∧ ∃ z, V.contains z ∧ y + z = x := by
  constructor
  · rintro ⟨p, h, rfl⟩
    obtain ⟨q, hq, r, hr, rfl⟩ := (C.repr_zoneSup U.zone V.zone s p).mp h
    exact ⟨X.view q (U.hi s hq), view_mem.mpr hq, X.view r (V.hi s hr), view_mem.mpr hr, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, _, ⟨r, hr, rfl⟩, rfl⟩
    rw [add_view, view_mem]
    exact (C.repr_zoneSup U.zone V.zone s _).mpr ⟨q, hq, r, hr, rfl⟩

instance : Lattice X.HSub where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ hx := (mem_inf.mp hx).1
  inf_le_right _ _ _ _ hx := (mem_inf.mp hx).2
  le_inf _ _ _ h1 h2 _ _ hx := mem_inf.mpr ⟨h1 hx, h2 hx⟩
  le_sup_left _ V _ _ hx := mem_sup.mpr ⟨_, hx, 0, V.zero_mem, add_zero _⟩
  le_sup_right U _ _ _ hx := mem_sup.mpr ⟨0, U.zero_mem, _, hx, zero_add _⟩
  sup_le _ _ W h1 h2 _ _ hx := by
    obtain ⟨_, hy, _, hz, rfl⟩ := mem_sup.mp hx
    exact W.mem_add (h1 hy) (h2 hz)

theorem le_iff : U ≤ V ↔ ∀ ⦃x : X.El ⊤⦄, U.contains x → V.contains x := by
  refine ⟨fun h _ hx => h hx, fun h => inf_eq_left.mp (ext fun x => ?_)⟩
  rw [mem_inf]
  exact ⟨And.left, fun hx => ⟨hx, h hx⟩⟩

def dim (U : X.HSub) : G.R := C.zoneDim U.zone - C.zoneDim X.den
def leak (U V : X.HSub) : G.R := U.dim - (U ⊓ V).dim

theorem dim_bot : (⊥ : X.HSub).dim = 0 := sub_self _

theorem dim_mono (h : U ≤ V) : U.dim ≤ V.dim :=
  sub_le_sub (C.zone_dim_mono fun s p hp =>
    view_mem.mp (h (view_mem.mpr hp : U.contains (X.view p (U.hi s hp))))) le_rfl

theorem leak_eq_zero : U.leak V = 0 ↔ U ≤ V := by
  have heq : U.leak V = C.zoneLeak U.zone V.zone := by
    change C.zoneDim U.zone - C.zoneDim X.den - (C.zoneDim (U.zone ⊓ V.zone) - C.zoneDim X.den) =
      C.zoneDim U.zone - C.zoneDim (U.zone ⊓ V.zone)
    ring
  rw [heq, C.zone_leak_eq_zero]
  constructor
  · intro h s x hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact view_mem.mpr (h s hp)
  · intro h s p hp
    exact view_mem.mp (h (view_mem.mpr hp : U.contains (X.view p (U.hi s hp))))

theorem eq_of_le_of_dim_ge (h : U ≤ V) (d : V.dim ≤ U.dim) : U = V :=
  le_antisymm h (leak_eq_zero.mp (by
    rw [leak, inf_eq_right.mpr h, sub_eq_zero]
    exact le_antisymm d (dim_mono h)))

theorem dim_nonneg (U : X.HSub) : 0 ≤ U.dim :=
  dim_bot ▸ dim_mono bot_le

theorem dim_eq_zero : U.dim = 0 ↔ U = ⊥ :=
  ⟨fun h => (eq_of_le_of_dim_ge bot_le (by rw [dim_bot, h])).symm,
    by rintro rfl; exact dim_bot⟩

theorem dim_inf_add_sup (U V : X.HSub) :
    (U ⊓ V).dim + (U ⊔ V).dim = U.dim + V.dim := by
  unfold dim
  change (C.zoneDim (C.zoneInf U.zone V.zone) - C.zoneDim X.den) +
      (C.zoneDim (C.zoneSup U.zone V.zone) - C.zoneDim X.den) =
      (C.zoneDim U.zone - C.zoneDim X.den) + (C.zoneDim V.zone - C.zoneDim X.den)
  have h := C.zone_dim_inf_add_sup U.zone V.zone
  change C.zoneDim (C.zoneInf U.zone V.zone) + C.zoneDim (C.zoneSup U.zone V.zone) =
    C.zoneDim U.zone + C.zoneDim V.zone at h
  linarith

theorem leak_eq (U V : X.HSub) : U.leak V = (U ⊔ V).dim - V.dim := by
  unfold leak; linarith [dim_inf_add_sup U V]

instance : IsModularLattice X.HSub where
  sup_inf_le_assoc_of_le := fun {U} V {W} h _ _ ha => by
    obtain ⟨z, g⟩ := mem_inf.mp ha
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp z
    exact mem_sup.mpr ⟨x, hx, y, mem_inf.mpr ⟨hy, by
      have := W.sub_mem g (h hx); simpa only [add_sub_cancel_left] using this⟩, rfl⟩

end HSub

def dim (X : HObj C) : G.R := (⊤ : X.HSub).dim

/-! ## 4. Binary Product of Objects (`HX/Prod.lean`) -/

abbrev prod (X Y : HObj C) : HObj C where
  wire := Knobs.prod X.wire Y.wire
  num := C.prodZone X.num Y.num
  den := C.prodZone X.den Y.den
  le s z hz := by
    rw [C.repr_prod] at hz ⊢
    exact ⟨X.le s hz.1, Y.le s hz.2⟩

def elFst {X Y : HObj C} (z : (X.prod Y).El s) : X.El s :=
  QuotientAddGroup.lift ((C.repr s (X.prod Y).den).addSubgroupOf (C.repr s (X.prod Y).num))
    { toFun := fun p => X.view (C.act (Knobs.fst X.wire Y.wire) p.1) ((C.repr_prod _ _ _).mp p.2).1
      map_zero' := view_eq_zero.mpr (by change C.act _ 0 ∈ _; rw [C.act_zero]; exact (C.repr s X.den).zero_mem)
      map_add' := fun p q => by
        rw [add_view]; apply view_eq.mpr
        change C.act (Knobs.fst X.wire Y.wire) (p.1 + q.1) - _ ∈ _
        rw [C.act_add, sub_self]; exact (C.repr s X.den).zero_mem }
    (fun p hp => by
      have hp' : C.act (Knobs.fst X.wire Y.wire) p.1 ∈ C.repr s X.den :=
        ((C.repr_prod X.den Y.den p.1).mp hp).1
      exact view_eq_zero.mpr hp')
    z

def elSnd {X Y : HObj C} (z : (X.prod Y).El s) : Y.El s :=
  QuotientAddGroup.lift ((C.repr s (X.prod Y).den).addSubgroupOf (C.repr s (X.prod Y).num))
    { toFun := fun p => Y.view (C.act (Knobs.snd X.wire Y.wire) p.1) ((C.repr_prod _ _ _).mp p.2).2
      map_zero' := view_eq_zero.mpr (by change C.act _ 0 ∈ _; rw [C.act_zero]; exact (C.repr s Y.den).zero_mem)
      map_add' := fun p q => by
        rw [add_view]; apply view_eq.mpr
        change C.act (Knobs.snd X.wire Y.wire) (p.1 + q.1) - _ ∈ _
        rw [C.act_add, sub_self]; exact (C.repr s Y.den).zero_mem }
    (fun p hp => by
      have hp' : C.act (Knobs.snd X.wire Y.wire) p.1 ∈ C.repr s Y.den :=
        ((C.repr_prod X.den Y.den p.1).mp hp).2
      exact view_eq_zero.mpr hp')
    z

def elPair {X Y : HObj C} (x : X.El s) (y : Y.El s) : (X.prod Y).El s :=
  Quotient.lift₂
    (fun (p : C.repr s X.num) (q : C.repr s Y.num) => (X.prod Y).view (C.pairPin p.1 q.1)
      ((C.repr_prod X.num Y.num _).mpr
        ⟨by rw [C.fst_pairPin]; exact p.2, by rw [C.snd_pairPin]; exact q.2⟩))
    (fun p1 q1 p2 q2 hp hq => by
      apply view_eq.mpr
      rw [C.repr_prod]
      have hsub : C.pairPin p1.1 q1.1 - C.pairPin p2.1 q2.1 =
          C.pairPin (p1.1 - p2.1) (q1.1 - q2.1) := by
        change (C.act (Knobs.inl X.wire Y.wire) p1.1 + C.act (Knobs.inr X.wire Y.wire) q1.1) -
            (C.act (Knobs.inl X.wire Y.wire) p2.1 + C.act (Knobs.inr X.wire Y.wire) q2.1) =
          C.act (Knobs.inl X.wire Y.wire) (p1.1 - p2.1) +
            C.act (Knobs.inr X.wire Y.wire) (q1.1 - q2.1)
        rw [C.act_sub, C.act_sub]; abel
      rw [hsub, C.fst_pairPin, C.snd_pairPin]
      have hp' : -p1.1 + p2.1 ∈ C.repr s X.den :=
        (QuotientAddGroup.leftRel_apply (s := (C.repr s X.den).addSubgroupOf (C.repr s X.num))).mp hp
      have hq' : -q1.1 + q2.1 ∈ C.repr s Y.den :=
        (QuotientAddGroup.leftRel_apply (s := (C.repr s Y.den).addSubgroupOf (C.repr s Y.num))).mp hq
      exact ⟨by have := (C.repr s X.den).neg_mem hp'; simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using this,
        by have := (C.repr s Y.den).neg_mem hq'; simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using this⟩)
    x y

theorem elFst_pair {X Y : HObj C} (x : X.El s) (y : Y.El s) :
    elFst (elPair x y) = x := by
  induction x using el_ind with
  | hview p hp =>
    induction y using el_ind with
    | hview q hq =>
      change X.view (C.act (Knobs.fst X.wire Y.wire) (C.pairPin p q)) _ = X.view p hp
      apply view_eq.mpr
      rw [C.fst_pairPin, sub_self]; exact (C.repr s X.den).zero_mem

theorem elSnd_pair {X Y : HObj C} (x : X.El s) (y : Y.El s) :
    elSnd (elPair x y) = y := by
  induction x using el_ind with
  | hview p hp =>
    induction y using el_ind with
    | hview q hq =>
      change Y.view (C.act (Knobs.snd X.wire Y.wire) (C.pairPin p q)) _ = Y.view q hq
      apply view_eq.mpr
      rw [C.snd_pairPin, sub_self]; exact (C.repr s Y.den).zero_mem

theorem el_eta {X Y : HObj C} (z : (X.prod Y).El s) :
    elPair (elFst z) (elSnd z) = z := by
  induction z using el_ind with
  | hview p hp =>
    change (X.prod Y).view (C.pairPin (C.act (Knobs.fst X.wire Y.wire) p)
      (C.act (Knobs.snd X.wire Y.wire) p)) _ = (X.prod Y).view p hp
    apply view_eq.mpr
    rw [C.pairPin_eq, sub_self]; exact (C.repr s (X.prod Y).den).zero_mem

theorem el_ext {X Y : HObj C} {z z' : (X.prod Y).El s}
    (hf : elFst z = elFst z') (hs : elSnd z = elSnd z') : z = z' := by
  rw [← el_eta z, hf, hs, el_eta]

theorem elFst_zero {X Y : HObj C} : elFst (0 : (X.prod Y).El s) = 0 :=
  view_eq_zero.mpr (by
    change C.act (Knobs.fst X.wire Y.wire) 0 ∈ C.repr s X.den
    rw [C.act_zero]; exact (C.repr s X.den).zero_mem)

theorem elSnd_zero {X Y : HObj C} : elSnd (0 : (X.prod Y).El s) = 0 :=
  view_eq_zero.mpr (by
    change C.act (Knobs.snd X.wire Y.wire) 0 ∈ C.repr s Y.den
    rw [C.act_zero]; exact (C.repr s Y.den).zero_mem)

theorem elFst_add {X Y : HObj C} (z z' : (X.prod Y).El s) :
    elFst (z + z') = elFst z + elFst z' := by
  induction z using el_ind with | hview p hp =>
  induction z' using el_ind with | hview q hq =>
  change X.view (C.act (Knobs.fst X.wire Y.wire) (p + q)) _ =
    X.view (C.act (Knobs.fst X.wire Y.wire) p) _ + X.view (C.act (Knobs.fst X.wire Y.wire) q) _
  rw [add_view]; apply view_eq.mpr
  rw [C.act_add, sub_self]; exact (C.repr s X.den).zero_mem

theorem elSnd_add {X Y : HObj C} (z z' : (X.prod Y).El s) :
    elSnd (z + z') = elSnd z + elSnd z' := by
  induction z using el_ind with | hview p hp =>
  induction z' using el_ind with | hview q hq =>
  change Y.view (C.act (Knobs.snd X.wire Y.wire) (p + q)) _ =
    Y.view (C.act (Knobs.snd X.wire Y.wire) p) _ + Y.view (C.act (Knobs.snd X.wire Y.wire) q) _
  rw [add_view]; apply view_eq.mpr
  rw [C.act_add, sub_self]; exact (C.repr s Y.den).zero_mem

theorem elFst_neg {X Y : HObj C} (z : (X.prod Y).El s) :
    elFst (-z) = -elFst z := by
  induction z using el_ind with | hview p hp =>
  change X.view (C.act (Knobs.fst X.wire Y.wire) (-p)) _ =
    -X.view (C.act (Knobs.fst X.wire Y.wire) p) _
  rw [neg_view]; apply view_eq.mpr
  rw [C.act_neg, sub_self]; exact (C.repr s X.den).zero_mem

theorem elSnd_neg {X Y : HObj C} (z : (X.prod Y).El s) :
    elSnd (-z) = -elSnd z := by
  induction z using el_ind with | hview p hp =>
  change Y.view (C.act (Knobs.snd X.wire Y.wire) (-p)) _ =
    -Y.view (C.act (Knobs.snd X.wire Y.wire) p) _
  rw [neg_view]; apply view_eq.mpr
  rw [C.act_neg, sub_self]; exact (C.repr s Y.den).zero_mem

theorem elPair_zero {X Y : HObj C} : elPair (0 : X.El s) (0 : Y.El s) = 0 :=
  el_ext (by rw [elFst_pair, elFst_zero]) (by rw [elSnd_pair, elSnd_zero])

theorem elPair_add {X Y : HObj C} (x x' : X.El s) (y y' : Y.El s) :
    elPair (x + x') (y + y') = elPair x y + elPair x' y' :=
  el_ext (by rw [elFst_pair, elFst_add, elFst_pair, elFst_pair])
    (by rw [elSnd_pair, elSnd_add, elSnd_pair, elSnd_pair])

theorem elPair_neg {X Y : HObj C} (x : X.El s) (y : Y.El s) :
    elPair (-x) (-y) = -elPair x y :=
  el_ext (by rw [elFst_pair, elFst_neg, elFst_pair])
    (by rw [elSnd_pair, elSnd_neg, elSnd_pair])

theorem elPair_sub {X Y : HObj C} (x x' : X.El s) (y y' : Y.El s) :
    elPair (x - x') (y - y') = elPair x y - elPair x' y' := by
  simp only [sub_eq_add_neg, elPair_add, elPair_neg]

end HObj
end Conjectures.Bsd.OraclePlateProof.HX

end B03bHxObjSub
-- ===== end Conjectures.Bsd.OraclePlateProof.B03bHxObjSub =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.B03cHxHomIso =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim standalone `RankCircuits.HX.{Rel,Graph,Hom,Image,Factor,Iso}`
for `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/HX/{Rel,Graph,Hom,Image,Factor,Iso}.lean
-/

noncomputable section B03cHxHomIso

namespace Conjectures.Bsd.OraclePlateProof.HX

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof.Bridge

variable {G : Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HObj

variable {X Y Z W : HObj C}

/-! ## 1. Product Subspaces, Relations & Functional Graphs (`Rel`, `Graph`) -/

namespace HSub

def prod (U : X.HSub) (V : Y.HSub) : (X.prod Y).HSub where
  zone := C.prodZone U.zone V.zone
  lo s z hz := by
    rw [C.repr_prod] at hz ⊢
    exact ⟨U.lo s hz.1, V.lo s hz.2⟩
  hi s z hz := by
    rw [C.repr_prod] at hz ⊢
    exact ⟨U.hi s hz.1, V.hi s hz.2⟩

theorem mem_prod {U : X.HSub} {V : Y.HSub} {z : (X.prod Y).El s} :
    (U.prod V).contains z ↔ U.contains (elFst z) ∧ V.contains (elSnd z) := by
  induction z using el_ind with
  | hview p hp =>
    rw [view_mem]
    change p ∈ C.repr s (C.prodZone U.zone V.zone) ↔ _
    rw [C.repr_prod]
    exact and_congr view_mem.symm view_mem.symm

theorem dim_prod (U : X.HSub) (V : Y.HSub) :
    (U.prod V).dim = U.dim + V.dim := by
  unfold dim prod
  change C.zoneDim (C.prodZone U.zone V.zone) - C.zoneDim (C.prodZone X.den Y.den) = _
  rw [C.zone_dim_prod, C.zone_dim_prod]
  ring

theorem leAt_iff_vanish {U V : X.HSub} :
    (∀ ⦃x : X.El s⦄, U.contains x → V.contains x) ↔ s.Vanish (U.leak V) := by
  have h1 : (∀ ⦃x : X.El s⦄, U.contains x → V.contains x) ↔ LeAt s U.zone V.zone := by
    constructor
    · intro h p hp
      exact view_mem.mp (h (view_mem.mpr hp : U.contains (X.view p (U.hi s hp))))
    · intro h x hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact view_mem.mpr (h hp)
  have hlk : C.zoneLeak U.zone V.zone = U.leak V := by
    change C.zoneDim U.zone - C.zoneDim (C.zoneInf U.zone V.zone) =
      (C.zoneDim U.zone - C.zoneDim X.den) - (C.zoneDim (C.zoneInf U.zone V.zone) - C.zoneDim X.den)
    ring
  rw [h1, C.zone_leAt_iff_vanish, hlk]

theorem leAt_of_le {U V : X.HSub} (h : U ≤ V) (s : Obs G) :
    ∀ ⦃x : X.El s⦄, U.contains x → V.contains x :=
  fun _ hx => h hx

theorem le_of_top {U V : X.HSub} (h : ∀ ⦃x : X.El ⊤⦄, U.contains x → V.contains x) :
    U ≤ V := le_iff.mpr h

/-- Domain of a relation subspace (projection onto `X`). -/
def dom (R : (X.prod Y).HSub) : X.HSub where
  zone := C.imageZone R.zone (Knobs.fst X.wire Y.wire)
  lo s x hx := by
    rw [C.repr_image]
    exact ⟨C.pairPin x 0, R.lo s ((C.repr_prod X.den Y.den _).mpr
      ⟨by rw [C.fst_pairPin]; exact hx, by rw [C.snd_pairPin]; exact (C.repr s Y.den).zero_mem⟩),
      C.fst_pairPin x 0⟩
  hi s x hx := by
    rw [C.repr_image] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ((C.repr_prod X.num Y.num z).mp (R.hi s hz)).1

theorem mem_dom {R : (X.prod Y).HSub} {x : X.El s} :
    R.dom.contains x ↔ ∃ y : Y.El s, R.contains (elPair x y) := by
  induction x using el_ind with
  | hview p hp =>
    rw [view_mem]
    change p ∈ C.repr s (C.imageZone R.zone (Knobs.fst X.wire Y.wire)) ↔ _
    rw [C.repr_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzn := R.hi s hz
      rw [C.repr_prod] at hzn
      refine ⟨Y.view (C.act (Knobs.snd X.wire Y.wire) z) hzn.2, ?_⟩
      change R.contains ((X.prod Y).view (C.pairPin _ _) _)
      rw [view_mem, C.pairPin_eq]
      exact hz
    · rintro ⟨y, hy⟩
      induction y using el_ind with
      | hview q hq =>
        exact ⟨C.pairPin p q, view_mem.mp hy, C.fst_pairPin p q⟩

/-- Vertical slice of a relation subspace (`{y | (0, y) ∈ R}`). -/
def vert (R : (X.prod Y).HSub) : Y.HSub where
  zone := C.imageZone (C.cutZone R.zone (Knobs.fst X.wire Y.wire)) (Knobs.snd X.wire Y.wire)
  lo s y hy := by
    rw [C.repr_image]
    refine ⟨C.pairPin 0 y, ?_, C.snd_pairPin 0 y⟩
    rw [C.repr_cut, C.fst_pairPin]
    exact ⟨R.lo s ((C.repr_prod X.den Y.den _).mpr
      ⟨by rw [C.fst_pairPin]; exact (C.repr s X.den).zero_mem, by rw [C.snd_pairPin]; exact hy⟩), rfl⟩
  hi s y hy := by
    rw [C.repr_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ((C.repr_prod X.num Y.num z).mp (R.hi s ((C.repr_cut _ _ _).mp hz).1)).2

theorem mem_vert {R : (X.prod Y).HSub} {y : Y.El s} :
    R.vert.contains y ↔ R.contains (elPair 0 y) := by
  induction y using el_ind with
  | hview q hq =>
    rw [view_mem]
    change q ∈ C.repr s (C.imageZone (C.cutZone R.zone (Knobs.fst X.wire Y.wire))
      (Knobs.snd X.wire Y.wire)) ↔ _
    rw [C.repr_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [C.repr_cut] at hz
      have heq : C.pairPin 0 (C.act (Knobs.snd X.wire Y.wire) z) = z := by
        rw [← hz.2]; exact C.pairPin_eq z
      change R.contains ((X.prod Y).view (C.pairPin 0 _) _)
      rw [view_mem, heq]; exact hz.1
    · intro hy
      have hy' : C.pairPin 0 q ∈ C.repr s R.zone := view_mem.mp hy
      exact ⟨C.pairPin 0 q, (C.repr_cut _ _ _).mpr ⟨hy', C.fst_pairPin 0 q⟩, C.snd_pairPin 0 q⟩

/-- Image of a subspace through a relation subspace. -/
def relImage (R : (X.prod Y).HSub) (U : X.HSub) : Y.HSub where
  zone := C.imageZone (C.zoneInf R.zone (C.prodZone U.zone Y.num)) (Knobs.snd X.wire Y.wire)
  lo s y hy := by
    rw [C.repr_image]
    refine ⟨C.pairPin 0 y, (C.repr_zoneInf _ _ s _).mpr
      ⟨R.lo s ((C.repr_prod X.den Y.den _).mpr
        ⟨by rw [C.fst_pairPin]; exact (C.repr s X.den).zero_mem, by rw [C.snd_pairPin]; exact hy⟩),
       (C.repr_prod U.zone Y.num _).mpr
        ⟨by rw [C.fst_pairPin]; exact (C.repr s U.zone).zero_mem,
         by rw [C.snd_pairPin]; exact Y.le s hy⟩⟩, C.snd_pairPin 0 y⟩
  hi s y hy := by
    rw [C.repr_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ((C.repr_prod U.zone Y.num z).mp ((C.repr_zoneInf _ _ s z).mp hz).2).2

theorem mem_relImage {R : (X.prod Y).HSub} {U : X.HSub} {y : Y.El s} :
    (R.relImage U).contains y ↔ ∃ x : X.El s, U.contains x ∧ R.contains (elPair x y) := by
  induction y using el_ind with
  | hview q hq =>
    rw [view_mem]
    change q ∈ C.repr s (C.imageZone (C.zoneInf R.zone (C.prodZone U.zone Y.num))
      (Knobs.snd X.wire Y.wire)) ↔ _
    rw [C.repr_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [C.repr_zoneInf, C.repr_prod] at hz
      refine ⟨X.view (C.act (Knobs.fst X.wire Y.wire) z) (U.hi s hz.2.1),
        view_mem.mpr hz.2.1, ?_⟩
      change R.contains ((X.prod Y).view (C.pairPin _ _) _)
      rw [view_mem, C.pairPin_eq]; exact hz.1
    · rintro ⟨x, hx, hxy⟩
      induction x using el_ind with
      | hview p hp =>
        exact ⟨C.pairPin p q, (C.repr_zoneInf _ _ s _).mpr
          ⟨view_mem.mp hxy, (C.repr_prod U.zone Y.num _).mpr
            ⟨by rw [C.fst_pairPin]; exact view_mem.mp hx,
             by rw [C.snd_pairPin]; exact hq⟩⟩, C.snd_pairPin p q⟩

/-- Converse of a relation subspace. -/
def relInv (R : (X.prod Y).HSub) : (Y.prod X).HSub where
  zone := C.imageZone R.zone (Knobs.Arr.pair (Knobs.snd X.wire Y.wire) (Knobs.fst X.wire Y.wire))
  lo s w hw := by
    rw [C.repr_image]
    have hsw : C.pairPin (C.act (Knobs.snd Y.wire X.wire) w) (C.act (Knobs.fst Y.wire X.wire) w) ∈
        C.repr s (C.prodZone X.den Y.den) := by
      rw [C.repr_prod, C.fst_pairPin, C.snd_pairPin]
      exact ⟨((C.repr_prod Y.den X.den w).mp hw).2, ((C.repr_prod Y.den X.den w).mp hw).1⟩
    refine ⟨_, R.lo s hsw, ?_⟩
    apply C.pairPin_eq w |> fun hw_eq => ?_
    rw [← hw_eq]
    have hc := kx.coherent
    change C.act (Knobs.Arr.pair (Knobs.snd X.wire Y.wire) (Knobs.fst X.wire Y.wire))
      (C.pairPin _ _) = _
    rw [← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
      C.snd_pairPin, C.fst_pairPin, C.snd_pairPin, C.fst_pairPin]
  hi s w hw := by
    rw [C.repr_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have hc := kx.coherent
    rw [C.repr_prod, ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair]
    exact ⟨((C.repr_prod X.num Y.num z).mp (R.hi s hz)).2,
      ((C.repr_prod X.num Y.num z).mp (R.hi s hz)).1⟩

theorem mem_relInv {R : (X.prod Y).HSub} {x : X.El s} {y : Y.El s} :
    R.relInv.contains (elPair y x) ↔ R.contains (elPair x y) := by
  have hact : ∀ (p : C.Pin s X.wire) (q : C.Pin s Y.wire),
      C.act (Knobs.Arr.pair (Knobs.snd X.wire Y.wire) (Knobs.fst X.wire Y.wire))
        (C.pairPin p q) = C.pairPin q p := fun p q => by
    have hc := kx.coherent
    rw [← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
      C.snd_pairPin, C.fst_pairPin]
  have hinv : ∀ (w : C.Pin s (Knobs.prod X.wire Y.wire)),
      C.act (Knobs.Arr.pair (Knobs.snd X.wire Y.wire) (Knobs.fst X.wire Y.wire)) w =
        C.pairPin (C.act (Knobs.snd X.wire Y.wire) w) (C.act (Knobs.fst X.wire Y.wire) w) := by
    intro w; rw [← C.pairPin_eq w, hact, C.fst_pairPin, C.snd_pairPin]
  induction x using el_ind with
  | hview p hp =>
    induction y using el_ind with
    | hview q hq =>
      change R.relInv.contains ((Y.prod X).view (C.pairPin q p) _) ↔
        R.contains ((X.prod Y).view (C.pairPin p q) _)
      rw [view_mem, view_mem]
      change C.pairPin q p ∈ C.repr s (C.imageZone R.zone _) ↔ _
      rw [C.repr_image]
      constructor
      · rintro ⟨z, hz, he⟩
        rw [hinv] at he
        have h1 : C.act (Knobs.snd X.wire Y.wire) z = q := by
          have := congrArg (C.act (Knobs.fst Y.wire X.wire)) he
          simpa only [C.fst_pairPin] using this
        have h2 : C.act (Knobs.fst X.wire Y.wire) z = p := by
          have := congrArg (C.act (Knobs.snd Y.wire X.wire)) he
          simpa only [C.snd_pairPin] using this
        have hz_eq : z = C.pairPin p q := by rw [← C.pairPin_eq z, h2, h1]
        rwa [← hz_eq]
      · intro h; exact ⟨C.pairPin p q, h, hact p q⟩

/-- Functional graph predicate (`HX.Obj.Sub.IsGraph`). -/
structure IsGraph (R : (X.prod Y).HSub) (s : Obs G) : Prop where
  total : ∀ x : X.El s, ∃ y : Y.El s, R.contains (elPair x y)
  single : ∀ ⦃x : X.El s⦄ ⦃y z : Y.El s⦄,
    R.contains (elPair x y) → R.contains (elPair x z) → y = z

theorem isGraph_iff {R : (X.prod Y).HSub} :
    R.IsGraph s ↔
      (∀ ⦃x : X.El s⦄, (⊤ : X.HSub).contains x → R.dom.contains x) ∧
      (∀ ⦃y : Y.El s⦄, R.vert.contains y → (⊥ : Y.HSub).contains y) := by
  constructor
  · intro h
    exact ⟨fun x _ => mem_dom.mpr (h.total x), fun y hy =>
      mem_bot.mpr (h.single (mem_vert.mp hy) (by rw [elPair_zero]; exact R.zero_mem))⟩
  · rintro ⟨h, k⟩
    refine ⟨fun x => mem_dom.mp (h mem_top), fun x y z hy hz => ?_⟩
    apply sub_eq_zero.mp (mem_bot.mp (k (mem_vert.mpr ?_)))
    have heq : elPair (0 : X.El s) (y - z) = elPair x y - elPair x z := by
      rw [← elPair_sub, sub_self]
    rw [heq]; exact R.sub_mem hy hz

theorem IsGraph.atObs {R : (X.prod Y).HSub} (h : R.IsGraph ⊤) (s : Obs G) : R.IsGraph s := by
  rw [isGraph_iff] at h ⊢
  exact ⟨leAt_of_le (le_of_top h.1) s, leAt_of_le (le_of_top h.2) s⟩

theorem isGraph_of_iff {R : (X.prod Y).HSub} (f : X.El s → Y.El s)
    (h : ∀ x y, R.contains (elPair x y) ↔ f x = y) : R.IsGraph s where
  total x := ⟨f x, (h x (f x)).mpr rfl⟩
  single _ _ _ ha hb := ((h _ _).mp ha).symm.trans ((h _ _).mp hb)

def IsGraph.run {R : (X.prod Y).HSub} (h : R.IsGraph s) (x : X.El s) : Y.El s :=
  (h.total x).choose

theorem IsGraph.mem_iff {R : (X.prod Y).HSub} (h : R.IsGraph s) {x : X.El s} {y : Y.El s} :
    R.contains (elPair x y) ↔ h.run x = y :=
  ⟨fun k => h.single (h.total x).choose_spec k, by rintro rfl; exact (h.total x).choose_spec⟩

/-- Composition of relation subspaces (`S.after R`). -/
def relAfter (S : (Y.prod Z).HSub) (R : (X.prod Y).HSub) : (X.prod Z).HSub where
  zone := C.imageZone
    (C.zoneInf (C.prodZone R.zone Z.num)
      (C.imageZone (C.prodZone X.num S.zone)
        (Knobs.Arr.pair
          (Knobs.Arr.pair (Knobs.fst X.wire (Knobs.prod Y.wire Z.wire))
            (Knobs.Arr.comp (Knobs.fst Y.wire Z.wire) (Knobs.snd X.wire (Knobs.prod Y.wire Z.wire))))
          (Knobs.Arr.comp (Knobs.snd Y.wire Z.wire) (Knobs.snd X.wire (Knobs.prod Y.wire Z.wire))))))
    (Knobs.Arr.pair (Knobs.Arr.comp (Knobs.fst X.wire Y.wire) (Knobs.fst (Knobs.prod X.wire Y.wire) Z.wire))
      (Knobs.snd (Knobs.prod X.wire Y.wire) Z.wire))
  lo s w hw := by
    let px := C.act (Knobs.fst X.wire Z.wire) w
    let pz := C.act (Knobs.snd X.wire Z.wire) w
    have hpx : px ∈ C.repr s X.den := ((C.repr_prod X.den Z.den w).mp hw).1
    have hpz : pz ∈ C.repr s Z.den := ((C.repr_prod X.den Z.den w).mp hw).2
    have hc := kx.coherent
    rw [C.repr_image]
    refine ⟨C.pairPin (C.pairPin px 0) pz, ?_, ?_⟩
    · rw [C.repr_zoneInf]
      constructor
      · rw [C.repr_prod, C.fst_pairPin, C.snd_pairPin]
        exact ⟨R.lo s ((C.repr_prod X.den Y.den _).mpr
          ⟨by rw [C.fst_pairPin]; exact hpx,
           by rw [C.snd_pairPin]; exact (C.repr s Y.den).zero_mem⟩), Z.le s hpz⟩
      · rw [C.repr_image]
        refine ⟨C.pairPin px (C.pairPin 0 pz), ?_, ?_⟩
        · rw [C.repr_prod, C.fst_pairPin, C.snd_pairPin]
          exact ⟨X.le s hpx, S.lo s ((C.repr_prod Y.den Z.den _).mpr
            ⟨by rw [C.fst_pairPin]; exact (C.repr s Y.den).zero_mem,
             by rw [C.snd_pairPin]; exact hpz⟩)⟩
        · rw [← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
            ← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
            C.act_comp, C.act_comp, C.fst_pairPin, C.snd_pairPin, C.fst_pairPin, C.snd_pairPin]
    · rw [← C.pairPin_eq w, ← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp,
        hc.fst_pair, hc.snd_pair, C.act_comp, C.fst_pairPin, C.fst_pairPin, C.snd_pairPin]
  hi s w hw := by
    rw [C.repr_image] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    have hc := kx.coherent
    rw [C.repr_zoneInf, C.repr_prod] at ht
    rw [C.repr_prod, ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair, C.act_comp]
    exact ⟨((C.repr_prod X.num Y.num _).mp (R.hi s ht.1.1)).1, ht.1.2⟩

theorem mem_relAfter {S : (Y.prod Z).HSub} {R : (X.prod Y).HSub}
    {x : X.El s} {z : Z.El s} :
    (S.relAfter R).contains (elPair x z) ↔ ∃ y : Y.El s, R.contains (elPair x y) ∧ S.contains (elPair y z) := by
  have hc := kx.coherent
  have hreass : ∀ (a : C.Pin s X.wire) (b : C.Pin s Y.wire) (c : C.Pin s Z.wire),
      C.act (Knobs.Arr.pair
        (Knobs.Arr.pair (Knobs.fst X.wire (Knobs.prod Y.wire Z.wire))
          (Knobs.Arr.comp (Knobs.fst Y.wire Z.wire) (Knobs.snd X.wire (Knobs.prod Y.wire Z.wire))))
        (Knobs.Arr.comp (Knobs.snd Y.wire Z.wire) (Knobs.snd X.wire (Knobs.prod Y.wire Z.wire))))
        (C.pairPin a (C.pairPin b c)) = C.pairPin (C.pairPin a b) c := fun a b c => by
    rw [← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
      ← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
      C.act_comp, C.act_comp, C.fst_pairPin, C.snd_pairPin, C.fst_pairPin, C.snd_pairPin]
  have hproj : ∀ (t : C.Pin s (Knobs.prod (Knobs.prod X.wire Y.wire) Z.wire)),
      C.act (Knobs.Arr.pair (Knobs.Arr.comp (Knobs.fst X.wire Y.wire) (Knobs.fst (Knobs.prod X.wire Y.wire) Z.wire))
        (Knobs.snd (Knobs.prod X.wire Y.wire) Z.wire)) t =
        C.pairPin (C.act (Knobs.fst X.wire Y.wire) (C.act (Knobs.fst _ _) t))
          (C.act (Knobs.snd _ _) t) := fun t => by
    rw [← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair, C.act_comp]
  induction x using el_ind with
  | hview p hp =>
    induction z using el_ind with
    | hview r hr =>
      change (S.relAfter R).contains ((X.prod Z).view (C.pairPin p r) _) ↔ _
      rw [HSub.view_mem]
      change C.pairPin p r ∈ C.repr s (C.imageZone _ _) ↔ _
      rw [C.repr_image]
      constructor
      · rintro ⟨t, ht, he⟩
        rw [hproj] at he
        have hp_eq : C.act (Knobs.fst X.wire Y.wire) (C.act (Knobs.fst _ _) t) = p := by
          have := congrArg (C.act (Knobs.fst X.wire Z.wire)) he
          simpa only [C.fst_pairPin] using this
        have hr_eq : C.act (Knobs.snd _ _) t = r := by
          have := congrArg (C.act (Knobs.snd X.wire Z.wire)) he
          simpa only [C.snd_pairPin] using this
        rw [C.repr_zoneInf, C.repr_prod, C.repr_image] at ht
        obtain ⟨u, hu, hu_eq⟩ := ht.2
        rw [C.repr_prod] at hu
        have hu_r : u = C.pairPin (C.act (Knobs.fst _ _) u)
            (C.pairPin (C.act (Knobs.fst Y.wire Z.wire) (C.act (Knobs.snd _ _) u))
              (C.act (Knobs.snd Y.wire Z.wire) (C.act (Knobs.snd _ _) u))) := by
          rw [C.pairPin_eq, C.pairPin_eq]
        rw [hu_r, hreass] at hu_eq
        let q := C.act (Knobs.fst Y.wire Z.wire) (C.act (Knobs.snd _ _) u)
        have ht_eq : t = C.pairPin (C.pairPin p q) r := by
          rw [← hu_eq]
          have h1 : C.act (Knobs.fst _ _) u = p := by
            have := congrArg (fun x => C.act (Knobs.fst X.wire Y.wire) (C.act (Knobs.fst _ _) x)) hu_eq
            simpa only [C.fst_pairPin] using this.trans hp_eq
          have h2 : C.act (Knobs.snd Y.wire Z.wire) (C.act (Knobs.snd _ _) u) = r := by
            have := congrArg (C.act (Knobs.snd _ _)) hu_eq
            simpa only [C.snd_pairPin] using this.trans hr_eq
          rw [h1, h2]
        have hq : q ∈ C.repr s Y.num := ((C.repr_prod Y.num Z.num _).mp (S.hi s hu.2)).1
        refine ⟨Y.view q hq, ?_, ?_⟩
        · change R.contains ((X.prod Y).view (C.pairPin p q) _)
          rw [view_mem]; rw [ht_eq, C.fst_pairPin] at ht; exact ht.1.1
        · change S.contains ((Y.prod Z).view (C.pairPin q r) _)
          rw [view_mem]
          have h2 : C.act (Knobs.snd Y.wire Z.wire) (C.act (Knobs.snd _ _) u) = r := by
            have := congrArg (C.act (Knobs.snd _ _)) hu_eq
            simpa only [C.snd_pairPin] using this.trans hr_eq
          have : C.act (Knobs.snd _ _) u = C.pairPin q r := by
            rw [← C.pairPin_eq (C.act (Knobs.snd _ _) u), h2]
          rw [← this]; exact hu.2
      · rintro ⟨y, hxy, hyz⟩
        induction y using el_ind with
        | hview q hq =>
          refine ⟨C.pairPin (C.pairPin p q) r, ?_, ?_⟩
          · rw [C.repr_zoneInf]
            refine ⟨(C.repr_prod _ _ _).mpr ⟨by rw [C.fst_pairPin]; exact view_mem.mp hxy,
              by rw [C.snd_pairPin]; exact hr⟩, (C.repr_image _ _ _).mpr
              ⟨C.pairPin p (C.pairPin q r), (C.repr_prod _ _ _).mpr
                ⟨by rw [C.fst_pairPin]; exact hp,
                 by rw [C.snd_pairPin]; exact view_mem.mp hyz⟩, hreass p q r⟩⟩
          · rw [hproj, C.fst_pairPin, C.fst_pairPin, C.snd_pairPin]

/-- Pairing of relation subspaces (`R.pair S`). -/
def relPair (R : (X.prod Y).HSub) (S : (X.prod Z).HSub) : (X.prod (Y.prod Z)).HSub where
  zone := C.zoneInf
    (C.imageZone (C.prodZone R.zone Z.num)
      (Knobs.Arr.pair (Knobs.Arr.comp (Knobs.fst X.wire Y.wire) (Knobs.fst (Knobs.prod X.wire Y.wire) Z.wire))
        (Knobs.Arr.pair (Knobs.Arr.comp (Knobs.snd X.wire Y.wire) (Knobs.fst (Knobs.prod X.wire Y.wire) Z.wire))
          (Knobs.snd (Knobs.prod X.wire Y.wire) Z.wire))))
    (C.imageZone (C.prodZone S.zone Y.num)
      (Knobs.Arr.pair (Knobs.Arr.comp (Knobs.fst X.wire Z.wire) (Knobs.fst (Knobs.prod X.wire Z.wire) Y.wire))
        (Knobs.Arr.pair (Knobs.snd (Knobs.prod X.wire Z.wire) Y.wire)
          (Knobs.Arr.comp (Knobs.snd X.wire Z.wire) (Knobs.fst (Knobs.prod X.wire Z.wire) Y.wire)))))
  lo s w hw := by
    let p := C.act (Knobs.fst X.wire (Knobs.prod Y.wire Z.wire)) w
    let qr := C.act (Knobs.snd X.wire (Knobs.prod Y.wire Z.wire)) w
    let q := C.act (Knobs.fst Y.wire Z.wire) qr
    let r := C.act (Knobs.snd Y.wire Z.wire) qr
    have hw_eq : w = C.pairPin p (C.pairPin q r) := by rw [C.pairPin_eq, C.pairPin_eq]
    rw [C.repr_prod] at hw
    have hp : p ∈ C.repr s X.den := hw.1
    rw [C.repr_prod] at hw
    have hq : q ∈ C.repr s Y.den := hw.2.1
    have hr : r ∈ C.repr s Z.den := hw.2.2
    have hc := kx.coherent
    rw [C.repr_zoneInf]
    constructor
    · rw [C.repr_image]
      refine ⟨C.pairPin (C.pairPin p q) r, (C.repr_prod _ _ _).mpr
        ⟨by rw [C.fst_pairPin]; exact R.lo s ((C.repr_prod _ _ _).mpr
            ⟨by rw [C.fst_pairPin]; exact hp, by rw [C.snd_pairPin]; exact hq⟩),
         by rw [C.snd_pairPin]; exact Z.le s hr⟩, ?_⟩
      rw [hw_eq, ← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
        ← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
        C.act_comp, C.act_comp, C.fst_pairPin, C.fst_pairPin, C.snd_pairPin, C.snd_pairPin]
    · rw [C.repr_image]
      refine ⟨C.pairPin (C.pairPin p r) q, (C.repr_prod _ _ _).mpr
        ⟨by rw [C.fst_pairPin]; exact S.lo s ((C.repr_prod _ _ _).mpr
            ⟨by rw [C.fst_pairPin]; exact hp, by rw [C.snd_pairPin]; exact hr⟩),
         by rw [C.snd_pairPin]; exact Y.le s hq⟩, ?_⟩
      rw [hw_eq, ← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
        ← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
        C.act_comp, C.act_comp, C.fst_pairPin, C.fst_pairPin, C.snd_pairPin, C.snd_pairPin]
  hi s w hw := by
    have hc := kx.coherent
    rw [C.repr_zoneInf] at hw
    rw [C.repr_image] at hw
    obtain ⟨t1, ht1, ht1_eq⟩ := hw.1
    rw [C.repr_prod] at ht1
    have ht1_n := R.hi s ht1.1
    rw [C.repr_prod] at ht1_n
    rw [← ht1_eq]
    change _ ∈ C.repr s (C.prodZone X.num (C.prodZone Y.num Z.num))
    rw [C.repr_prod, C.repr_prod]
    simp only [← C.act_comp, hc.fst_pair, hc.snd_pair]
    simp only [C.act_comp]
    exact ⟨ht1_n.1, ht1_n.2, ht1.2⟩

theorem mem_relPair {R : (X.prod Y).HSub} {S : (X.prod Z).HSub}
    {x : X.El s} {y : Y.El s} {z : Z.El s} :
    (R.relPair S).contains (elPair x (elPair y z)) ↔
      R.contains (elPair x y) ∧ S.contains (elPair x z) := by
  have hc := kx.coherent
  have hf1 : ∀ (a : C.Pin s X.wire) (b : C.Pin s Y.wire) (c : C.Pin s Z.wire),
      C.act (Knobs.Arr.pair (Knobs.Arr.comp (Knobs.fst X.wire Y.wire) (Knobs.fst (Knobs.prod X.wire Y.wire) Z.wire))
        (Knobs.Arr.pair (Knobs.Arr.comp (Knobs.snd X.wire Y.wire) (Knobs.fst (Knobs.prod X.wire Y.wire) Z.wire))
          (Knobs.snd (Knobs.prod X.wire Y.wire) Z.wire)))
        (C.pairPin (C.pairPin a b) c) = C.pairPin a (C.pairPin b c) := fun a b c => by
    rw [← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
      ← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
      C.act_comp, C.act_comp, C.fst_pairPin, C.fst_pairPin, C.snd_pairPin, C.snd_pairPin]
  have hf2 : ∀ (a : C.Pin s X.wire) (b : C.Pin s Y.wire) (c : C.Pin s Z.wire),
      C.act (Knobs.Arr.pair (Knobs.Arr.comp (Knobs.fst X.wire Z.wire) (Knobs.fst (Knobs.prod X.wire Z.wire) Y.wire))
        (Knobs.Arr.pair (Knobs.snd (Knobs.prod X.wire Z.wire) Y.wire)
          (Knobs.Arr.comp (Knobs.snd X.wire Z.wire) (Knobs.fst (Knobs.prod X.wire Z.wire) Y.wire))))
        (C.pairPin (C.pairPin a c) b) = C.pairPin a (C.pairPin b c) := fun a b c => by
    rw [← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
      ← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair,
      C.act_comp, C.act_comp, C.fst_pairPin, C.fst_pairPin, C.snd_pairPin, C.snd_pairPin]
  induction x using el_ind with | hview p hp =>
  induction y using el_ind with | hview q hq =>
  induction z using el_ind with | hview r hr =>
    change (R.relPair S).contains ((X.prod (Y.prod Z)).view (C.pairPin p (C.pairPin q r)) _) ↔ _
    rw [view_mem]
    change C.pairPin p (C.pairPin q r) ∈ C.repr s (C.zoneInf _ _) ↔ _
    rw [C.repr_zoneInf, C.repr_image, C.repr_image]
    constructor
    · rintro ⟨⟨t1, ht1, ht1_eq⟩, ⟨t2, ht2, ht2_eq⟩⟩
      rw [C.repr_prod] at ht1 ht2
      have h1 : t1 = C.pairPin (C.pairPin p q) r := by
        have ht1r : t1 = C.pairPin (C.pairPin (C.act (Knobs.fst X.wire Y.wire) (C.act (Knobs.fst _ _) t1))
          (C.act (Knobs.snd X.wire Y.wire) (C.act (Knobs.fst _ _) t1))) (C.act (Knobs.snd _ _) t1) := by
          rw [C.pairPin_eq, C.pairPin_eq]
        rw [ht1r, hf1] at ht1_eq
        have ha : C.act (Knobs.fst X.wire Y.wire) (C.act (Knobs.fst _ _) t1) = p := by
          have := congrArg (C.act (Knobs.fst _ _)) ht1_eq; simpa only [C.fst_pairPin] using this
        have hb : C.act (Knobs.snd X.wire Y.wire) (C.act (Knobs.fst _ _) t1) = q := by
          have := congrArg (fun x => C.act (Knobs.fst _ _) (C.act (Knobs.snd _ _) x)) ht1_eq
          simpa only [C.fst_pairPin, C.snd_pairPin] using this
        have hc' : C.act (Knobs.snd _ _) t1 = r := by
          have := congrArg (fun x => C.act (Knobs.snd _ _) (C.act (Knobs.snd _ _) x)) ht1_eq
          simpa only [C.snd_pairPin] using this
        rw [ht1r, ha, hb, hc']
      have h2 : t2 = C.pairPin (C.pairPin p r) q := by
        have ht2r : t2 = C.pairPin (C.pairPin (C.act (Knobs.fst X.wire Z.wire) (C.act (Knobs.fst _ _) t2))
          (C.act (Knobs.snd X.wire Z.wire) (C.act (Knobs.fst _ _) t2))) (C.act (Knobs.snd _ _) t2) := by
          rw [C.pairPin_eq, C.pairPin_eq]
        rw [ht2r, hf2] at ht2_eq
        have ha : C.act (Knobs.fst X.wire Z.wire) (C.act (Knobs.fst _ _) t2) = p := by
          have := congrArg (C.act (Knobs.fst _ _)) ht2_eq; simpa only [C.fst_pairPin] using this
        have hc' : C.act (Knobs.snd X.wire Z.wire) (C.act (Knobs.fst _ _) t2) = r := by
          have := congrArg (fun x => C.act (Knobs.snd _ _) (C.act (Knobs.snd _ _) x)) ht2_eq
          simpa only [C.snd_pairPin] using this
        have hb : C.act (Knobs.snd _ _) t2 = q := by
          have := congrArg (fun x => C.act (Knobs.fst _ _) (C.act (Knobs.snd _ _) x)) ht2_eq
          simpa only [C.fst_pairPin, C.snd_pairPin] using this
        rw [ht2r, ha, hb, hc']
      rw [h1, C.fst_pairPin] at ht1
      rw [h2, C.fst_pairPin] at ht2
      exact ⟨view_mem.mpr ht1.1, view_mem.mpr ht2.1⟩
    · rintro ⟨hxy, hxz⟩
      exact ⟨⟨C.pairPin (C.pairPin p q) r, (C.repr_prod _ _ _).mpr
          ⟨by rw [C.fst_pairPin]; exact view_mem.mp hxy, by rw [C.snd_pairPin]; exact hr⟩, hf1 p q r⟩,
        ⟨C.pairPin (C.pairPin p r) q, (C.repr_prod _ _ _).mpr
          ⟨by rw [C.fst_pairPin]; exact view_mem.mp hxz, by rw [C.snd_pairPin]; exact hq⟩, hf2 p q r⟩⟩

end HSub

/-! ## 2. Morphisms (`HX/Hom.lean`) -/

structure HHom (X Y : HObj C) where
  graph : (X.prod Y).HSub
  isGraph : graph.IsGraph ⊤

namespace HHom

theorem graph_injective : Function.Injective (@graph G kx C X Y) := by
  rintro ⟨r, _⟩ ⟨t, _⟩ h; change r = t at h; subst t; rfl

def apply (f : HHom X Y) {s : Obs G} (x : X.El s) : Y.El s :=
  (f.isGraph.atObs s).run x

instance : CoeFun (HHom X Y) (fun _ => ∀ {s}, X.El s → Y.El s) := ⟨apply⟩

theorem pair_mem_graph {f : HHom X Y} {x : X.El s} {y : Y.El s} :
    f.graph.contains (elPair x y) ↔ f x = y := (f.isGraph.atObs s).mem_iff

theorem mem_graph {f : HHom X Y} {z : (X.prod Y).El s} :
    f.graph.contains z ↔ f (elFst z) = elSnd z := by
  rw [← pair_mem_graph, el_eta]

theorem ext {f g : HHom X Y} (h : ∀ x : X.El ⊤, f x = g x) : f = g :=
  graph_injective (HSub.ext fun z => by simp only [mem_graph, h])

theorem apply_zero (f : HHom X Y) : f (0 : X.El s) = 0 :=
  pair_mem_graph.mp (by rw [elPair_zero]; exact f.graph.zero_mem)

theorem apply_add (f : HHom X Y) (x y : X.El s) : f (x + y) = f x + f y :=
  pair_mem_graph.mp (by
    rw [elPair_add]
    exact f.graph.mem_add (pair_mem_graph.mpr rfl) (pair_mem_graph.mpr rfl))

theorem apply_neg (f : HHom X Y) (x : X.El s) : f (-x) = -f x :=
  eq_neg_of_add_eq_zero_left (by rw [← apply_add, neg_add_cancel, apply_zero])

theorem apply_sub (f : HHom X Y) (x y : X.El s) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, apply_add, apply_neg, sub_eq_add_neg]

def comp (g : HHom Y Z) (f : HHom X Y) : HHom X Z where
  graph := g.graph.relAfter f.graph
  isGraph := HSub.isGraph_of_iff (fun x => g (f x)) fun x z => by
    rw [HSub.mem_relAfter]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      have h1 := pair_mem_graph.mp hxy
      have h2 := pair_mem_graph.mp hyz
      rw [h1, h2]
    · intro h; exact ⟨f x, pair_mem_graph.mpr rfl, pair_mem_graph.mpr h⟩

theorem comp_apply (g : HHom Y Z) (f : HHom X Y) (x : X.El s) :
    g.comp f x = g (f x) :=
  pair_mem_graph.mp ((HSub.mem_relAfter).mpr ⟨f x, pair_mem_graph.mpr rfl, pair_mem_graph.mpr rfl⟩)

def pair (f : HHom X Y) (g : HHom X Z) : HHom X (Y.prod Z) where
  graph := f.graph.relPair g.graph
  isGraph := HSub.isGraph_of_iff (fun x => elPair (f x) (g x)) fun x w => by
    rw [← el_eta w, HSub.mem_relPair, pair_mem_graph, pair_mem_graph]
    exact ⟨fun ⟨h1, h2⟩ => el_ext (by rw [elFst_pair, h1, elFst_pair]) (by rw [elSnd_pair, h2, elSnd_pair]),
      fun h => ⟨by rw [← elFst_pair (f x) (g x), h, elFst_pair],
        by rw [← elSnd_pair (f x) (g x), h, elSnd_pair]⟩⟩

theorem pair_apply (f : HHom X Y) (g : HHom X Z) (x : X.El s) :
    f.pair g x = elPair (f x) (g x) :=
  pair_mem_graph.mp ((HSub.mem_relPair).mpr ⟨pair_mem_graph.mpr rfl, pair_mem_graph.mpr rfl⟩)

/-- Graph of a wire arrow descending from `X` to `Y`. -/
def ofWire (f : kx.Arr X.wire Y.wire)
    (hn : C.imageZone X.num f ≤ Y.num) (hd : C.imageZone X.den f ≤ Y.den) : HHom X Y where
  graph :=
    { zone := C.imageZone X.num (Knobs.Arr.pair (Knobs.id X.wire) f) ⊔ C.prodZone X.den Y.den
      lo := le_sup_right
      hi := sup_le (fun s w hw => by
        rw [C.repr_image] at hw
        obtain ⟨p, hp, rfl⟩ := hw
        have hc := kx.coherent
        rw [C.repr_prod, ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair, C.act_id]
        exact ⟨hp, hn s ((C.repr_image X.num f _).mpr ⟨p, hp, rfl⟩)⟩)
        (fun s w hw => by
          rw [C.repr_prod] at hw ⊢
          exact ⟨X.le s hw.1, Y.le s hw.2⟩) }
  isGraph := by
    let phi : X.El ⊤ → Y.El ⊤ := QuotientAddGroup.lift
      ((C.repr ⊤ X.den).addSubgroupOf (C.repr ⊤ X.num))
      { toFun := fun p => Y.view (C.act f p.1) (hn ⊤ ((C.repr_image X.num f _).mpr ⟨p.1, p.2, rfl⟩))
        map_zero' := view_eq_zero.mpr (by
          change C.act f 0 ∈ C.repr ⊤ Y.den
          rw [C.act_zero]; exact (C.repr ⊤ Y.den).zero_mem)
        map_add' := fun p q => by
          rw [add_view]; apply view_eq.mpr
          change C.act f (p.1 + q.1) - (C.act f p.1 + C.act f q.1) ∈ C.repr ⊤ Y.den
          rw [C.act_add, sub_self]; exact (C.repr ⊤ Y.den).zero_mem }
      (fun p hp => view_eq_zero.mpr (hd ⊤ ((C.repr_image X.den f _).mpr ⟨p.1, hp, rfl⟩)))
    refine HSub.isGraph_of_iff phi fun x y => ?_
    induction x using el_ind with | hview p hp =>
    induction y using el_ind with | hview q hq =>
      have hact : ∀ (a : C.Pin ⊤ X.wire),
          C.act (Knobs.Arr.pair (Knobs.id X.wire) f) a = C.pairPin a (C.act f a) := fun a => by
        have hc := kx.coherent
        rw [← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair, C.act_id]
      change HSub.contains _ ((X.prod Y).view (C.pairPin p q) _) ↔ _
      rw [HSub.view_mem]
      change C.pairPin p q ∈ C.repr ⊤ (C.imageZone X.num (Knobs.Arr.pair (Knobs.id X.wire) f) ⊔
        C.prodZone X.den Y.den) ↔
        Y.view (C.act f p) (hn ⊤ ((C.repr_image X.num f _).mpr ⟨p, hp, rfl⟩)) = Y.view q hq
      change C.pairPin p q ∈ C.repr ⊤ (C.zoneSup _ _) ↔ _
      rw [C.repr_zoneSup, view_eq]
      constructor
      · rintro ⟨u, hu, v, hv, huv⟩
        rw [C.repr_image] at hu
        obtain ⟨a, ha, rfl⟩ := hu
        rw [hact] at huv
        rw [C.repr_prod] at hv
        have hp_eq : a + C.act (Knobs.fst X.wire Y.wire) v = p := by
          have := congrArg (C.act (Knobs.fst X.wire Y.wire)) huv
          simpa only [C.act_add, C.fst_pairPin] using this
        have hq_eq : C.act f a + C.act (Knobs.snd X.wire Y.wire) v = q := by
          have := congrArg (C.act (Knobs.snd X.wire Y.wire)) huv
          simpa only [C.act_add, C.snd_pairPin] using this
        have hfa : C.act f (p - a) ∈ C.repr ⊤ Y.den := by
          have he : p - a = C.act (Knobs.fst X.wire Y.wire) v := eq_sub_of_add_eq' hp_eq |>.symm
          rw [he]; exact hd ⊤ ((C.repr_image X.den f _).mpr ⟨_, hv.1, rfl⟩)
        have hdiff : C.act f p - q = C.act f (p - a) - C.act (Knobs.snd X.wire Y.wire) v := by
          rw [C.act_sub, ← hq_eq]; abel
        rw [hdiff]
        exact (C.repr ⊤ Y.den).sub_mem hfa hv.2
      · intro hdiff
        refine ⟨C.pairPin p (C.act f p), (C.repr_image _ _ _).mpr ⟨p, hp, hact p⟩,
          C.pairPin 0 (q - C.act f p), (C.repr_prod _ _ _).mpr
            ⟨by rw [C.fst_pairPin]; exact (C.repr ⊤ X.den).zero_mem,
             by rw [C.snd_pairPin]; have := (C.repr ⊤ Y.den).neg_mem hdiff; simpa only [neg_sub] using this⟩, ?_⟩
        rw [← C.pairPin_eq (C.pairPin p (C.act f p) + C.pairPin 0 (q - C.act f p)),
          C.act_add, C.act_add, C.fst_pairPin, C.fst_pairPin, C.snd_pairPin, C.snd_pairPin]
        rw [add_zero, add_sub_cancel]

theorem ofWire_view (f : kx.Arr X.wire Y.wire)
    (hn : C.imageZone X.num f ≤ Y.num) (hd : C.imageZone X.den f ≤ Y.den)
    {s : Obs G} (p : C.Pin s X.wire) (hp : p ∈ C.repr s X.num) :
    ofWire f hn hd (X.view p hp) =
      Y.view (C.act f p) (hn s ((C.repr_image X.num f _).mpr ⟨p, hp, rfl⟩)) := by
  have hc := kx.coherent
  apply pair_mem_graph.mp
  change (ofWire f hn hd).graph.contains ((X.prod Y).view (C.pairPin p (C.act f p)) _)
  rw [HSub.view_mem]
  change C.pairPin p (C.act f p) ∈ C.repr s (C.zoneSup _ _)
  rw [C.repr_zoneSup]
  refine ⟨C.pairPin p (C.act f p), (C.repr_image _ _ _).mpr ⟨p, hp, ?_⟩,
    0, (C.repr s (C.prodZone X.den Y.den)).zero_mem, add_zero _⟩
  rw [← C.pairPin_eq (C.act _ _), ← C.act_comp, ← C.act_comp, hc.fst_pair, hc.snd_pair, C.act_id]

def id (X : HObj C) : HHom X X :=
  ofWire (Knobs.id X.wire)
    (fun s p hp => by rw [C.repr_image] at hp; obtain ⟨q, hq, rfl⟩ := hp; simpa only [C.act_id] using hq)
    (fun s p hp => by rw [C.repr_image] at hp; obtain ⟨q, hq, rfl⟩ := hp; simpa only [C.act_id] using hq)

def fst (X Y : HObj C) : HHom (X.prod Y) X :=
  ofWire (Knobs.fst X.wire Y.wire)
    (fun s p hp => by rw [C.repr_image] at hp; obtain ⟨z, hz, rfl⟩ := hp; exact ((C.repr_prod _ _ z).mp hz).1)
    (fun s p hp => by rw [C.repr_image] at hp; obtain ⟨z, hz, rfl⟩ := hp; exact ((C.repr_prod _ _ z).mp hz).1)

def snd (X Y : HObj C) : HHom (X.prod Y) Y :=
  ofWire (Knobs.snd X.wire Y.wire)
    (fun s p hp => by rw [C.repr_image] at hp; obtain ⟨z, hz, rfl⟩ := hp; exact ((C.repr_prod _ _ z).mp hz).2)
    (fun s p hp => by rw [C.repr_image] at hp; obtain ⟨z, hz, rfl⟩ := hp; exact ((C.repr_prod _ _ z).mp hz).2)

def inl (X Y : HObj C) : HHom X (X.prod Y) :=
  ofWire (Knobs.inl X.wire Y.wire)
    (fun s z hz => by
      have hc := kx.coherent
      rw [C.repr_image] at hz; obtain ⟨p, hp, rfl⟩ := hz
      rw [C.repr_prod, ← C.act_comp, ← C.act_comp, hc.fst_inl, hc.snd_inl, C.act_id, C.act_zero_map]
      exact ⟨hp, (C.repr s Y.num).zero_mem⟩)
    (fun s z hz => by
      have hc := kx.coherent
      rw [C.repr_image] at hz; obtain ⟨p, hp, rfl⟩ := hz
      rw [C.repr_prod, ← C.act_comp, ← C.act_comp, hc.fst_inl, hc.snd_inl, C.act_id, C.act_zero_map]
      exact ⟨hp, (C.repr s Y.den).zero_mem⟩)

def inr (X Y : HObj C) : HHom Y (X.prod Y) :=
  ofWire (Knobs.inr X.wire Y.wire)
    (fun s z hz => by
      have hc := kx.coherent
      rw [C.repr_image] at hz; obtain ⟨q, hq, rfl⟩ := hz
      rw [C.repr_prod, ← C.act_comp, ← C.act_comp, hc.fst_inr, hc.snd_inr, C.act_id, C.act_zero_map]
      exact ⟨(C.repr s X.num).zero_mem, hq⟩)
    (fun s z hz => by
      have hc := kx.coherent
      rw [C.repr_image] at hz; obtain ⟨q, hq, rfl⟩ := hz
      rw [C.repr_prod, ← C.act_comp, ← C.act_comp, hc.fst_inr, hc.snd_inr, C.act_id, C.act_zero_map]
      exact ⟨(C.repr s X.den).zero_mem, hq⟩)

def zeroHom (X Y : HObj C) : HHom X Y :=
  ofWire (0 : kx.Arr X.wire Y.wire)
    (fun s y hy => by rw [C.repr_image] at hy; obtain ⟨_, _, rfl⟩ := hy; rw [C.act_zero_map]; exact (C.repr s Y.num).zero_mem)
    (fun s y hy => by rw [C.repr_image] at hy; obtain ⟨_, _, rfl⟩ := hy; rw [C.act_zero_map]; exact (C.repr s Y.den).zero_mem)

def negWire (X : HObj C) : HHom X X :=
  ofWire (-Knobs.id X.wire)
    (fun s p hp => by rw [C.repr_image] at hp; obtain ⟨q, hq, rfl⟩ := hp; rw [C.act_neg_map, C.act_id]; exact (C.repr s X.num).neg_mem hq)
    (fun s p hp => by rw [C.repr_image] at hp; obtain ⟨q, hq, rfl⟩ := hp; rw [C.act_neg_map, C.act_id]; exact (C.repr s X.den).neg_mem hq)

def plusHom (X : HObj C) : HHom (X.prod X) X :=
  ofWire (Knobs.add X.wire)
    (fun s p hp => by
      rw [C.repr_image] at hp; obtain ⟨z, hz, rfl⟩ := hp
      rw [Knobs.add, C.act_add_map]
      exact (C.repr s X.num).add_mem ((C.repr_prod _ _ z).mp hz).1 ((C.repr_prod _ _ z).mp hz).2)
    (fun s p hp => by
      rw [C.repr_image] at hp; obtain ⟨z, hz, rfl⟩ := hp
      rw [Knobs.add, C.act_add_map]
      exact (C.repr s X.den).add_mem ((C.repr_prod _ _ z).mp hz).1 ((C.repr_prod _ _ z).mp hz).2)

theorem id_apply (x : X.El s) : id X x = x := by
  induction x using el_ind with | hview p hp =>
  rw [id, ofWire_view]; simp only [C.act_id]

theorem fst_apply (z : (X.prod Y).El s) : fst X Y z = elFst z := by
  induction z using el_ind with | hview p hp =>
  rw [fst, ofWire_view]; rfl

theorem snd_apply (z : (X.prod Y).El s) : snd X Y z = elSnd z := by
  induction z using el_ind with | hview p hp =>
  rw [snd, ofWire_view]; rfl

theorem inl_apply (x : X.El s) : inl X Y x = elPair x 0 := by
  induction x using el_ind with | hview p hp =>
  rw [inl, ofWire_view]
  apply el_ext
  · rw [elFst_pair]; change X.view (C.act (Knobs.fst _ _) (C.act (Knobs.inl _ _) p)) _ = X.view p hp
    simp only [← C.act_comp, kx.coherent.fst_inl, C.act_id]
  · rw [elSnd_pair]; change Y.view (C.act (Knobs.snd _ _) (C.act (Knobs.inl _ _) p)) _ = 0
    simp only [← C.act_comp, kx.coherent.snd_inl, C.act_zero_map, view_zero]

theorem inr_apply (y : Y.El s) : inr X Y y = elPair 0 y := by
  induction y using el_ind with | hview q hq =>
  rw [inr, ofWire_view]
  apply el_ext
  · rw [elFst_pair]; change X.view (C.act (Knobs.fst _ _) (C.act (Knobs.inr _ _) q)) _ = 0
    simp only [← C.act_comp, kx.coherent.fst_inr, C.act_zero_map, view_zero]
  · rw [elSnd_pair]; change Y.view (C.act (Knobs.snd _ _) (C.act (Knobs.inr _ _) q)) _ = Y.view q hq
    simp only [← C.act_comp, kx.coherent.snd_inr, C.act_id]

theorem zeroHom_apply (x : X.El s) : zeroHom X Y x = 0 := by
  induction x using el_ind with | hview p hp =>
  rw [zeroHom, ofWire_view]; simp only [C.act_zero_map, view_zero]

theorem negWire_apply (x : X.El s) : negWire X x = -x := by
  induction x using el_ind with | hview p hp =>
  rw [negWire, ofWire_view, neg_view]; simp only [C.act_neg_map, C.act_id]

theorem plusHom_apply (z : (X.prod X).El s) : plusHom X z = elFst z + elSnd z := by
  induction z using el_ind with | hview p hp =>
  rw [plusHom, ofWire_view]
  change X.view (C.act (Knobs.add X.wire) p) _ = X.view _ _ + X.view _ _
  rw [add_view]; simp only [Knobs.add, C.act_add_map]

instance : Zero (HHom X Y) := ⟨zeroHom X Y⟩
instance : Add (HHom X Y) := ⟨fun f g => (plusHom Y).comp (f.pair g)⟩
instance : Neg (HHom X Y) := ⟨fun f => f.comp (negWire X)⟩

theorem zero_apply (x : X.El s) : (0 : HHom X Y) x = 0 := zeroHom_apply x
theorem add_apply (f g : HHom X Y) (x : X.El s) : (f + g) x = f x + g x := by
  change (plusHom Y).comp (f.pair g) x = _
  rw [comp_apply, plusHom_apply, pair_apply, elFst_pair, elSnd_pair]
theorem neg_apply (f : HHom X Y) (x : X.El s) : (-f) x = -f x := by
  change f.comp (negWire X) x = _
  rw [comp_apply, negWire_apply, apply_neg]

instance : Sub (HHom X Y) := ⟨fun f g => f + (-g)⟩

instance : AddCommGroup (HHom X Y) :=
  { toAdd := inferInstance, toZero := inferInstance, toNeg := inferInstance, toSub := inferInstance,
    nsmul := nsmulRec, zsmul := zsmulRec, sub_eq_add_neg := fun _ _ => rfl,
    zero_add := fun _ => ext fun _ => by simp only [add_apply, zero_apply, zero_add], add_zero := fun _ => ext fun _ => by simp only [add_apply, zero_apply, add_zero],
    neg_add_cancel := fun _ => ext fun _ => by simp only [add_apply, neg_apply, zero_apply, neg_add_cancel], add_assoc := fun _ _ _ => ext fun _ => by simp only [add_apply, add_assoc], add_comm := fun _ _ => ext fun _ => by simp only [add_apply, add_comm] }

theorem sub_apply (f g : HHom X Y) (x : X.El s) : (f - g) x = f x - g x := by
  change (f + (-g)) x = f x - g x
  rw [add_apply, neg_apply, sub_eq_add_neg]

def copair (f : HHom X Z) (g : HHom Y Z) : HHom (X.prod Y) Z :=
  f.comp (fst X Y) + g.comp (snd X Y)

def hprod (f : HHom X Y) (g : HHom Z W) : HHom (X.prod Z) (Y.prod W) :=
  (f.comp (fst X Z)).pair (g.comp (snd X Z))

theorem id_comp (f : HHom X Y) : (id Y).comp f = f := ext fun x => by rw [comp_apply, id_apply]
theorem comp_id (f : HHom X Y) : f.comp (id X) = f := ext fun x => by rw [comp_apply, id_apply]
theorem comp_assoc (h : HHom Z W) (g : HHom Y Z) (f : HHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ => by simp only [comp_apply]

/-! ## 3. Image, Preimage, Kernel, Range, Rank (`HX/Image.lean`) -/

def image (f : HHom X Y) (U : X.HSub) : Y.HSub := f.graph.relImage U
def preimage (f : HHom X Y) (V : Y.HSub) : X.HSub := f.graph.relInv.relImage V
def range (f : HHom X Y) : Y.HSub := f.image ⊤
def ker (f : HHom X Y) : X.HSub := f.preimage ⊥
def rank (f : HHom X Y) : G.R := f.range.dim

theorem mem_image (f : HHom X Y) {U : X.HSub} {y : Y.El s} :
    (f.image U).contains y ↔ ∃ x : X.El s, U.contains x ∧ f x = y := by
  rw [image, HSub.mem_relImage]
  exact exists_congr fun x => and_congr_right fun _ => pair_mem_graph

theorem mem_preimage (f : HHom X Y) {V : Y.HSub} {x : X.El s} :
    (f.preimage V).contains x ↔ V.contains (f x) := by
  rw [preimage, HSub.mem_relImage]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [HSub.mem_relInv, pair_mem_graph] at hxy
    rwa [hxy]
  · intro hx; exact ⟨f x, hx, HSub.mem_relInv.mpr (pair_mem_graph.mpr rfl)⟩

theorem mem_range (f : HHom X Y) {y : Y.El s} :
    f.range.contains y ↔ ∃ x : X.El s, f x = y := by
  simp only [range, mem_image, HSub.mem_top, true_and]

theorem mem_ker (f : HHom X Y) {x : X.El s} :
    f.ker.contains x ↔ f x = 0 := by
  simp only [ker, mem_preimage, HSub.mem_bot]

theorem dim_inf_ker_add_image (f : HHom X Y) (U : X.HSub) :
    (U ⊓ f.ker).dim + (f.image U).dim = U.dim := by
  let S := C.zoneInf f.graph.zone (C.prodZone U.zone Y.num)
  have hS_dim : C.zoneDim S = U.dim + C.zoneDim X.den + C.zoneDim Y.den := by
    have h1 := C.zone_dim_ker_add_image S (Knobs.fst X.wire Y.wire)
    have him : C.imageZone S (Knobs.fst X.wire Y.wire) = U.zone := C.zone_ext fun p => by
      rw [C.repr_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ((C.repr_prod U.zone Y.num z).mp ((C.repr_zoneInf _ _ ⊤ z).mp hz).2).1
      · intro hp
        let x := X.view p (U.hi ⊤ hp)
        obtain ⟨q, hq, hfx⟩ : ∃ q hq, Y.view q hq = f x :=
          el_ind (motive := fun y => ∃ q hq, Y.view q hq = y) (f x) fun q hq => ⟨q, hq, rfl⟩
        refine ⟨C.pairPin p q, (C.repr_zoneInf _ _ ⊤ _).mpr
          ⟨HSub.view_mem.mp (pair_mem_graph.mpr hfx.symm),
           (C.repr_prod U.zone Y.num _).mpr ⟨by rw [C.fst_pairPin]; exact hp,
             by rw [C.snd_pairPin]; exact hq⟩⟩, C.fst_pairPin p q⟩
    have hker : C.zoneDim (C.cutZone S (Knobs.fst X.wire Y.wire)) = C.zoneDim Y.den := by
      apply C.zone_dim_eq_of_image Y.den (Knobs.snd X.wire Y.wire)
      · apply C.zone_ext; intro q; rw [C.repr_image]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [C.repr_cut, C.repr_zoneInf, C.repr_prod] at hz
          have h0 : C.act (Knobs.fst X.wire Y.wire) z = 0 := hz.2
          have hpe : C.pairPin (0 : C.Pin ⊤ X.wire) (C.act (Knobs.snd X.wire Y.wire) z) = z := by
            have := C.pairPin_eq z; rwa [h0] at this
          have hy : f 0 = Y.view (C.act (Knobs.snd X.wire Y.wire) z) hz.1.2.2 := by
            apply pair_mem_graph.mp
            change f.graph.contains ((X.prod Y).view (C.pairPin 0 _) _)
            rw [HSub.view_mem, hpe]; exact hz.1.1
          rw [f.apply_zero] at hy
          exact view_eq_zero.mp hy.symm
        · intro hq
          refine ⟨C.pairPin 0 q, ?_, C.snd_pairPin 0 q⟩
          rw [C.repr_cut, C.repr_zoneInf, C.repr_prod, C.fst_pairPin, C.snd_pairPin]
          exact ⟨⟨f.graph.lo ⊤ ((C.repr_prod X.den Y.den _).mpr
            ⟨by rw [C.fst_pairPin]; exact (C.repr ⊤ X.den).zero_mem,
             by rw [C.snd_pairPin]; exact hq⟩), (C.repr ⊤ U.zone).zero_mem, Y.le ⊤ hq⟩, rfl⟩
      · intro z hz hs
        have hf := ((C.repr_cut _ _ z).mp hz).2
        rw [← C.pairPin_eq z, hf, hs]
        change C.act (Knobs.inl _ _) 0 + C.act (Knobs.inr _ _) 0 = 0
        rw [C.act_zero, C.act_zero, add_zero]
    rw [him, hker] at h1
    unfold HSub.dim; linarith
  have h2 := C.zone_dim_whereIn S (Knobs.snd X.wire Y.wire) Y.den
  have hpre : C.zoneDim (C.zoneWhereIn S (Knobs.snd X.wire Y.wire) Y.den) =
      C.zoneDim (U ⊓ f.ker).zone + C.zoneDim Y.den := by
    let T := C.zoneWhereIn S (Knobs.snd X.wire Y.wire) Y.den
    have h2' := C.zone_dim_ker_add_image T (Knobs.fst X.wire Y.wire)
    have him2' : C.imageZone T (Knobs.fst X.wire Y.wire) = (U ⊓ f.ker).zone := C.zone_ext fun p => by
      rw [C.repr_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [C.repr_zoneWhereIn, C.repr_zoneInf, C.repr_prod] at hz
        have hp : C.act (Knobs.fst X.wire Y.wire) z ∈ C.repr ⊤ U.zone := hz.1.2.1
        have hfx : f (X.view (C.act (Knobs.fst X.wire Y.wire) z) (U.hi ⊤ hp)) = 0 := by
          have : f (X.view (C.act (Knobs.fst X.wire Y.wire) z) (U.hi ⊤ hp)) =
              Y.view (C.act (Knobs.snd X.wire Y.wire) z) hz.1.2.2 := by
            apply pair_mem_graph.mp
            change f.graph.contains ((X.prod Y).view (C.pairPin _ _) _)
            rw [HSub.view_mem, C.pairPin_eq]; exact hz.1.1
          rw [this, view_eq_zero]; exact hz.2
        exact HSub.view_mem.mp (HSub.mem_inf.mpr ⟨HSub.view_mem.mpr hp, (mem_ker f).mpr hfx⟩)
      · intro hp
        have ⟨hpU, hpk⟩ := HSub.mem_inf.mp (HSub.view_mem.mpr hp : (U ⊓ f.ker).contains (X.view p ((U ⊓ f.ker).hi ⊤ hp)))
        refine ⟨C.pairPin p 0, ?_, C.fst_pairPin p 0⟩
        rw [C.repr_zoneWhereIn, C.repr_zoneInf, C.repr_prod, C.fst_pairPin, C.snd_pairPin]
        exact ⟨⟨HSub.view_mem.mp (pair_mem_graph.mpr ((mem_ker f).mp hpk)),
          HSub.view_mem.mp hpU, (C.repr ⊤ Y.num).zero_mem⟩, (C.repr ⊤ Y.den).zero_mem⟩
    have hker2' : C.zoneDim (C.cutZone T (Knobs.fst X.wire Y.wire)) = C.zoneDim Y.den := by
      apply C.zone_dim_eq_of_image Y.den (Knobs.snd X.wire Y.wire)
      · apply C.zone_ext; intro q; rw [C.repr_image]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [C.repr_cut, C.repr_zoneWhereIn] at hz
          exact hz.1.2
        · intro hq
          refine ⟨C.pairPin 0 q, ?_, C.snd_pairPin 0 q⟩
          rw [C.repr_cut, C.repr_zoneWhereIn, C.repr_zoneInf, C.repr_prod, C.fst_pairPin, C.snd_pairPin]
          exact ⟨⟨⟨f.graph.lo ⊤ ((C.repr_prod X.den Y.den _).mpr
            ⟨by rw [C.fst_pairPin]; exact (C.repr ⊤ X.den).zero_mem,
             by rw [C.snd_pairPin]; exact hq⟩),
            (C.repr ⊤ U.zone).zero_mem, Y.le ⊤ hq⟩, hq⟩, rfl⟩
      · intro z hz hs
        rw [C.repr_cut] at hz
        rw [← C.pairPin_eq z, hz.2, hs]
        change C.act (Knobs.inl _ _) 0 + C.act (Knobs.inr _ _) 0 = 0
        rw [C.act_zero, C.act_zero, add_zero]
    rw [him2', hker2'] at h2'; exact h2'.symm.trans (add_comm _ _)
  have hYle : Y.den ≤ C.imageZone S (Knobs.snd X.wire Y.wire) := fun s q hq => by
    change q ∈ C.repr s (C.imageZone S (Knobs.snd X.wire Y.wire))
    rw [C.repr_image]
    refine ⟨C.pairPin 0 q, (C.repr_zoneInf _ _ s _).mpr
      ⟨f.graph.lo s ((C.repr_prod X.den Y.den _).mpr
        ⟨by rw [C.fst_pairPin]; exact (C.repr s X.den).zero_mem,
         by rw [C.snd_pairPin]; exact hq⟩),
       (C.repr_prod U.zone Y.num _).mpr
        ⟨by rw [C.fst_pairPin]; exact (C.repr s U.zone).zero_mem,
         by rw [C.snd_pairPin]; exact Y.le s hq⟩⟩, C.snd_pairPin 0 q⟩
  have hinf : C.imageZone S (Knobs.snd X.wire Y.wire) ⊓ Y.den = Y.den := inf_eq_right.mpr hYle
  have hlk : C.zoneLeak (C.imageZone S (Knobs.snd X.wire Y.wire)) Y.den = (f.image U).dim := by
    change C.zoneDim (C.imageZone S (Knobs.snd X.wire Y.wire)) -
      C.zoneDim (C.imageZone S (Knobs.snd X.wire Y.wire) ⊓ Y.den) =
      C.zoneDim (C.imageZone S (Knobs.snd X.wire Y.wire)) - C.zoneDim Y.den
    rw [hinf]
  rw [hpre, hlk] at h2
  change (C.zoneDim (U ⊓ f.ker).zone - C.zoneDim X.den) + (f.image U).dim =
    C.zoneDim U.zone - C.zoneDim X.den
  have hS_dim' : C.zoneDim S = C.zoneDim U.zone - C.zoneDim X.den + C.zoneDim X.den + C.zoneDim Y.den := hS_dim
  linarith

theorem dim_ker_add_range (f : HHom X Y) : f.ker.dim + f.rank = X.dim := by
  have h := f.dim_inf_ker_add_image ⊤
  rw [top_inf_eq] at h
  exact h

theorem range_bot_iff {f : HHom X Y} : f.range = ⊥ ↔ f = 0 := by
  constructor
  · intro h; apply ext; intro x
    have hx := f.mem_range.mpr ⟨x, rfl⟩
    rw [h, HSub.mem_bot] at hx; rw [hx, zero_apply]
  · rintro rfl; apply HSub.ext; intro y
    simp only [mem_range, zero_apply, HSub.mem_bot, exists_const, eq_comm]

theorem rank_eq_zero {f : HHom X Y} : f.rank = 0 ↔ f = 0 := by
  rw [rank, HSub.dim_eq_zero, range_bot_iff]

theorem rank_zero : (0 : HHom X Y).rank = 0 := rank_eq_zero.mpr rfl
theorem rank_nonneg (f : HHom X Y) : 0 ≤ f.rank := HSub.dim_nonneg _

/-! ## 4. Injective, Surjective, Bijective, Factor, Iso (`Factor`, `Iso`) -/

def Injective (f : HHom X Y) : Prop :=
  ∀ ⦃s : Obs G⦄ ⦃x x' : X.El s⦄, f x = f x' → x = x'

def Surjective (f : HHom X Y) : Prop :=
  ∀ ⦃s : Obs G⦄ (y : Y.El s), ∃ x : X.El s, f x = y

def Bijective (f : HHom X Y) : Prop := f.Injective ∧ f.Surjective

theorem ker_eq_bot_iff {f : HHom X Y} : f.ker = ⊥ ↔ f.Injective := by
  constructor
  · intro h s x x' e
    apply sub_eq_zero.mp
    apply HSub.mem_bot.mp
    rw [← h, mem_ker, apply_sub, e, sub_self]
  · intro h; apply le_antisymm _ bot_le
    intro s x hx; rw [HSub.mem_bot]
    exact h (by rw [(mem_ker f).mp hx, apply_zero])

theorem range_eq_top_iff {f : HHom X Y} : f.range = ⊤ ↔ f.Surjective := by
  rw [eq_top_iff]
  exact ⟨fun h _ y => (mem_range f).mp (h HSub.mem_top),
    fun h _ y _ => (mem_range f).mpr (h y)⟩

theorem injective_iff {f : HHom X Y} :
    f.Injective ↔ ∀ x : X.El ⊤, f x = 0 → x = 0 := by
  rw [← ker_eq_bot_iff, ← le_bot_iff, HSub.le_iff]
  simp only [mem_ker, HSub.mem_bot]

theorem surjective_iff {f : HHom X Y} :
    f.Surjective ↔ ∀ y : Y.El ⊤, ∃ x : X.El ⊤, f x = y := by
  rw [← range_eq_top_iff, eq_top_iff, HSub.le_iff]
  simp only [HSub.mem_top, mem_range, true_implies]

theorem Injective.ker {f : HHom X Y} (h : f.Injective) : f.ker = ⊥ := ker_eq_bot_iff.mpr h
theorem Surjective.range {f : HHom X Y} (h : f.Surjective) : f.range = ⊤ := range_eq_top_iff.mpr h

theorem Injective.dim_image {f : HHom X Y} (h : f.Injective) (U : X.HSub) :
    (f.image U).dim = U.dim := by
  have h1 := f.dim_inf_ker_add_image U
  rw [h.ker, inf_bot_eq, HSub.dim_bot, zero_add] at h1
  exact h1

theorem Bijective.dim_eq {f : HHom X Y} (h : f.Bijective) : X.dim = Y.dim := by
  have h1 := h.1.dim_image ⊤
  change f.range.dim = X.dim at h1
  rw [h.2.range] at h1
  exact h1.symm

def bijective_of_inverse {f : HHom X Y} (g : HHom Y X)
    (l : ∀ x : X.El ⊤, g (f x) = x)
    (r : ∀ y : Y.El ⊤, f (g y) = y) : f.Bijective :=
  ⟨injective_iff.mpr fun x hx => by rw [← l x, hx, g.apply_zero],
   surjective_iff.mpr fun y => ⟨g y, r y⟩⟩

def inv (f : HHom X Y) (h : f.Bijective) : HHom Y X where
  graph := f.graph.relInv
  isGraph := by
    have ht : ∀ y : Y.El ⊤, ∃ x : X.El ⊤, f.graph.relInv.contains (elPair y x) := fun y =>
      let ⟨x, hx⟩ := h.2 y; ⟨x, HSub.mem_relInv.mpr (pair_mem_graph.mpr hx)⟩
    have hs : ∀ ⦃y : Y.El ⊤⦄ ⦃x1 x2 : X.El ⊤⦄,
        f.graph.relInv.contains (elPair y x1) → f.graph.relInv.contains (elPair y x2) → x1 = x2 :=
      fun _ _ _ h1 h2 => h.1 (by
        rw [pair_mem_graph.mp (HSub.mem_relInv.mp h1), pair_mem_graph.mp (HSub.mem_relInv.mp h2)])
    exact ⟨ht, hs⟩

theorem apply_inv {f : HHom X Y} (h : f.Bijective) (y : Y.El s) : f (f.inv h y) = y :=
  pair_mem_graph.mp (HSub.mem_relInv.mp (pair_mem_graph.mpr (rfl : f.inv h y = _)))

theorem inv_apply {f : HHom X Y} (h : f.Bijective) (x : X.El s) : f.inv h (f x) = x :=
  h.1 (apply_inv h (f x))

instance : Ring (HHom X X) :=
  { (inferInstance : AddCommGroup (HHom X X)) with
    one := id X
    mul := comp
    one_mul := id_comp
    mul_one := comp_id
    mul_assoc := comp_assoc
    zero_mul := fun f => ext fun x => by
      change ((0 : HHom X X).comp f) x = (0 : HHom X X) x
      rw [comp_apply, zero_apply, zero_apply]
    mul_zero := fun f => ext fun x => by
      change (f.comp (0 : HHom X X)) x = (0 : HHom X X) x
      rw [comp_apply, zero_apply, apply_zero]
    left_distrib := fun f g h => ext fun x => by
      change (f.comp (g + h)) x = (f.comp g + f.comp h) x
      rw [comp_apply, add_apply, apply_add, add_apply, comp_apply, comp_apply]
    right_distrib := fun f g h => ext fun x => by
      change ((f + g).comp h) x = (f.comp h + g.comp h) x
      rw [comp_apply, add_apply, add_apply, comp_apply, comp_apply] }

end HHom

structure HIso (X Y : HObj C) extends hom : HHom X Y where
  bijective : hom.Bijective

namespace HIso

def refl (X : HObj C) : HIso X X :=
  ⟨HHom.id X, HHom.bijective_of_inverse (HHom.id X)
    (fun x => by rw [HHom.id_apply, HHom.id_apply])
    (fun y => by rw [HHom.id_apply, HHom.id_apply])⟩

def symm (u : HIso X Y) : HIso Y X :=
  ⟨u.hom.inv u.bijective, HHom.bijective_of_inverse u.hom
    (fun y => HHom.apply_inv u.bijective y) (fun x => HHom.inv_apply u.bijective x)⟩

def trans (u : HIso X Y) (v : HIso Y Z) : HIso X Z :=
  ⟨v.hom.comp u.hom,
   ⟨fun _ _ _ h => u.bijective.1 (v.bijective.1 (by simpa only [HHom.comp_apply] using h)),
    fun _ z => let ⟨y, hy⟩ := v.bijective.2 z; let ⟨x, hx⟩ := u.bijective.2 y;
      ⟨x, by rw [HHom.comp_apply, hx, hy]⟩⟩⟩

theorem hom_injective : Function.Injective (@hom G kx C X Y) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

theorem ext {u v : HIso X Y} (h : ∀ x : X.El ⊤, u.hom x = v.hom x) : u = v :=
  hom_injective (HHom.ext h)

theorem dim_eq (u : HIso X Y) : X.dim = Y.dim := u.bijective.dim_eq

end HIso

end HObj
end Conjectures.Bsd.OraclePlateProof.HX

end B03cHxHomIso
-- ===== end Conjectures.Bsd.OraclePlateProof.B03cHxHomIso =====
