import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP04EngineBase2
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OraclePlateCore.OP03EngineBase1

/-!
# Conjectures.Bsd.ShaAvArenaV2ArenaTheory.OraclePlateCore.OP05EngineBase3

Coarsened (verbatim concatenation, topological order) of:
- `Conjectures.Bsd.OraclePlateProof.B03dHxPiAndSum`
- `Conjectures.Bsd.OraclePlateProof.B04aHFinsetAndInt`
- `Conjectures.Bsd.OraclePlateProof.B04bHFinsetOps`
- `Conjectures.Bsd.OraclePlateProof.B04cIntegerSumAndHPerm`

Each original body is kept intact inside `noncomputable section <OrigStem> ... end <OrigStem>`;
per-file attribution docstrings are preserved below.
-/

-- ===== begin Conjectures.Bsd.OraclePlateProof.B03dHxPiAndSum =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Verbatim standalone `RankCircuits.HX.{Pi,Sum,SumHom,Matrix,Tel}`
for `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/HX/{Pi,PiMap,Codiag,Sum,SumHom}.lean
- OAI/NumberTheory/EllipticRank/HX/{Matrix,Tel}.lean
-/

noncomputable section B03dHxPiAndSum

namespace Conjectures.Bsd.OraclePlateProof.HX

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.OraclePlateProof.Bridge
open scoped Classical

variable {G : Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

/-- Extra `Signature.lean` coherence laws for hyperproduct wires
(separated here so `B03`/`B03b`/`B03c` need no recompilation). -/
class CoherentExt (K : Knobs) : Prop where
  subtotal_plus {I : NSA.Obj.{0}} [K.Ar I] (A : K.Wire) {p : IPred I} {i : I}
    (hi : ¬ Truth (ieval p i)) :
    Knobs.subtotal A (IPred.plus i p) = Knobs.eval (fun _ => A) i + Knobs.subtotal A p
  eval_tuple {I : NSA.Obj.{0}} [K.Ar I] {A : K.Wire} {W : I → K.Wire}
    {f : ∀ i, K.Arr A (W i)} {i : I} :
    Knobs.Arr.comp (Knobs.eval W i) (Knobs.tuple f) = f i
  eval_single_self {I : NSA.Obj.{0}} [K.Ar I] {W : I → K.Wire} {i : I} :
    Knobs.Arr.comp (Knobs.eval W i) (Knobs.single W i) = Knobs.id (W i)
  eval_single_of_ne {I : NSA.Obj.{0}} [K.Ar I] {W : I → K.Wire} {i j : I} (h : j ≠ i) :
    Knobs.Arr.comp (Knobs.eval W j) (Knobs.single W i) = 0

namespace HObj

variable {I J K : Obj.{0}}

/-! ## 1. Hyperproducts of Objects & Elements (`HX/Pi.lean`) -/

abbrev pi (hI : G.Small I) (A : I → HObj C) : HObj C where
  wire := Knobs.pi (fun i => (A i).wire)
  num := C.piZone hI (fun i => (A i).num)
  den := C.piZone hI (fun i => (A i).den)
  le := (ObsOrder.holdsTop _ _).mp fun x hx =>
    (C.repr_pi hI hI x).mpr fun i => (A i).le ⊤ ((C.repr_pi hI hI x).mp hx i)

theorem pi_le_of_pointwise (hI : G.Small I) {W : I → kx.Wire} {U V : ∀ i, C.Zone (W i)}
    (h : ∀ i, U i ≤ V i) : C.piZone hI U ≤ C.piZone hI V :=
  (ObsOrder.holdsTop _ _).mp fun x hx =>
    (C.repr_pi hI hI x).mpr fun i => h i ⊤ ((C.repr_pi hI hI x).mp hx i)

theorem eval_mem_of_pi_top (hI : G.Small I) {W : I → kx.Wire} {U : ∀ i, C.Zone (W i)}
    {x : C.Pin ⊤ (Knobs.pi W)} (hx : x ∈ C.repr ⊤ (C.piZone hI U)) (i : I) :
    C.act (Knobs.eval W i) x ∈ C.repr ⊤ (U i) :=
  (C.repr_pi hI hI x).mp hx i

theorem eval_image_pi_le (hI : G.Small I) {W : I → kx.Wire} (U : ∀ i, C.Zone (W i)) (i : I) :
    C.imageZone (C.piZone hI U) (Knobs.eval W i) ≤ U i :=
  (ObsOrder.holdsTop _ _).mp fun _ hy => by
    obtain ⟨x, hx, rfl⟩ := (C.repr_image _ _ _).mp hy
    exact eval_mem_of_pi_top hI hx i

def evalHom (hI : G.Small I) (A : I → HObj C) (i : I) : HHom (pi hI A) (A i) :=
  HHom.ofWire (Knobs.eval (fun j => (A j).wire) i)
    (eval_image_pi_le hI (fun j => (A j).num) i)
    (eval_image_pi_le hI (fun j => (A j).den) i)

def elEval (hI : G.Small I) {A : I → HObj C} (x : (pi hI A).El s) (i : I) : (A i).El s :=
  evalHom hI A i x

theorem elEval_view (hI : G.Small I) {A : I → HObj C}
    (p : C.Pin s (pi hI A).wire) (hp : p ∈ C.repr s (pi hI A).num) (i : I) :
    elEval hI ((pi hI A).view p hp) i =
      (A i).view (C.act (Knobs.eval (fun j => (A j).wire) i) p)
        (eval_image_pi_le hI (fun j => (A j).num) i s ((C.repr_image _ _ _).mpr ⟨p, hp, rfl⟩)) :=
  HHom.ofWire_view _ _ _ p hp

theorem elEval_zero (hI : G.Small I) {A : I → HObj C} (i : I) :
    elEval hI (0 : (pi hI A).El s) i = 0 := (evalHom hI A i).apply_zero

theorem elEval_add (hI : G.Small I) {A : I → HObj C} (x y : (pi hI A).El s) (i : I) :
    elEval hI (x + y) i = elEval hI x i + elEval hI y i := (evalHom hI A i).apply_add x y

theorem elEval_neg (hI : G.Small I) {A : I → HObj C} (x : (pi hI A).El s) (i : I) :
    elEval hI (-x) i = -elEval hI x i := (evalHom hI A i).apply_neg x

theorem elEval_sub (hI : G.Small I) {A : I → HObj C} (x y : (pi hI A).El s) (i : I) :
    elEval hI (x - y) i = elEval hI x i - elEval hI y i := (evalHom hI A i).apply_sub x y

theorem elPi_ext (hI : G.Small I) (hs : s.q.Small I) {A : I → HObj C}
    {x y : (pi hI A).El s} (h : ∀ i, elEval hI x i = elEval hI y i) : x = y := by
  induction x using el_ind with | hview p hp =>
  induction y using el_ind with | hview q hq =>
  apply view_eq.mpr
  change p - q ∈ C.repr s (C.piZone hI (fun i => (A i).den))
  rw [C.repr_pi hs hI]
  intro i
  have hi := h i
  rw [elEval_view, elEval_view, view_eq] at hi
  rwa [C.act_sub]

/-- Element tuple over a product object (valid when `s.q.Small I`). -/
def elPi (hI : G.Small I) (hs : s.q.Small I) {A : I → HObj C}
    (x : ∀ i, (A i).El s) : (pi hI A).El s :=
  if h : ∃ y : (pi hI A).El s, ∀ i, elEval hI y i = x i then h.choose else 0

theorem elPi_eq (hI : G.Small I) (hs : s.q.Small I) {A : I → HObj C}
    {x : ∀ i, (A i).El s} {y : (pi hI A).El s}
    (h : ∀ i, elEval hI y i = x i) : elPi hI hs x = y := by
  have he : ∃ y : (pi hI A).El s, ∀ i, elEval hI y i = x i := ⟨y, h⟩
  rw [elPi, dite_eq_left he]
  exact elPi_ext hI hs fun i => (he.choose_spec i).trans (h i).symm

theorem elPi_eval (hI : G.Small I) (hs : s.q.Small I) {A : I → HObj C}
    (x : ∀ i, (A i).El s) (i : I) : elEval hI (elPi hI hs x) i = x i := by
  have hex : ∃ p : ∀ j, C.Pin s (A j).wire, ∀ j,
      ∃ hp : p j ∈ C.repr s (A j).num, (A j).view (p j) hp = x j := by
    refine ⟨fun j => (el_ind (motive := fun y => ∃ p hp, (A j).view p hp = y)
        (x j) fun p hp => ⟨p, hp, rfl⟩).choose, fun j => ?_⟩
    exact (el_ind (motive := fun y => ∃ p hp, (A j).view p hp = y)
      (x j) fun p hp => ⟨p, hp, rfl⟩).choose_spec
  obtain ⟨p, hp⟩ := hex
  let pt := C.tuple hs p
  have hpt : pt ∈ C.repr s (pi hI A).num :=
    (C.repr_pi hs hI pt).mpr fun j => by
      rw [C.tuple_eval hs j]; exact (hp j).choose
  have hspec : ∀ j, elEval hI ((pi hI A).view pt hpt) j = x j := fun j => by
    rw [elEval_view]
    have he := C.tuple_eval hs (A := fun j => (A j).wire) (x := p) j
    calc (A j).view (C.act (Knobs.eval _ j) pt) _
        = (A j).view (p j) (hp j).choose := by
            apply view_eq.mpr; rw [he, sub_self]; exact (C.repr s (A j).den).zero_mem
      _ = x j := (hp j).choose_spec
  rw [elPi_eq hI hs hspec]
  exact hspec i

/-- Product subspace `Sub.pi`. -/
def piSub (hI : G.Small I) {A : I → HObj C} (U : ∀ i, (A i).HSub) : (pi hI A).HSub where
  zone := C.piZone hI (fun i => (U i).zone)
  lo := pi_le_of_pointwise hI (fun i => (U i).lo)
  hi := pi_le_of_pointwise hI (fun i => (U i).hi)

theorem mem_piSub (hI : G.Small I) (hs : s.q.Small I) {A : I → HObj C}
    {U : ∀ i, (A i).HSub} {x : (pi hI A).El s} :
    (piSub hI U).contains x ↔ ∀ i, (U i).contains (elEval hI x i) := by
  induction x using el_ind with | hview p hp =>
  rw [HSub.view_mem]
  change p ∈ C.repr s (C.piZone hI (fun i => (U i).zone)) ↔ _
  rw [C.repr_pi hs hI]
  refine forall_congr' fun i => ?_
  rw [elEval_view, HSub.view_mem]

/-! ## 2. Diagonal, Single, Power & Matrix Helpers (`HX/{PiMap,Codiag,Sum,Matrix}.lean`) -/

def diagHom (hI : G.Small I) (X : HObj C) : HHom X (pi hI (fun _ : I => X)) :=
  haveI := kx.arity hI
  HHom.ofWire (Knobs.diag I X.wire)
    ((ObsOrder.holdsTop _ _).mp fun _ hy => by
      obtain ⟨p, hp, rfl⟩ := (C.repr_image _ _ _).mp hy
      exact (C.repr_pi hI hI _).mpr fun i => by
        rw [← C.act_comp, kx.coherent.eval_diag, C.act_id]; exact hp)
    ((ObsOrder.holdsTop _ _).mp fun _ hy => by
      obtain ⟨p, hp, rfl⟩ := (C.repr_image _ _ _).mp hy
      exact (C.repr_pi hI hI _).mpr fun i => by
        rw [← C.act_comp, kx.coherent.eval_diag, C.act_id]; exact hp)

theorem diagHom_eval (hI : G.Small I) (X : HObj C) (x : X.El s) (i : I) :
    elEval hI (diagHom hI X x) i = x := by
  haveI := kx.arity hI
  induction x using el_ind with | hview p hp =>
  rw [diagHom, HHom.ofWire_view, elEval_view]
  apply view_eq.mpr
  rw [← C.act_comp, kx.coherent.eval_diag, C.act_id, sub_self]
  exact (C.repr s X.den).zero_mem

def singleHom [hext : CoherentExt kx.toKnobs] (hI : G.Small I)
    (A : I → HObj C) (i : I) : HHom (A i) (pi hI A) :=
  haveI := kx.arity hI
  HHom.ofWire (Knobs.single (fun j => (A j).wire) i)
    ((ObsOrder.holdsTop _ _).mp fun _ hy => by
      obtain ⟨p, hp, rfl⟩ := (C.repr_image _ _ _).mp hy
      exact (C.repr_pi hI hI _).mpr fun j => by
        by_cases h : j = i
        · subst h
          rw [← C.act_comp, hext.eval_single_self, C.act_id]; exact hp
        · rw [← C.act_comp, hext.eval_single_of_ne h, C.act_zero_map]
          exact (C.repr ⊤ (A j).num).zero_mem)
    ((ObsOrder.holdsTop _ _).mp fun _ hy => by
      obtain ⟨p, hp, rfl⟩ := (C.repr_image _ _ _).mp hy
      exact (C.repr_pi hI hI _).mpr fun j => by
        by_cases h : j = i
        · subst h
          rw [← C.act_comp, hext.eval_single_self, C.act_id]; exact hp
        · rw [← C.act_comp, hext.eval_single_of_ne h, C.act_zero_map]
          exact (C.repr ⊤ (A j).den).zero_mem)

theorem eval_singleHom_self [hext : CoherentExt kx.toKnobs] (hI : G.Small I)
    (A : I → HObj C) (i : I) (x : (A i).El s) :
    elEval hI (singleHom hI A i x) i = x := by
  haveI := kx.arity hI
  induction x using el_ind with | hview p hp =>
  rw [singleHom, HHom.ofWire_view, elEval_view]
  apply view_eq.mpr
  rw [← C.act_comp, hext.eval_single_self, C.act_id, sub_self]
  exact (C.repr s (A i).den).zero_mem

theorem eval_singleHom_of_ne [hext : CoherentExt kx.toKnobs] (hI : G.Small I)
    (A : I → HObj C) {i j : I} (h : j ≠ i) (x : (A i).El s) :
    elEval hI (singleHom hI A i x) j = 0 := by
  haveI := kx.arity hI
  induction x using el_ind with | hview p hp =>
  rw [singleHom, HHom.ofWire_view, elEval_view]
  apply view_eq_zero.mpr
  rw [← C.act_comp, hext.eval_single_of_ne h, C.act_zero_map]
  exact (C.repr s (A j).den).zero_mem

def pow (X : HObj C) (hI : G.Small I) : HObj C :=
  pi hI (fun _ : I => X)

def powSub {X : HObj C} (U : X.HSub) (hI : G.Small I) : (X.pow hI).HSub :=
  piSub hI (fun _ : I => U)

end HObj
end Conjectures.Bsd.OraclePlateProof.HX

end B03dHxPiAndSum
-- ===== end Conjectures.Bsd.OraclePlateProof.B03dHxPiAndSum =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.B04aHFinsetAndInt =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure-germ `HFinset`, `Scale.Light`, `Scale.Tiny`, `Scale.intRing`, `Scale.Integer`,
and `Integer.sum` for standalone `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/{Scale,RSum,RSumMore,IPredTelescope,Cast}.lean
- OAI/NumberTheory/EllipticRank/HX/Integer.lean
-/

noncomputable section B04aHFinsetAndInt

namespace Conjectures.Bsd.OraclePlateProof.Bridge

universe u v

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open scoped Classical

/-! ## 1. `Scale.Tiny`, `Scale.intRing`, `Scale.Integer` -/

namespace Scale

def Tiny (G : Scale) (x : Hy ℝ) : Prop := G.Negligible x

theorem tiny_zero (G : Scale) : G.Tiny 0 := G.negligible_zero

theorem tiny_to_mod {G : Scale} {x : Hy ℝ} (h : G.Tiny x) : G.Mod x :=
  ⟨0, by
    by_contra hc
    exact h ⟨0, by simpa only [pow_zero, one_mul, abs_one] using le_of_not_ge hc⟩⟩

theorem mod_of_abs_le {G : Scale} {x y : Hy ℝ} (hx : |x| ≤ |y|) (hy : G.Mod y) : G.Mod x := by
  obtain ⟨n, hn⟩ := hy
  exact ⟨n, hx.trans hn⟩

private theorem eq_germ_of_g {α : Type} {j : Stage} {av : Sample → α} {a : Hy α}
    (h : GermKit.g j av = germEquiv α a) : a = germ j av :=
  (germEquiv α).injective (h.symm.trans ((germEquiv α).apply_symm_apply _).symm)

private theorem hnatToReal_germ (j : Stage) (mv : Sample → ℕ) :
    hnatToReal (germ j mv) = germ j (fun k => (mv k : ℝ)) :=
  hyMap_germ (fun k : ℕ => (k : ℝ)) j mv

private theorem hintToReal_germ (j : Stage) (av : Sample → ℤ) :
    hintToReal (germ j av) = germ j (fun k => (av k : ℝ)) :=
  hyMap_germ (fun k : ℤ => (k : ℝ)) j av

private theorem hy_int_add_germ (j : Stage) (av bv : Sample → ℤ) :
    germ j av + germ j bv = germ j (fun k => av k + bv k) :=
  hyMap₂_germ (· + ·) j av bv

private theorem hy_int_mul_germ (j : Stage) (av bv : Sample → ℤ) :
    germ j av * germ j bv = germ j (fun k => av k * bv k) :=
  hyMap₂_germ (· * ·) j av bv

private theorem hy_int_neg_germ (j : Stage) (av : Sample → ℤ) :
    -(germ j av) = germ j (fun k => -av k) :=
  hyMap_germ Neg.neg j av

private theorem hy_real_add_germ (j : Stage) (av bv : Sample → ℝ) :
    germ j av + germ j bv = germ j (fun k => av k + bv k) :=
  hyMap₂_germ (· + ·) j av bv

private theorem hy_real_mul_germ (j : Stage) (av bv : Sample → ℝ) :
    germ j av * germ j bv = germ j (fun k => av k * bv k) :=
  hyMap₂_germ (· * ·) j av bv

private theorem hy_real_neg_germ (j : Stage) (av : Sample → ℝ) :
    -(germ j av) = germ j (fun k => -av k) :=
  hyMap_germ Neg.neg j av

theorem mod_hnatToReal_cast_le {G : Scale} {m n : Hy ℕ} (h : m ≤ n)
    (hn : G.Mod (hnatToReal n)) : G.Mod (hnatToReal m) := by
  have hm0 : (0 : Hy ℝ) ≤ hnatToReal m := by
    obtain ⟨j, mv, hm⟩ := GermKit.g_surj ℕ (germEquiv ℕ m)
    rw [eq_germ_of_g hm, hnatToReal_germ]
    change hyPred₂ (· ≤ ·) (std 0) (germ j (fun k => (mv k : ℝ)))
    rw [← germ_const j (0 : ℝ)]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Nat.cast_nonneg (mv k))
  have hle : hnatToReal m ≤ hnatToReal n := by
    obtain ⟨j, mv, nv, hm, hn'⟩ := GermKit.pair_surj (germEquiv ℕ m) (germEquiv ℕ n)
    have hme := eq_germ_of_g hm
    have hne := eq_germ_of_g hn'
    have hmn : ∀ᶠ k in base j, mv k ≤ nv k := by
      have h' : hyPred₂ (· ≤ ·) m n := h
      rw [hme, hne] at h'
      exact (hyPred₂_iff (· ≤ ·)).mp h'
    rw [hme, hne, hnatToReal_germ, hnatToReal_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (hmn.mono fun k hk => Nat.cast_le.mpr hk)
  exact mod_of_abs_le (by rw [abs_of_nonneg hm0, abs_of_nonneg (hm0.trans hle)]; exact hle) hn

/-- Subring of `G`-moderate hyperintegers (`Scale.intRing`). -/
def intRing (G : Scale) : Subring (Hy ℤ) :=
  ⟨⟨⟨⟨{a | G.Mod (hintToReal a)},
      fun {a b} ha hb => by
        have he : hintToReal (a * b) = hintToReal a * hintToReal b := by
          obtain ⟨j, av, bv, ha', hb'⟩ := GermKit.pair_surj (germEquiv ℤ a) (germEquiv ℤ b)
          rw [eq_germ_of_g ha', eq_germ_of_g hb', hy_int_mul_germ,
            hintToReal_germ, hintToReal_germ, hintToReal_germ, hy_real_mul_germ]
          exact congrArg (germ j) (funext fun k => Int.cast_mul _ _)
        change G.Mod (hintToReal (a * b))
        rw [he]; exact G.mod_mul ha hb⟩,
      by
        change G.Mod (hintToReal (std 1))
        have h1 : hintToReal (std 1) = (1 : Hy ℝ) :=
          (hyMap_std (fun k : ℤ => (k : ℝ)) 1).trans (by rw [Int.cast_one]; rfl)
        rw [h1]; exact G.mod_one⟩,
      fun {a b} ha hb => by
        have he : hintToReal (a + b) = hintToReal a + hintToReal b := by
          obtain ⟨j, av, bv, ha', hb'⟩ := GermKit.pair_surj (germEquiv ℤ a) (germEquiv ℤ b)
          rw [eq_germ_of_g ha', eq_germ_of_g hb', hy_int_add_germ,
            hintToReal_germ, hintToReal_germ, hintToReal_germ, hy_real_add_germ]
          exact congrArg (germ j) (funext fun k => Int.cast_add _ _)
        change G.Mod (hintToReal (a + b))
        rw [he]; exact G.mod_add ha hb,
      by
        change G.Mod (hintToReal (std 0))
        have h0 : hintToReal (std 0) = (0 : Hy ℝ) :=
          (hyMap_std (fun k : ℤ => (k : ℝ)) 0).trans (by rw [Int.cast_zero]; rfl)
        rw [h0]; exact G.mod_zero⟩,
    fun {a} ha => by
      have he : hintToReal (-a) = -hintToReal a := by
        obtain ⟨j, av, ha'⟩ := GermKit.g_surj ℤ (germEquiv ℤ a)
        rw [eq_germ_of_g ha', hy_int_neg_germ, hintToReal_germ, hintToReal_germ, hy_real_neg_germ]
        exact congrArg (germ j) (funext fun k => Int.cast_neg _)
      change G.Mod (hintToReal (-a))
      rw [he]; exact G.mod_neg ha⟩

/-- Value-moderate internal integers at `G` (verbatim `Scale.Integer`). -/
abbrev Integer (G : Scale) := ↥G.intRing

namespace Integer

def widen {G H : Scale} (h : G ≤ H) (a : G.Integer) : H.Integer :=
  ⟨a.1, mod_mono h a.2⟩

def real {G : Scale} (a : G.Integer) : Hy ℝ := hintToReal a.1

theorem real_mod {G : Scale} (a : G.Integer) : G.Mod (real a) := a.2

theorem hintToReal_inj {a b : Hy ℤ} (h : hintToReal a = hintToReal b) : a = b := by
  obtain ⟨j, av, bv, ha, hb⟩ := GermKit.pair_surj (germEquiv ℤ a) (germEquiv ℤ b)
  rw [eq_germ_of_g ha, eq_germ_of_g hb] at h ⊢
  rw [hintToReal_germ, hintToReal_germ] at h
  have h1 : ∀ᶠ k in base j, (av k : ℝ) = (bv k : ℝ) := germ_eq.mp h
  exact germ_eq.mpr (h1.mono fun k hk => Int.cast_injective hk)

theorem real_inj {G : Scale} : Function.Injective (@real G) :=
  fun _ _ h => Subtype.ext (hintToReal_inj h)

theorem real_zero {G : Scale} : real (0 : G.Integer) = 0 :=
  (hyMap_std (fun k : ℤ => (k : ℝ)) 0).trans (by rw [Int.cast_zero]; rfl)
theorem real_one {G : Scale} : real (1 : G.Integer) = 1 :=
  (hyMap_std (fun k : ℤ => (k : ℝ)) 1).trans (by rw [Int.cast_one]; rfl)

theorem real_add {G : Scale} (a b : G.Integer) : real (a + b) = real a + real b := by
  obtain ⟨j, av, bv, ha, hb⟩ := GermKit.pair_surj (germEquiv ℤ a.1) (germEquiv ℤ b.1)
  change hintToReal (a.1 + b.1) = hintToReal a.1 + hintToReal b.1
  rw [eq_germ_of_g ha, eq_germ_of_g hb, hy_int_add_germ,
    hintToReal_germ, hintToReal_germ, hintToReal_germ, hy_real_add_germ]
  exact congrArg (germ j) (funext fun k => Int.cast_add _ _)

theorem real_neg {G : Scale} (a : G.Integer) : real (-a) = -real a := by
  obtain ⟨j, av, ha⟩ := GermKit.g_surj ℤ (germEquiv ℤ a.1)
  change hintToReal (-a.1) = -hintToReal a.1
  rw [eq_germ_of_g ha, hy_int_neg_germ, hintToReal_germ, hintToReal_germ, hy_real_neg_germ]
  exact congrArg (germ j) (funext fun k => Int.cast_neg _)

theorem real_sub {G : Scale} (a b : G.Integer) : real (a - b) = real a - real b := by
  rw [sub_eq_add_neg, real_add, real_neg, sub_eq_add_neg]

theorem real_mul {G : Scale} (a b : G.Integer) : real (a * b) = real a * real b := by
  obtain ⟨j, av, bv, ha, hb⟩ := GermKit.pair_surj (germEquiv ℤ a.1) (germEquiv ℤ b.1)
  change hintToReal (a.1 * b.1) = hintToReal a.1 * hintToReal b.1
  rw [eq_germ_of_g ha, eq_germ_of_g hb, hy_int_mul_germ,
    hintToReal_germ, hintToReal_germ, hintToReal_germ, hy_real_mul_germ]
  exact congrArg (germ j) (funext fun k => Int.cast_mul _ _)

end Integer

end Scale

/-! ## 2. Pure-germ `HFinset` -/

/-- Internal finite subset of a `Type 0` internal object. -/
def HFinset (I : Obj.{0}) : Obj.{0} :=
  Obj.ofToken (GermKit.G.map Finset I.token)

namespace HFinset

private theorem tok_eq (I : Obj.{0}) {j : Stage} {α : Sample → Type}
    (hI : I.token = GermKit.g j α) :
    (HFinset I).token = GermKit.g j (fun k => Finset (α k)) := by
  rw [HFinset, Obj.token_ofToken, hI]; rfl

/-- Membership relation for `HFinset`. -/
def mem {I : Obj.{0}} (x : I) (s : HFinset I) : Prop := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let ps := GermKit.exists_pay ((tok_payload s).trans (tok_eq I hI))
  let rs := ps.choose; let sv := ps.choose_spec.choose
  let px := GermKit.exists_pay ((tok_payload x).trans (hI.trans (GermKit.g_reidx rs α).symm))
  let rx := px.choose; let xv := px.choose_spec.choose
  exact ∀ᶠ k in base rx.stage, xv k ∈ sv (rx k)

/-- Internal cardinality of `HFinset`. -/
def card {I : Obj.{0}} (s : HFinset I) : Hy ℕ := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let ps := GermKit.exists_pay ((tok_payload s).trans (tok_eq I hI))
  exact germ ps.choose.stage (fun k => (ps.choose_spec.choose k).card)

def empty (I : Obj.{0}) : HFinset I := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  exact fromPayload (HFinset I) (GermKit.pay j (fun k => (∅ : Finset (α k))))
    ((GermKit.tok_pay j _).trans (tok_eq I hI).symm)

def singleton {I : Obj.{0}} (x : I) : HFinset I := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let px := GermKit.exists_pay ((tok_payload x).trans hI)
  exact fromPayload (HFinset I) (GermKit.pay px.choose.stage (fun k => ({px.choose_spec.choose k} : Finset (α (px.choose k)))))
    ((GermKit.tok_pay _ _).trans (by
      change GermKit.g px.choose.stage (fun k => Finset (α (px.choose k))) = _
      rw [GermKit.g_reidx px.choose (fun k => Finset (α k)), tok_eq I hI]))

def union {I : Obj.{0}} (s t : HFinset I) : HFinset I := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let ps := GermKit.exists_pay ((tok_payload s).trans (tok_eq I hI))
  let rs := ps.choose; let sv := ps.choose_spec.choose
  let pt' := GermKit.exists_pay ((tok_payload t).trans ((tok_eq I hI).trans (GermKit.g_reidx rs (fun k => Finset (α k))).symm))
  let rt := pt'.choose; let tv := pt'.choose_spec.choose
  exact fromPayload (HFinset I) (GermKit.pay rt.stage (fun k => sv (rt k) ∪ tv k))
    ((GermKit.tok_pay _ _).trans (by
      change GermKit.g rt.stage (fun k => Finset (α (rs (rt k)))) = _
      rw [GermKit.g_reidx rt (fun k => Finset (α (rs k))),
        GermKit.g_reidx rs (fun k => Finset (α k)), tok_eq I hI]))

def subset {I : Obj.{0}} (s t : HFinset I) : Prop :=
  ∀ ⦃x : I⦄, mem x s → mem x t

theorem subset_refl {I : Obj.{0}} (s : HFinset I) : subset s s := fun _ h => h
theorem subset_trans {I : Obj.{0}} {r s t : HFinset I} (h1 : subset r s) (h2 : subset s t) :
    subset r t := fun _ h => h2 (h1 h)

theorem mem_spec {I : Obj.{0}} {x : I} {s : HFinset I}
    {j : Stage} {α : Sample → Type} (hI : I.token = GermKit.g j α)
    {rs : Reidx j} {sv : ∀ k, Finset (α (rs k))}
    (hs : payload s = GermKit.pay rs.stage sv)
    {rx : Reidx rs.stage} {xv : ∀ k, α (rs (rx k))}
    (hx : payload x = GermKit.pay rx.stage xv) :
    mem x s ↔ ∀ᶠ k in base rx.stage, xv k ∈ sv (rx k) := by
  let pt := obj_single_tok I
  let j0 := pt.choose; let α0 := pt.choose_spec.choose
  have hI0 : I.token = GermKit.g j0 α0 := pt.choose_spec.choose_spec
  let ps0 := GermKit.exists_pay ((tok_payload s).trans (tok_eq I hI0))
  let rs0 := ps0.choose; let sv0 := ps0.choose_spec.choose
  have hs0 : payload s = GermKit.pay rs0.stage sv0 := ps0.choose_spec.choose_spec.symm
  let px0 := GermKit.exists_pay ((tok_payload x).trans (hI0.trans (GermKit.g_reidx rs0 α0).symm))
  let rx0 := px0.choose; let xv0 := px0.choose_spec.choose
  have hx0 : payload x = GermKit.pay rx0.stage xv0 := px0.choose_spec.choose_spec.symm
  change (∀ᶠ k in base rx0.stage, xv0 k ∈ sv0 (rx0 k)) ↔
    ∀ᶠ k in base rx.stage, xv k ∈ sv (rx k)
  let m := rx0.stage.joint rx.stage
  let q0 := Reidx.grow (Stage.le_joint_left rx0.stage rx.stage)
  let q1 := Reidx.grow (Stage.le_joint_right rx0.stage rx.stage)
  have hsp : GermKit.pay m (fun k => sv0 (rx0 (q0 k))) =
      GermKit.pay m (fun k => sv (rx (q1 k))) := by
    have h1 : GermKit.pay m (fun k => sv0 (rx0 (q0 k))) = GermKit.pay rs0.stage sv0 :=
      GermKit.pay_reidx (rx0.comp q0) sv0
    have h2 : GermKit.pay m (fun k => sv (rx (q1 k))) = GermKit.pay rs.stage sv :=
      GermKit.pay_reidx (rx.comp q1) sv
    rw [h1, h2, ← hs0, ← hs]
  have hxp : GermKit.pay m (fun k => xv0 (q0 k)) =
      GermKit.pay m (fun k => xv (q1 k)) := by
    have h1 : GermKit.pay m (fun k => xv0 (q0 k)) = GermKit.pay rx0.stage xv0 :=
      GermKit.pay_reidx q0 xv0
    have h2 : GermKit.pay m (fun k => xv (q1 k)) = GermKit.pay rx.stage xv :=
      GermKit.pay_reidx q1 xv
    rw [h1, h2, ← hx0, ← hx]
  have hlift : ∀ {A B : Type} {a : A} {b : B} {sa : Finset A} {sb : Finset B},
      (⟨A, a⟩ : GermKit.D.{0}) = ⟨B, b⟩ →
      (⟨Finset A, sa⟩ : GermKit.D.{0}) = ⟨Finset B, sb⟩ →
      (a ∈ sa ↔ b ∈ sb) := by
    rintro A B a b sa sb h1 h2
    have hAB : A = B := congrArg GermKit.D.type h1
    subst hAB
    rw [GermKit.dyn_inj h1, GermKit.dyn_inj h2]
  have heq : (fun k => xv0 (q0 k) ∈ sv0 (rx0 (q0 k))) =ᶠ[base m]
      (fun k => xv (q1 k) ∈ sv (rx (q1 k))) := by
    filter_upwards [GermKit.geq.mp hxp, GermKit.geq.mp hsp] with k hxk hsk
    exact propext (hlift hxk hsk)
  have h0 : (∀ᶠ k in base rx0.stage, xv0 k ∈ sv0 (rx0 k)) ↔
      ∀ᶠ k in base m, xv0 (q0 k) ∈ sv0 (rx0 (q0 k)) := by
    constructor <;> intro h
    · change ∀ᶠ w in full, xv0 (trim rx0.stage w) ∈ sv0 (rx0 (trim rx0.stage w)) at h
      change ∀ᶠ w in full, xv0 (q0 (trim m w)) ∈ sv0 (rx0 (q0 (trim m w)))
      filter_upwards [h, q0.eqv] with w hw ew
      rw [show q0 (trim m w) = trim rx0.stage w from ew]; exact hw
    · change ∀ᶠ w in full, xv0 (q0 (trim m w)) ∈ sv0 (rx0 (q0 (trim m w))) at h
      change ∀ᶠ w in full, xv0 (trim rx0.stage w) ∈ sv0 (rx0 (trim rx0.stage w))
      filter_upwards [h, q0.eqv] with w hw ew
      rw [← show q0 (trim m w) = trim rx0.stage w from ew]; exact hw
  have h1 : (∀ᶠ k in base rx.stage, xv k ∈ sv (rx k)) ↔
      ∀ᶠ k in base m, xv (q1 k) ∈ sv (rx (q1 k)) := by
    constructor <;> intro h
    · change ∀ᶠ w in full, xv (trim rx.stage w) ∈ sv (rx (trim rx.stage w)) at h
      change ∀ᶠ w in full, xv (q1 (trim m w)) ∈ sv (rx (q1 (trim m w)))
      filter_upwards [h, q1.eqv] with w hw ew
      rw [show q1 (trim m w) = trim rx.stage w from ew]; exact hw
    · change ∀ᶠ w in full, xv (q1 (trim m w)) ∈ sv (rx (q1 (trim m w))) at h
      change ∀ᶠ w in full, xv (trim rx.stage w) ∈ sv (rx (trim rx.stage w))
      filter_upwards [h, q1.eqv] with w hw ew
      rw [← show q1 (trim m w) = trim rx.stage w from ew]; exact hw
  rw [h0, h1]
  exact eventually_congr (heq.mono fun _ hk => iff_of_eq hk)

theorem mem_empty {I : Obj.{0}} (x : I) : ¬ mem x (empty I) := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let px := GermKit.exists_pay ((tok_payload x).trans hI)
  let idr : Reidx j := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  have he : payload (empty I) = GermKit.pay idr.stage (fun k => (∅ : Finset (α (idr k)))) :=
    payload_fromPayload _ _
  rw [mem_spec hI he (rx := px.choose) (xv := px.choose_spec.choose) px.choose_spec.choose_spec.symm]
  intro h
  obtain ⟨k, hk⟩ := h.exists
  exact Finset.notMem_empty _ hk

theorem ext {I : Obj.{0}} {s t : HFinset I} (h : ∀ x : I, mem x s ↔ mem x t) : s = t := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let ps := GermKit.exists_pay ((tok_payload s).trans (tok_eq I hI))
  let rs := ps.choose; let sv := ps.choose_spec.choose
  have hs : payload s = GermKit.pay rs.stage sv := ps.choose_spec.choose_spec.symm
  let pt' := GermKit.exists_pay ((tok_payload t).trans ((tok_eq I hI).trans (GermKit.g_reidx rs _).symm))
  let rt := pt'.choose; let tv := pt'.choose_spec.choose
  have ht : payload t = GermKit.pay rt.stage tv := pt'.choose_spec.choose_spec.symm
  apply payload_inj
  rw [hs, ht, ← GermKit.pay_reidx rt sv]
  apply GermKit.pay_eq.mpr
  by_contra hne
  have hex : ∀ᶠ k in base rt.stage, sv (rt k) ≠ tv k :=
    ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rt.stage))).mp
      (Eventually.of_forall fun k => Classical.em (sv (rt k) = tv k))).resolve_left hne
  let β := fun k => α (rs (rt k))
  have hα : I.token = GermKit.g rt.stage β :=
    hI.trans ((GermKit.g_reidx rs α).symm.trans (GermKit.g_reidx rt (fun k => α (rs k))).symm)
  have hdiff : ∀ᶠ k in base rt.stage, ∃ a : β k, (a ∈ sv (rt k)) ≠ (a ∈ tv k) :=
    hex.mono fun k hk => by
      by_contra hall; push Not at hall
      exact hk (Finset.ext fun a => by simpa only [eq_iff_iff] using hall a)
  obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hdiff
  let xv : ∀ k, β (rr k) := fun k => (hrr k).choose
  let x : I := fromPayload I (GermKit.pay rr.stage xv)
    ((GermKit.tok_pay _ _).trans (by
      change GermKit.g rr.stage (fun k => β (rr k)) = I.token
      rw [GermKit.g_reidx rr β, hα]))
  have hxs : mem x s ↔ ∀ᶠ k in base rr.stage, xv k ∈ sv (rt (rr k)) :=
    mem_spec hI (rs := rs.comp rt) (sv := fun k => sv (rt k))
      (hs.trans (GermKit.pay_reidx rt sv).symm) (rx := rr) (xv := xv) (payload_fromPayload _ _)
  have hxt : mem x t ↔ ∀ᶠ k in base rr.stage, xv k ∈ tv (rr k) :=
    mem_spec hI (rs := rs.comp rt) (sv := tv) ht (rx := rr) (xv := xv) (payload_fromPayload _ _)
  have hcontra := h x
  rw [hxs, hxt] at hcontra
  have hspec : ∀ k, (xv k ∈ sv (rt (rr k))) ≠ (xv k ∈ tv (rr k)) := fun k => (hrr k).choose_spec
  by_cases h1 : ∀ᶠ k in base rr.stage, xv k ∈ sv (rt (rr k))
  · have h2 := hcontra.mp h1
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    exact hspec k (propext ⟨fun _ => hk2, fun _ => hk1⟩)
  · have h1' : ∀ᶠ k in base rr.stage, xv k ∉ sv (rt (rr k)) :=
      ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rr.stage))).mp
        (Eventually.of_forall fun k => Classical.em (xv k ∈ sv (rt (rr k))))).resolve_left h1
    have h2' : ∀ᶠ k in base rr.stage, xv k ∈ tv (rr k) :=
      h1'.mono fun k hk => by
        by_contra hnt; exact hspec k (propext ⟨fun h => (hk h).elim, fun h => (hnt h).elim⟩)
    exact h1 (hcontra.mpr h2')

/-- Hyperfinite `Light` cardinality predicate at scale `G`. -/
def Light (G : Scale) {I : Obj.{0}} (s : HFinset I) : Prop :=
  G.Mod (hnatToReal (HFinset.card s))

theorem card_spec {I : Obj.{0}} {s : HFinset I}
    {j : Stage} {α : Sample → Type} (hI : I.token = GermKit.g j α)
    {rs : Reidx j} {sv : ∀ k, Finset (α (rs k))}
    (hs : payload s = GermKit.pay rs.stage sv) :
    HFinset.card s = germ rs.stage (fun k => (sv k).card) := by
  let pt := obj_single_tok I
  let j0 := pt.choose; let α0 := pt.choose_spec.choose
  have hI0 : I.token = GermKit.g j0 α0 := pt.choose_spec.choose_spec
  let ps0 := GermKit.exists_pay ((tok_payload s).trans (tok_eq I hI0))
  let rs0 := ps0.choose; let sv0 := ps0.choose_spec.choose
  have hs0 : payload s = GermKit.pay rs0.stage sv0 := ps0.choose_spec.choose_spec.symm
  change germ rs0.stage (fun k => (sv0 k).card) = germ rs.stage (fun k => (sv k).card)
  let m := rs0.stage.joint rs.stage
  let q0 := Reidx.grow (Stage.le_joint_left rs0.stage rs.stage)
  let q1 := Reidx.grow (Stage.le_joint_right rs0.stage rs.stage)
  have hα_eq : (fun k => α0 (rs0 (q0 k))) =ᶠ[base m] (fun k => α (rs (q1 k))) := by
    apply GermKit.geq.mp
    have hg0 : GermKit.g m (fun k => α0 (rs0 (q0 k))) = GermKit.g rs0.stage (fun k => α0 (rs0 k)) :=
      GermKit.g_reidx q0 (fun k => α0 (rs0 k))
    have hg1 : GermKit.g m (fun k => α (rs (q1 k))) = GermKit.g rs.stage (fun k => α (rs k)) :=
      GermKit.g_reidx q1 (fun k => α (rs k))
    calc GermKit.g m (fun k => α0 (rs0 (q0 k)))
        = GermKit.g rs0.stage (fun k => α0 (rs0 k)) := hg0
      _ = GermKit.g j0 α0 := GermKit.g_reidx rs0 α0
      _ = I.token := hI0.symm
      _ = GermKit.g j α := hI
      _ = GermKit.g rs.stage (fun k => α (rs k)) := (GermKit.g_reidx rs α).symm
      _ = GermKit.g m (fun k => α (rs (q1 k))) := hg1.symm
  have hp_eq : GermKit.pay m (fun k => sv0 (q0 k)) = GermKit.pay m (fun k => sv (q1 k)) := by
    have h0 : GermKit.pay m (fun k => sv0 (q0 k)) = GermKit.pay rs0.stage sv0 :=
      GermKit.pay_reidx q0 sv0
    have h1 : GermKit.pay m (fun k => sv (q1 k)) = GermKit.pay rs.stage sv :=
      GermKit.pay_reidx q1 sv
    rw [h0, h1, ← hs0, ← hs]
  have h1 : germ rs0.stage (fun k => (sv0 k).card) = germ m (fun k => (sv0 (q0 k)).card) := by
    apply (germEquiv ℕ).injective
    rw [show germEquiv ℕ (germ rs0.stage (fun k => (sv0 k).card)) =
        GermKit.g rs0.stage (fun k => (sv0 k).card) from (germEquiv ℕ).apply_symm_apply _,
      show germEquiv ℕ (germ m (fun k => (sv0 (q0 k)).card)) =
        GermKit.g m (fun k => (sv0 (q0 k)).card) from (germEquiv ℕ).apply_symm_apply _]
    exact (GermKit.g_reidx q0 (fun k => (sv0 k).card)).symm
  have h2 : germ rs.stage (fun k => (sv k).card) = germ m (fun k => (sv (q1 k)).card) := by
    apply (germEquiv ℕ).injective
    rw [show germEquiv ℕ (germ rs.stage (fun k => (sv k).card)) =
        GermKit.g rs.stage (fun k => (sv k).card) from (germEquiv ℕ).apply_symm_apply _,
      show germEquiv ℕ (germ m (fun k => (sv (q1 k)).card)) =
        GermKit.g m (fun k => (sv (q1 k)).card) from (germEquiv ℕ).apply_symm_apply _]
    exact (GermKit.g_reidx q1 (fun k => (sv k).card)).symm
  rw [h1, h2]
  apply germ_eq.mpr
  filter_upwards [hα_eq, GermKit.geq.mp hp_eq] with k hαk hpk
  have hcast : ∀ {A B : Type} {a : Finset A} {b : Finset B},
      A = B → (⟨Finset A, a⟩ : GermKit.D.{0}) = ⟨Finset B, b⟩ → a.card = b.card := by
    rintro A B a b rfl hd; rw [GermKit.dyn_inj hd]
  exact hcast hαk hpk

theorem light_empty (G : Scale) (I : Obj.{0}) : Light G (empty I) := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hcard : HFinset.card (empty I) = std 0 := by
    have he : payload (empty I) = GermKit.pay j (fun k => (∅ : Finset (α k))) :=
      payload_fromPayload _ _
    rw [card_spec hI (rs := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
      (sv := fun k => (∅ : Finset (α k))) he]
    change germ j (fun _ => (0 : ℕ)) = std 0
    exact germ_const j 0
  rw [Light, hcard]
  have h0 : hnatToReal (std 0) = (0 : Hy ℝ) := hyMap_std (fun k : ℕ => (k : ℝ)) 0
  rw [h0]
  exact G.mod_zero

end HFinset

end Conjectures.Bsd.OraclePlateProof.Bridge

end B04aHFinsetAndInt
-- ===== end Conjectures.Bsd.OraclePlateProof.B04aHFinsetAndInt =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.B04bHFinsetOps =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete pure-germ `HFinset` operations (`union`, `singleton`, `image`, `splice`,
`univ`, `gather`), `Scale.Light` closure, and `Scale.Integer.sum` / `pos` for
standalone `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/{RSum,RSumMore,IPredTelescope}.lean
- OAI/NumberTheory/EllipticRank/{Engine/Splice,HX/Integer}.lean
-/

noncomputable section B04bHFinsetOps

namespace Conjectures.Bsd.OraclePlateProof.Bridge

universe u v

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open scoped Classical

/-! ## 1. `HFinset` Lattice, Cardinality & `Light` Closure -/

namespace HFinset

private theorem tok_eq' (I : Obj.{0}) {j : Stage} {α : Sample → Type}
    (hI : I.token = GermKit.g j α) :
    (HFinset I).token = GermKit.g j (fun k => Finset (α k)) := by
  rw [HFinset, Obj.token_ofToken, hI]; rfl

private theorem base_ev_transport {j : Stage} (q : Reidx j) {P : Sample → Prop}
    (h1 : ∀ᶠ k in base j, P k) : ∀ᶠ k in base q.stage, P (q k) := by
  change ∀ᶠ w in full, P (trim j w) at h1
  change ∀ᶠ w in full, P (q (trim q.stage w))
  filter_upwards [h1, q.eqv] with w hw ew
  rw [show q (trim q.stage w) = trim j w from ew]; exact hw

private theorem base_ev_of_reidx {j : Stage} (q : Reidx j) {P : Sample → Prop}
    (h1 : ∀ᶠ k in base q.stage, P (q k)) : ∀ᶠ k in base j, P k := by
  change ∀ᶠ w in full, P (q (trim q.stage w)) at h1
  change ∀ᶠ w in full, P (trim j w)
  filter_upwards [h1, q.eqv] with w hw ew
  rw [← show q (trim q.stage w) = trim j w from ew]; exact hw

theorem mem_singleton {I : Obj.{0}} {x y : I} :
    mem x (singleton y) ↔ x = y := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let py := GermKit.exists_pay ((tok_payload y).trans hI)
  let ry := py.choose; let yv := py.choose_spec.choose
  have hy : payload y = GermKit.pay ry.stage yv := py.choose_spec.choose_spec.symm
  let px := GermKit.exists_pay ((tok_payload x).trans (hI.trans (GermKit.g_reidx ry α).symm))
  let rx := px.choose; let xv := px.choose_spec.choose
  have hx : payload x = GermKit.pay rx.stage xv := px.choose_spec.choose_spec.symm
  have hs : payload (singleton y) = GermKit.pay ry.stage (fun k => ({yv k} : Finset (α (ry k)))) :=
    payload_fromPayload _ _
  rw [mem_spec hI hs hx]
  simp only [Finset.mem_singleton]
  constructor
  · intro h; apply payload_inj
    rw [hx, hy, ← GermKit.pay_reidx rx yv]
    exact GermKit.pay_eq.mpr h
  · rintro rfl
    have he : GermKit.pay rx.stage xv = GermKit.pay rx.stage (fun k => yv (rx k)) :=
      hx.symm.trans (hy.trans (GermKit.pay_reidx rx yv).symm)
    exact (GermKit.geq.mp he).mono fun k hk => GermKit.dyn_inj hk

theorem mem_union {I : Obj.{0}} {x : I} {s t : HFinset I} :
    mem x (union s t) ↔ mem x s ∨ mem x t := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let ps := GermKit.exists_pay ((tok_payload s).trans (tok_eq' I hI))
  let rs := ps.choose; let sv := ps.choose_spec.choose
  have hs : payload s = GermKit.pay rs.stage sv := ps.choose_spec.choose_spec.symm
  let pt' := GermKit.exists_pay ((tok_payload t).trans ((tok_eq' I hI).trans (GermKit.g_reidx rs _).symm))
  let rt := pt'.choose; let tv := pt'.choose_spec.choose
  have ht : payload t = GermKit.pay rt.stage tv := pt'.choose_spec.choose_spec.symm
  let px := GermKit.exists_pay ((tok_payload x).trans (hI.trans
    ((GermKit.g_reidx rs α).symm.trans (GermKit.g_reidx rt (fun k => α (rs k))).symm)))
  let rx := px.choose; let xv := px.choose_spec.choose
  have hx : payload x = GermKit.pay rx.stage xv := px.choose_spec.choose_spec.symm
  have hu : payload (union s t) = GermKit.pay rt.stage (fun k => sv (rt k) ∪ tv k) :=
    payload_fromPayload _ _
  have hm_u : mem x (union s t) ↔ ∀ᶠ k in base rx.stage, xv k ∈ sv (rt (rx k)) ∪ tv (rx k) :=
    mem_spec hI (rs := rs.comp rt) hu hx
  have hm_s : mem x s ↔ ∀ᶠ k in base rx.stage, xv k ∈ sv (rt (rx k)) :=
    mem_spec hI (rs := rs.comp rt) (sv := fun k => sv (rt k))
      (hs.trans (GermKit.pay_reidx rt sv).symm) hx
  have hm_t : mem x t ↔ ∀ᶠ k in base rx.stage, xv k ∈ tv (rx k) :=
    mem_spec hI (rs := rs.comp rt) ht hx
  rw [hm_u, hm_s, hm_t]
  simp only [Finset.mem_union]
  exact Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rx.stage))

theorem subset_antisymm {I : Obj.{0}} {s t : HFinset I}
    (h1 : subset s t) (h2 : subset t s) : s = t :=
  ext fun x => ⟨fun h => h1 h, fun h => h2 h⟩

instance {I : Obj.{0}} : SemilatticeSup (HFinset I) where
  le := subset
  le_refl := subset_refl
  le_trans _ _ _ := subset_trans
  le_antisymm _ _ := subset_antisymm
  sup := union
  le_sup_left _ _ _ h := mem_union.mpr (Or.inl h)
  le_sup_right _ _ _ h := mem_union.mpr (Or.inr h)
  sup_le _ _ _ h1 h2 _ h := (mem_union.mp h).elim (fun hx => h1 hx) (fun hx => h2 hx)

instance {I : Obj.{0}} : OrderBot (HFinset I) where
  bot := empty I
  bot_le _ x hx := (mem_empty x hx).elim

theorem card_empty {I : Obj.{0}} : HFinset.card (empty I) = std 0 := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have he : payload (empty I) = GermKit.pay j (fun k => (∅ : Finset (α k))) :=
    payload_fromPayload _ _
  rw [card_spec hI (rs := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
    (sv := fun k => (∅ : Finset (α k))) he]
  change germ j (fun _ => (0 : ℕ)) = std 0
  exact germ_const j 0

theorem card_singleton {I : Obj.{0}} (x : I) : HFinset.card (singleton x) = std 1 := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let px := GermKit.exists_pay ((tok_payload x).trans hI)
  have he : payload (singleton x) = GermKit.pay px.choose.stage
      (fun k => ({px.choose_spec.choose k} : Finset (α (px.choose k)))) :=
    payload_fromPayload _ _
  rw [card_spec hI (rs := px.choose)
    (sv := fun k => ({px.choose_spec.choose k} : Finset (α (px.choose k)))) he]
  change germ px.choose.stage (fun _ => (1 : ℕ)) = std 1
  exact germ_const px.choose.stage 1

theorem card_union_le {I : Obj.{0}} (s t : HFinset I) :
    HFinset.card (union s t) ≤ HFinset.card s + HFinset.card t := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let ps := GermKit.exists_pay ((tok_payload s).trans (tok_eq' I hI))
  let rs := ps.choose; let sv := ps.choose_spec.choose
  have hs : payload s = GermKit.pay rs.stage sv := ps.choose_spec.choose_spec.symm
  let pt' := GermKit.exists_pay ((tok_payload t).trans ((tok_eq' I hI).trans (GermKit.g_reidx rs _).symm))
  let rt := pt'.choose; let tv := pt'.choose_spec.choose
  have ht : payload t = GermKit.pay rt.stage tv := pt'.choose_spec.choose_spec.symm
  have hpu : payload (union s t) = GermKit.pay rt.stage (fun k => sv (rt k) ∪ tv k) :=
    payload_fromPayload _ _
  have hu := card_spec hI (rs := rs.comp rt) (sv := fun k => sv (rt k) ∪ tv k) hpu
  have hcs := card_spec hI (rs := rs.comp rt) (sv := fun k => sv (rt k))
    (hs.trans (GermKit.pay_reidx rt sv).symm)
  have hct := card_spec hI (rs := rs.comp rt) ht
  rw [hu, hcs, hct]
  change hyPred₂ (· ≤ ·) _ (hyMap₂ (· + ·) _ _)
  rw [hyMap₂_germ (· + ·) (rs.comp rt).stage]
  have hle : ∀ k, (sv (rt k) ∪ tv k).card ≤ (sv (rt k)).card + (tv k).card :=
    fun k => Finset.card_union_le (sv (rt k)) (tv k)
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall hle)

theorem card_le_of_subset {I : Obj.{0}} {s t : HFinset I} (h : subset s t) :
    HFinset.card s ≤ HFinset.card t := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let ps := GermKit.exists_pay ((tok_payload s).trans (tok_eq' I hI))
  let rs := ps.choose; let sv := ps.choose_spec.choose
  have hs : payload s = GermKit.pay rs.stage sv := ps.choose_spec.choose_spec.symm
  let pt' := GermKit.exists_pay ((tok_payload t).trans ((tok_eq' I hI).trans (GermKit.g_reidx rs _).symm))
  let rt := pt'.choose; let tv := pt'.choose_spec.choose
  have ht : payload t = GermKit.pay rt.stage tv := pt'.choose_spec.choose_spec.symm
  have hsub : ∀ᶠ k in base rt.stage, sv (rt k) ⊆ tv k := by
    by_contra hne
    have hnot : ∀ᶠ k in base rt.stage, ¬ (sv (rt k) ⊆ tv k) :=
      ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rt.stage))).mp
        (Eventually.of_forall fun k => Classical.em (sv (rt k) ⊆ tv k))).resolve_left hne
    have hex : ∀ᶠ k in base rt.stage, ∃ a, a ∈ sv (rt k) ∧ a ∉ tv k :=
      hnot.mono fun k hk => by
        rw [Finset.subset_iff] at hk; push Not at hk; exact hk
    obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hex
    let xv : ∀ k, α (rs (rt (rr k))) := fun k => (hrr k).choose
    let x : I := fromPayload I (GermKit.pay rr.stage xv)
      ((GermKit.tok_pay _ _).trans (by
        change GermKit.g rr.stage (fun k => α (rs (rt (rr k)))) = I.token
        rw [GermKit.g_reidx rr (fun k => α (rs (rt k))),
          GermKit.g_reidx rt (fun k => α (rs k)), GermKit.g_reidx rs α, hI]))
    have hxs : mem x s := (mem_spec hI (rs := rs.comp rt) (sv := fun k => sv (rt k))
      (hs.trans (GermKit.pay_reidx rt sv).symm) (rx := rr) (payload_fromPayload _ _)).mpr
      (Eventually.of_forall fun k => (hrr k).choose_spec.1)
    have hxt : mem x t := h hxs
    have hxt' : ∀ᶠ k in base rr.stage, xv k ∈ tv (rr k) :=
      (mem_spec hI (rs := rs.comp rt) ht (rx := rr) (payload_fromPayload _ _)).mp hxt
    obtain ⟨k, hk⟩ := hxt'.exists
    exact (hrr k).choose_spec.2 hk
  rw [card_spec hI (rs := rs.comp rt) (sv := fun k => sv (rt k))
      (hs.trans (GermKit.pay_reidx rt sv).symm),
    card_spec hI (rs := rs.comp rt) ht]
  exact (hyPred₂_iff (· ≤ ·)).mpr (hsub.mono fun k hk => Finset.card_le_card hk)

theorem light_singleton (G : Scale) {I : Obj.{0}} (x : I) : Light G (singleton x) := by
  rw [Light, card_singleton]
  have h1 : hnatToReal (std 1) = (1 : Hy ℝ) :=
    (hyMap_std (fun k : ℕ => (k : ℝ)) 1).trans (by rw [Nat.cast_one]; rfl)
  rw [h1]
  exact G.mod_one

theorem light_union {G : Scale} {I : Obj.{0}} {s t : HFinset I}
    (hs : Light G s) (ht : Light G t) : Light G (union s t) := by
  have heq : ∀ {j : Stage} {av : Sample → ℕ} {a : Hy ℕ},
      GermKit.g j av = germEquiv ℕ a → a = germ j av :=
    fun h => (germEquiv ℕ).injective (h.symm.trans ((germEquiv ℕ).apply_symm_apply _).symm)
  have hadd : hnatToReal (HFinset.card s + HFinset.card t) =
      hnatToReal (HFinset.card s) + hnatToReal (HFinset.card t) := by
    obtain ⟨j, sv, tv, h1, h2⟩ := GermKit.pair_surj (germEquiv ℕ (HFinset.card s)) (germEquiv ℕ (HFinset.card t))
    rw [heq h1, heq h2]
    change hyMap (fun k : ℕ => (k : ℝ)) (hyMap₂ (· + ·) (germ j sv) (germ j tv)) =
      hyMap₂ (· + ·) (hyMap (fun k : ℕ => (k : ℝ)) (germ j sv)) (hyMap (fun k : ℕ => (k : ℝ)) (germ j tv))
    rw [hyMap₂_germ (· + ·) j sv tv,
      hyMap_germ (fun k : ℕ => (k : ℝ)) j _,
      hyMap_germ (fun k : ℕ => (k : ℝ)) j sv,
      hyMap_germ (fun k : ℕ => (k : ℝ)) j tv,
      hyMap₂_germ (· + ·) j _ _]
    exact congrArg (germ j) (funext fun k => Nat.cast_add _ _)
  exact Scale.mod_hnatToReal_cast_le (card_union_le s t) (hadd ▸ G.mod_add hs ht)

theorem light_of_subset {G : Scale} {I : Obj.{0}} {s t : HFinset I}
    (ht : Light G t) (h : subset s t) : Light G s :=
  Scale.mod_hnatToReal_cast_le (card_le_of_subset h) ht

theorem light_of_card {G : Scale} {I J : Obj.{0}} {s : HFinset I} {t : HFinset J}
    (ht : Light G t) (h : HFinset.card s ≤ HFinset.card t) : Light G s :=
  Scale.mod_hnatToReal_cast_le h ht

/-- Disjoint union of `HFinset`s over a `HFinset` index (`Engine.splice`). -/
def splice {I J : Obj.{0}} (s : HFinset I) (f : Arr I (HFinset J)) : HFinset J := by
  let pt := obj_pair_tok I J
  let j := pt.choose; let α := pt.choose_spec.choose; let β := pt.choose_spec.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec.choose_spec.1
  have hJ : J.token = GermKit.g j β := pt.choose_spec.choose_spec.choose_spec.2
  have hF : (Arr I (HFinset J)).token = GermKit.g j (fun k => α k → Finset (β k)) := by
    rw [Arr, obj₂, Obj.token_ofToken, hI, tok_eq' J hJ]; rfl
  let ps := GermKit.exists_pay ((tok_payload s).trans (tok_eq' I hI))
  let rs := ps.choose; let sv := ps.choose_spec.choose
  let pf := GermKit.exists_pay ((tok_payload f).trans (hF.trans (GermKit.g_reidx rs _).symm))
  let rf := pf.choose; let fv := pf.choose_spec.choose
  exact fromPayload (HFinset J) (GermKit.pay rf.stage (fun k => (sv (rf k)).biUnion (fv k)))
    ((GermKit.tok_pay _ _).trans (by
      change GermKit.g rf.stage (fun k => Finset (β (rs (rf k)))) = _
      rw [GermKit.g_reidx rf (fun k => Finset (β (rs k))),
        GermKit.g_reidx rs (fun k => Finset (β k)), tok_eq' J hJ]))

/-- Universal `HFinset` of a hyperfinite object. -/
def univ (I : Obj.{0}) : HFinset I := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  let fv : ∀ k, Finset (α k) := fun k =>
    if h : Finite (α k) then
      letI := Fintype.ofFinite (α k); Finset.univ
    else ∅
  exact fromPayload (HFinset I) (GermKit.pay j fv)
    ((GermKit.tok_pay _ _).trans (tok_eq' I hI).symm)

private theorem finite_ev_of_isHFinite {I : Obj.{0}} (hfin : IsHFinite I)
    {j : Stage} {α : Sample → Type} (hI : I.token = GermKit.g j α) :
    ∀ᶠ k in base j, Finite (α k) := by
  have h1 : GermKit.g j (fun k => Finite (α k)) = GermKit.g j (fun _ => True) := by
    apply Subtype.ext
    have he : GermKit.G.map Finite I.token = GermKit.g j (fun k => Finite (α k)) := by
      rw [hI]; rfl
    have hc : GermKit.gc Prop True = GermKit.g j (fun _ => True) := by
      exact (GermKit.g_reidx (Reidx.grow (by
        exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
          Eventually.of_forall fun w => by
            change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
              Sample.mk (Plane.trim Plane.Stage.first w.head) 0
            rw [Plane.trim_trim (Nat.zero_le _)]⟩ : ShelfModel.Stage.first ≤ j)) (fun _ => True)).symm
    exact (congrArg Subtype.val he).symm.trans (hfin.trans (congrArg Subtype.val hc))
  exact (GermKit.geq.mp h1).mono fun k hk => of_eq_true hk

theorem mem_univ {I : Obj.{0}} (hfin : IsHFinite I) (x : I) : mem x (univ I) := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hf := finite_ev_of_isHFinite hfin hI
  let px := GermKit.exists_pay ((tok_payload x).trans hI)
  let idr : Reidx j := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  let fv : ∀ k, Finset (α (idr k)) := fun k =>
    if h : Finite (α (idr k)) then
      @Finset.univ (α (idr k)) (@Fintype.ofFinite _ h)
    else ∅
  have hpu : payload (univ I) = GermKit.pay idr.stage fv := payload_fromPayload _ _
  rw [mem_spec hI hpu (rx := px.choose) px.choose_spec.choose_spec.symm]
  exact (base_ev_transport px.choose hf).mono fun k hk => by
    dsimp only [fv, idr, id]; rw [dite_eq_left hk]
    exact @Finset.mem_univ _ (@Fintype.ofFinite _ hk) _

theorem card_univ {I : Obj.{0}} (hfin : IsHFinite I) : HFinset.card (univ I) = hcard I := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hf := finite_ev_of_isHFinite hfin hI
  let idr : Reidx j := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩
  let fv : ∀ k, Finset (α (idr k)) := fun k =>
    if h : Finite (α (idr k)) then
      @Finset.univ (α (idr k)) (@Fintype.ofFinite _ h)
    else ∅
  have hpu : payload (univ I) = GermKit.pay idr.stage fv := payload_fromPayload _ _
  rw [card_spec hI hpu]
  apply (germEquiv ℕ).injective
  have hc : germEquiv ℕ (hcard I) = GermKit.g j (fun k => Nat.card (α k)) := by
    rw [hcard, (germEquiv ℕ).apply_symm_apply, hI]; rfl
  rw [hc, show germEquiv ℕ (germ idr.stage fun k => (fv k).card) =
    GermKit.g idr.stage (fun k => (fv k).card) from (germEquiv ℕ).apply_symm_apply _]
  exact GermKit.geq.mpr (hf.mono fun k hk => by
    dsimp only [fv, idr, id]; rw [dite_eq_left hk]
    exact (@Finset.card_univ (α k) (@Fintype.ofFinite _ hk)).trans
      (@Nat.card_eq_fintype_card (α k) (@Fintype.ofFinite _ hk)).symm)

theorem light_of_small {G : Scale} {I : Obj.{0}} (hs : G.Small I) (s : HFinset I) :
    Light G s :=
  light_of_card (t := univ I) (by rw [Light, card_univ hs.finite]; exact hs.card)
    (card_le_of_subset fun x _ => mem_univ hs.finite x)

end HFinset

/-! ## 2. `IPred` membership lemmas & `HEquiv` / `HPerm` helpers -/

namespace IPred

theorem mem_fullP {I : Obj.{0}} (i : I) : Truth (ieval (fullP (I := I)) i) := by
  let s0 := obj_single_tok I
  let j := s0.choose; let α := s0.choose_spec.choose
  have hI : I.token = GermKit.g j α := s0.choose_spec.choose_spec
  let pi := GermKit.exists_pay ((tok_payload i).trans hI)
  have he := ieval_spec (fullP (I := I)) i hI (fixed_token Prop j)
    (rf := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) (payload_fromPayload _ _)
    (rx := pi.choose) pi.choose_spec.choose_spec.symm
  rw [germ_eq_of_pay_fixed he, truth_iff_eventually]
  exact Eventually.of_forall fun _ => trivial

theorem mem_emptyP {I : Obj.{0}} (i : I) : ¬ Truth (ieval (emptyP (I := I)) i) := by
  let s0 := obj_single_tok I
  let j := s0.choose; let α := s0.choose_spec.choose
  have hI : I.token = GermKit.g j α := s0.choose_spec.choose_spec
  let pi := GermKit.exists_pay ((tok_payload i).trans hI)
  have he := ieval_spec (emptyP (I := I)) i hI (fixed_token Prop j)
    (rf := ⟨j, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) (payload_fromPayload _ _)
    (rx := pi.choose) pi.choose_spec.choose_spec.symm
  rw [germ_eq_of_pay_fixed he, not_truth_iff_eventually]
  exact Eventually.of_forall fun _ => id

end IPred

end Conjectures.Bsd.OraclePlateProof.Bridge

end B04bHFinsetOps
-- ===== end Conjectures.Bsd.OraclePlateProof.B04bHFinsetOps =====

-- ===== begin Conjectures.Bsd.OraclePlateProof.B04cIntegerSumAndHPerm =====

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete pure-germ `Scale.Integer.{sum,partSum,pos,pos_sub_neg}`, `Scale.Small`
closure, `HEquiv`/`HPerm` group ops, and `Harp.UnionObj.{left,right,elim,cases,fork}`
for standalone `PlateBuild.build`.

Zero custom tactics, zero p283/tainted imports, pure std axioms.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/NSA/{RSum,RSumMore,IPredTelescope,Cast}.lean
- OAI/NumberTheory/RankCircuits/{HPerm,Harp/Arity}.lean
- OAI/NumberTheory/EllipticRank/HX/{Integer,Biprod}.lean
-/

noncomputable section B04cIntegerSumAndHPerm

namespace Conjectures.Bsd.OraclePlateProof.Bridge

universe u v

open Filter Finset
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.OraclePlateProof
open Conjectures.Bsd.OraclePlateProof.Run
open scoped Classical

/-! ## 1. Pure-germ `hsumArrInt` and `Scale.Integer.sum` -/

namespace Scale.Integer

private theorem eq_germ_of_g_int {α : Type} {j : Stage} {av : Sample → α} {a : Hy α}
    (h : GermKit.g j av = germEquiv α a) : a = germ j av :=
  (germEquiv α).injective (h.symm.trans ((germEquiv α).apply_symm_apply _).symm)

private theorem hnatToReal_germ' (j : Stage) (mv : Sample → ℕ) :
    hnatToReal (germ j mv) = germ j (fun k => (mv k : ℝ)) :=
  hyMap_germ (fun k : ℕ => (k : ℝ)) j mv

private theorem hintToReal_germ' (j : Stage) (av : Sample → ℤ) :
    hintToReal (germ j av) = germ j (fun k => (av k : ℝ)) :=
  hyMap_germ (fun k : ℤ => (k : ℝ)) j av

/-- Internal Finset sum of an internal integer-valued arrow over a hyperfinite object. -/
def hsumArrInt {I : Obj.{0}} (f : Arr I (fixed ℤ)) : Hy ℤ := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hI : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hF : (Arr I (fixed ℤ)).token = GermKit.g j (fun k => α k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hI, fixed_token ℤ j]; rfl
  let pf := GermKit.exists_pay ((tok_payload f).trans hF)
  let rf := pf.choose; let fv := pf.choose_spec.choose
  exact germ rf.stage fun k =>
    if hf : Finite (α (rf k)) then
      letI := Fintype.ofFinite (α (rf k))
      ∑ i : α (rf k), fv k i
    else 0

theorem hsumArrInt_spec {I : Obj.{0}} (f : Arr I (fixed ℤ))
    {j : Stage} {α : Sample → Type} (hI : I.token = GermKit.g j α)
    {rf : Reidx j} {fv : ∀ k, α (rf k) → ℤ}
    (hf : payload f = GermKit.pay rf.stage fv) :
    hsumArrInt f = germ rf.stage fun k =>
      if _hfin : Finite (α (rf k)) then
        letI := Fintype.ofFinite (α (rf k))
        ∑ i : α (rf k), fv k i
      else 0 := by
  let pt := obj_single_tok I
  let j0 := pt.choose; let α0 := pt.choose_spec.choose
  have hI0 : I.token = GermKit.g j0 α0 := pt.choose_spec.choose_spec
  have hF0 : (Arr I (fixed ℤ)).token = GermKit.g j0 (fun k => α0 k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hI0, fixed_token ℤ j0]; rfl
  let pf0 := GermKit.exists_pay ((tok_payload f).trans hF0)
  let rf0 := pf0.choose; let fv0 := pf0.choose_spec.choose
  have hf0 : payload f = GermKit.pay rf0.stage fv0 := pf0.choose_spec.choose_spec.symm
  let m := rf0.stage.joint rf.stage
  let q0 := Reidx.grow (Stage.le_joint_left rf0.stage rf.stage)
  let q1 := Reidx.grow (Stage.le_joint_right rf0.stage rf.stage)
  have hα_eq : (fun k => α0 (rf0 (q0 k))) =ᶠ[base m] (fun k => α (rf (q1 k))) := by
    apply GermKit.geq.mp
    have hg0 : GermKit.g m (fun k => α0 (rf0 (q0 k))) = GermKit.g rf0.stage (fun k => α0 (rf0 k)) :=
      GermKit.g_reidx q0 (fun k => α0 (rf0 k))
    have hg1 : GermKit.g m (fun k => α (rf (q1 k))) = GermKit.g rf.stage (fun k => α (rf k)) :=
      GermKit.g_reidx q1 (fun k => α (rf k))
    calc GermKit.g m (fun k => α0 (rf0 (q0 k)))
        = GermKit.g rf0.stage (fun k => α0 (rf0 k)) := hg0
      _ = GermKit.g j0 α0 := GermKit.g_reidx rf0 α0
      _ = I.token := hI0.symm
      _ = GermKit.g j α := hI
      _ = GermKit.g rf.stage (fun k => α (rf k)) := (GermKit.g_reidx rf α).symm
      _ = GermKit.g m (fun k => α (rf (q1 k))) := hg1.symm
  have hp_eq : GermKit.pay m (fun k => fv0 (q0 k)) = GermKit.pay m (fun k => fv (q1 k)) := by
    have h0 : GermKit.pay m (fun k => fv0 (q0 k)) = GermKit.pay rf0.stage fv0 :=
      GermKit.pay_reidx q0 fv0
    have h1 : GermKit.pay m (fun k => fv (q1 k)) = GermKit.pay rf.stage fv :=
      GermKit.pay_reidx q1 fv
    rw [h0, h1, ← hf0, ← hf]
  have h1 : hsumArrInt f = germ m (fun k =>
      if hfin : Finite (α0 (rf0 (q0 k))) then
        letI := Fintype.ofFinite (α0 (rf0 (q0 k)))
        ∑ i : α0 (rf0 (q0 k)), fv0 (q0 k) i
      else 0) := by
    apply (germEquiv ℤ).injective
    rw [show germEquiv ℤ (hsumArrInt f) = GermKit.g rf0.stage _ from (germEquiv ℤ).apply_symm_apply _,
      show germEquiv ℤ (germ m _) = GermKit.g m _ from (germEquiv ℤ).apply_symm_apply _]
    exact (GermKit.g_reidx q0 _).symm
  have h2 : (germ rf.stage fun k =>
      if hfin : Finite (α (rf k)) then
        letI := Fintype.ofFinite (α (rf k))
        ∑ i : α (rf k), fv k i
      else 0) = germ m (fun k =>
      if hfin : Finite (α (rf (q1 k))) then
        letI := Fintype.ofFinite (α (rf (q1 k)))
        ∑ i : α (rf (q1 k)), fv (q1 k) i
      else 0) := by
    apply (germEquiv ℤ).injective
    rw [show germEquiv ℤ (germ rf.stage _) = GermKit.g rf.stage _ from (germEquiv ℤ).apply_symm_apply _,
      show germEquiv ℤ (germ m _) = GermKit.g m _ from (germEquiv ℤ).apply_symm_apply _]
    exact (GermKit.g_reidx q1 _).symm
  rw [h1, h2]
  apply germ_eq.mpr
  filter_upwards [hα_eq, GermKit.geq.mp hp_eq] with k hαk hpk
  have hcast : ∀ {A B : Type} {fa : A → ℤ} {fb : B → ℤ},
      A = B → (⟨A → ℤ, fa⟩ : GermKit.D.{0}) = ⟨B → ℤ, fb⟩ →
      (if hfin : Finite A then (letI := Fintype.ofFinite A; ∑ i : A, fa i) else 0) =
      (if hfin : Finite B then (letI := Fintype.ofFinite B; ∑ i : B, fb i) else 0) := by
    rintro A B fa fb rfl hd; rw [GermKit.dyn_inj hd]
  exact hcast hαk hpk

theorem hsumArrInt_mod {G : Scale} {I : Obj.{0}} (hI : G.Small I)
    (g : Arr I (fixed ℤ)) (hg : ∀ i : I, G.Mod (hintToReal (ieval g i))) :
    G.Mod (hintToReal (hsumArrInt g)) := by
  let pt := obj_single_tok I
  let j := pt.choose; let α := pt.choose_spec.choose
  have hIt : I.token = GermKit.g j α := pt.choose_spec.choose_spec
  have hF : (Arr I (fixed ℤ)).token = GermKit.g j (fun k => α k → ℤ) := by
    rw [Arr, obj₂, Obj.token_ofToken, hIt, fixed_token ℤ j]; rfl
  let pg := GermKit.exists_pay ((tok_payload g).trans hF)
  let rg := pg.choose; let gv := pg.choose_spec.choose
  have hg_pay : payload g = GermKit.pay rg.stage gv := pg.choose_spec.choose_spec.symm
  have hfin_j : ∀ᶠ k in base j, Finite (α k) := by
    have h1 : GermKit.g j (fun k => Finite (α k)) = GermKit.g j (fun _ => True) := by
      apply Subtype.ext
      have he : GermKit.G.map Finite I.token = GermKit.g j (fun k => Finite (α k)) := by
        rw [hIt]; rfl
      have hc : GermKit.gc Prop True = GermKit.g j (fun _ => True) :=
        (GermKit.g_reidx (Reidx.grow (by
          exact ⟨fun x => ⟨Plane.trim Plane.Stage.first x.head, 0⟩,
            Eventually.of_forall fun w => by
              change Sample.mk (Plane.trim Plane.Stage.first (Plane.trim j.horizon w.head)) 0 =
                Sample.mk (Plane.trim Plane.Stage.first w.head) 0
              rw [Plane.trim_trim (Nat.zero_le _)]⟩ : ShelfModel.Stage.first ≤ j)) (fun _ => True)).symm
      exact (congrArg Subtype.val he).symm.trans (hI.finite.trans (congrArg Subtype.val hc))
    exact (GermKit.geq.mp h1).mono fun k hk => of_eq_true hk
  have hfin : ∀ᶠ k in base rg.stage, Finite (α (rg k)) := by
    change ∀ᶠ w in full, Finite (α (trim j w)) at hfin_j
    change ∀ᶠ w in full, Finite (α (rg (trim rg.stage w)))
    filter_upwards [hfin_j, rg.eqv] with w hw ew
    rw [show rg (trim rg.stage w) = trim j w from ew]; exact hw
  have hcard_eq : hcard I = germ rg.stage (fun k => Nat.card (α (rg k))) := by
    apply (germEquiv ℕ).injective
    have he : GermKit.G.map Nat.card I.token = GermKit.g j (fun k => Nat.card (α k)) := by
      rw [hIt]; rfl
    rw [show germEquiv ℕ (hcard I) = GermKit.G.map Nat.card I.token from (germEquiv ℕ).apply_symm_apply _,
      show germEquiv ℕ (germ rg.stage _) = GermKit.g rg.stage _ from (germEquiv ℕ).apply_symm_apply _,
      he, ← GermKit.g_reidx rg (fun k => Nat.card (α k))]
  by_cases hempty : ∀ᶠ k in base rg.stage, IsEmpty (α (rg k))
  · have hz : hsumArrInt g = 0 := by
      rw [hsumArrInt_spec g hIt hg_pay]
      change germ rg.stage _ = std (0 : ℤ)
      rw [← germ_const rg.stage (0 : ℤ)]
      apply germ_eq.mpr
      filter_upwards [hfin, hempty] with k hfk hek
      rw [dite_eq_left hfk]
      letI := Fintype.ofFinite (α (rg k))
      letI := hek
      simp
    rw [hz]
    have h0 : hintToReal (0 : Hy ℤ) = 0 :=
      (hyMap_std (fun k : ℤ => (k : ℝ)) 0).trans (by rw [Int.cast_zero]; rfl)
    rw [h0]; exact G.mod_zero
  · have hne : ∀ᶠ k in base rg.stage, Nonempty (α (rg k)) :=
      ((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim rg.stage))).mp
        (Eventually.of_forall fun k => by
          by_cases h : Nonempty (α (rg k))
          · exact Or.inl h
          · exact Or.inr (not_nonempty_iff.mp h))).resolve_right hempty
    have hmax : ∀ᶠ k in base rg.stage, ∃ a : α (rg k), ∀ b : α (rg k), |gv k b| ≤ |gv k a| := by
      filter_upwards [hfin, hne] with k hfk hnk
      let := Fintype.ofFinite (α (rg k))
      let := hnk
      exact Finite.exists_max (fun b => |gv k b|)
    obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hmax
    let mv : ∀ k, α (rg (rr k)) := fun k => (hrr k).choose
    let i0 : I := fromPayload I (GermKit.pay rr.stage mv)
      ((GermKit.tok_pay _ _).trans (by
        change GermKit.g rr.stage (fun k => α (rg (rr k))) = I.token
        rw [GermKit.g_reidx rr (fun k => α (rg k)), GermKit.g_reidx rg α, hIt]))
    have hev := ieval_spec g i0 (hIt.trans (GermKit.g_reidx rg α).symm)
      (fixed_token ℤ rg.stage)
      (rf := ⟨rg.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩) hg_pay
      (rx := rr) (payload_fromPayload _ _)
    have hgv0 : ieval g i0 = germ rr.stage (fun k => gv (rr k) (mv k)) :=
      germ_eq_of_pay_fixed hev
    have hmod_prod : G.Mod (hnatToReal (hcard I) * hintToReal (ieval g i0)) :=
      G.mod_mul hI.card (hg i0)
    have habs : |hintToReal (hsumArrInt g)| ≤
        |hnatToReal (hcard I) * hintToReal (ieval g i0)| := by
      rw [hsumArrInt_spec g hIt hg_pay, hcard_eq, hgv0]
      have hre_s : hintToReal (germ rg.stage fun k =>
          if hfin : Finite (α (rg k)) then
            letI := Fintype.ofFinite (α (rg k)); ∑ i : α (rg k), gv k i
          else 0) = germ rr.stage fun k =>
          if hfin : Finite (α (rg (rr k))) then
            letI := Fintype.ofFinite (α (rg (rr k))); ((∑ i : α (rg (rr k)), gv (rr k) i : ℤ) : ℝ)
          else 0 := by
        rw [hintToReal_germ']
        have hr : germ rg.stage (fun k =>
            ((if hfin : Finite (α (rg k)) then
              letI := Fintype.ofFinite (α (rg k)); ∑ i : α (rg k), gv k i
            else 0 : ℤ) : ℝ)) =
            germ rr.stage (fun k =>
              ((if hfin : Finite (α (rg (rr k))) then
                letI := Fintype.ofFinite (α (rg (rr k))); ∑ i : α (rg (rr k)), gv (rr k) i
              else 0 : ℤ) : ℝ)) := by
          apply (germEquiv ℝ).injective
          rw [show germEquiv ℝ (germ rg.stage _) = GermKit.g rg.stage _ from (germEquiv ℝ).apply_symm_apply _,
            show germEquiv ℝ (germ rr.stage _) = GermKit.g rr.stage _ from (germEquiv ℝ).apply_symm_apply _]
          exact (GermKit.g_reidx rr _).symm
        rw [hr]; exact germ_eq.mpr (Eventually.of_forall fun k => by dsimp only; split <;> simp)
      have hre_c : hnatToReal (germ rg.stage fun k => Nat.card (α (rg k))) =
          germ rr.stage (fun k => (Nat.card (α (rg (rr k))) : ℝ)) := by
        rw [hnatToReal_germ']
        apply (germEquiv ℝ).injective
        rw [show germEquiv ℝ (germ rg.stage _) = GermKit.g rg.stage _ from (germEquiv ℝ).apply_symm_apply _,
          show germEquiv ℝ (germ rr.stage _) = GermKit.g rr.stage _ from (germEquiv ℝ).apply_symm_apply _]
        exact (GermKit.g_reidx rr _).symm
      rw [hre_s, hre_c, hintToReal_germ']
      have hmul_g : ∀ (xv yv : Sample → ℝ),
          germ rr.stage xv * germ rr.stage yv = germ rr.stage (fun k => xv k * yv k) :=
        hyMap₂_germ (· * ·) rr.stage
      have habs_g : ∀ (xv : Sample → ℝ),
          |germ rr.stage xv| = germ rr.stage (fun k => |xv k|) := by
        intro xv
        rw [abs_eq_max_neg]
        change hyMap₂ max (germ rr.stage xv) (hyMap Neg.neg (germ rr.stage xv)) = _
        rw [hyMap_germ, hyMap₂_germ]
        exact germ_eq.mpr (Eventually.of_forall fun k => abs_eq_max_neg.symm)
      rw [hmul_g, habs_g, habs_g]
      have hfin_rr : ∀ᶠ k in base rr.stage, Finite (α (rg (rr k))) := by
        change ∀ᶠ w in full, Finite (α (rg (trim rg.stage w))) at hfin
        change ∀ᶠ w in full, Finite (α (rg (rr (trim rr.stage w))))
        filter_upwards [hfin, rr.eqv] with w hw ew
        rw [show rr (trim rr.stage w) = trim rg.stage w from ew]; exact hw
      exact (hyPred₂_iff (· ≤ ·)).mpr (hfin_rr.mono fun k hfk => by
        rw [dite_eq_left hfk]
        letI := Fintype.ofFinite (α (rg (rr k)))
        have hbd : ∀ b : α (rg (rr k)), |gv (rr k) b| ≤ |gv (rr k) (mv k)| := (hrr k).choose_spec
        calc |((∑ i : α (rg (rr k)), gv (rr k) i : ℤ) : ℝ)|
            = |∑ i : α (rg (rr k)), (gv (rr k) i : ℝ)| := by push_cast; rfl
          _ ≤ ∑ i : α (rg (rr k)), |(gv (rr k) i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : α (rg (rr k)), |(gv (rr k) (mv k) : ℝ)| :=
              Finset.sum_le_sum fun i _ => by exact_mod_cast hbd i
          _ = (Nat.card (α (rg (rr k))) : ℝ) * |(gv (rr k) (mv k) : ℝ)| := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
          _ = |(Nat.card (α (rg (rr k))) : ℝ) * (gv (rr k) (mv k) : ℝ)| := by
              rw [abs_mul, abs_of_nonneg (a := (Nat.card (α (rg (rr k))) : ℝ)) (Nat.cast_nonneg _)])
    exact Scale.mod_of_abs_le habs hmod_prod

/-- Hyperfinite sum of a `G.Integer`-valued function over a `G.Small` index. -/
def sum {G : Scale} {I : Obj.{0}} (hI : G.Small I) (f : I → G.Integer) : G.Integer :=
  if h : ∃ g : Arr I (fixed ℤ), ∀ i : I, (f i).1 = ieval g i then
    ⟨hsumArrInt h.choose, hsumArrInt_mod hI h.choose fun i => by rw [← h.choose_spec i]; exact (f i).2⟩
  else 0

theorem sum_eq_hsumArrInt {G : Scale} {I : Obj.{0}} (hI : G.Small I)
    {f : I → G.Integer} (g : Arr I (fixed ℤ)) (hg : ∀ i : I, (f i).1 = ieval g i) :
    (sum hI f).1 = hsumArrInt g := by
  have he : ∃ g : Arr I (fixed ℤ), ∀ i : I, (f i).1 = ieval g i := ⟨g, hg⟩
  rw [sum, dite_eq_left he]
  have hge : he.choose = g := by
    let pt := obj_single_tok I
    let j := pt.choose; let α := pt.choose_spec.choose
    have hIt : I.token = GermKit.g j α := pt.choose_spec.choose_spec
    have hF : (Arr I (fixed ℤ)).token = GermKit.g j (fun k => α k → ℤ) := by
      rw [Arr, obj₂, Obj.token_ofToken, hIt, fixed_token ℤ j]; rfl
    let p1 := GermKit.exists_pay ((tok_payload he.choose).trans hF)
    let r1 := p1.choose; let v1 := p1.choose_spec.choose
    have hp1 : payload he.choose = GermKit.pay r1.stage v1 := p1.choose_spec.choose_spec.symm
    let p2 := GermKit.exists_pay ((tok_payload g).trans (hF.trans (GermKit.g_reidx r1 _).symm))
    let r2 := p2.choose; let v2 := p2.choose_spec.choose
    have hp2 : payload g = GermKit.pay r2.stage v2 := p2.choose_spec.choose_spec.symm
    apply payload_inj
    rw [hp1, hp2, ← GermKit.pay_reidx r2 v1]
    apply GermKit.pay_eq.mpr
    by_contra hne
    have hne' : ∀ᶠ k in base r2.stage, ∃ a : α (r1 (r2 k)), v1 (r2 k) a ≠ v2 k a :=
      (((Ultrafilter.eventually_or (f := uf.map (ShelfModel.trim r2.stage))).mp
        (Eventually.of_forall fun k => Classical.em (v1 (r2 k) = v2 k))).resolve_left hne).mono
        fun k hk => by by_contra hall; push Not at hall; exact hk (funext hall)
    obtain ⟨rr, _, hrr⟩ := reindex_of_eventually hne'
    let xv : ∀ k, α (r1 (r2 (rr k))) := fun k => (hrr k).choose
    let i0 : I := fromPayload I (GermKit.pay rr.stage xv)
      ((GermKit.tok_pay _ _).trans (by
        change GermKit.g rr.stage (fun k => α (r1 (r2 (rr k)))) = I.token
        rw [GermKit.g_reidx rr (fun k => α (r1 (r2 k))),
          GermKit.g_reidx r2 (fun k => α (r1 k)), GermKit.g_reidx r1 α, hIt]))
    have hi1 : ieval he.choose i0 = germ rr.stage (fun k => v1 (r2 (rr k)) (xv k)) :=
      germ_eq_of_pay_fixed (ieval_spec he.choose i0
        (hIt.trans ((GermKit.g_reidx r1 _).symm.trans (GermKit.g_reidx r2 _).symm))
        (fixed_token ℤ r2.stage)
        (rf := ⟨r2.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
        (hp1.trans (GermKit.pay_reidx r2 v1).symm) (rx := rr) (payload_fromPayload _ _))
    have hi2 : ieval g i0 = germ rr.stage (fun k => v2 (rr k) (xv k)) :=
      germ_eq_of_pay_fixed (ieval_spec g i0
        (hIt.trans ((GermKit.g_reidx r1 _).symm.trans (GermKit.g_reidx r2 _).symm))
        (fixed_token ℤ r2.stage)
        (rf := ⟨r2.stage, id, le_rfl, Eventually.of_forall fun _ => rfl⟩)
        hp2 (rx := rr) (payload_fromPayload _ _))
    have heq := (he.choose_spec i0).symm.trans (hg i0)
    rw [hi1, hi2] at heq
    obtain ⟨k, hk⟩ := (germ_eq.mp heq).exists
    exact (hrr k).choose_spec hk
  change hsumArrInt he.choose = hsumArrInt g
  rw [hge]

/-- Positive part of a `G.Integer`. -/
def posZ (a : Hy ℤ) : Hy ℕ := hyMap Int.toNat a
def pos {G : Scale} (a : G.Integer) : Hy ℕ := posZ a.1

theorem pos_real {G : Scale} (a : G.Integer) :
    hnatToReal (pos a) = max (real a) 0 := by
  obtain ⟨j, av, ha⟩ := GermKit.g_surj ℤ (germEquiv ℤ a.1)
  have hae := eq_germ_of_g_int ha
  change hnatToReal (hyMap Int.toNat a.1) = max (hintToReal a.1) (std 0)
  rw [hae, hyMap_germ Int.toNat j av, hnatToReal_germ', hintToReal_germ', ← germ_const j (0 : ℝ)]
  have hmax : max (germ j (fun k => (av k : ℝ))) (germ j fun _ => (0 : ℝ)) =
      germ j (fun k => max (av k : ℝ) 0) := by
    by_cases h : germ j (fun k => (av k : ℝ)) ≤ germ j fun _ => (0 : ℝ)
    · rw [max_eq_right h]
      exact germ_eq.mpr (((hyPred₂_iff (· ≤ ·)).mp h).mono fun k hk => (max_eq_right hk).symm)
    · rw [max_eq_left (le_of_not_ge h)]
      have hgt : germ j (fun _ => (0 : ℝ)) ≤ germ j (fun k => (av k : ℝ)) := le_of_not_ge h
      exact germ_eq.mpr (((hyPred₂_iff (· ≤ ·)).mp hgt).mono fun k hk => (max_eq_left hk).symm)
  rw [hmax]
  exact germ_eq.mpr (Eventually.of_forall fun k => by
    dsimp only
    rw [show max (av k : ℝ) 0 = ((max (av k) 0 : ℤ) : ℝ) by rw [Int.cast_max, Int.cast_zero]]
    exact_mod_cast (show ((av k).toNat : ℤ) = max (av k) 0 by omega))

theorem mod_pos {G : Scale} (a : G.Integer) : G.Mod (hnatToReal (pos a)) := by
  rw [pos_real]
  have h0 : |max (real a) 0| ≤ |real a| := by
    rcases le_or_gt 0 (real a) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h.le, abs_zero]; exact abs_nonneg _
  exact Scale.mod_of_abs_le h0 a.real_mod

end Scale.Integer

end Conjectures.Bsd.OraclePlateProof.Bridge

end B04cIntegerSumAndHPerm
-- ===== end Conjectures.Bsd.OraclePlateProof.B04cIntegerSumAndHPerm =====
