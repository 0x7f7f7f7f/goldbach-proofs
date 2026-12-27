import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ShaFlags
import Conjectures.Bsd.PortNeutralUnitary.A22

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Slope.FlagLattice.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable (W : Coh) [W.Metric] {X : W.G.Ob}

structure RFlag (A : W.C.Ob) (x : X.Flag) : Prop where
  bundle : W.Bundle A
  eta : W.η.ob A = X
  simple : Simple x
  reg (t : ℝ) : W.Reg A (x.atCut t)
variable {W}

def Place.flagMod (v : W.Place) (A : W.C.Ob) (x : X.Flag) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨A⟩
  Classical.epsilon fun B =>
    v.Lat A B ∧
    W.d B = W.d A + v.weight * len x ∧
    ∀ ⦃l s : ℝ⦄, anchor l ≤ x → l ≤ s →
      W.Below (v.latticeOf l s A (v.winSpec l s A (x.atCut s))) B

structure FlagLatticeAPI (W : Coh) [W.Metric] [W.Strict] : Prop where
  bound {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place)
    {l u : ℝ} (le : l ≤ u) (lo : anchor l ≤ x) (hi : x ≤ anchor u) :
    v.Bound l u A (v.flagMod A x)
  lattice {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place) :
    v.Lat A (v.flagMod A x)
  d {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place) :
    W.d (v.flagMod A x) = W.d A + v.weight * len x
  integral {X Y : W.G.Ob} {A B} {x : X.Flag} {y : Y.Flag}
    (hx : W.RFlag A x) (hy : W.RFlag B y) (v : W.Place) {f} (hf : W.Integral A B f)
    (le : ∀ t, f.map (x.atCut t) ≤ y.atCut t) :
    W.Integral (v.flagMod A x) (v.flagMod B y) f
  mono {X : W.G.Ob} {A} {x y : X.Flag}
    (hx : W.RFlag A x) (hy : W.RFlag A y) (v : W.Place) (le : x ≤ y) :
    W.Below (v.flagMod A x) (v.flagMod A y)
  rTensor {X Y : W.G.Ob} {A B} {x : X.Flag} {y : Y.Flag}
    (hx : W.RFlag A x) (hy : W.RFlag B y) :
    W.RFlag (A * B) (X.tensorFlag Y x y)
  tensor {X Y : W.G.Ob} {A B} {x : X.Flag} {y : Y.Flag}
    (hx : W.RFlag A x) (hy : W.RFlag B y) (v : W.Place) :
    v.flagMod (A * B) (X.tensorFlag Y x y) = v.flagMod A x * v.flagMod B y
  rLine {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) {L} (hl : W.Line L) :
    W.RFlag (L * A) x
  line {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place) {L} (hl : W.Line L) :
    v.flagMod (L * A) x = L * v.flagMod A x
  rDil {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) {t : ℝ} (ht : 0 ≤ t) :
    W.RFlag A (dil t x)
  rShift {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (t : ℝ) :
    W.RFlag A (shift x t)
  scoreShift {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place) (t : ℝ) :
    v.flagMod A (shift x t) = v.shift t (v.flagMod A x)
  rInd {X : W.G.Ob} {A} (U : Set.Iic X.full) (h : W.Reg A (U : W.G.Cut))
    (e : W.η.ob A = X) : W.RFlag A (indic U)
  posInd {X : W.G.Ob} {A} (U : Set.Iic X.full) (h : W.Reg A (U : W.G.Cut))
    (e : W.η.ob A = X) (v : W.Place) {t : ℝ} (ht : 0 ≤ t) :
    v.flagMod A (dil t (indic U)) = v.shift t (v.modif t A (v.spec t A U))

class FlagLattice : Prop where
  api (W : Coh) [W.Metric] [W.Strict] : FlagLatticeAPI W
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C05.Geom.Push.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.ShaFiniteness
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped unitInterval ENNReal
variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {f : L → M} {c d : ℝ}
namespace Push
variable (p : Push c f)
include p

lemma cut_pushF (x : F L) (t : ℝ) : cut (pushF f x) t = f (cut x t) :=
  p.cut_push (X := F L) (Y := F M) x t

lemma pushF_mono : Monotone (pushF f) :=
  p.push_mono (X := F L) (Y := F M)

lemma pushF_zero : pushF f 0 = 0 :=
  p.push_zero (X := F L) (Y := F M)

lemma pushF_shift (x : F L) (s : ℝ) : pushF f (shift x s) = shift (pushF f x) s :=
  p.push_shift (X := F L) (Y := F M) x s

lemma pushF_anchor (s : ℝ) : pushF f (anchor s) = anchor s :=
  p.push_anchor (X := F L) (Y := F M) s

lemma pushF_indic (U : L) : pushF f (indic U) = indic (f U) :=
  p.push_ind (X := F L) (Y := F M) U

lemma pushF_dil (s : ℝ) (x : F L) : pushF f (dil s x) = dil s (pushF f x) :=
  p.push_dil (X := F L) (Y := F M) s x

lemma pushF_clip (x : F L) (a b : ℝ) : pushF f (clip x a b) = clip (pushF f x) a b :=
  p.push_clip (X := F L) (Y := F M) x a b

lemma gap_pushF_le (x y : F L) : gap (pushF f x) (pushF f y) ≤ c * gap x y :=
  p.gap_push_le (X := F L) (Y := F M) x y

lemma d1_pushF_le (x y : F L) : d1 (pushF f x) (pushF f y) ≤ c * d1 x y :=
  p.d1_push_le (X := F L) (Y := F M) x y

lemma call_pushF_le (x y : F L) (s : ℝ) :
    call (pushF f x) (pushF f y) s ≤ c * call x y s :=
  p.call_push_le (X := F L) (Y := F M) x y s

lemma dist_pushF_sq_le (x y : F L) : dist (pushF f x) (pushF f y) ^ 2 ≤ c * dist x y ^ 2 :=
  p.dist_push_sq_le (X := F L) (Y := F M) x y

lemma size_pushF_sq_le (x : F L) : size (pushF f x) ^ 2 ≤ c * size x ^ 2 :=
  p.size_push_sq_le (X := F L) (Y := F M) x

lemma lipschitz_pushF : LipschitzWith (Real.sqrt c).toNNReal (pushF f) :=
  p.lipschitz_push (X := F L) (Y := F M)

lemma continuous_pushF : Continuous (pushF f) :=
  p.continuous_push (X := F L) (Y := F M)

lemma pushF_comp {g : M → N} (q : Push d g) (x : F L) :
    pushF (g ∘ f) x = pushF g (pushF f x) :=
  p.push_comp (X := F L) (Y := F M) (Z := F N) q x

lemma pushF_chord {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) (t : I) :
    pushF f (chord x y t) = chord (pushF f x) (pushF f y) t :=
  p.push_chord (X := F L) (Y := F M) h t

lemma pushF_cadd {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) :
    pushF f (cadd x y) = cadd (pushF f x) (pushF f y) :=
  p.push_cadd (X := F L) (Y := F M) h
end Push
namespace Grade
variable (p : Grade c f)
include p

lemma marginal_pushF (x : F L) :
    displ 0 (pushF f x) = ENNReal.ofReal c • displ 0 x :=
  p.marginal_push (X := F L) (Y := F M) x

lemma len_pushF (x : F L) : len (pushF f x) = c * len x :=
  p.len_push (X := F L) (Y := F M) x

lemma size_pushF_sq (x : F L) : size (pushF f x) ^ 2 = c * size x ^ 2 :=
  p.size_push_sq (X := F L) (Y := F M) x

lemma le_pair_pushF (x y : F L) :
    c * pair x y ≤ pair (pushF f x) (pushF f y) :=
  p.le_pair_push (X := F L) (Y := F M) x y

lemma displ_pushF_of_dist {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) :
    displ (pushF f x) (pushF f y) = ENNReal.ofReal c • displ x y :=
  p.displ_push_of_dist (X := F L) (Y := F M) h
end Grade
namespace Embed
variable (p : Embed c f)
include p

lemma gap_pushF (x y : F L) :
    gap (pushF f x) (pushF f y) = c * gap x y :=
  p.gap_push (X := F L) (Y := F M) x y

lemma call_pushF (x y : F L) (s : ℝ) :
    call (pushF f x) (pushF f y) s = c * call x y s :=
  p.call_push (X := F L) (Y := F M) x y s

lemma displ_pushF (x y : F L) :
    displ (pushF f x) (pushF f y) = ENNReal.ofReal c • displ x y :=
  p.displ_push (X := F L) (Y := F M) x y

lemma dist_pushF_sq (x y : F L) :
    dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2 :=
  p.dist_push_sq (X := F L) (Y := F M) x y

lemma pair_pushF (x y : F L) :
    pair (pushF f x) (pushF f y) = c * pair x y :=
  p.pair_push (X := F L) (Y := F M) x y

lemma pushF_chord (x y : F L) (t : I) :
    pushF f (chord x y t) = chord (pushF f x) (pushF f y) t :=
  p.push_chord (X := F L) (Y := F M) x y t

lemma pushF_cadd (x y : F L) :
    pushF f (cadd x y) = cadd (pushF f x) (pushF f y) :=
  p.push_cadd (X := F L) (Y := F M) x y

lemma pushF_inf (x y : F L) :
    pushF f (x ⊓ y) = pushF f x ⊓ pushF f y :=
  p.push_inf (X := F L) (Y := F M) x y

lemma pushF_sup (x y : F L) :
    pushF f (x ⊔ y) = pushF f x ⊔ pushF f y :=
  p.push_sup (X := F L) (Y := F M) x y
end Embed
namespace RIso
variable (e : RIso L M)

lemma isometry_pushF : Isometry (pushF e) :=
  e.isometry_push (X := F L) (Y := F M)

lemma symm_pushF_pushF (x : F L) : pushF e.symm (pushF e x) = x :=
  e.symm_push_push (X := F L) (Y := F M) x

lemma pushF_symm_pushF (y : F M) : pushF e (pushF e.symm y) = y :=
  e.push_symm_push (X := F L) (Y := F M) y
end RIso

lemma pushF_id (x : F L) : pushF id x = x := push_id x

lemma Push.pushF_congr {g : L → M} (p : Push c f) (q : Push d g) {x y : F L}
    (h : ∀ t, f (cut x t) = g (cut y t)) : pushF f x = pushF g y :=
  cut_ext fun t => by rw [p.cut_pushF, q.cut_pushF, h]

lemma Simple.pushF {x : F L} (hx : Simple x) (p : Push c f) : Simple (pushF f x) :=
  hx.push p

lemma Levels.Supports.pushF {g : Levels} {x : F L}
    (hx : g.Supports x) (p : Push c f) : g.Supports (pushF f x) :=
  hx.push p

lemma Push.pushF_round (p : Push c f) (g : Levels) (x : F L) :
    pushF f (g.round x) = g.round (pushF f x) :=
  p.push_round (Y := F M) g x
variable {X : Type*} [Flags X]

def canonical (x : X) : F (Obj X) := push (X := X) id x

theorem cut_canonical (x : X) (t : ℝ) : cut (canonical x) t = cut x t :=
  Push.id.cut_push (X := X) (Y := F (Obj X)) x t

def canonicalEquiv (X : Type*) [Flags X] : X ≃o F (Obj X) where
  toFun := canonical
  invFun := push id
  left_inv := fun x => cut_ext fun t =>
    (Push.id.cut_push (X := F (Obj X)) (Y := X) (canonical x) t).trans (cut_canonical x t)
  right_inv := fun y => cut_ext fun t =>
    (cut_canonical (push (X := F (Obj X)) id y : X) t).trans
      (Push.id.cut_push (X := F (Obj X)) (Y := X) y t)
  map_rel_iff' := fun {x y} => by
    change canonical x ≤ canonical y ↔ _
    rw [le_iff_cut, le_iff_cut]
    simp only [cut_canonical]

theorem canonical_surjective : Function.Surjective (canonical (X := X)) :=
  (canonicalEquiv X).surjective

theorem canonical_injective : Function.Injective (canonical (X := X)) :=
  (canonicalEquiv X).injective

theorem isometry_canonical : Isometry (canonical (X := X)) :=
  RIso.isometry_push (X := X) (Y := F (Obj X)) (RIso.refl _)

theorem canonical_le_canonical {x y : X} : canonical x ≤ canonical y ↔ x ≤ y :=
  (canonicalEquiv X).le_iff_le

theorem canonical_zero :
    canonical (0 : X) = 0 :=
  Push.id.push_zero (X := X) (Y := F (Obj X))

theorem canonical_anchor (s : ℝ) :
    canonical (anchor s : X) = anchor s :=
  Push.id.push_anchor (X := X) (Y := F (Obj X)) s

theorem canonical_shift (x : X) (s : ℝ) :
    canonical (shift x s) = shift (canonical x) s :=
  Push.id.push_shift (X := X) (Y := F (Obj X)) x s

theorem canonical_clip (x : X) (a b : ℝ) :
    canonical (clip x a b) = clip (canonical x) a b :=
  Push.id.push_clip (X := X) (Y := F (Obj X)) x a b

theorem canonical_dil (s : ℝ) (x : X) :
    canonical (dil s x) = dil s (canonical x) :=
  Push.id.push_dil (X := X) (Y := F (Obj X)) s x

theorem canonical_ind (U : Obj X) :
    canonical (ind U : X) = indic U :=
  Push.id.push_ind (X := X) (Y := F (Obj X)) U

theorem canonical_inf (x y : X) :
    canonical (x ⊓ y) = canonical x ⊓ canonical y :=
  Embed.id.push_inf (X := X) (Y := F (Obj X)) x y

theorem canonical_sup (x y : X) :
    canonical (x ⊔ y) = canonical x ⊔ canonical y :=
  Embed.id.push_sup (X := X) (Y := F (Obj X)) x y

theorem canonical_cadd (x y : X) :
    canonical (cadd x y) = cadd (canonical x) (canonical y) :=
  Embed.id.push_cadd (X := X) (Y := F (Obj X)) x y

theorem canonical_chord (x y : X) (t : I) :
    canonical (chord x y t) = chord (canonical x) (canonical y) t :=
  Embed.id.push_chord (X := X) (Y := F (Obj X)) x y t

theorem gap_canonical (x y : X) :
    gap (canonical x) (canonical y) = gap x y :=
  (Embed.id.gap_push (X := X) (Y := F (Obj X)) x y).trans (one_mul _)

theorem pair_canonical (x y : X) :
    pair (canonical x) (canonical y) = pair x y :=
  (Embed.id.pair_push (X := X) (Y := F (Obj X)) x y).trans (one_mul _)

theorem len_canonical (x : X) :
    len (canonical x) = len x :=
  (Embed.id.toGrade.len_push (X := X) (Y := F (Obj X)) x).trans (one_mul _)

theorem displ_canonical (x y : X) :
    displ (canonical x) (canonical y) = displ x y := by
  simpa only [canonical, ENNReal.ofReal_one, one_smul] using
    Embed.id.displ_push (X := X) (Y := F (Obj X)) x y

theorem simple_canonical {x : X} : Simple (canonical x) ↔ Simple x := by
  unfold Simple
  rw [funext (cut_canonical x)]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.ShaFiniteness
end
end
end

-- C05.Geom.AtCut.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {C : Sheet} [C.Length] [C.Complete] {U : C.Cut} {X : C.Ob}

theorem Cut.rate_flag (U : C.Cut) : rate U.Flag = len U := rate_F (Set.Iic U)

theorem Ob.rate_flag (X : C.Ob) : rate X.Flag = X.rk := X.full.rate_flag

theorem atCut_zero (t : ℝ) : (0 : U.Flag).atCut t = if t ≤ 0 then U else ⊥ := by
  rw [F.atCut, cut_zero]; split <;> rfl

theorem atCut_anchor (a t : ℝ) :
    (anchor a : U.Flag).atCut t = if t ≤ a then U else ⊥ := by
  rw [F.atCut, cut_anchor]; split <;> rfl

theorem atCut_indic (A : Set.Iic U) (t : ℝ) :
    (indic A).atCut t = if t ≤ 0 then U else if t ≤ 1 then (A : C.Cut) else ⊥ := by
  rw [F.atCut, indic, cut_ind]
  split
  · rfl
  · split <;> rfl

theorem atCut_shift (x : U.Flag) (s t : ℝ) :
    (shift x s).atCut t = x.atCut (t - s) :=
  congrArg Subtype.val (cut_shift ..)

theorem atCut_clip (x : U.Flag) (a b t : ℝ) :
    (clip x a b).atCut t = if t ≤ a then U else if t ≤ b then x.atCut t else ⊥ := by
  rw [F.atCut, cut_clip]
  split
  · rfl
  · split <;> rfl

theorem atCut_dil {a : ℝ} (ha : 0 < a) (x : U.Flag) (t : ℝ) :
    (dil a x).atCut t = x.atCut (t / a) :=
  congrArg Subtype.val (cut_dil ha ..)

theorem atCut_inf (x y : U.Flag) (t : ℝ) :
    (x ⊓ y).atCut t = x.atCut t ⊓ y.atCut t :=
  congrArg Subtype.val (cut_inf x y t)

theorem atCut_sup (x y : U.Flag) (t : ℝ) :
    (x ⊔ y).atCut t = x.atCut t ⊔ y.atCut t :=
  congrArg Subtype.val (cut_sup x y t)

theorem Cut.ofCuts_eq {g : ℝ → C.Cut} {x : U.Flag} (h : ∀ t, g t = x.atCut t) :
    U.ofCuts g = x := by
  rw [funext h, Cut.ofCuts_atCut]

theorem Ob.ofCuts_eq {g : ℝ → C.Cut} {x : X.Flag} (h : ∀ t, g t = x.atCut t) :
    X.ofCuts g = x := Cut.ofCuts_eq h

theorem simple_iff_atCut {x : U.Flag} :
    Simple x ↔ (Set.range x.atCut).Finite := by
  have h : Set.range x.atCut = Subtype.val '' (Set.range (cut x) : Set (Set.Iic U)) :=
    Set.range_comp _ _
  rw [h, Set.finite_image_iff Subtype.val_injective.injOn]
  rfl

theorem atCut_pushF {M : Type*} [RankLat M] {f : M → Set.Iic U} {c : ℝ}
    (h : Push c f) (x : F M) (t : ℝ) :
    (pushF f x).atCut t = f (cut x t) :=
  congrArg Subtype.val (h.cut_pushF x t)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C05.Geom.Via.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete] {U : C.Cut} {V : D.Cut}
open scoped unitInterval

structure Via (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f U = V
  gap_f {A B} : A ≤ U → B ≤ U → Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap (f A) (f B) ≤ c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap A B
  eq (x) : F x = V.ofCuts fun t => f (x.atCut t)

structure ViaGrade (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends Via c f F where
  len_f {A} : A ≤ U → Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len (f A) = c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len A

structure ViaEmbed (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends ViaGrade c f F where
  inf_f {A B} : A ≤ U → B ≤ U → f (A ⊓ B) = f A ⊓ f B
variable {c : ℝ} {f : C.Cut → D.Cut} {F : U.Flag → V.Flag}
namespace Via
variable (h : Via c f F)
include h

theorem mono_f {A B} (ab : A ≤ B) (b : B ≤ U) : f A ≤ f B := by
  have k := h.gap_f (ab.trans b) b
  rw [gap_eq_zero.mpr ab, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

theorem le {A} (a : A ≤ U) : f A ≤ V :=
  (h.mono_f a le_rfl).trans h.top.le

def cutMap (A : Set.Iic U) : Set.Iic V :=
  ⟨f A, h.le A.2⟩

theorem push : Push c h.cutMap where
  nonneg := h.nonneg
  bot := Subtype.ext h.bot
  top := Subtype.ext h.top
  gap_le A B := h.gap_f A.2 B.2

theorem function_eq : F = pushF h.cutMap :=
  funext fun x => (h.eq x).trans <| Cut.ofCuts_eq fun t => by
    rw [atCut_pushF h.push]; rfl

theorem cut (x : U.Flag) (t : ℝ) : (F x).atCut t = f (x.atCut t) := by
  rw [h.function_eq, atCut_pushF h.push]
  rfl

theorem map_mono : Monotone F := by
  rw [h.function_eq]
  apply h.push.pushF_mono

theorem map_zero : F 0 = 0 := by
  rw [h.function_eq]
  apply h.push.pushF_zero

theorem map_shift (x : U.Flag) (s : ℝ) : F (shift x s) = shift (F x) s := by
  rw [h.function_eq]
  apply h.push.pushF_shift

theorem map_anchor (s : ℝ) : F (anchor s) = anchor s := by
  rw [h.function_eq]
  apply h.push.pushF_anchor

theorem map_dil (s : ℝ) (x : U.Flag) : F (dil s x) = dil s (F x) := by
  rw [h.function_eq]
  apply h.push.pushF_dil

theorem map_clip (x : U.Flag) (a b : ℝ) : F (clip x a b) = clip (F x) a b := by
  rw [h.function_eq]
  apply h.push.pushF_clip

theorem gap_map_le (x y : U.Flag) : gap (F x) (F y) ≤ c * gap x y := by
  rw [h.function_eq]
  apply h.push.gap_pushF_le

theorem d1_map_le (x y : U.Flag) : d1 (F x) (F y) ≤ c * d1 x y := by
  rw [h.function_eq]
  apply h.push.d1_pushF_le

theorem call_map_le (x y : U.Flag) (s : ℝ) :
    call (F x) (F y) s ≤ c * call x y s := by
  rw [h.function_eq]
  apply h.push.call_pushF_le

theorem dist_map_sq_le (x y : U.Flag) : dist (F x) (F y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [h.function_eq]
  apply h.push.dist_pushF_sq_le

theorem size_map_sq_le (x : U.Flag) : size (F x) ^ 2 ≤ c * size x ^ 2 := by
  rw [h.function_eq]
  apply h.push.size_pushF_sq_le

theorem lipschitz_map : LipschitzWith (Real.sqrt c).toNNReal F := by
  rw [h.function_eq]
  apply h.push.lipschitz_pushF

theorem continuous_map : Continuous F := by
  rw [h.function_eq]
  apply h.push.continuous_pushF

theorem map_chord {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) (t : I) :
    F (chord x y t) = chord (F x) (F y) t := by
  rw [h.function_eq] at e ⊢
  apply h.push.pushF_chord e

theorem map_cadd {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) :
    F (cadd x y) = cadd (F x) (F y) := by
  rw [h.function_eq] at e ⊢
  apply h.push.pushF_cadd e

theorem simple {x : U.Flag} (hx : Simple x) : Simple (F x) := by
  rw [h.function_eq]; exact hx.pushF h.push

theorem inCap {x : U.Flag} {a b : ℝ} (hx : InCap a b x) : InCap a b (F x) :=
  ⟨(h.map_anchor _).symm.le.trans (h.map_mono hx.1),
    (h.map_mono hx.2).trans (h.map_anchor _).le⟩

theorem map_indic {A : Set.Iic U} {B : Set.Iic V} (he : f A = B) :
    F (indic A) = indic B := by
  rw [h.function_eq, h.push.pushF_indic]
  exact congrArg indic (Subtype.ext he)
end Via
namespace ViaGrade
variable (h : ViaGrade c f F)
include h

theorem grade : Grade c h.cutMap where
  nonneg := h.nonneg
  top := h.push.top
  mono := fun _ B e => h.mono_f e B.2
  len_eq A := h.len_f A.2

theorem marginal_map (x : U.Flag) :
    displ 0 (F x) = ENNReal.ofReal c • displ 0 x := by
  rw [h.function_eq]
  apply h.grade.marginal_pushF

theorem len_map (x : U.Flag) : len (F x) = c * len x := by
  rw [h.function_eq]
  apply h.grade.len_pushF

theorem size_map_sq (x : U.Flag) : size (F x) ^ 2 = c * size x ^ 2 := by
  rw [h.function_eq]
  apply h.grade.size_pushF_sq

theorem le_pair_map (x y : U.Flag) :
    c * pair x y ≤ pair (F x) (F y) := by
  rw [h.function_eq]
  apply h.grade.le_pair_pushF

theorem displ_map_of_dist {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) :
    displ (F x) (F y) = ENNReal.ofReal c • displ x y := by
  rw [h.function_eq] at e ⊢
  apply h.grade.displ_pushF_of_dist e
end ViaGrade
namespace ViaEmbed
variable (h : ViaEmbed c f F)
include h

theorem embed : Embed c h.cutMap where
  toGrade := h.grade
  inf A B := Subtype.ext (h.inf_f A.2 B.2)

theorem gap_map (x y : U.Flag) :
    gap (F x) (F y) = c * gap x y := by
  rw [h.function_eq]
  apply h.embed.gap_pushF

theorem call_map (x y : U.Flag) (s : ℝ) :
    call (F x) (F y) s = c * call x y s := by
  rw [h.function_eq]
  apply h.embed.call_pushF

theorem displ_map (x y : U.Flag) :
    displ (F x) (F y) = ENNReal.ofReal c • displ x y := by
  rw [h.function_eq]
  apply h.embed.displ_pushF

theorem dist_map_sq (x y : U.Flag) :
    dist (F x) (F y) ^ 2 = c * dist x y ^ 2 := by
  rw [h.function_eq]
  apply h.embed.dist_pushF_sq

theorem pair_map (x y : U.Flag) :
    pair (F x) (F y) = c * pair x y := by
  rw [h.function_eq]
  apply h.embed.pair_pushF

theorem map_chord (x y : U.Flag) (t : I) :
    F (chord x y t) = chord (F x) (F y) t := by
  rw [h.function_eq]
  apply h.embed.pushF_chord

theorem map_cadd (x y : U.Flag) :
    F (cadd x y) = cadd (F x) (F y) := by
  rw [h.function_eq]
  apply h.embed.pushF_cadd

theorem map_inf (x y : U.Flag) :
    F (x ⊓ y) = F x ⊓ F y := by
  rw [h.function_eq]
  apply h.embed.pushF_inf

theorem map_sup (x y : U.Flag) :
    F (x ⊔ y) = F x ⊔ F y := by
  rw [h.function_eq]
  apply h.embed.pushF_sup
end ViaEmbed

theorem Via.dist_map_le (h : Via 1 f F) (x y : U.Flag) : dist (F x) (F y) ≤ dist x y :=
  le_of_sq_le_sq (by simpa only [one_mul] using h.dist_map_sq_le x y) dist_nonneg

theorem ViaEmbed.dist_map (h : ViaEmbed 1 f F) (x y : U.Flag) : dist (F x) (F y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((h.dist_map_sq x y).trans (one_mul _))

theorem ViaEmbed.isometry (h : ViaEmbed 1 f F) : Isometry F :=
  Isometry.of_dist_eq h.dist_map
variable {E : Sheet} [E.Length] [E.Complete] {W : E.Cut}
variable {d : ℝ} {g : D.Cut → E.Cut} {G : V.Flag → W.Flag}

theorem Via.comp (hg : Via d g G) (hf : Via c f F) :
    Via (d * c) (g ∘ f) (G ∘ F) where
  nonneg := mul_nonneg hg.nonneg hf.nonneg
  bot := (congrArg g hf.bot).trans hg.bot
  top := (congrArg g hf.top).trans hg.top
  gap_f a b := by
    rw [mul_assoc]
    exact (hg.gap_f (hf.le a) (hf.le b)).trans
      (mul_le_mul_of_nonneg_left (hf.gap_f a b) hg.nonneg)
  eq x := Eq.symm (Cut.ofCuts_eq fun t => by
    rw [Function.comp_apply, Function.comp_apply, hg.cut, hf.cut])

theorem ViaGrade.comp (hg : ViaGrade d g G) (hf : ViaGrade c f F) :
    ViaGrade (d * c) (g ∘ f) (G ∘ F) where
  toVia := hg.toVia.comp hf.toVia
  len_f a := by rw [Function.comp_apply, hg.len_f (hf.le a), hf.len_f a, mul_assoc]

theorem ViaEmbed.comp (hg : ViaEmbed d g G) (hf : ViaEmbed c f F) :
    ViaEmbed (d * c) (g ∘ f) (G ∘ F) where
  toViaGrade := hg.toViaGrade.comp hf.toViaGrade
  inf_f a b := (congrArg g (hf.inf_f a b)).trans (hg.inf_f (hf.le a) (hf.le b))

theorem viaEmbed_id (U : C.Cut) : ViaEmbed 1 id (id : U.Flag → U.Flag) where
  nonneg := zero_le_one
  bot := rfl
  top := rfl
  gap_f _ _ := by simp
  eq x := (Cut.ofCuts_atCut x).symm
  len_f _ := by simp
  inf_f _ _ := rfl

theorem Ob.Flag.via_rebase {X Y : C.Ob} (e : X = Y) :
    ViaEmbed 1 (fun x => x) (fun x : X.Flag => x.rebase Y) := by
  subst Y
  have h : (fun x : X.Flag => x.rebase X) = (fun x => x) :=
    funext fun x => Cut.ofCuts_atCut x
  rw [h]
  exact viaEmbed_id _
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Action.Measured.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

def Length.multiple (C : Sheet) [C.Length] (c : ℝ) : C.Charge where
  eval x := len x * c
  zero := by rw [Cut.len_bot, zero_mul]
  val x y := by rw [← add_mul, ← add_mul, len_val]
  map f x h := by
    have h' := (Length.charge C).map f h
    exact (add_mul _ _ _).symm.trans (congrArg (· * c) h')
namespace Map
variable {C D : Sheet} [C.Length]

def Measured (F : C.Map D) [F.PP] (q : D.Charge) (c : ℝ) : Prop :=
  F.Preserves (Length.multiple C c) q
namespace Measured
variable {F : C.Map D} [F.PP] {q : D.Charge} {c : ℝ} (h : F.Measured q c)

theorem of_obj [C.Reg] [F.ClosedSub]
    (h : ∀ X, F.Dom X → q.obj (F.ob X) = X.rk * c) :
    F.Measured q c := Preserves.of_obj h
include h

theorem obj {X} (d : F.Dom X) : q.obj (F.ob X) = X.rk * c :=
  Preserves.obj h d

theorem arr {f : C.Arr} (d : F.Dom f.src) (e : F.Dom f.tgt) :
    q.arr (F.arr f) = len f * c :=
  Preserves.arr h d e

theorem cut {X U} (d : F.Dom X) (u : U ≤ X.full) :
    q (F.cut U) = len U * c := h d u

theorem gap {X U V} (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    q.gap (F.cut U) (F.cut V) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap U V * c :=
  (Preserves.gap h d u v).trans (sub_mul _ _ _).symm

theorem d1 {X U V} (d : F.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    q.d1 (F.cut U) (F.cut V) = dist U V * c := by
  rw [Charge.d1, h.gap d u v, h.gap d v u, ← add_mul, Cut.dist_eq, d1_eq]

theorem reflects [C.Ranked] (hc : c ≠ 0) : F.Reflects where
  le_of d U V u v e := by
    have : Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap U V * c = 0 := by
      rw [← h.gap d u v, Charge.gap, inf_of_le_left e, sub_self]
    exact le_of_gap ((mul_eq_zero.mp this).resolve_right hc).le
omit h

theorem lp [D.Length] (h : F.Measured (Length.charge D) 1) : F.LengthPreserving where
  len_cut d u := (h.cut d u).trans (mul_one _)
end Measured
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C05.Geom.LinkFlag.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {C D : Sheet} [C.Length] [D.Length] {X : C.Ob} {Y : D.Ob}
variable {M : C.Map D} [M.PP] {c : ℝ}

structure ScaleLen (M : C.Map D) [M.PP] (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  len_cut {X U} : M.Dom X → U ≤ X.full → len (M.cut U) = c * len U

theorem scaleLen_one (M : C.Map D) [M.PP] [M.LengthPreserving] : M.ScaleLen 1 where
  nonneg := zero_le_one
  len_cut d u := (M.len_cut d u).trans (one_mul _).symm

theorem Measured.scaleLen (h : M.Measured (Length.charge D) c) (hc : 0 ≤ c) :
    M.ScaleLen c :=
  ⟨hc, fun d u => (h.cut d u).trans (mul_comm ..)⟩
namespace ScaleLen
variable (h : M.ScaleLen c)
include h

theorem measured : M.Measured (Length.charge D) c :=
  fun _ _ d u => (h.len_cut d u).trans (mul_comm ..)

theorem rk_ob (d : M.Dom X) : (M.ob X).rk = c * X.rk :=
  (h.measured.obj d).trans (mul_comm ..)

theorem len_arr {f : C.Arr} (d : M.Dom f.src) (e : M.Dom f.tgt) :
    len (M.arr f) = c * len f :=
  (h.measured.arr d e).trans (mul_comm ..)

theorem gap_cut {U V} (d : M.Dom X) (u : U ≤ X.full) (v : V ≤ X.full) :
    gap (M.cut U) (M.cut V) = c * gap U V :=
  (h.measured.gap d u v).trans (mul_comm ..)

theorem len_link (l : M.Link) {U} (u : U ≤ l.src.full) :
    len (l.cut U) = c * len U :=
  (Preserves.link h.measured l u).trans (mul_comm ..)

theorem rk_tgt (l : M.Link) : l.tgt.rk = c * l.src.rk :=
  (Preserves.link_obj h.measured l).trans (mul_comm ..)

theorem len_link_arr (l m : M.Link) {f : C.Arr} (hf : (Sheet.Arr.On f l.src m.src)) :
    len (l.arr m f) = c * len f :=
  (Preserves.link_arr h.measured l m hf).trans (mul_comm ..)

theorem gap_link (l : M.Link) {U} (u : U ≤ l.src.full) (V) :
    gap (l.cut U) (l.cut V) = c * gap U V := by
  rw [gap_eq, gap_eq, ← l.cut_inf, h.len_link l u,
    h.len_link l (inf_le_left.trans u), mul_sub]
end ScaleLen
variable [C.Complete] [D.Complete]

def Link.flagTo (l : M.Link) (Y : D.Ob) (x : X.Flag) : Y.Flag :=
  Y.ofCuts fun t => l.cut (x.atCut t)
namespace ScaleLen
variable (h : M.ScaleLen c)
include h

theorem via_flag (d : M.Dom X) : ViaEmbed c M.cut (M.flag X) where
  nonneg := h.nonneg
  bot := M.cut_bot
  top := M.cut_full d
  gap_f a b := (h.gap_cut d a b).le
  eq _ := rfl
  len_f := h.len_cut d
  inf_f := M.cut_inf d

theorem via_link (l : M.Link) : ViaEmbed c l.cut l.flag where
  nonneg := h.nonneg
  bot := l.cut_bot
  top := l.cut_full
  gap_f a _ := (h.gap_link l a _).le
  eq _ := rfl
  len_f := h.len_link l
  inf_f _ _ := l.cut_inf ..

theorem via_flagTo {l : M.Link} (s : l.src = X) (t : l.tgt = Y) :
    ViaEmbed c l.cut (l.flagTo Y : X.Flag → Y.Flag) := by
  subst X Y
  exact h.via_link l
end ScaleLen
variable [M.LengthPreserving]

theorem via_flag (d : M.Dom X) : ViaEmbed 1 M.cut (M.flag X) := M.scaleLen_one.via_flag d

theorem Link.via_flag (l : M.Link) : ViaEmbed 1 l.cut l.flag := M.scaleLen_one.via_link l
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- C05.Geom.LinkFlagEq.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
variable (M : C.Map D) [M.PP] {X : C.Ob}

theorem link_flagTo (d : M.Dom X) (x : X.Flag) :
    (M.link X).flagTo (M.ob X) x = M.flag X x :=
  congrArg (M.ob X).ofCuts (funext fun t => M.link_cut d (x.atCut_le t))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- C05.Geom.CylinderFlag.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
variable (X Y : C.Ob)

theorem scale_tensorRight [Y.FlatCylinder] : Y.tensorRight.ScaleLen Y.rk where
  nonneg := Y.rk_nonneg
  len_cut _ u := (Cut.len_mul u le_rfl).trans (mul_comm ..)

theorem scale_tensorLeft [X.FlatCylinder] : X.tensorLeft.ScaleLen X.rk where
  nonneg := X.rk_nonneg
  len_cut _ u := Cut.len_mul le_rfl u
variable [C.Complete]

theorem via_lFlag : ViaEmbed Y.rk (· * Y.full) (X.lFlag Y) := by
  let : C.FlatRects := ProductLength.flatRects
  exact Y.scale_tensorRight.via_flag (X := X) trivial

theorem via_rFlag : ViaEmbed X.rk (X.full * ·) (X.rFlag Y) := by
  let : C.FlatRects := ProductLength.flatRects
  exact X.scale_tensorLeft.via_flag (X := Y) trivial

theorem atCut_lFlag (x : X.Flag) (t : ℝ) :
    (X.lFlag Y x).atCut t = x.atCut t * Y.full := (X.via_lFlag Y).cut ..

theorem atCut_rFlag (y : Y.Flag) (t : ℝ) :
    (X.rFlag Y y).atCut t = X.full * y.atCut t := (X.via_rFlag Y).cut ..

@[simp] theorem tensorFlag_zero (x : X.Flag) :
    X.tensorFlag Y x 0 = X.lFlag Y x := by
  rw [tensorFlag, (X.via_rFlag Y).map_zero, cadd_zero]

@[simp] theorem zero_tensorFlag (y : Y.Flag) :
    X.tensorFlag Y 0 y = X.rFlag Y y := by
  rw [tensorFlag, (X.via_lFlag Y).map_zero, zero_cadd]

omit [C.ProductLength] in
theorem link_tensorRight_flagTo [Y.FlatCylinder] (x : X.Flag) :
    (Y.tensorRight.link X).flagTo (X * Y) x = X.lFlag Y x :=
  Y.tensorRight.link_flagTo trivial x

omit [C.ProductLength] in
theorem link_tensorLeft_flagTo [X.FlatCylinder] (y : Y.Flag) :
    (X.tensorLeft.link Y).flagTo (X * Y) y = X.rFlag Y y :=
  X.tensorLeft.link_flagTo trivial y
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
end
end
end

-- C05.Geom.Rect.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.ShaFiniteness
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

structure IsRect (r : L → M → N) : Prop where
  top : r ⊤ ⊤ = ⊤
  inf (u v : L) (x y : M) : r (u ⊓ v) (x ⊓ y) = r u x ⊓ r v y
  len (u : L) (v : M) : len (r u v) = len u * len v

def rectF (r : L → M → N) (x : F L) (y : F M) : F N :=
  cadd (pushF (r · ⊤) x) (pushF (r ⊤) y)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C05.Geom.RectAPI.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.ShaFiniteness Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
namespace IsRect
variable {r : L → M → N} (h : IsRect r)
include h

theorem total_eq : total N = total L * total M := by
  simpa only [h.top, total] using h.len ⊤ ⊤

theorem mono {a a' : L} {b b' : M} (ha : a ≤ a') (hb : b ≤ b') : r a b ≤ r a' b' := by
  rw [← inf_eq_left, ← h.inf, inf_eq_left.mpr ha, inf_eq_left.mpr hb]

theorem cross (a : L) (b : M) : r a ⊤ ⊓ r ⊤ b = r a b := by
  rw [← h.inf, inf_top_eq, top_inf_eq]

theorem flip : IsRect (fun b a => r a b) where
  top := h.top
  inf _ _ _ _ := h.inf ..
  len _ _ := (h.len ..).trans (mul_comm ..)

theorem embed_left : Embed (total M) (r · ⊤) where
  nonneg := total_nonneg _
  top := h.top
  mono _ _ ha := h.mono ha le_rfl
  len_eq a := (h.len ..).trans (mul_comm ..)
  inf a a' := by rw [← h.inf, inf_idem]

theorem embed_right : Embed (total L) (r ⊤) :=
  h.flip.embed_left
open MeasureTheory in
private theorem pair_left (x : F L) (z : F N) (c : ℝ)
    (hz : ∀ a : L, pair (indic (r a ⊤)) z = Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len a * c) :
    pair ((pushF (r · ⊤)) x) z = Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len x * c := by
  have ht : pair (indic ⊤) z = total L * c := by
    rw [← h.top]
    exact hz ⊤
  rw [← integral_layer_pair, len_eq_cut, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [layer, h.embed_left.toPush.cut_pushF]
  dsimp only
  rw [hz, ht, tailLen, sub_mul, ite_mul, zero_mul]
  rfl

theorem pair_push_push (x : F L) (y : F M) :
    pair ((pushF (r · ⊤)) x) ((pushF (r ⊤)) y) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len x * Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len y := by
  apply h.pair_left
  intro a
  rw [pair_comm, mul_comm]
  apply h.flip.pair_left
  intro b
  rw [pair_comm, pair_ind, h.cross, h.len, mul_comm]

theorem rotates_left (x x' : F L) (y : F M) :
    Rotates ((pushF (r · ⊤)) x) ((pushF (r · ⊤)) x') ((pushF (r ⊤)) y) := by
  rw [Rotates, ← h.embed_left.pushF_cadd, h.pair_push_push, h.pair_push_push,
    h.pair_push_push, len_cadd, add_mul]

theorem rotates_right (y y' : F M) (x : F L) :
    Rotates ((pushF (r ⊤)) y) ((pushF (r ⊤)) y') ((pushF (r · ⊤)) x) :=
  h.flip.rotates_left y y' x

theorem rotates_rectF (x x' : F L) (y y' : F M) :
    Rotates (rectF r x y) ((pushF (r · ⊤)) x') ((pushF (r ⊤)) y') := by
  have h₁ := (h.rotates_right y y' (cadd x x')).cycle.cycle
  rw [h.embed_left.pushF_cadd] at h₁
  rw [rectF, Rotates, move_cadd (h.rotates_left x x' y), h₁,
    h.rotates_left x x' y', (h.rotates_right y y' x).cycle.cycle]
  ring

theorem rectF_cadd (x x' : F L) (y y' : F M) :
    rectF r (cadd x x') (cadd y y') =
      cadd (rectF r x y) (rectF r x' y') := by
  rw [rectF, h.embed_left.pushF_cadd, h.embed_right.pushF_cadd]
  have h₁ := (h.rotates_right y y' (cadd x x')).cycle.cycle.assoc
  rw [h.embed_left.pushF_cadd] at h₁
  rw [← h₁, ← move_cadd (h.rotates_left x x' y)]
  exact (h.rotates_rectF x x' y y').assoc

theorem pair_rectF (x x' : F L) (y y' : F M) :
    pair (rectF r x y) (rectF r x' y') =
      total M * pair x x' + total L * pair y y' + Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len x * Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len y' + Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len x' * Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len y := by
  have hh := (h.rotates_rectF x x' y y').cycle
  rw [rectF] at hh
  rw [rectF, rectF, pair_comm, hh,
    pair_comm ((pushF (r · ⊤)) x'), pair_comm ((pushF (r ⊤)) y'), (h.rotates_left x' x y).cycle,
    (h.rotates_right y y' x).cycle.cycle, pair_comm ((pushF (r ⊤)) y),
    h.pair_push_push, h.pair_push_push, h.embed_left.pair_pushF, h.embed_right.pair_pushF]
  ring

theorem len_rectF (x : F L) (y : F M) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len (rectF r x y) = total M * Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len x + total L * Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len y := by
  rw [rectF, len_cadd, h.embed_left.len_pushF, h.embed_right.len_pushF]

theorem rectF_zero_right (x : F L) : rectF r x 0 = (pushF (r · ⊤)) x := by
  rw [rectF, h.embed_right.toPush.pushF_zero, cadd_zero]

theorem rectF_zero_left (y : F M) : rectF r 0 y = (pushF (r ⊤)) y := by
  rw [rectF, h.embed_left.toPush.pushF_zero, zero_cadd]

theorem rectF_zero : rectF r 0 0 = 0 := by
  rw [h.rectF_zero_left, h.embed_right.toPush.pushF_zero]

theorem dil_rectF (t : ℝ) (x : F L) (y : F M) :
    dil t (rectF r x y) = rectF r (dil t x) (dil t y) := by
  rw [rectF, dil_cadd, rectF, h.embed_left.toPush.pushF_dil, h.embed_right.toPush.pushF_dil]

theorem chord_rectF (x x' : F L) (y y' : F M) (t : unitInterval) :
    chord (rectF r x y) (rectF r x' y') t =
      rectF r (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, h.dil_rectF, h.dil_rectF, h.rectF_cadd]

theorem size_rectF_sq (x : F L) (y : F M) :
    size (rectF r x y) ^ 2 =
      total M * size x ^ 2 + total L * size y ^ 2 + 2 * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len x * Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len y) := by
  rw [rectF, size_sq_cadd, h.embed_left.size_pushF_sq, h.embed_right.size_pushF_sq,
    h.pair_push_push]

theorem dist_rectF_sq (x x' : F L) (y y' : F M) :
    dist (rectF r x y) (rectF r x' y') ^ 2 =
      total M * dist x x' ^ 2 + total L * dist y y' ^ 2 +
        2 * ((Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len x - Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len x') * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len y - Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len y')) := by
  rw [dist_sq_eq, h.size_rectF_sq, h.size_rectF_sq, h.pair_rectF, dist_sq_eq, dist_sq_eq]
  ring
section
variable {L' M' N' : Type*} [RankLat L'] [RankLat M'] [RankLat N']
  {r' : L' → M' → N'} (h' : IsRect r')
include h'

theorem pushF_rectF {f : L → L'} {g : M → M'} {k : N → N'} {a b : ℝ}
    (hf : Grade a f) (hg : Grade b g) (hk : Grade (a*b) k)
    (sq : ∀ A B, k (r A B) = r' (f A) (g B)) (x : F L) (y : F M) :
    pushF k (rectF r x y) = rectF r' (pushF f x) (pushF g y) := by
  have hx : pushF k ((pushF (r · ⊤)) x) = pushF (r' · ⊤) (pushF f x) := by
    refine cut_ext fun t => ?_
    rw [hk.toPush.cut_pushF, h.embed_left.toPush.cut_pushF, sq,
      h'.embed_left.toPush.cut_pushF, hf.toPush.cut_pushF, hg.top]
  have hy : pushF k ((pushF (r ⊤)) y) = pushF (r' ⊤) (pushF g y) := by
    refine cut_ext fun t => ?_
    rw [hk.toPush.cut_pushF, h.embed_right.toPush.cut_pushF, sq,
      h'.embed_right.toPush.cut_pushF, hg.toPush.cut_pushF, hf.top]
  rw [rectF, rectF, ← hx, ← hy]
  apply hk.toPush.pushF_cadd
  rw [dist_sq_eq, dist_sq_eq, hk.size_pushF_sq, hk.size_pushF_sq, hx, hy,
    h'.pair_push_push, h.pair_push_push, hf.len_pushF, hg.len_pushF]
  ring
end
section
variable {K R S : Type*} [RankLat K] [RankLat R] [RankLat S]
  {s : N → K → R} {r' : M → K → S} {s' : L → S → R}

theorem rectF_assoc (hs : IsRect s) (hr' : IsRect r') (hs' : IsRect s')
    (ha : ∀ U V W, s (r U V) W = s' U (r' V W))
    (x : F L) (y : F M) (z : F K) :
    rectF s (rectF r x y) z = rectF s' x (rectF r' y z) := by
  unfold rectF
  rw [hs.embed_left.pushF_cadd, hs'.embed_right.pushF_cadd,
    (hs.rotates_left _ _ _).assoc]
  congr 1
  · refine cut_ext fun t => ?_
    rw [hs.embed_left.toPush.cut_pushF, h.embed_left.toPush.cut_pushF, ha, hr'.top,
      hs'.embed_left.toPush.cut_pushF]
  · congr 1
    · refine cut_ext fun t => ?_
      rw [hs.embed_left.toPush.cut_pushF, h.embed_right.toPush.cut_pushF, ha,
        hs'.embed_right.toPush.cut_pushF, hr'.embed_left.toPush.cut_pushF]
    · refine cut_ext fun t => ?_
      rw [hs.embed_right.toPush.cut_pushF, hs'.embed_right.toPush.cut_pushF,
        hr'.embed_right.toPush.cut_pushF, ← ha, h.top]
end

theorem exists_maxFlat {X : Set (F L)} {Y : Set (F M)}
    (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F N), MaxFlat Z ∧ (∀ x ∈ X, (pushF (r · ⊤)) x ∈ Z) ∧ (∀ y ∈ Y, (pushF (r ⊤)) y ∈ Z) := by
  let W := {z | ∃ x ∈ X, ∃ y ∈ Y, rectF r x y = z}
  suffices hw : ConeFlat W by
    obtain ⟨Z,hsub,hZ⟩ := hw.exists_max
    exact ⟨Z,hZ, fun x hx => hsub ⟨x,hx,0,hY.zero_mem,h.rectF_zero_right _⟩,
      fun y hy => hsub ⟨0,hX.zero_mem,y,hy,h.rectF_zero_left _⟩⟩
  constructor
  · exact ⟨0,hX.zero_mem,0,hY.zero_mem,h.rectF_zero⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩ t
    exact ⟨_,hX.dil_mem hx t,_,hY.dil_mem hy t,(h.dil_rectF ..).symm⟩
  · rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨x',hx',y',hy',rfl⟩
    exact ⟨_,hX.cadd_mem hx hx',_,hY.cadd_mem hy hy',h.rectF_cadd ..⟩
  · rintro _ _ _ ⟨x,hx,y,hy,rfl⟩ ⟨x',hx',y',hy',rfl⟩ ⟨u,hu,v,hv,rfl⟩
    rw [← h.rectF_cadd,h.pair_rectF,h.pair_rectF,h.pair_rectF,hX.linear hx hx' hu,
      hY.linear hy hy' hv,len_cadd,len_cadd]
    ring
open MeasureTheory MeasurableSpace Set
section
omit h

private theorem pair_prod {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (he : ∀ a b c d : ℝ, κ ((Ici a ×ˢ Ici b) ×ˢ (Ici c ×ˢ Ici d)) =
        μ (Ici a ×ˢ Ici b) * ν (Ici c ×ˢ Ici d)) : κ = μ.prod ν := by
  let C : Set (Set ℝ) := range Ici
  let D := image2 (· ×ˢ ·) C C
  have s : IsCountablySpanning C := by
    refine ⟨fun n => Ici (-(n:ℝ)), fun _ => ⟨_,rfl⟩, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (-x)
    exact mem_iUnion_of_mem n (mem_Ici.mpr (neg_le.mp hn.le))
  have g := (borel_eq_generateFrom_Ici ℝ).symm
  have gd : generateFrom D = _ := generateFrom_eq_prod g g s s
  have pd : IsPiSystem D := isPiSystem_Ici.prod isPiSystem_Ici
  let span (u : Measure (ℝ × ℝ)) [IsFiniteMeasure u] : u.FiniteSpanningSetsIn D :=
    ⟨fun n => Ici (-(n:ℝ)) ×ˢ Ici (-(n:ℝ)), fun _ => mem_image2_of_mem ⟨_,rfl⟩ ⟨_,rfl⟩,
      fun _ => measure_lt_top .., eq_univ_of_forall fun x => by
        obtain ⟨n,hn⟩ := exists_nat_gt (-min x.1 x.2)
        exact mem_iUnion_of_mem n (le_min_iff.mp (neg_le.mp hn.le))⟩
  symm
  apply Measure.prod_eq_generateFrom gd gd pd pd (span μ) (span ν)
  rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ _ ⟨_,⟨c,rfl⟩,_,⟨d,rfl⟩,rfl⟩
  exact he ..

private def scores (x x' : F L) (ω : F L → ℝ) : ℝ × ℝ := (ω x, ω x')

private theorem mscores (x x' : F L) : Measurable (scores x x') :=
  (measurable_pi_apply x).prodMk (measurable_pi_apply x')
open Filter

private theorem pair_box {X : Set (F L)} {μ} (hX : MaxFlat X) (hμ : ScoreLaw X μ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) (a b : ℝ) :
    ind (X := F L) (cut x a ⊓ cut x' b) ∈ X ∧
    seen (cut x a ⊓ cut x' b) =ᵐ[μ] scores x x' ⁻¹' (Ici a ×ˢ Ici b) := by
  have hu := hX.cut_mem hx a
  have hv := hX.cut_mem hx' b
  exact ⟨hX.patch.inf_mem hu hv, (hμ.seen_inf hu hv).trans
    ((hμ.seen_cut hx a).inter (hμ.seen_cut hx' b))⟩

private theorem mass_box {X : Set (F L)} {μ} (hX : MaxFlat X) (hμ : ScoreLaw X μ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) (a b : ℝ) :
    μ.map (scores x x') (Ici a ×ˢ Ici b) =
      ENNReal.ofReal (Conjectures.Bsd.SeedC03.HeckeWeil.AR.Len.len (cut x a ⊓ cut x' b)) := by
  have := hμ.finite
  obtain ⟨hi,he⟩ := pair_box hX hμ hx hx' a b
  rw [Measure.map_apply (mscores ..) (measurableSet_Ici.prod measurableSet_Ici),
    ← measure_congr he, ← ofReal_measureReal, hμ.measure_seen hi, one_mul]
end

theorem quad_scores {X : Set (F L)} {μ} (hX : MaxFlat X) (hμ : ScoreLaw X μ)
    {Y : Set (F M)} {ν} (hY : MaxFlat Y) (hν : ScoreLaw Y ν)
    {Z : Set (F N)} {κ} (hZ : MaxFlat Z) (hκ : ScoreLaw Z κ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) (hl : (pushF (r · ⊤)) x ∈ Z) (hl' : (pushF (r · ⊤)) x' ∈ Z)
    {y y'} (hy : y ∈ Y) (hy' : y' ∈ Y) (hr : (pushF (r ⊤)) y ∈ Z) (hr' : (pushF (r ⊤)) y' ∈ Z) :
    κ.map (fun ω => ((ω ((pushF (r · ⊤)) x), ω ((pushF (r · ⊤)) x')), (ω ((pushF (r ⊤)) y), ω ((pushF (r ⊤)) y')))) =
      (μ.map (fun ω => (ω x, ω x'))).prod (ν.map (fun ω => (ω y, ω y'))) := by
  have := hμ.finite
  have := hν.finite
  have := hκ.finite
  let p := scores ((pushF (r · ⊤)) x) ((pushF (r · ⊤)) x')
  let q := scores ((pushF (r ⊤)) y) ((pushF (r ⊤)) y')
  change κ.map (fun ω => (p ω, q ω)) = (μ.map (scores x x')).prod (ν.map (scores y y'))
  apply pair_prod
  intro a b c d
  rw [Measure.map_apply ((mscores ..).prodMk (mscores ..))
      ((measurableSet_Ici.prod measurableSet_Ici).prod (measurableSet_Ici.prod measurableSet_Ici)),
    mass_box hX hμ hx hx', mass_box hY hν hy hy', ← ENNReal.ofReal_mul (len_nonneg _)]
  change κ (p ⁻¹' (Ici a ×ˢ Ici b) ∩ q ⁻¹' (Ici c ×ˢ Ici d)) = _
  obtain ⟨hlm,hle⟩ := pair_box hZ hκ hl hl' a b
  obtain ⟨hrm,hre⟩ := pair_box hZ hκ hr hr' c d
  rw [← measure_congr ((hκ.seen_inf hlm hrm).trans (hle.inter hre)), ← ofReal_measureReal,
    hκ.measure_seen (hZ.patch.inf_mem hlm hrm), one_mul]
  rw [h.embed_left.toPush.cut_pushF, h.embed_left.toPush.cut_pushF,
    h.embed_right.toPush.cut_pushF, h.embed_right.toPush.cut_pushF,
    ← h.embed_left.inf, ← h.embed_right.inf, h.cross, h.len]

omit h in
private theorem diff_map {X : Set (F L)} {μ} (hμ : ScoreLaw X μ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) :
    (μ.map (scores x x')).map (fun z => z.2 - z.1) = displ x x' := by
  rw [Measure.map_map (by fun_prop) (mscores ..)]
  simpa [Function.comp_def, scores] using hμ.map_diff hx hx'

theorem displ_rectF (x x' : F L) (y y' : F M) :
    displ (rectF r x y) (rectF r x' y') = (displ x x').conv (displ y y') := by
  obtain ⟨X,hX,hx,hx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨Y,hY,hy,hy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z,hZ,hL,hR⟩ := h.exists_maxFlat hX.flat hY.flat
  obtain ⟨μ,hμ⟩ := hX.scores
  obtain ⟨ν,hν⟩ := hY.scores
  obtain ⟨κ,hκ⟩ := hZ.scores
  have := hμ.finite
  have := hν.finite
  let f := fun ω => (scores ((pushF (r · ⊤)) x) ((pushF (r · ⊤)) x') ω, scores ((pushF (r ⊤)) y) ((pushF (r ⊤)) y') ω)
  have hf : Measurable f := (mscores ..).prodMk (mscores ..)
  have hfq : κ.map f = (μ.map (scores x x')).prod (ν.map (scores y y')) :=
    h.quad_scores hX hμ hY hν hZ hκ hx hx' (hL _ hx) (hL _ hx')
      hy hy' (hR _ hy) (hR _ hy')
  have he : κ.map (fun ω => ω (rectF r x' y') - ω (rectF r x y)) =
      displ (rectF r x y) (rectF r x' y') := by
    simpa [rectF] using hκ.map_diff (hZ.flat.cadd_mem (hL _ hx) (hR _ hy))
      (hZ.flat.cadd_mem (hL _ hx') (hR _ hy'))
  rw [← he, ← diff_map hμ hx hx', ← diff_map hν hy hy', Measure.conv,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← hfq, Measure.map_map (by fun_prop) hf, Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [hκ.ae_cadd (hL _ hx) (hR _ hy), hκ.ae_cadd (hL _ hx') (hR _ hy')] with ω e e'
  change ω _ - ω _ = (ω ((pushF (r · ⊤)) x') - ω ((pushF (r · ⊤)) x)) + (ω ((pushF (r ⊤)) y') - ω ((pushF (r ⊤)) y))
  rw [rectF, rectF, e, e']
  ring

theorem marginal_rectF (x : F L) (y : F M) :
    displ 0 (rectF r x y) = (displ 0 x).conv (displ 0 y) := by
  rw [← h.rectF_zero, h.displ_rectF]
end IsRect
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- C05.Geom.TensorFlag.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
variable (X Y : C.Ob)

def rectCut (U : Set.Iic X.full) (V : Set.Iic Y.full) : Set.Iic (X * Y).full :=
  ⟨U.1 * V.1, Cut.mul_le_full U.2 V.2⟩

theorem lFlag_eq_push : X.lFlag Y = pushF (X.rectCut Y · ⊤) :=
  (X.via_lFlag Y).function_eq

theorem rFlag_eq_push : X.rFlag Y = pushF (X.rectCut Y ⊤) :=
  (X.via_rFlag Y).function_eq

theorem tensorFlag_eq : X.tensorFlag Y = rectF (X.rectCut Y) := by
  funext x y
  rw [tensorFlag, rectF, lFlag_eq_push, rFlag_eq_push]

theorem tensorFlag_shift (x : X.Flag) (y : Y.Flag) (a b : ℝ) :
    X.tensorFlag Y (shift x a) (shift y b) = shift (X.tensorFlag Y x y) (a + b) := by
  rw [tensorFlag, (X.via_lFlag Y).map_shift, (X.via_rFlag Y).map_shift, cadd_shift, tensorFlag]

theorem tensorFlag_mono {x x' : X.Flag} {y y' : Y.Flag} (h : x ≤ x') (k : y ≤ y') :
    X.tensorFlag Y x y ≤ X.tensorFlag Y x' y' :=
  cadd_mono ((X.via_lFlag Y).map_mono h) ((X.via_rFlag Y).map_mono k)

theorem continuous_tensorFlag : Continuous (Function.uncurry (X.tensorFlag Y)) :=
  Continuous.cadd ((X.via_lFlag Y).continuous_map.comp continuous_fst)
    ((X.via_rFlag Y).continuous_map.comp continuous_snd)
variable [C.PureRects]

theorem isRect : IsRect (X.rectCut Y) where
  top := Subtype.ext (full_mul ..).symm
  inf u v x y := Subtype.ext (Cut.mul_inf_mul_cut u.2 v.2 x.2 y.2).symm
  len u v := Cut.len_mul u.2 v.2

theorem pair_cylinders (x : X.Flag) (y : Y.Flag) :
    pair (X.lFlag Y x) (X.rFlag Y y) = len x * len y := by
  simp only [lFlag_eq_push, rFlag_eq_push]
  exact (X.isRect Y).pair_push_push ..

theorem rotates_left (x x' : X.Flag) (y : Y.Flag) :
    Rotates (X.lFlag Y x) (X.lFlag Y x') (X.rFlag Y y) := by
  simp only [lFlag_eq_push, rFlag_eq_push]
  exact (X.isRect Y).rotates_left ..

theorem rotates_right (y y' : Y.Flag) (x : X.Flag) :
    Rotates (X.rFlag Y y) (X.rFlag Y y') (X.lFlag Y x) := by
  simp only [lFlag_eq_push, rFlag_eq_push]
  exact (X.isRect Y).rotates_right ..

theorem rotates_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) :
    Rotates (X.tensorFlag Y x y) (X.lFlag Y x') (X.rFlag Y y') := by
  simp only [lFlag_eq_push, rFlag_eq_push, tensorFlag_eq]
  exact (X.isRect Y).rotates_rectF ..

theorem tensorFlag_cadd (x x' : X.Flag) (y y' : Y.Flag) :
    X.tensorFlag Y (cadd x x') (cadd y y') =
      cadd (X.tensorFlag Y x y) (X.tensorFlag Y x' y') := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).rectF_cadd ..

theorem pair_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) :
    pair (X.tensorFlag Y x y) (X.tensorFlag Y x' y') =
      Y.rk * pair x x' + X.rk * pair y y' + len x * len y' + len x' * len y := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).pair_rectF ..

theorem len_tensorFlag (x : X.Flag) (y : Y.Flag) :
    len (X.tensorFlag Y x y) = Y.rk * len x + X.rk * len y := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).len_rectF ..

theorem dil_tensorFlag (t : ℝ) (x : X.Flag) (y : Y.Flag) :
    dil t (X.tensorFlag Y x y) = X.tensorFlag Y (dil t x) (dil t y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).dil_rectF ..

theorem chord_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) (t : unitInterval) :
    chord (X.tensorFlag Y x y) (X.tensorFlag Y x' y') t =
      X.tensorFlag Y (chord x x' t) (chord y y' t) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).chord_rectF ..

theorem size_tensorFlag_sq (x : X.Flag) (y : Y.Flag) :
    size (X.tensorFlag Y x y) ^ 2 =
      Y.rk * size x ^ 2 + X.rk * size y ^ 2 + 2 * (len x * len y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).size_rectF_sq ..

theorem dist_tensorFlag_sq (x x' : X.Flag) (y y' : Y.Flag) :
    dist (X.tensorFlag Y x y) (X.tensorFlag Y x' y') ^ 2 =
      Y.rk * dist x x' ^ 2 + X.rk * dist y y' ^ 2 +
        2 * ((len x - len x') * (len y - len y')) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).dist_rectF_sq ..

theorem displ_tensorFlag (x x' : X.Flag) (y y' : Y.Flag) :
    displ (X.tensorFlag Y x y) (X.tensorFlag Y x' y') = (displ x x').conv (displ y y') := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).displ_rectF ..

theorem marginal_tensorFlag (x : X.Flag) (y : Y.Flag) :
    displ 0 (X.tensorFlag Y x y) = (displ 0 x).conv (displ 0 y) := by
  simp only [tensorFlag_eq]
  exact (X.isRect Y).marginal_rectF ..
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
end
end
end

-- C03.Slope.RFlag.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Sheet.Ob.mul_le_tensorFlag {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
    [C.ProductLength] [C.Complete] (X Y : C.Ob) (x : X.Flag) (y : Y.Flag) (s t : ℝ) :
    x.atCut s * y.atCut t ≤ (X.tensorFlag Y x y).atCut (s+t) := by
  have h : (X.lFlag Y x).atCut s ⊓ (X.rFlag Y y).atCut t ≤
      (X.tensorFlag Y x y).atCut (s+t) :=
    inf_le_cut_cadd (X.lFlag Y x) (X.rFlag Y y) s t
  rw [atCut_lFlag, atCut_rFlag] at h
  apply le_trans _ h
  exact le_inf (mul_le_mul' le_rfl (y.atCut_le _)) (mul_le_mul' (x.atCut_le _) le_rfl)
namespace Coh
variable {W : Coh} [W.Metric] {X Y : W.G.Ob}
    {A B : W.C.Ob} {x : X.Flag} {y : Y.Flag}

lemma Bundle.rFlag_zero (a : W.Bundle A) (he : W.η.ob A = X) :
    W.RFlag A (0 : X.Flag) where
  bundle := a
  eta := he
  simple := simple_zero
  reg t := by
    subst X
    rw [atCut_zero]
    split
    · exact a.reg_full
    · exact a.reg_bot

lemma rFlag_indic (U : Set.Iic X.full) (h : W.Reg A U) (e : W.η.ob A = X) :
    W.RFlag A (indic U) where
  bundle := h.bundle
  eta := e
  simple := simple_ind _
  reg t := by
    subst X
    rw [atCut_indic]
    split_ifs
    · exact h.bundle.reg_full
    · exact h
    · exact h.bundle.reg_bot

lemma RFlag.dil (h : W.RFlag A x) {t : ℝ} (ht : 0 ≤ t) : W.RFlag A (dil t x) := by
  rcases ht.eq_or_lt with e | ht
  · subst t
    simpa using h.bundle.rFlag_zero h.eta
  exact ⟨h.bundle, h.eta, h.simple.dil _, fun s => by rw [atCut_dil ht]; exact h.reg _⟩

lemma RFlag.shift (h : W.RFlag A x) (t : ℝ) : W.RFlag A (shift x t) :=
  ⟨h.bundle, h.eta, h.simple.shift _, fun s => by rw [atCut_shift]; exact h.reg _⟩

private lemma basis (a : W.Bundle A) (he : W.η.ob A = X) :
    IsBasisLattice {U : Set.Iic X.full | W.Reg A U} where
  bot_mem := a.reg_bot
  top_mem := by subst X; exact a.reg_full
  supClosed := fun _ h _ k => Reg.sup h k
  infClosed := fun _ h _ k => Reg.inf h k

lemma RFlag.cadd (h : W.RFlag A x) {x' : X.Flag} (h' : W.RFlag A x') :
    W.RFlag A (cadd x x') := by
  have hh := SimpleOn.cadd (x := x) (y := x')
    ⟨h.simple, h.reg⟩ ⟨h'.simple, h'.reg⟩ (basis h.bundle h.eta).toIsSublattice
  exact ⟨h.bundle, h.eta, hh.simple, hh.mem⟩

lemma Bundle.dense_rFlag [W.Dense] (a : W.Bundle A) (he : W.η.ob A = X) :
    Base.SetDense {x : X.Flag | W.RFlag A x} := by
  subst X
  have d : Base.SetDense {U : Set.Iic (W.η.ob A).full | W.Reg A U} := by
    rw [Base.SetDense, Subtype.dense_iff]
    intro U le
    have h := Dense.visible (show W.Host A U from ⟨a, le⟩)
    refine closure_mono ?_ h.mem_closure
    exact fun X (h : W.Reg A X) => ⟨⟨X,h.le⟩, h, rfl⟩
  refine ((basis a rfl).dense_simpleOn (X := (W.η.ob A).Flag) d).mono ?_
  exact fun x hx => ⟨a, rfl, hx.1, hx.2⟩
variable [W.Strict]

lemma RFlag.lFlag (h : W.RFlag A x) (b : W.Bundle B) (he : W.η.ob B = Y) :
    W.RFlag (A * B) (X.lFlag Y x) where
  bundle := h.bundle.mul b
  eta := by rw [W.η.ob_mulT, h.eta, he]
  simple := (X.via_lFlag Y).simple h.simple
  reg t := by subst Y; rw [Ob.atCut_lFlag]; exact (h.reg t).mul b.reg_full

lemma RFlag.rFlag (h : W.RFlag B y) (a : W.Bundle A) (he : W.η.ob A = X) :
    W.RFlag (A * B) (X.rFlag Y y) where
  bundle := a.mul h.bundle
  eta := by rw [W.η.ob_mulT, he, h.eta]
  simple := (X.via_rFlag Y).simple h.simple
  reg t := by subst X; rw [Ob.atCut_rFlag]; exact a.reg_full.mul (h.reg t)

lemma RFlag.tensor (h : W.RFlag A x) (k : W.RFlag B y) :
    W.RFlag (A * B) (X.tensorFlag Y x y) :=
  (h.lFlag k.bundle k.eta).cadd (k.rFlag h.bundle h.eta)
end Coh
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- C03.Slope.Grid.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.ShaFiniteness.Levels
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X] {x : X}

lemma Simple.levels_cap (hx : Simple x) {a b : ℝ} (hab : a ≤ b) (h : InCap a b x) :
    ∃ g : Levels, g.lo = a ∧ g.hi = b ∧ g.Supports x := by
  obtain ⟨g,hg⟩ := hx.levels
  let S := insert a (insert b (range g ∩ Icc a b))
  have sub : S ⊆ Icc a b :=
    insert_subset_iff.mpr ⟨left_mem_Icc.mpr hab,
      insert_subset_iff.mpr ⟨right_mem_Icc.mpr hab, inter_subset_right⟩⟩
  have fin : S.Finite := (((finite_range _).inter_of_left _).insert b).insert a
  obtain ⟨k,hk⟩ := Levels.exists_range fin (insert_nonempty ..)
  have mem (i) : k i ∈ S := hk ▸ mem_range_self i
  obtain ⟨i,hi⟩ : a ∈ range k := by rw [hk]; exact Or.inl rfl
  obtain ⟨j,hj⟩ : b ∈ range k := by rw [hk]; exact Or.inr (Or.inl rfl)
  refine ⟨k,
    le_antisymm ((k.lo_le i).trans_eq hi) (sub (mem 0)).1,
    le_antisymm (sub (mem _)).2 (hj ▸ k.le_hi j), ?_⟩
  intro s t eq
  have low : s ≤ a ↔ t ≤ a := by rw [← hi]; exact eq i
  have high : s ≤ b ↔ t ≤ b := by rw [← hj]; exact eq j
  by_cases la : s ≤ a
  · rw [h.cut_top la, h.cut_top (low.mp la)]
  by_cases lb : s ≤ b
  swap
  · rw [h.cut_bot (not_le.mp lb), h.cut_bot (not_le.mp (mt high.mpr lb))]
  apply hg
  intro p
  rcases le_total (g p) a with e | e
  · exact iff_of_false (fun l => la (l.trans e)) (fun l => la (low.mpr (l.trans e)))
  rcases le_total b (g p) with f | f
  · exact iff_of_true (lb.trans f) ((high.mp lb).trans f)
  obtain ⟨p',he⟩ : g p ∈ range k := by
    rw [hk]
    exact Or.inr (Or.inr ⟨mem_range_self p, e, f⟩)
  rw [← he]
  exact eq p'
namespace Levels
variable (g : Levels) {c : ℝ}

def scale (hc : 0 < c) : Levels where
  n := g.n
  val i := c * g i
  strictMono _ _ h := mul_lt_mul_of_pos_left (g.strictMono h) hc

lemma scale_val (hc : 0 < c) (i : Fin (g.n+1)) :
    g.scale hc i = c * g i := rfl

lemma jump_scale (hc : 0 < c) (i : Fin g.n) :
    (g.scale hc).jump i = c * g.jump i :=
  (mul_sub ..).symm

omit [CutTheory X] [ScoreTheory X] in
lemma Supports.scale {g} (h : Levels.Supports g x) (hc : 0 < c) :
    (g.scale hc).Supports (dil c x) := by
  intro s t eq
  rw [cut_dil hc, cut_dil hc]
  apply h
  intro i
  rw [div_le_iff₀' hc, div_le_iff₀' hc]
  exact eq i
end Levels
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.ShaFiniteness
end
end
end

-- C03.Loc.PanelDefs.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place

noncomputable def panel {W : Coh} (v : W.Place) (l u : ℝ)
    (A : W.C.Ob) (X : W.G.Cut) : W.C.Ob :=
  v.latticeOf l u A (v.winSpec l u A X)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- C03.Loc.WinSpec.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Coh.Place.Dom
open Conjectures.Bsd.SeedC03.Coh.Reg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace Place.Dom
variable {W : Coh} [W.Strict] {v : W.Place}
  {A B : W.C.Ob} {X Y : W.G.Cut}

theorem up_spec {h k} (x : v.Dom A X) (p : 0 ≤ h) (s : h ≤ k) :
    (v.up h k A).comap (v.spec k A X) = v.shiftCut (h-k) (v.spec h A X) := by
  have q := p.trans s
  have p' := sub_nonneg.mpr s
  have le : v.shiftCut (h-k) (v.spec h A X) ≤ (v.up h k A).comap (v.spec k A X) := by
    have t := (x.shift v (-(k-h))).map_spec q x (v.incoming_on (k-h) A)
      (by rw [v.eta_incoming p', map_id]; exact inf_le_left)
    rw [redArr_incoming, x.spec_shift q, ← v.up_down p s, neg_sub,
      map_comp, ← shiftCut_map, x.down_spec p s] at t
    (focus (rewrite [map_le_iff_le_comap] at t; rotate_left; exact Eq.mpr (congrArg (fun x => v.shiftCut (h - k) (v.spec h A X) ≤ x.full) (src_up v h k A)) (shiftCut_le_full v (h - k) (spec_le x p)); try with_reducible rfl))
    exact t
  symm
  by_contra ne
  have tor := v.tor_red p A
  have t := (tor.shift v (h-k)).strict.mono_lt (by exact le_trans (comap_le_full (v.up h k A) (v.spec k A X)) (Eq.mpr (congrArg (fun x => x.full ≤ (v.shift (h - k) (v.red h A)).full) (src_up v h k A)) (le_refl (v.shift (h - k) (v.red h A)).full))) (le.lt_of_ne ne)
  rw [tor.charge_shiftCut v _ (x.spec_le p), x.charge_spec p,
      W.charge.comap_mono_arr (v.mono_up p s x.bundle),
      (v.exact_up_down p s A).eq, inf_comm] at t
  have e := W.charge.map (v.down k (k-h) A) (U := v.spec k A X) (by exact le_trans (spec_le x q) (Eq.mpr (congrArg (fun x => (v.red k A).full ≤ x.full) (src_down v k (k - h) A)) (le_refl (v.red k A).full)))
  rw [x.down_spec p' (sub_le_self _ p), x.charge_spec p', x.charge_spec q] at e
  linarith only [t, e]
variable {l m u : ℝ} (x : v.Dom A X)
include x

theorem winSpec_eq_spec (p : l ≤ u) :
    v.winSpec l u A X = v.spec (u-l) (v.shift u A) X :=
  (x.spec_shift (sub_nonneg.mpr p) v u).symm

theorem winSpec_le (p : l ≤ u) :
    v.winSpec l u A X ≤ (v.win l u A).full :=
  v.shiftCut_le_full u (x.spec_le (sub_nonneg.mpr p))

theorem charge_winSpec (p : l ≤ u) :
    W.charge (v.winSpec l u A X) = v.weight * (u-l) * len X := by
  rw [x.winSpec_eq_spec p, (x.shift v u).charge_spec (sub_nonneg.mpr p)]

theorem winDown_winSpec (p : l ≤ m) (q : m ≤ u) :
    (v.winDown l m u A).map (v.winSpec l u A X) = v.winSpec m u A X := by
  rw [winDown_eq_down, x.winSpec_eq_spec (p.trans q), x.winSpec_eq_spec q]
  exact (x.shift v u).down_spec (sub_nonneg.mpr q) (sub_le_sub_left p u)

theorem winUp_winSpec (p : l ≤ m) (q : m ≤ u) :
    (v.winUp l m u A).comap (v.winSpec l u A X) = v.winSpec l m A X := by
  unfold winUp winSpec
  rw [← shiftCut_comap, x.up_spec (sub_nonneg.mpr p) (sub_le_sub_right q l),
      ← shiftCut_add, show u + (m - l - (u - l)) = m by ring]

theorem winSpec_mono (p : l ≤ u) (y : v.Dom A Y) (le : X ≤ Y) :
    v.winSpec l u A X ≤ v.winSpec l u A Y :=
  v.shiftCut_mono u (x.mono (sub_nonneg.mpr p) y le)

theorem map_winSpec (p : l ≤ u) (y : v.Dom B Y) {f : W.C.Arr}
    (hf : (Sheet.Arr.On f A B)) (le : (W.η.arr f).map X ≤ Y) :
    (v.winArr l u f).map (v.winSpec l u A X) ≤ v.winSpec l u B Y := by
  unfold winArr winSpec
  rw [← shiftCut_map]
  exact v.shiftCut_mono u (x.map_spec (sub_nonneg.mpr p) y hf le)

theorem winSpec_shift (p : l ≤ u) (w : W.Place) (t) :
    v.winSpec l u (w.shift t A) X = w.shiftCut t (v.winSpec l u A X) := by
  unfold winSpec
  rw [x.spec_shift (sub_nonneg.mpr p), shiftCut_comm]

theorem winSpec_mul_winSpec (p : l ≤ u) (y : v.Dom B Y)
    {l' u'} (e : u'-l' = u-l) :
    v.winSpec l u A X * v.winSpec l' u' B Y =
      v.winSpec (l+u') (u+u') (A * B) (X * Y) := by
  unfold winSpec
  rw [shiftCut_mul_shiftCut, e, add_sub_add_right_eq_sub, x.spec_mul (sub_nonneg.mpr p) y]

theorem winSpec_mul_full (p : l ≤ u) (b : W.Bundle B) :
    v.winSpec l u (A * B) (X * (W.η.ob B).full) = v.winSpec l u A X * B.full := by
  unfold winSpec
  rw [x.spec_mul_full (sub_nonneg.mpr p) b, shiftCut_mul]

theorem winSpec_full_mul (p : l ≤ u) (b : W.Bundle B) :
    v.winSpec l u (B * A) ((W.η.ob B).full * X) = B.full * v.winSpec l u A X := by
  unfold winSpec
  rw [x.spec_full_mul (sub_nonneg.mpr p) b, mul_shiftCut]

theorem gap_winSpec_le (p : l ≤ u) (y : v.Dom A Y) :
    W.charge.gap (v.winSpec l u A X) (v.winSpec l u A Y) ≤
      v.weight * (u-l) * gap X Y := by
  rw [x.winSpec_eq_spec p, y.winSpec_eq_spec p]
  exact (x.shift v u).gap_spec_le (sub_nonneg.mpr p) (y.shift v u)
end Place.Dom
namespace Place
variable {W : Coh} (v : W.Place) {l u : ℝ}

theorem shiftCut_winSpec (l u t) (A X) :
    v.shiftCut t (v.winSpec l u A X) = v.winSpec (l+t) (u+t) A X := by
  unfold winSpec
  rw [← shiftCut_add, add_sub_add_right_eq_sub, add_comm t u]

theorem winSpec_neg_zero (h) (A X) :
    v.winSpec (-h) 0 A X = v.spec h A X := by
  simp [winSpec]
variable [W.Strict] {A : W.C.Ob}

theorem winSpec_bot (p : l ≤ u) (a : W.Bundle A) : v.winSpec l u A ⊥ = ⊥ := by
  rw [winSpec, spec_bot v (sub_nonneg.mpr p) a, shiftCut_bot]

theorem winSpec_full (p : l ≤ u) (a : W.Bundle A) :
    v.winSpec l u A (W.η.ob A).full = (v.win l u A).full := by
  rw [winSpec, spec_full v (sub_nonneg.mpr p) a, shiftCut_full, win]
end Place
namespace Reg
variable {W : Coh} [W.Strict] {A : W.C.Ob} {X : W.G.Cut}
variable (x : W.Reg A X) (v : W.Place) {l u : ℝ}
include x

theorem winSpec_eq_proj (p : l ≤ u) :
    v.winSpec l u A X = (v.winProj l u A).map (W.sat (v.shift u A) X) := by
  rw [(x.dom v).winSpec_eq_spec p, v.winProj_eq_reduce]
  exact (x.shift v u).spec_eq_reduce v (sub_nonneg.mpr p)

theorem shortExact_win (l u) :
    ShortExact (v.winArr l u (W.inc A X)) (v.winArr l u (W.proj A X)) :=
  (v.shortExact_shiftArr u).mpr (x.shortExact_red v _)

theorem mono_win_inc (l u) : (v.winArr l u (W.inc A X)).Mono :=
  (x.shortExact_win v l u).mono

theorem im_win_inc (p : l ≤ u) :
    (v.winArr l u (W.inc A X)).im = v.winSpec l u A X := by
  rw [Place.winArr, ← v.shiftCut_im, x.im_red_inc v (sub_nonneg.mpr p), Place.winSpec]

theorem ker_win_proj (p : l ≤ u) :
    (v.winArr l u (W.proj A X)).ker = v.winSpec l u A X :=
  (x.shortExact_win v l u).eq.symm.trans (x.im_win_inc v p)
end Reg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.RatMul.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Rational
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {f g : W.G.Arr}
namespace Rational
variable (h : W.Rational A B f)
include h
section
variable (k : W.Rational C D g)
include k

theorem mul : W.Rational (A * C) (B * D) (f * g) :=
  (h.below.mul k.below).rational (h.integral.mul k.integral)

theorem below_domain_mul :
    W.Below (W.domain A B f * W.domain C D g) (W.domain (A * C) (B * D) (f * g)) :=
  (h.below.mul k.below).below_domain (h.integral.mul k.integral)

theorem pole_mul :
    W.pole (A * C) (B * D) (f * g) ≤ W.r A * W.pole C D g + W.pole A B f * W.r C := by
  refine ((h.below.mul k.below).pole_le (h.integral.mul k.integral)).trans_eq ?_
  rw [W.d_mul h.left, W.d_mul h.below.left, h.below.r, k.below.r, h.pole_eq, k.pole_eq]
  ring
end

private theorem sat_graph' :
    W.Saturated ((Sheet.HasPlus.plus A B))
      ((W.incl (W.domain A B f) A).pair (W.lift (W.domain A B f) B f)).im :=
  h.sat_graph ▸ h.graph.saturated
variable (c : W.Bundle C)
include c

theorem domain_mul_id :
    W.domain (A * C) (B * C) (f * (W.η.ob C).id) = W.domain A B f * C := by
  have i := W.integral_id c
  apply (h.below.mul c.below).domain_eq (h.integral.mul i)
  (focus (rewrite [h.below.incl_mul c.below, W.incl_self c, h.integral.lift_mul i, W.lift_id c,
    ← Ob.plusMul_pair (show _ = A by exact tgt_incl_bundle W (W.domain A B f) A) (show _ = B by exact tgt_lift W (W.domain A B f) B f) (show _ = C by exact Ob.tgt_id C),
    Arr.im_comp, Arr.im_mul, Ob.im_id]; rotate_left; exact Eq.trans (src_incl_bundle W (W.domain A B f) A) (Eq.symm (src_lift W (W.domain A B f) B f)); try with_reducible rfl))
  exact (h.sat_graph'.mul_full c).map_of_iso (by exact Arr.on_iff.mpr ⟨Ob.src_plusMul A B C, Ob.tgt_plusMul A B C⟩) (by exact Ob.iso_plusMul A B C)

theorem domain_id_mul :
    W.domain (C * A) (C * B) ((W.η.ob C).id * f) = C * W.domain A B f := by
  have i := W.integral_id c
  apply (c.below.mul h.below).domain_eq (i.mul h.integral)
  (focus (rewrite [c.below.incl_mul h.below, W.incl_self c, i.lift_mul h.integral, W.lift_id c,
    ← Ob.mulPlus_pair (show _ = A by exact tgt_incl_bundle W (W.domain A B f) A) (show _ = B by exact tgt_lift W (W.domain A B f) B f) (show _ = C by exact Ob.tgt_id C),
    Arr.im_comp, Arr.im_mul, Ob.im_id]; rotate_left; exact Eq.trans (src_incl_bundle W (W.domain A B f) A) (Eq.symm (src_lift W (W.domain A B f) B f)); try with_reducible rfl))
  exact (h.sat_graph'.full_mul c).map_of_iso (by exact Arr.on_iff.mpr ⟨Ob.src_mulPlus C A B, Ob.tgt_mulPlus C A B⟩) (by exact Ob.iso_mulPlus C A B)

theorem pole_mul_id :
    W.pole (A * C) (B * C) (f * (W.η.ob C).id) = W.pole A B f * W.r C := by
  rw [(h.mul (W.integral_id c).rational).pole_eq, h.domain_mul_id c, h.pole_eq,
    W.d_mul h.left, W.d_mul h.below.left, h.below.r]
  ring

theorem pole_id_mul :
    W.pole (C * A) (C * B) ((W.η.ob C).id * f) = W.r C * W.pole A B f := by
  rw [((W.integral_id c).rational.mul h).pole_eq, h.domain_id_mul c, h.pole_eq,
    W.d_mul c, W.d_mul c, h.below.r]
  ring

theorem integral_mul_id (ne : W.r C ≠ 0) :
    W.Integral (A * C) (B * C) (f * (W.η.ob C).id) ↔ W.Integral A B f := by
  rw [← (h.mul (W.integral_id c).rational).pole_zero_iff, h.pole_mul_id c,
    mul_eq_zero, or_iff_left ne, h.pole_zero_iff]

theorem integral_id_mul (ne : W.r C ≠ 0) :
    W.Integral (C * A) (C * B) ((W.η.ob C).id * f) ↔ W.Integral A B f := by
  rw [← ((W.integral_id c).rational.mul h).pole_zero_iff, h.pole_id_mul c,
    mul_eq_zero, or_iff_right ne, h.pole_zero_iff]
end Rational
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.FormsOps.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Below
open Conjectures.Bsd.SeedC03.Coh.Comm
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} [W.Strict] {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}
namespace Below

theorem meet_eq (h : W.Below C A) (k : W.Below C B)
    (le : W.d A - W.formGap A B ≤ W.d C) : W.meet A B = C :=
  Eq.symm ((h.meet k).eq_of_d (by rwa [(h.comm_right k).d_meet]))

theorem join_eq (h : W.Below A C) (k : W.Below B C)
    (le : W.d C ≤ W.d B + W.formGap A B) : W.join A B = C :=
  (h.join k).eq_of_d (by rwa [(h.comm_left k).d_join])
end Below
namespace Comm
variable (h : W.Comm A B)
include h
section
variable (k : W.Comm C D)
include k

theorem plus : W.Comm ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) := by
  constructor
  rw [W.η.ob_plusT, ← Arr.id_plus_id]
  exact h.toRational.plus k.toRational

theorem gap_plus : W.formGap ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) = W.formGap A B + W.formGap C D := by
  rw [Coh.formGap,W.η.ob_plusT, ← Arr.id_plus_id]
  exact h.pole_plus k.toRational

theorem dist_plus : W.formDist ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) = W.formDist A B + W.formDist C D := by
  unfold Coh.formDist
  rw [h.gap_plus k, h.symm.gap_plus k.symm]
  ring

theorem meet_plus :
    W.meet ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) = (Sheet.HasPlus.plus (W.meet A B) (W.meet C D)) := by
  rw [← (h.plus k).domain_eq, W.η.ob_plusT, ← Arr.id_plus_id, h.domain_plus k.toRational,
    h.domain_eq, k.domain_eq]

theorem join_plus :
    W.join ((Sheet.HasPlus.plus A C)) ((Sheet.HasPlus.plus B D)) = (Sheet.HasPlus.plus (W.join A B) (W.join C D)) := by
  apply (h.join_left.plus k.join_left).join_eq (h.join_right.plus k.join_right)
  rw [W.d_plus, W.d_plus, h.d_join, k.d_join, h.gap_plus k]
  exact le_of_eq (by ring)

theorem mul : W.Comm (A * C) (B * D) := by
  constructor
  rw [W.η.ob_mulT, Ob.id_mul]
  exact h.toRational.mul k.toRational

theorem gap_mul_le :
    W.formGap (A * C) (B * D) ≤ W.r A * W.formGap C D + W.formGap A B * W.r C := by
  rw [Coh.formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_mul k.toRational

theorem dist_mul_le :
    W.formDist (A * C) (B * D) ≤ W.r A * W.formDist C D + W.formDist A B * W.r C :=
  (add_le_add (h.gap_mul_le k) (h.symm.gap_mul_le k.symm)).trans_eq (by
    rw [h.r, k.r]; unfold Coh.formDist; ring)
end
section
variable (c : W.Bundle C)
include c

theorem gap_mul_right :
    W.formGap (A * C) (B * C) = W.formGap A B * W.r C := by
  rw [Coh.formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_mul_id c

theorem gap_mul_left :
    W.formGap (C * A) (C * B) = W.r C * W.formGap A B := by
  rw [Coh.formGap,W.η.ob_mulT, Ob.id_mul]
  exact h.pole_id_mul c

theorem dist_mul_right :
    W.formDist (A * C) (B * C) = W.formDist A B * W.r C := by
  rw [Coh.formDist, h.gap_mul_right c, h.symm.gap_mul_right c, ← add_mul, Coh.formDist]

theorem dist_mul_left :
    W.formDist (C * A) (C * B) = W.r C * W.formDist A B := by
  rw [Coh.formDist, h.gap_mul_left c, h.symm.gap_mul_left c, ← mul_add, Coh.formDist]

theorem meet_mul :
    W.meet (A * C) (B * C) = W.meet A B * C := by
  rw [← (h.mul c.comm).domain_eq, W.η.ob_mulT, Ob.id_mul, h.domain_mul_id c, h.domain_eq]

theorem mul_meet :
    W.meet (C * A) (C * B) = C * W.meet A B := by
  rw [← (c.comm.mul h).domain_eq, W.η.ob_mulT, Ob.id_mul, h.domain_id_mul c, h.domain_eq]

theorem join_mul :
    W.join (A * C) (B * C) = W.join A B * C := by
  apply (h.join_left.mul c.below).join_eq (h.join_right.mul c.below)
  rw [W.d_mul h.join_left.right, W.d_mul h.right, h.join_right.r, h.d_join, h.gap_mul_right c]
  exact le_of_eq (by ring)

theorem mul_join :
    W.join (C * A) (C * B) = C * W.join A B := by
  apply (c.below.mul h.join_left).join_eq (c.below.mul h.join_right)
  rw [W.d_mul c, W.d_mul c, h.join_right.r, h.d_join, h.gap_mul_left c]
  exact le_of_eq (by ring)

theorem mul_below_right (ne : W.r C ≠ 0) :
    W.Below (A * C) (B * C) ↔ W.Below A B := by
  rw [← (h.mul c.comm).gap_zero_iff, h.gap_mul_right c, mul_eq_zero, or_iff_left ne, h.gap_zero_iff]

theorem mul_below_left (ne : W.r C ≠ 0) :
    W.Below (C * A) (C * B) ↔ W.Below A B := by
  rw [← (c.comm.mul h).gap_zero_iff, h.gap_mul_left c, mul_eq_zero, or_iff_right ne, h.gap_zero_iff]
end
end Comm
namespace Isom
variable (i : W.Isom A B f)
include i

theorem rational_left_iff :
    W.Rational C B f ↔ W.Comm C A := by
  refine ⟨fun r => ?_, fun h => i.toIntegral.rational.change_left h.symm⟩
  have k := i.inv.toIntegral.rational.comp r
  rw [i.iso.inv_comp, r.on.src] at k
  exact ⟨k⟩

theorem rational_right_iff :
    W.Rational A D f ↔ W.Comm B D := by
  refine ⟨fun r => ?_, fun h => i.toIntegral.rational.change_right h⟩
  have k := r.comp i.inv.toIntegral.rational
  rw [i.iso.comp_inv, i.on.tgt] at k
  exact ⟨k⟩

theorem pole_left (h : W.Comm C A) :
    W.pole C B f = W.formGap C A := by
  rw [Coh.formGap, ← h.pole_postcomp_isom i, Arr.comp_id (i.on.src.trans h.eta.symm)]

theorem pole_right (h : W.Comm B D) :
    W.pole A D f = W.formGap B D := by
  rw [Coh.formGap, ← h.pole_precomp_epi i.toIntegral i.iso_lift.epi, Arr.id_comp i.on.tgt]
variable (j : W.Isom C D f)
include j

theorem comm_congr : W.Comm A C ↔ W.Comm B D :=
  j.rational_left_iff.symm.trans i.rational_right_iff
variable (h : W.Comm A C)
include h

theorem gap_congr :
    W.formGap A C = W.formGap B D := by
  rw [← j.pole_left h, i.pole_right ((i.comm_congr j).mp h)]

theorem dist_congr :
    W.formDist A C = W.formDist B D := by
  rw [Coh.formDist, Coh.formDist, i.gap_congr j h, j.gap_congr i h.symm]

theorem meet : W.Isom (W.meet A C) (W.meet B D) f := by
  have k := (i.comm_congr j).mp h
  refine Integral.isom (k.integral_meet.mpr ⟨i.shrink h.meet_left, j.shrink h.meet_right⟩)
    i.iso ?_
  rw [h.d_meet, k.d_meet, i.d, i.gap_congr j h]

theorem join : W.Isom (W.join A C) (W.join B D) f := by
  have k := (i.comm_congr j).mp h
  refine Integral.isom (h.integral_join.mpr ⟨i.grow k.join_left, j.grow k.join_right⟩)
    i.iso ?_
  rw [h.d_join, k.d_join, j.d, i.gap_congr j h]
end Isom
namespace Comm
variable (h : W.Comm A B) (x : W.Reg A X)
include h x

theorem pre : W.Comm (W.pre A X) (W.pre B X) :=
  have m := h.meet_left.reg_iff.mpr x
  (h.meet_left.pre m).comm_right (h.meet_right.pre m)

theorem post : W.Comm (W.post A X) (W.post B X) :=
  have m := h.meet_left.reg_iff.mpr x
  (h.meet_left.post m).comm_right (h.meet_right.post m)
end Comm

theorem Reg.below_pre (x : W.Reg A X) :
    W.Below B (W.pre A X) ↔ W.Integral B A ((W.η.ob A).incl X) := by
  refine ⟨fun b => x.integral_incl.shrink b, fun i => ⟨?_⟩⟩
  rw [← x.integral_incl_comp i.on.src.symm, Arr.comp_id i.on.src]
  exact i

theorem Reg.post_below (x : W.Reg A X) :
    W.Below (W.post A X) B ↔ W.Integral A B ((W.η.ob A).proj X) := by
  refine ⟨fun b => x.integral_proj.grow b, fun i => ⟨?_⟩⟩
  rw [x.eta_post, ← x.integral_comp_proj (by exact Ob.src_id ((W.η.ob A).quot X)), Arr.id_comp (by exact Ob.tgt_proj (W.η.ob A) X)]
  exact i
namespace Comm
variable (h : W.Comm A B) (x : W.Reg A X)
include h x

theorem pre_meet :
    W.pre (W.meet A B) X = W.meet (W.pre A X) (W.pre B X) := by
  have m := h.meet_left.reg_iff.mpr x
  apply ((h.meet_left.pre m).meet (h.meet_right.pre m)).antisymm
  rw [m.below_pre,h.integral_meet]
  constructor
  · rw [h.meet_left.eta, ← x.below_pre]; exact (h.pre x).meet_left
  · rw [h.meet_right.eta, ← (h.reg_iff.mp x).below_pre]; exact (h.pre x).meet_right

theorem post_join :
    W.post (W.join A B) X = W.join (W.post A X) (W.post B X) := by
  have y := h.reg_iff.mp x
  refine Below.antisymm ?_ ((h.join_left.post x).join (h.join_right.post y))
  rw [(h.join_left.reg_iff.mp x).post_below,h.integral_join]
  constructor
  · rw [← h.join_left.eta, ← x.post_below]; exact (h.post x).join_left
  · rw [← h.join_right.eta, ← y.post_below]; exact (h.post x).join_right

theorem deg_meet : W.deg (W.meet A B) X = W.deg A X - W.formGap (W.pre A X) (W.pre B X) := by
  rw [← (h.meet_left.reg_iff.mpr x).d_pre, h.pre_meet x, (h.pre x).d_meet, x.d_pre]

theorem deg_supermod :
    W.deg A X + W.deg B X ≤ W.deg (W.meet A B) X + W.deg (W.join A B) X := by
  have y := h.reg_iff.mp x
  have le := ((h.join_left.pre x).join (h.join_right.pre y)).d_le
  rw [(h.pre x).d_join, y.d_pre, (h.join_left.reg_iff.mp x).d_pre] at le
  rw [h.deg_meet x]
  linarith

theorem gap_pre_post :
    W.formGap (W.pre A X) (W.pre B X) + W.formGap (W.post A X) (W.post B X) ≤
      W.formGap A B := by
  rw [(h.post x).gap_join, ← h.post_join x, (h.join_left.reg_iff.mp x).d_post,
    (h.reg_iff.mp x).d_post, h.d_join]
  linarith [h.deg_supermod x, h.deg_meet x]

theorem gap_pre : W.formGap (W.pre A X) (W.pre B X) ≤ W.formGap A B :=
  le_trans (le_add_of_nonneg_right (h.post x).gap_nonneg) (h.gap_pre_post x)

theorem gap_post : W.formGap (W.post A X) (W.post B X) ≤ W.formGap A B :=
  le_trans (le_add_of_nonneg_left (h.pre x).gap_nonneg) (h.gap_pre_post x)

theorem dist_pre : W.formDist (W.pre A X) (W.pre B X) ≤ W.formDist A B := add_le_add (h.gap_pre x) (h.symm.gap_pre (h.reg_iff.mp x))

theorem dist_post : W.formDist (W.post A X) (W.post B X) ≤ W.formDist A B := add_le_add (h.gap_post x) (h.symm.gap_post (h.reg_iff.mp x))

end Comm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Map
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Map
open Sheet
variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
  {A B C : W.C.Ob} {f : W.G.Arr} {U : W.C.Cut}

theorem integral_of_rational (h : W.Rational A B f) :
    V.Integral (F.c.ob A) (F.c.ob B) (F.g.arr f) ↔ W.Integral A B f := by
  rw [← (F.rational h).pole_zero_iff, F.pole h, h.pole_zero_iff]

theorem below_of_comm (h : W.Comm A B) :
    V.Below (F.c.ob A) (F.c.ob B) ↔ W.Below A B := by
  rw [← (F.comm h).gap_zero_iff, F.formGap h, h.gap_zero_iff]

theorem formDist (h : W.Comm A B) :
    V.formDist (F.c.ob A) (F.c.ob B) = W.formDist A B := by
  rw [Coh.formDist, Coh.formDist, F.formGap h, F.formGap h.symm]

theorem ob_inj_of_comm (h : W.Comm A B) :
    F.c.ob A = F.c.ob B ↔ A = B := by
  rw [← (F.comm h).dist_zero_iff,F.formDist h,h.dist_zero_iff]

theorem ob_meet (h : W.Comm A B) :
    F.c.ob (W.meet A B) = V.meet (F.c.ob A) (F.c.ob B) := by
  rw [← h.domain_eq,F.ob_domain h.toRational,F.g.arr_idT,← F.eta_ob,(F.comm h).domain_eq]

theorem ob_codomain (h : W.Rational A B f) :
    F.c.ob (W.codomain A B f) = V.codomain (F.c.ob A) (F.c.ob B) (F.g.arr f) := by
  have k := F.rational h
  have b := (k.integral_codomain_iff (F.below h.below_codomain)).mp
    (F.integral h.integral_codomain)
  exact Eq.symm (b.eq_of_d (by rw [F.d,k.d_codomain,F.pole h,F.d,h.d_codomain]))

theorem ob_join (h : W.Comm A B) :
    F.c.ob (W.join A B) = V.join (F.c.ob A) (F.c.ob B) := by
  rw [← h.codomain_eq,F.ob_codomain h.toRational,F.g.arr_idT,← F.eta_ob,(F.comm h).codomain_eq]

theorem fullCut (h : W.FullCut A U) : V.FullCut (F.c.ob A) (F.c.cut U) :=
  ⟨F.bundle h.bundle, F.c.cut_le_fullT h.le, by rw [F.eta_cut,h.eta,F.g.cut_fullT,F.eta_ob]⟩

theorem cut_im_incl (h : W.Below A B) :
    F.c.cut (W.incl A B).im = (V.incl (F.c.ob A) (F.c.ob B)).im := by
  rw [F.c.cut_imT,F.arr_incl h]

theorem cut_bandCut (h : W.Below A B) (k : W.Below C B) :
    F.c.cut (W.bandCut A B C) = V.bandCut (F.c.ob A) (F.c.ob B) (F.c.ob C) := by
  (focus (rewrite [bandCut,F.c.cut_mapT,F.arr_bandProj h,F.cut_im_incl k,bandCut]; rotate_left; exact le_trans (Arr.im_le_full (W.incl C B)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (W.bandProj A B).src.full) (tgt_incl_bundle W C B)) (congrArg (fun x => B.full ≤ x.full) (src_bandProj W A B))) (le_refl B.full)); try with_reducible rfl))

theorem ob_bandForm (h : W.Below A B) (u : U ≤ (W.band A B).full) :
    F.c.ob (W.bandForm A B U) = V.bandForm (F.c.ob A) (F.c.ob B) (F.c.cut U) := by
  (focus (rewrite [bandForm,F.c.ob_subT,F.c.cut_comapT,F.arr_bandProj h,bandForm]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => (W.band A B).full ≤ x.full) (tgt_bandProj W A B)) (le_refl (W.band A B).full)); exact le_trans (Arr.comap_le_full (W.bandProj A B) U) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (src_bandProj W A B)) (le_refl B.full)); try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Map
end
end
