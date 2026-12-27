import Conjectures.Bsd.W28P709RoomTask.RoomLift.Volume

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09 shading, spectator bounds, masks and the directed room reduction. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Conjectures.Bsd.RadcomMegaC07C08 (KNet DiagAlgebra PriceTheory
  PriceSpec CoreTheory KernelPriceBasic AlgebraTheory SectionTheory RectangleTheory cohCell)
open Conjectures.Bsd.LowerWaveFV1 (PacketBound)
open Filter MeasureTheory Topology
open Conjectures.Bsd.RadcomMegaC07C08.KernelExt (diag)
open scoped Classical

open Conjectures.Bsd.RadcomC06Faithful (SpectBound Pin Fix near)
open Conjectures.Bsd.C08Opt (FreeUl)
namespace Conjectures.Bsd.SeedC03.Coh
section
variable (W : Coh) [W.Strict]
lemma near_forall {ι : Type*} [Small.{0} ι] {P : Strong W W → ι → Prop}
    (h : ∀ i, ∀ᶠ F in near W, P F i) :
    ∀ᶠ F in near W, ∀ i, P F i := by
  change ∀ i, ∃ s : Set (Pin W), Small.{0} s ∧ ∀ F, (∀ p ∈ s, Fix W F p) → P F i at h
  choose s hs h using h
  exact ⟨⋃ i, s i, inferInstance, fun F hF i =>
    h i F (fun p hp => hF p (Set.mem_iUnion.mpr ⟨i,hp⟩))⟩

lemma near_pin (p : Pin W) : ∀ᶠ F in near W, Fix W F p :=
  ⟨{p}, inferInstance, fun _ h => h p rfl⟩

lemma near_g_ob (x : W.G.Ob) : ∀ᶠ F in near W, F.g.ob x = x :=
  near_pin W (.g_ob x)

lemma near_g_arr (x : W.G.Arr) : ∀ᶠ F in near W, F.g.arr x = x :=
  near_pin W (.g_arr x)

lemma near_g_cut (x : W.G.Cut) : ∀ᶠ F in near W, F.g.cut x = x :=
  near_pin W (.g_cut x)

lemma near_c_ob (x : W.C.Ob) : ∀ᶠ F in near W, F.c.ob x = x :=
  near_pin W (.c_ob x)

lemma near_c_arr (x : W.C.Arr) : ∀ᶠ F in near W, F.c.arr x = x :=
  near_pin W (.c_arr x)

lemma near_c_cut (x : W.C.Cut) : ∀ᶠ F in near W, F.c.cut x = x :=
  near_pin W (.c_cut x)

end

/-- Returned limits, expressed as a relation.

`p.Rep T x X`: sequence of cuts `x` on `T` representing the cut `X` on
`p.ret` of `T`. -/
structure Pan (W : Coh) [W.Strict] (U : Ultrafilter ℕ) where
  ret : Strong W W
  Rep : W.G.Ob → (ℕ → W.G.Cut) → W.G.Cut → Prop
  const {T X} : X ≤ T.full → Rep T (fun _ => X) (ret.g.cut X)
  inf {T x X y Y} :
    Rep T x X → Rep T y Y → Rep T (fun i => x i ⊓ y i) (X ⊓ Y)
  sup {T x X y Y} :
    Rep T x X → Rep T y Y → Rep T (fun i => x i ⊔ y i) (X ⊔ Y)
  mul {T P x X y Y} :
    Rep T x X → Rep P y Y → Rep (T * P) (fun i => x i * y i) (X * Y)
  map {T P x X f} : (Arr.On f T P) →
    Rep T x X → Rep P (fun i => f.map (x i)) ((ret.g.arr f).map X)
  comap {T P y Y f} : (Arr.On f T P) →
    Rep P y Y → Rep T (fun i => f.comap (y i)) ((ret.g.arr f).comap Y)
  mono {T x X y Y} : Rep T x X → Rep T y Y → (∀ᶠ i in U, x i ≤ y i) → X ≤ Y
  le {T x X} : Rep T x X → X ≤ (ret.g.ob T).full
  len {T x X} : Rep T x X → Tendsto (fun i => len (x i)) U (𝓝 (len X))
  cheap {A x} : W.Neutral A → W.Cheap A U x → (∀ᶠ i in U, x i ≤ (W.η.ob A).full) →
    ∃ X, Rep (W.η.ob A) x X ∧ W.Clear (ret.c.ob A) X
  spect {A B} {n : ℕ} {d : ℕ → W.G.Cut} {k k' : ℕ → Fin n → W.G.Cut} {r}
      {D} {K K' : Fin n → W.G.Cut} {R} :
    W.Bundle A → W.Bundle B →
    Rep (W.η.ob A * W.η.ob B) d D →
    (∀ j, Rep (W.η.ob A) (fun i => k i j) (K j)) →
    (∀ j, Rep (W.η.ob A) (fun i => k' i j) (K' j)) →
    Tendsto r U (𝓝 R) →
    (∀ᶠ i in U, SpectBound (W.η.ob A) (W.η.ob B) (d i) (k i) (k' i) (r i)) →
    SpectBound (ret.g.ob (W.η.ob A)) (ret.g.ob (W.η.ob B)) D K K' R

namespace Pan

class Theory : Prop where
  exists_pan (W : Coh) [W.Core] [Monster W] (U : Ultrafilter ℕ) [FreeUl U]
      {P : Strong W W → Prop} :
    (∀ᶠ f in near W, P f) → ∃ p : Pan W U, P p.ret

variable {W : Coh} [W.Strict] {U : Ultrafilter ℕ} (p : Pan W U)
variable {T : W.G.Ob} {x y : ℕ → W.G.Cut} {X Y : W.G.Cut}

lemma fixed (h : X ≤ T.full) (e : p.ret.g.cut X = X) :
    p.Rep T (fun _ => X) X := by
  simpa only [e] using p.const h

lemma eq (hx : p.Rep T x X) (hy : p.Rep T y Y)
    (h : ∀ᶠ i in U, x i = y i) : X = Y :=
  le_antisymm (p.mono hx hy (h.mono fun _ e => e.le))
    (p.mono hy hx (h.mono fun _ e => e.ge))

lemma full (T : W.G.Ob) :
    p.Rep T (fun _ => T.full) (p.ret.g.ob T).full := by
  rw [← p.ret.g.cut_full (p.ret.g.dom_all T)]
  exact p.const le_rfl

lemma one : p.Rep 1 (fun _ => 1) 1 := by
  simpa only [p.ret.g.ob_one, Sheet.Rectangle.full_one] using p.full 1

lemma ten {ι : Type*} {T : ι → W.G.Ob} {x : ℕ → ι → W.G.Cut} {X : ι → W.G.Cut}
    (s : Finset ι) (h : ∀ j, p.Rep (T j) (fun i => x i j) (X j)) :
    p.Rep (s.ten T) (fun i => s.ten (x i)) (s.ten X) := by
  unfold Finset.ten
  induction s.toList with
  | nil => exact p.one
  | cons j l ih => simpa only [List.map_cons, List.prod_cons] using p.mul (h j) ih

end Pan

end Conjectures.Bsd.SeedC03.Coh

/- C09/Base/Shade -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Formula
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Conjectures.Bsd.SeedC03.Coh
variable {G : QGroup} {W : Coh} [W.Core]
variable {L : Weaver W G} {U : Ultrafilter ℕ}

private def shift (G : QGroup) (n : ℕ) : Z G := Z.tau (-n)

/-- Ordinary constants and shifted representatives. -/
private structure Rich (L : Weaver W G) (p : Pan W U) : Prop where
  kernel (c w P) :
    p.Rep (W.η.ob (L.tape c w).obj)
      (fun _ => (L.tape c w).ker P) ((L.tape c w).ker P)
  diagonal (c w d v P) :
    p.Rep (W.η.ob ((L.tape c w).obj * (L.tape d v).obj))
      (fun _ => (L.tape c w).diag (L.tape d v) P) ((L.tape c w).diag (L.tape d v) P)
  shade (c w) (P : Profile G) :
    p.Rep (W.η.ob (L.tape c w).obj)
      (fun n => (L.tape c w).ker (P.rt (shift G n))) ((L.shade c w).ker P)
  clear (c w P) : W.Clear (L.tape c w).obj ((L.shade c w).ker P)

private lemma early [FreeUl U] : Tendsto (shift G) U Z.early :=
  (Z.tendsto_tau_neg_early.comp tendsto_natCast_atTop_atTop).mono_left (Conjectures.Bsd.C08Opt.FreeUl.le_atTop U)

private lemma obtain_shift [FreeUl U] (p : Pan W U)
    [Conjectures.Bsd.SeedC03.C08.CoreTheory] {R : Rotor W G} [R.Law]
    {T : Kernel W G} (h : T.Normal R) (P : Profile G) :
    ∃ X, p.Rep (W.η.ob T.obj) (fun n => T.ker (P.rt (shift G n))) X ∧
      W.Clear (p.ret.c.ob T.obj) X := by
  refine p.cheap h.neutral ?_ (.of_forall fun n => h.toBasic.ker_le _)
  simp only [← h.toInput.tr_ker]
  exact (h.toInput.core P).cheap.comp early

private lemma obtain_rich [Monster W] [Pan.Theory] [Conjectures.Bsd.SeedC03.C08.CoreTheory]
    (U : Ultrafilter ℕ) [FreeUl U] [L.Ready]
    {R : Rotor W G} [R.Law] (h : L.Normal R) (hb : ∀ w, (L.base w).Normal R) :
    ∃ z, ∃ p : Pan W U, Rich {L with second := z} p := by
  -- Pin small family
  have hobj := near_forall W fun c => near_forall W fun w =>
    near_c_ob W (L.tape c w).obj
  have harr := near_forall W fun c => near_forall W fun w =>
    near_g_arr W ((W.η.ob (L.base w).obj).enter c)
  have hker := near_forall W fun c => near_forall W fun w => near_forall W fun P =>
    near_g_cut W ((L.tape c w).ker P)
  have hd := near_forall W fun c => near_forall W fun w =>
    near_forall W fun d => near_forall W fun v => near_forall W fun P =>
      near_g_cut W ((L.tape c w).diag (L.tape d v) P)
  obtain ⟨p, hpobj, hparr, hpker, hpd⟩ :=
    Pan.Theory.exists_pan W U (hobj.and <| harr.and <| hker.and hd)
  -- Return the shifts before tagging
  choose z hz _ using fun w => obtain_shift p (hb w)
  let L' := {L with second := z}
  have hrep (c w) (P : Profile G) :
      p.Rep (W.η.ob (L.tape c w).obj)
        (fun n => (L.tape c w).ker (P.rt (shift G n))) ((L'.shade c w).ker P) := by
    have ht := p.map ((W.η.ob (L.base w).obj).enter_on c) (hz w P)
    rw [hparr, ← W.η.ob_tag (W.η.dom_all _)] at ht
    exact ht
  refine ⟨z, p, {
    kernel c w P := p.fixed ((L.basic c w).ker_le P) (hpker c w P)
    diagonal c w d v P := p.fixed (L.clear_diag c w d v P).le (hpd c w d v P)
    shade := hrep
    clear := ?_
  }⟩
  intro c w P
  obtain ⟨X, hr, hc⟩ := obtain_shift p (h.normal c w) P
  rw [hpobj, p.eq hr (hrep c w P) (.of_forall fun _ => rfl)] at hc
  exact hc

variable [L.Ready] {p : Pan W U}

private lemma Rich.full (r : Rich L p) (c w) :
    p.Rep (W.η.ob (L.tape c w).obj)
      (fun _ => (W.η.ob (L.tape c w).obj).full) (W.η.ob (L.tape c w).obj).full := by
  simpa only [(L.basic c w).ker_zero] using r.kernel c w 0

section Shaded
variable [Conjectures.Bsd.SeedC03.C08.CoreTheory] {R : Rotor W G} [R.Law]

/-- Transfer arbitrary (nonempty) meets through finite operations. -/
private lemma meets_through_shift {ι : Type} [Nonempty ι] {f g : ι → W.G.Cut}
    (A : W.C.Ob) (hc : W.Clear A (⨅ i, f i))
    (hd : p.Rep (W.η.ob A) (fun _ => ⨅ i, f i) (⨅ i, f i))
    (h : ∀ i, R.action.Core A (f i) ∧
      p.Rep (W.η.ob A) (fun n => R.action.tr A (f i) (shift G n)) (g i)) :
    (⨅ i, g i) = ⨅ i, f i := by
  symm
  apply eq_of_len_eq
  · -- All new rectangles contain old diagonal
    refine le_ciInf fun i => p.mono hd (h i).2 (.of_forall fun n => ?_)
    rw [← hc.tr R.action (shift G n), (hc.core R.action).tr_le_tr (h i).1]
    exact ciInf_le (OrderBot.bddBelow _) i
  · -- Finite meets have same length
    obtain ⟨j⟩ := ‹Nonempty ι›
    rw [← meets_eq_iInf f j, ← meets_eq_iInf g j]
    refine tendsto_nhds_unique ((tendsto_meetsFin ..).len.congr fun s => ?_)
      (tendsto_meetsFin ..).len
    have hr : R.action.Core A (meetsFin (f j) f s) ∧
        p.Rep (W.η.ob A) (fun n => R.action.tr A (meetsFin (f j) f s) (shift G n))
          (meetsFin (g j) g s) := by
      refine rel_meetsFin (R := fun x y => R.action.Core A x ∧
        p.Rep (W.η.ob A) (fun n => R.action.tr A x (shift G n)) y) (h j)
        (fun i _ x y k => ⟨k.1.inf (h i).1, ?_⟩)
      simp only [k.1.tr_inf (h i).1]
      exact p.inf k.2 (h i).2
    refine tendsto_nhds_unique ?_ (p.len hr.2)
    simp only [hr.1.len_tr]
    exact tendsto_const_nhds

private lemma Rich.shaded (r : Rich L p) (h : L.Normal R) : L.Shaded where
  clear_shade := r.clear
  basic_shade c w := {
    neutral := (L.basic c w).neutral
    width_nonneg := (L.basic c w).width_nonneg
    ρ_pos := (L.basic c w).ρ_pos
    rank := (L.basic c w).rank
    visible P := ((r.clear c w P).core R.action).visible
    ker_sup P Q := by
      refine p.eq (r.shade c w _) (p.inf (r.shade c w P) (r.shade c w Q))
        (.of_forall fun n => ?_)
      rw [Profile.rt_sup, (L.basic c w).ker_sup]
    len_ker P := by
      refine tendsto_nhds_unique (p.len (r.shade c w P)) ?_
      simp only [(L.basic c w).len_ker, Profile.mass_rt]
      exact tendsto_const_nhds
  }
  diag_shade c w d v P := by
    unfold Conjectures.Bsd.RadcomMegaC07C08.KernelExt.diag Conjectures.Bsd.RadcomMegaC07C08.KernelExt.rect
    refine meets_through_shift (R := R) _ (L.clear_diag c w d v P)
      (r.diagonal c w d v P) (fun b => ?_)
    have h1 := (h.normal c w).toInput
    have h2 := (h.normal d v).toInput
    have hL := h1.core b.left
    have hR := h2.core b.right
    refine ⟨hL.cyl hR, ?_⟩
    have he (A B : W.C.Ob) (X Y : W.G.Cut) :
        Conjectures.Bsd.RadcomMegaC07C08.cohCyl W A B X Y = W.cyl A B X Y := rfl
    simp only [he, hL.tr_cyl hR, h1.tr_ker, h2.tr_ker, W.η.ob_mulT]
    exact p.sup (p.mul (r.shade c w b.left) (r.full d v))
      (p.mul (r.full c w) (r.shade d v b.right))

end Shaded

section Mixed

private lemma Rich.section_rep (r : Rich L p) {ι : Type} [Finite ι] (c : L.Cloth ι) (E) :
    p.Rep c.baseOb (fun _ => c.sec E) (c.sec E) := by
  have hf {κ : Type} [Finite κ] (b : L.Cloth κ) :
      p.Rep b.baseOb (fun _ => b.full) b.full := by
    rw [b.base_batch, b.full_batch]
    exact p.ten (x := fun _ i => (b.fiber i).full) _ (fun i => r.full ..)
  refine pred_meets_finite (P := fun x => p.Rep c.baseOb (fun _ => x) x) (hf c) ?_
  rintro ⟨⟨i, j⟩, hij⟩ X hX
  refine p.inf hX (y := fun _ => c.edge i j (E i j)) ?_
  rw [c.base_peel_pair hij]
  have hd := r.diagonal (c.color i) (c.width i) (c.color j) (c.width j) (E i j)
  rw [W.η.ob_mulT] at hd
  exact p.mul hd (hf _)

private lemma early_mass (P Q : Profile G) :
    ∀ᶠ z in Z.early, (P ⊔ Q.rt z).mass = P.mass + Q.mass := by
  filter_upwards [P.eventually_disjoint_support_early Q] with z hz
  have hs : P ⊔ Q.rt z = P + Q.rt z := by
    apply Profile.ext
    intro x
    rw [Profile.sup_apply, Profile.add_apply]
    by_cases hx : x ∈ P.support
    · rw [(Q.rt z).eq_zero_of_notMem_support (Set.disjoint_left.mp hz hx),
        max_eq_left (P.nonneg x), add_zero]
    · rw [P.eq_zero_of_notMem_support hx, max_eq_right ((Q.rt z).nonneg x), zero_add]
  rw [hs, Profile.mass_add, Profile.mass_rt]

private lemma Rich.mixed (r : Rich L p) [FreeUl U]
    [W.Scaled]
    {R : Rotor W G} [R.Law] [HasTapes R] (h : L.Normal R) :
    Mixed L := by
  intro ι _ c E hE F H
  let J (n : ℕ) (i : ι) := (H i).rt (shift G n)
  have hk : p.Rep c.baseOb (fun _ => c.kernels F) (c.kernels F) := by
    rw [c.base_batch]
    exact p.ten (x := fun _ i => (c.slot i).ker (F i)) _ (fun i => r.kernel ..)
  have hs : p.Rep c.baseOb (fun n => c.kernels (J n)) (c.shades H) := by
    rw [c.base_batch]
    exact p.ten (x := fun n i => (c.slot i).ker (J n i)) _ (fun i => r.shade ..)
  refine tendsto_nhds_unique
    (p.len <| p.inf (p.inf (r.section_rep c E) hk) hs) (tendsto_const_nhds.congr' ?_)
  have hm : ∀ᶠ n in (U : Filter ℕ), ∀ i, ((F ⊔ J n) i).mass = (F i).mass + (H i).mass :=
    eventually_all.mpr fun i => early.eventually (early_mass (F i) (H i))
  filter_upwards [hm] with n hn
  rw [inf_assoc, ← c.kernels_sup, deletion h hE c _]
  exact congrArg _ (funext fun i => by rw [hn, sub_add_eq_sub_sub])

end Mixed

theorem baseService
    [Conjectures.Bsd.SeedC03.C08.CoreTheory] [Pan.Theory] : BaseService := by
  constructor
  intro W _ _ _ _ _ G hG R _ _ a ha hb L hbase hn hr
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : FreeUl U := Conjectures.Bsd.C08Opt.FreeUl.of_nat (Ultrafilter.of_le _)
  obtain ⟨z, p, r⟩ := obtain_rich U hn hbase
  let L' := {L with second := z}
  have : L'.Ready := ⟨L.basic, L.algebra, L.clear_diag⟩
  have h : L'.Normal R := ⟨hn.normal⟩
  exact ⟨z, exists_sky hG ha hb h (r.shaded h) (r.mixed h)⟩

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Formula

open Conjectures.Bsd.RadcomC06Faithful (SpectBound spectCut)

/- Hub/Spect/Basic -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}
variable {T P : C.Ob} {D : C.Cut} {K K' : Fin n → C.Cut} {r : ℝ}

/-- Test as in SpectBound for one spectator `X`, omitting typing hypotheses. -/
def SpectAt [C.Length] (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (X : C.Ob) : Prop :=
  ∀ M Z, M ≤ (P*X).full → (∀ j, Z j ≤ (P*X).full) →
    |len (spectCut T P D K X M Z) - len (spectCut T P D K' X M Z)| ≤ r * X.rk

theorem SpectBound.atObj [C.Length] (h : SpectBound T P D K K' r) (X : C.Ob) :
    SpectAt T P D K K' r X :=
  h.bound X

theorem spectCut_le (d : D ≤ (T * P).full) {X M Z} :
    spectCut T P D K X M Z ≤ (T * P * X).full := by
  unfold spectCut
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.fold_empty]
    exact le_trans inf_le_left (mul_le_full d le_rfl)
  | cons _ _ _ ih =>
    rw [Finset.fold_cons]
    exact le_trans inf_le_right ih

theorem spectFold_map {ι A B : Type*} [SemilatticeInf A] [SemilatticeInf B]
    {u : A} {v : B} {f : ι → A} {g : ι → B} {m : A → B} {s : Finset ι}
    (inf : ∀ a b, m (a ⊓ b) = m a ⊓ m b)
    (h1 : m u = v) (h2 : ∀ i, m (f i) = g i) :
    m (s.fold ((· ⊓ ·) : A → A → A) u f) = s.fold ((· ⊓ ·) : B → B → B) v g := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.fold_empty]
  | cons _ _ _ ih => rw [Finset.fold_cons, Finset.fold_cons, inf, ih, h2]

end Conjectures.Bsd.SeedC03.Sheet

/- Hub/Spect/On -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}

def spectSlice (T P : C.Ob) (D : C.Cut) (K : Fin n → C.Cut)
    (a b M : C.Cut) (Z : Fin n → C.Cut) : C.Cut :=
  Finset.univ.fold (· ⊓ ·) ((D*b ⊔ (T*P).full*a) ⊓ T.full*M)
    fun j => K j * (P.full*b) ⊔ T.full * Z j

def SpectOn [C.Length] (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (Y : C.Ob) : Prop :=
  ∀ a b, a ≤ b → b ≤ Y.full →
    ∀ M Z, P.full*a ≤ M → M ≤ P.full*b → (∀ j, P.full*a ≤ Z j) → (∀ j, Z j ≤ P.full*b) →
    |len (spectSlice T P D K a b M Z) - len (spectSlice T P D K' a b M Z)| ≤ r*(len b - len a)

end Conjectures.Bsd.SeedC03.Sheet

/- Hub/Spect/Slicing -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Arr Ob Slice

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] {n : ℕ}

/-- One instance of `SpectOn`, at endpoints `a ≤ b`. -/
def SpectBetween (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (a b : C.Cut) : Prop :=
  ∀ M Z, P.full*a ≤ M → M ≤ P.full*b → (∀ j, P.full*a ≤ Z j) → (∀ j, Z j ≤ P.full*b) →
    |len (spectSlice T P D K a b M Z) - len (spectSlice T P D K' a b M Z)| ≤ r*(len b - len a)

variable [C.Ab] [C.Biexact]
variable {T P : C.Ob} {D : C.Cut} {K K' : Fin n → C.Cut} {r : ℝ}
          (d : D ≤ (T*P).full) (k : ∀ j, K j ≤ T.full) (k' : ∀ j, K' j ≤ T.full) {s : C.Slice}

include d k

omit d k [C.Length] in
private theorem pull_cyl (hs : s.Valid) {X : C.Ob} {U : C.Cut} (u : U ≤ X.full) :
    (X.whole*s).pull (U * s.obj.full) = U*s.hi ⊔ X.full*s.lo := by
  rw [X.valid_whole.pull_mul hs u le_rfl, pull_whole, hs.pull_full, hs.lo_whole_mul,
      inf_eq_left.mpr u]

private theorem spectCut_len (hs : s.Valid) {M : C.Cut} {Z : Fin n → C.Cut}
    (m : M ≤ (P*s.obj).full) (z : ∀ j, Z j ≤ (P*s.obj).full) :
    len (spectSlice T P D K s.lo s.hi ((P.whole*s).pull M) (fun j => (P.whole*s).pull (Z j))) =
    len (spectCut T P D K s.obj M Z) + len ((T*P).full * s.lo) := by
  have hs' := P.valid_whole.mul hs
  have hs'' := (T*P).valid_whole.mul hs
  have f : T.Flat := T.flat
  rw [← hs.lo_whole_mul, ← hs''.len_pull (spectCut_le (K := K) (M := M) (Z := Z)
      (X := s.obj) d)]
  symm
  congr 1
  unfold spectCut spectSlice
  apply spectFold_map hs''.pull_inf
  · rw [hs''.pull_inf, pull_cyl hs d, whole_mul, mul_assoc, hs'.pull_whole_mul f m]
  · intro j
    rw [hs''.pull_sup, whole_mul, mul_assoc, hs'.pull_whole_mul f (z j)]
    change (T.whole*(P.whole*s)).pull (K j * (P.whole*s).obj.full) ⊔ _ = _
    rw [pull_cyl hs' (k j), sup_assoc,
        sup_eq_right.mpr (mul_le_mul' le_rfl ((P.whole*s).lo_le_pull (Z j))),
        hi_mul, hi_whole]

include k'

theorem spectAt_iff_between (hs : s.Valid) :
    SpectAt T P D K K' r s.obj ↔ SpectBetween T P D K K' r s.lo s.hi := by
  let s' := P.whole*s
  have v : s'.Valid := P.valid_whole.mul hs
  have hi : s'.hi = P.full*s.hi := by simp only [s', hi_mul, hi_whole]
  have lo : s'.lo = P.full*s.lo := hs.lo_whole_mul P
  constructor
  · intro h M Z ml mu zl zu
    rw [← hi] at mu zu
    rw [← lo] at ml zl
    let A := s'.push M
    let B := fun j => s'.push (Z j)
    have a : A ≤ (P*s.obj).full := v.push_le M
    have b : ∀ j, B j ≤ (P*s.obj).full := fun _ => v.push_le _
    have ea : (P.whole*s).pull A = M := v.pull_push ml mu
    have eb : (fun j => (P.whole*s).pull (B j)) = Z := funext fun j => v.pull_push (zl j) (zu j)
    rw [← ea, ← eb, ← hs.rk_obj, spectCut_len d k hs a b, spectCut_len d k' hs a b, add_sub_add_right_eq_sub]
    exact h A B a b
  · intro h M Z m z
    have l (U) := lo.ge.trans (s'.lo_le_pull U)
    have u (U) := (s'.pull_le_hi U).trans hi.le
    have h' := h _ (fun j => s'.pull (Z j)) (l M) (u M) (fun j => l (Z j)) (fun j => u (Z j))
    unfold s' at h'
    rw [spectCut_len d k hs m z, spectCut_len d k' hs m z, add_sub_add_right_eq_sub, ← hs.rk_obj] at h'
    exact h'

theorem SpectOn.atSlice (hs : s.Valid) (h : SpectOn T P D K K' r s.host) :
    SpectAt T P D K K' r s.obj :=
  (spectAt_iff_between d k k' hs).mpr (h _ _ s.lo_le_hi hs.hi_le)

theorem spectBound_of_on_slice (A : Set C.Ob)
    (cover : ∀ X, ∃ s : C.Slice, s.Valid ∧ s.host ∈ A ∧ s.obj = X)
    (h : ∀ Y ∈ A, SpectOn T P D K K' r Y) :
    SpectBound T P D K K' r := by
  refine ⟨d, k, k', fun X => ?_⟩
  obtain ⟨s, hs, hy, rfl⟩ := cover X
  exact (h _ hy).atSlice d k k' hs

theorem spectBound_of_on (A : Set C.Ob)
    (cover : ∀ X : C.Ob, ∃ Y ∈ A, ∃ lo hi f, lo ≤ hi ∧ hi ≤ Y.full ∧
              Arr.On f (Y.cell lo hi) X ∧ f.Iso)
    (h : ∀ Y ∈ A, SpectOn T P D K K' r Y) :
    SpectBound T P D K K' r := by
  apply spectBound_of_on_slice d k k' A _ h
  intro X
  obtain ⟨Y, hy, lo, hi, f, _, _, hf, i⟩ := cover X
  let s := Y.slice lo hi
  have v : s.Valid := Y.valid_slice lo hi
  change Arr.On f s.obj X at hf
  refine ⟨⟨s.host, s.mid, X, s.i, Arr.comp f s.p⟩, ⟨v.i, ?_, v.mono, ?_⟩, hy, rfl⟩
  · exact hf.comp v.p
  · exact i.epi.comp v.epi (by rw [v.p.tgt,hf.src])

end Conjectures.Bsd.SeedC03.Sheet

/- Hub/Spect/Dense -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet Ob

namespace Sheet
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    {T P : C.Ob} {D : C.Cut} {n : ℕ} {K K' : Fin n → C.Cut} {r : ℝ}

private theorem cont_slice {ι : Type*} [TopologicalSpace ι] {a b M : ι → C.Cut}
    {Z : ι → Fin n → C.Cut} (ha : Continuous a) (hb : Continuous b)
    (hM : Continuous M) (hZ : ∀ j, Continuous fun i => Z i j) :
    Continuous fun i => spectSlice T P D K (a i) (b i) (M i) (Z i) := by
  unfold spectSlice
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.fold_empty]
    exact ((continuous_const.mul hb).sup (continuous_const.mul ha)).inf (continuous_const.mul hM)
  | cons j _ _ ih =>
    simp only [Finset.fold_cons]
    exact ((continuous_const.mul (continuous_const.mul hb)).sup (continuous_const.mul (hZ j))).inf ih

private theorem spect_of_closure {s : Set C.Cut} {a b : C.Cut}
    (ha : a ∈ closure s) (hb : b ∈ closure s) (ab : a ≤ b)
    (hs : ∀ x ∈ s, ∀ y ∈ s, SpectBetween T P D K K' r (x ⊓ y) y) :
    SpectBetween T P D K K' r a b := by
  intro M Z ml mu zl zu
  let lo (p : C.Cut × C.Cut) := p.1 ⊓ p.2
  let cl (p : C.Cut × C.Cut) (X : C.Cut) :=
    P.full * lo p ⊔ (X ⊓ P.full * p.2)
  let val (L : Fin n → C.Cut) (p : C.Cut × C.Cut) :=
    len (spectSlice T P D L (lo p) p.2 (cl p M) (fun j => cl p (Z j)))
  have closed : IsClosed {p | |val K p - val K' p| ≤ r*(len p.2 - len (lo p))} := by
    have lc : Continuous lo := continuous_fst.inf continuous_snd
    have cc (X) : Continuous fun p => cl p X :=
      (continuous_const.mul lc).sup (continuous_const.inf (continuous_const.mul continuous_snd))
    have c (L) : Continuous (val L) :=
      continuous_len.comp (cont_slice lc continuous_snd (cc M) (fun j => cc (Z j)))
    exact isClosed_le ((c K).sub (c K')).abs
      (continuous_const.mul ((continuous_len.comp continuous_snd).sub (continuous_len.comp lc)))
  have hc : (a,b) ∈ closure (s ×ˢ s) := by rw [closure_prod_eq]; exact ⟨ha,hb⟩
  have h : |val K (a,b) - val K' (a,b)| ≤ r*(len b - len (lo (a,b))) := by
    refine closure_minimal ?_ closed hc
    rintro p ⟨x,y⟩
    have l (X) : P.full * lo p ≤ cl p X := le_sup_left
    have u (X) : cl p X ≤ P.full * p.2 :=
      sup_le (mul_le_mul' le_rfl inf_le_right) inf_le_right
    exact hs _ x _ y _ (fun j => cl p (Z j)) (l M) (u M) (fun j => l (Z j)) (fun j => u (Z j))
  have fix (X) (xl : P.full*a ≤ X) (xu : X ≤ P.full*b) : cl (a,b) X = X := by
    simp only [cl, lo, inf_eq_left.mpr ab, inf_eq_left.mpr xu, sup_eq_right.mpr xl]
  unfold val at h
  rw [fix M ml mu, funext (fun j => fix (Z j) (zl j) (zu j)),
      show lo (a,b) = a from inf_eq_left.mpr ab] at h
  exact h

end Sheet
namespace Coh

variable (W : Coh) [W.Strict] [W.Trimmed] [W.Dense]
    {T P : W.G.Ob} {D : W.G.Cut} {n : ℕ} {K K' : Fin n → W.G.Cut} {r : ℝ}

theorem spectBound_of_bundle (d : D ≤ (T*P).full) (k : ∀ j, K j ≤ T.full)
    (k' : ∀ j, K' j ≤ T.full)
    (h : ∀ A, W.Bundle A → SpectAt T P D K K' r (W.η.ob A)) :
    SpectBound T P D K K' r := by
  apply spectBound_of_on d k k' (W.η.ob '' {A | W.Bundle A})
  · intro X
    obtain ⟨A, lo, hi, f, host, hl, hf, i⟩ := Trimmed.interval (W := W) X
    exact ⟨_, ⟨A, host.bundle, rfl⟩, lo, hi, f, hl, host.le, hf, i⟩
  · rintro _ ⟨A, hA, rfl⟩ a b ab hb
    have vb : W.Visible A b := Dense.visible ⟨hA,hb⟩
    have va : W.Visible A a := Dense.visible ⟨hA, ab.trans hb⟩
    apply spect_of_closure va.mem_closure vb.mem_closure ab
    rintro x (hx : W.Reg A x) y (hy : W.Reg A y)
    have hz := hy.reg_incl_comap (hx.inf hy)
    have H := h _ hz.bundle_post
    rw [hz.eta_post, hy.eta_pre] at H
    have H' := (spectAt_iff_between d k k' ((W.η.ob A).valid_slice (x ⊓ y) y)).mp H
    rw [lo_slice inf_le_right hy.le, hi_slice hy.le] at H'
    exact H'

end Coh
end Conjectures.Bsd.SeedC03

open Conjectures.Bsd.RadcomC06Faithful (SpectBound Pin Fix near spectCut)
open Conjectures.Bsd.C08Opt (FreeUl)
open Conjectures.Bsd.SeedC03.Coh (near_forall near_g_arr near_g_cut near_c_ob)
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks

private theorem kerAlg {W : Coh} [W.Core] {G : QGroup} {T S : Kernel W G}
    (hT : T.Basic) (hS : S.Basic) : DiagAlgebra T S :=
  Conjectures.Bsd.ClosureC08AlgebraTheory.diag_algebra hT hS

private theorem clearDiag {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    {R : Rotor W G} [R.Law] [HasTapes R] {T S : Kernel W G}
    (hT : T.Normal R) (hS : S.Input R) (P : Profile G) :
    W.Clear (T.obj * S.obj) (T.diag S P) := by
  have : CoreTheory := Conjectures.Bsd.ClosureC08CoreTheory
  have : SectionTheory := Conjectures.Bsd.ClosureC08SectionTheory
  have : RectangleTheory := Conjectures.Bsd.ClosureC08RectangleTheory
  exact (RectangleTheory.spec R).clear_diag hT.toInput hS P

end Conjectures.Bsd.SpineP677.C09.Raw.Masks

/- C09/Masks/Portions -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Filter Topology
open scoped Classical

/-- Mesh step. -/
def step (n : ℕ) : ℝ := ((n+1 : ℝ)^4)⁻¹

lemma step_pos (n) : 0 < step n := by unfold step; positivity

/-- Mesh indexing set. -/
def zone (n : ℕ) : Finset ℤ :=
  Finset.Ico (-((n+1 : ℤ)^5)) ((n+1 : ℤ)^5)

abbrev Spot (n : ℕ) := ↥(zone n)

variable {n : ℕ}

/-- Mesh point. -/
def pos (i : Spot n) : ℝ := (i.val : ℝ) * step n

lemma total_step (n : ℕ) :
    (Fintype.card (Spot n) : ℝ) * step n = 2*(n+1 : ℝ) := by
  have h : ((zone n).card : ℝ) = (n+1 : ℝ)^5 - -(n+1 : ℝ)^5 := by
    exact_mod_cast Int.card_Ico_of_le _ _ (neg_le_self (by positivity))
  unfold Spot step
  rw [Fintype.card_coe, h]
  field_simp
  ring

lemma tendsto_radius : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma tendsto_step : Tendsto step atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_radius).inv_tendsto_atTop

private lemma mem_zone {i : ℤ} :
    i ∈ zone n ↔ -(n+1 : ℝ) ≤ (i : ℝ) * step n ∧ (i : ℝ) * step n < (n+1 : ℝ) := by
  unfold zone step
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), neg_mul,
    ← pow_succ', Finset.mem_Ico]
  norm_cast

private lemma ceil_tendsto (x : ℝ) :
    Tendsto (fun n => (⌈x / step n⌉ : ℝ) * step n) atTop (𝓝 x) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => x + step n) atTop (𝓝 x) by simpa using tendsto_step.const_add x)
  · exact fun n => (div_le_iff₀ (step_pos n)).mp (Int.le_ceil _)
  · intro n
    apply (le_div_iff₀ (step_pos n)).mp
    rw [add_div, div_self (step_pos n).ne']
    exact (Int.ceil_lt_add_one _).le

def extent (n : ℕ) (l r : ℝ) : ℝ :=
  ∑ i : Spot n, if pos i ∈ Set.Ico l r then step n else 0

lemma extent_tendsto (l r : ℝ) :
    Tendsto (fun n => extent n l r) atTop (𝓝 (max (r-l) 0)) := by
  apply (((ceil_tendsto r).sub (ceil_tendsto l)).max tendsto_const_nhds).congr'
  filter_upwards [tendsto_radius.eventually (eventually_ge_atTop (-l)),
    tendsto_radius.eventually (eventually_ge_atTop r)] with n hn hn'
  have hz : {i ∈ zone n | ((i : ℤ) : ℝ)*step n ∈ Set.Ico l r} =
      Finset.Ico ⌈l / step n⌉ ⌈r / step n⌉ := by
    ext i
    rw [Finset.mem_filter, mem_zone, Set.mem_Ico,
      Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, div_le_iff₀ (step_pos n),
      lt_div_iff₀ (step_pos n)]
    exact and_iff_right_of_imp fun h => ⟨(neg_le.mp hn).trans h.1, h.2.trans_le hn'⟩
  have e : (∑ i ∈ zone n, if (i : ℝ)*step n ∈ Set.Ico l r then step n else 0) =
      extent n l r :=
    Finset.sum_subtype (p := fun i => i ∈ zone n) _ (fun _ => Iff.rfl) _
  rw [← e, ← Finset.sum_filter, hz, Finset.sum_const, Int.card_Ico, nsmul_eq_mul,
    ← Int.cast_natCast (R := ℝ), Int.toNat_eq_max]
  push_cast
  rw [max_mul_of_nonneg _ _ (step_pos n).le, sub_mul, zero_mul]

structure Portions (J : Type) where
  l : J → ℝ
  r : J → ℝ
  disj : Pairwise fun i j => Disjoint (Set.Ico (l i) (r i)) (Set.Ico (l j) (r j))

namespace Portions
variable {J : Type} (p : Portions J)

def part (j : J) : Set ℝ := Set.Ico (p.l j) (p.r j)

def width (j : J) : ℝ := max (p.r j - p.l j) 0

lemma unique {x i j} (hi : x ∈ p.part i) (hj : x ∈ p.part j) : i = j :=
  by_contra fun h => Set.disjoint_left.mp (p.disj h) hi hj

/-- Assign targets to mesh positions, base target `b` for unused positions. -/
def spread {α : Type*} (b : α) (C : J → α) (i : Spot n) : α :=
  if h : ∃ j, pos i ∈ p.part j then C h.choose else b

variable {α : Type*}

lemma spread_mem (b : α) (C : J → α) {i : Spot n} {j} (h : pos i ∈ p.part j) :
    p.spread b C i = C j := by
  have e : ∃ j, pos i ∈ p.part j := ⟨_, h⟩
  rw [spread, dite_eq_left e, p.unique e.choose_spec h]

lemma spread_out (b : α) (C : J → α) {i : Spot n} (h : ∀ j, pos i ∉ p.part j) :
    p.spread b C i = b :=
  dite_eq_right (not_exists.mpr h)

lemma spread_all {b : α} {C : J → α} {Q : α → Prop}
    (hb : Q b) (hc : ∀ j, Q (C j)) (i : Spot n) :
    Q (p.spread b C i) := by
  unfold spread
  split
  · exact hc _
  · exact hb

def round (n : ℕ) (j : J) : ℝ := extent n (p.l j) (p.r j)

variable [Fintype J]

lemma sum_spread (n : ℕ) {b : α} (C : J → α) (g : α → ℝ) (hg : g b = 0) :
    (∑ i : Spot n, step n * g (p.spread b C i)) =
      ∑ j, p.round n j * g (C j) := by
  unfold round extent
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ∃ j, pos i ∈ p.part j
  · obtain ⟨j, hj⟩ := h
    unfold part at hj
    rw [p.spread_mem b C hj, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ite_eq_left hj]
    intro k _ hk
    rw [ite_eq_right, zero_mul]
    exact fun e => hk (p.unique e hj)
  · rw [p.spread_out b C (not_exists.mp h), hg, mul_zero]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right, zero_mul]
    exact fun e => h ⟨j, e⟩

def discrepancy (n : ℕ) : ℝ :=
  ∑ j, |p.round n j - p.width j|

lemma discrepancy_tendsto : Tendsto p.discrepancy atTop (𝓝 0) := by
  have h (j) : Tendsto (fun n => |p.round n j - p.width j|) atTop (𝓝 0) := by
    simpa only [round, width, sub_self, abs_zero] using
      ((extent_tendsto (p.l j) (p.r j)).sub_const (p.width j)).abs
  unfold discrepancy
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ => h j

end Portions

/-- Grouping parameter in the soft-hard comparison. -/
def chunks (n : ℕ) : ℕ := (n+1)^2

lemma chunks_pos (n : ℕ) : 0 < chunks n := by unfold chunks; positivity

/-- Error at mesh level, per unit opposite rank, excluding rounding discrepancy. -/
def fuzz (t : ℝ) (n : ℕ) : ℝ :=
  Conjectures.Bsd.SeedC03.C09.SoftHard.error (chunks n) t (step n) 1 1 (2*(n+1 : ℝ))

lemma error_eq (t r : ℝ) (n : ℕ) :
    Conjectures.Bsd.SeedC03.C09.SoftHard.error (chunks n) t (step n) r r (2*(n+1 : ℝ)) = fuzz t n * r := by
  unfold fuzz Conjectures.Bsd.SeedC03.C09.SoftHard.error
  ring

lemma fuzz_tendsto (t : ℝ) : Tendsto (fuzz t) atTop (𝓝 0) := by
  have h := tendsto_radius.inv_tendsto_atTop
  have g := ((((h.pow 3).const_mul (2*(2+max t 0))).add (h.const_mul 2)).add (h.pow 2))
  norm_num only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, add_zero] at g
  apply g.congr
  intro n
  unfold fuzz Conjectures.Bsd.SeedC03.C09.SoftHard.error chunks step
  push_cast
  simp only [Pi.inv_apply]
  field_simp
  ring

namespace Portions
variable {J : Type} [Fintype J] (p : Portions J)

/-- Total error per unit opposite rank. -/
def err (t : ℝ) (n : ℕ) : ℝ := fuzz t n + p.discrepancy n

lemma err_tendsto (t : ℝ) : Tendsto (p.err t) atTop (𝓝 0) := by
  unfold err
  simpa using (fuzz_tendsto t).add p.discrepancy_tendsto

end Portions
end Conjectures.Bsd.SpineP677.C09.Raw.Masks

/- C09/Masks/Estimate -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Core] {J : Type}

abbrev host (B : W.C.Ob) : W.G.Cut := (W.η.ob B).full

/-- Scale cost small enough for the estimate per unit rank. -/
structure Light (B : W.C.Ob) (C : W.G.Cut) (q : ℝ) : Prop where
  reg : W.Reg B C
  cap : (W.D B).H 0 ≤ q * W.r B
  deg : (W.D B).H 0 - W.deg B C ≤ q * W.r B

variable {B : W.C.Ob} {q : ℝ}

private lemma light_of {C : W.G.Cut} (h : W.Reg B C)
    (hall : ∀ X, W.Reg B X → W.deg B X ≤ 0)
    (hC : W.deg B C = 0) (hq : 0 ≤ q * W.r B) :
    Light B C q := by
  have cap : (W.D B).H 0 ≤ 0 := by
    apply h.bundle.good.H_le_iff.mpr
    intro X hx
    rw [Deg.score, zero_mul, sub_zero]
    exact hall X hx
  exact ⟨h, cap.trans hq, by rw [hC, sub_zero]; exact cap.trans hq⟩

lemma light_one {C : W.G.Cut} (h : W.Clear B C) : Light B C 1 :=
  light_of h.reg (fun _ => h.neutral.le) h.eq (by rw [one_mul]; exact W.r_nonneg _)

lemma eventually_light {C : W.G.Cut} (h : W.Reg B C) :
    ∀ᶠ q in atTop, Light B C q := by
  rcases (W.r_nonneg B).eq_or_lt with h0 | h0
  · have hz (X) (hx : W.Reg B X) : W.deg B X = 0 := by
      have hbot := W.tor_iff.mp h0.symm
      rw [show X = ⊥ from le_bot_iff.mp (hx.le.trans hbot.le)]
      exact h.bundle.deg_bot
    exact .of_forall fun q =>
      light_of h (fun X hx => (hz X hx).le) (hz C h) (by rw [← h0, mul_zero])
  · have t := tendsto_id.atTop_mul_const h0
    filter_upwards [t.eventually (eventually_ge_atTop _), t.eventually (eventually_ge_atTop _)]
      with q a b
    exact ⟨h, a, b⟩

namespace Portions
variable (p : Portions J)

abbrev fee (C : J → W.G.Cut) : Pens J W.G.Cut := Weaver.fees p.l p.r C

def targets (n : ℕ) (B : W.C.Ob) (C : J → W.G.Cut) : Spot n → W.G.Cut :=
  p.spread (host B) C

private def cells (n : ℕ) (B : W.C.Ob) (C : J → W.G.Cut) : Pens (Spot n) W.G.Cut :=
  ⟨fun _ => step n, p.targets n B C⟩

private def rounded (n : ℕ) (C : J → W.G.Cut) : Pens J W.G.Cut :=
  ⟨p.round n, C⟩

variable [Fintype J]

/-- Pressure at scale `q`. -/
def value (q : ℝ) (B : W.C.Ob) (Y : W.G.Cut) (C : J → W.G.Cut) (t : ℝ) : ℝ :=
  ((W.D B).restrict (· ≤ Y)).P ((p.fee C).scale q) (q*t) / q

omit [W.Core] in
lemma value_one (B : W.C.Ob) (Y : W.G.Cut) (C : J → W.G.Cut) (t : ℝ) :
    p.value 1 B Y C t = ((W.D B).restrict (· ≤ Y)).P (p.fee C) t := by
  simp [value]

omit [W.Core] in
private lemma round_pressure (q : ℝ) (B : W.C.Ob) (Y : W.G.Cut) (C : J → W.G.Cut)
    (t : ℝ) (n : ℕ) :
    ((W.D B).restrict (· ≤ Y)).P ((p.cells n B C).scale q) t =
      ((W.D B).restrict (· ≤ Y)).P ((p.rounded n C).scale q) t := by
  apply Deg.P_loss_congr
  intro X hx
  have h : W.Reg B X := hx.1
  rw [Pens.loss_scale, Pens.loss_scale]
  congr 1
  exact p.sum_spread n C (gap X) (gap_of_le h.le)

private lemma value_le (hb : W.Bundle B) (hq : 0 < q)
    (Y : W.G.Cut) (C : J → W.G.Cut) (t : ℝ) (n : ℕ) :
    |((W.D B).restrict (· ≤ Y)).P ((p.cells n B C).scale q) (q*t) / q - p.value q B Y C t|
      ≤ p.discrepancy n * W.r B := by
  rw [value, p.round_pressure, ← sub_div, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  apply ((hb.good.cap_feasible Y).abs_P_sub_P_le (R := W.r B) ?_ _ _ _ _).trans
  · rw [sub_self, abs_zero, zero_mul, zero_add, discrepancy, Finset.sum_mul, Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    change _ * d1 (C j) (C j) + |q * p.round n j - q * p.width j| * _ = _
    rw [d1_self, mul_zero, zero_add, ← mul_sub, abs_mul, abs_of_pos hq]
    ring
  · intro X hx
    have h : W.Reg B X := hx.1
    exact len_mono h.le

/-- Main estimate, at arbitrary scale: hard capacity versus genuine pressure
with the exact portion lengths. -/
lemma estimate [Conjectures.Bsd.SeedC03.C09.SoftHard.Service.{0}]
    {Y : W.G.Cut} {C : J → W.G.Cut} {n : ℕ} {T : Spot n → W.C.Ob} {Z : Spot n → W.G.Cut}
    (hq : 0 < q) (hY : Y ≤ host B)
    (hb : Light B (host B) q) (hc : ∀ j, Light B (C j) q)
    (ha : Pairwise fun i j => (T i).Apart (T j))
    (cell : ∀ i, Conjectures.Bsd.SeedC03.C09.SoftHard.Cell q (step n) (T i) (Z i)) (t : ℝ) :
    |W.capAt q (B * Finset.univ.ten T) (Conjectures.Bsd.SeedC03.C09.SoftHard.hard B (p.targets n B C) T Z Y) t
      - p.value q B Y C t| ≤ p.err t n * W.r B := by
  have lc (i) : Light B (p.targets n B C i) q := p.spread_all (Q := fun V => Light B V q) hb hc i
  have setup : Conjectures.Bsd.SeedC03.C09.SoftHard.Setup B (p.cells n B C) T Z q (step n) (W.r B) (W.r B) :=
    { q_pos := hq
      h_nonneg := (step_pos _).le
      nonneg := fun _ => (step_pos _).le
      mesh := fun _ => le_rfl
      bundle := hb.reg.bundle
      reg := fun i => (lc i).reg
      rank := le_rfl
      cap := hb.cap
      deg := fun i => (lc i).deg
      apart := ha
      cell := cell }
  have mass : (p.cells n B C).mass = 2*(n+1 : ℝ) := by
    rw [← total_step]
    simp [Pens.mass, cells]
  have bound := setup.bounds.approx hY t (chunks_pos n)
  rw [mass, error_eq] at bound
  rw [err, add_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (p.value_le hb.reg.bundle hq Y C t n))
  rw [Coh.capAt, ← sub_div, abs_div, abs_of_pos hq]
  exact (div_le_iff₀' hq).mpr bound

end Portions
end Conjectures.Bsd.SpineP677.C09.Raw.Masks

/- C09/Masks/Venue -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}

/-- The leaf tapes, edges, spectator. -/
structure Venue (L : Weaver W G) (I : Type) where
  c : L.Cloth I
  p : I → Profile G
  lsc (i) : (p i).Lsc
  X : W.C.Ob

variable [W.Core]

/-- An isomorphism between tapes. -/
structure TapeIso (T S : Kernel W G) where
  f : W.G.Arr
  integral : W.Integral T.obj S.obj f
  iso : f.Iso
  kernel (P) : f.map (T.ker P) = S.ker P

lemma gen_mul (A B : W.C.Ob) : W.η.ob (A * B) = W.η.ob A * W.η.ob B := by
  rw [W.η.ob_mulT]

lemma host_mul (A B : W.C.Ob) : host (A * B) = host A * host B := by
  unfold host
  rw [gen_mul, full_mul]

namespace Venue
variable [Finite I] (v : Venue L I)

/-- Opposite tensor product. -/
def obj : W.C.Ob := v.c.obj * v.X

/-- Object complementary to a leaf. -/
def rem (i : I) : W.C.Ob := (v.c.erase i).obj * v.X

/-- Trial cut using mask pieces K on center T. -/
def play (T : Kernel W G) (K : J → W.G.Cut) (M : W.G.Cut) (C : J → W.G.Cut) :
    W.G.Cut :=
  Weaver.trialCut T.obj v.c.obj (v.c.incident T v.p) v.X M K C

/-- Opposite pressure domain. -/
def domain (M : W.G.Cut) (z : Z G) : W.G.Cut :=
  M ⊓ v.c.kernels (fun i => (v.p i).rt z) * host v.X

/-- Diagonal, as cylinder (including spectator). -/
def beam (T : Kernel W G) (i : I) : W.G.Cut :=
  T.diag (v.c.slot i) (v.p i) * host (v.rem i)

/-- Kernel, as cylinder. -/
def ray (z : Z G) (i : I) : W.G.Cut :=
  (v.c.slot i).ker ((v.p i).rt z) * host (v.rem i)

variable {T S : Kernel W G} {M : W.G.Cut}

lemma peel (i) : v.obj = (v.c.slot i).obj * v.rem i := by
  rw [obj, v.c.obj_peel (Weaver.removesSubtype i), mul_assoc]
  rfl

lemma host_obj : host v.obj = v.c.full * host v.X :=
  host_mul _ _

lemma bundle [L.Ready] (hx : W.Bundle v.X) : W.Bundle v.obj :=
  v.c.bundle.mul hx

lemma neutral [L.Ready] (hx : W.Neutral v.X) : W.Neutral v.obj :=
  v.c.neutral.mul hx

lemma bundle_rem [L.Ready] (hx : W.Bundle v.X) (i) : W.Bundle (v.rem i) :=
  (v.c.erase i).bundle.mul hx

lemma neutral_rem [L.Ready] (hx : W.Neutral v.X) (i) : W.Neutral (v.rem i) :=
  (v.c.erase i).neutral.mul hx

lemma domain_le (hM : M ≤ host v.obj) (z) : v.domain M z ≤ host v.obj :=
  inf_le_of_left_le hM

lemma play_le (T) (K : J → W.G.Cut) (hM : M ≤ host v.obj) (C) :
    v.play T K M C ≤ host T.obj * host v.obj :=
  (meets_le_self ..).trans (inf_le_of_right_le (mul_le_mul' le_rfl hM))

variable [L.Ready]

lemma ray_le (z i) : v.ray z i ≤ host v.obj := by
  rw [v.peel i, host_mul]
  exact mul_le_mul' ((v.c.basic i).ker_le _) le_rfl

lemma domain_meets (hM : M ≤ host v.obj) (z) :
    v.domain M z = meets M (v.ray z) := by
  rw [domain, ← v.c.kAll_false, v.c.kAll_meets,
    meets_mul_cut (U := v.c.full) le_rfl _ le_rfl]
  · rw [← v.host_obj, ← meets_inf_left, inf_eq_left.mpr hM]
    congr 1
    funext i
    rw [ray, rem, host_mul, ← mul_assoc]
    rfl
  exact fun _ => v.c.kAt_le ..


lemma beam_le (hT : T.Basic) (i) : v.beam T i ≤ host T.obj * host v.obj := by
  rw [v.peel i, host_mul, ← mul_assoc, ← host_mul]
  exact mul_le_mul' ((kerAlg hT (v.c.basic i)).diag_le _) le_rfl

lemma play_meets (hT : T.Basic) (K : J → W.G.Cut) (hM : M ≤ host v.obj) (C) :
    v.play T K M C =
      meets (meets (host T.obj * M) (v.beam T)) (fun j => W.cyl T.obj v.obj (K j) (C j)) := by
  unfold play Weaver.trialCut
  congr 1
  rw [v.c.incident_meets, meets_mul_cut (X := W.η.ob (T.obj * v.c.obj)) _ _ le_rfl]
  · rw [inf_comm, ← meets_inf_left, mul_assoc, ← v.host_obj,
        inf_eq_left.mpr (mul_le_mul' le_rfl hM)]
    congr 1
    funext i
    rw [beam, rem, host_mul, ← mul_assoc]
    rfl
  · exact (host_mul ..).ge
  · intro i
    rw [v.c.obj_peel (Weaver.removesSubtype i), ← mul_assoc, gen_mul, full_mul]
    exact mul_le_mul' ((kerAlg hT (v.c.basic i)).diag_le _) le_rfl

lemma map_beam (hT : T.Basic) (hS : S.Basic) (e : TapeIso T S) (i) :
    (e.f * (W.η.ob v.obj).id).map (v.beam T i) = v.beam S i := by
  have a := v.c.basic i
  have d := kerAlg hT a
  rw [v.peel i, gen_mul, id_mul, ← mul_assoc, beam, beam, map_mul_cut]
  · rw [Ob.map_id, inf_idem, d.map_iso hS a e.integral.on e.iso e.kernel
      (g := (W.η.ob (v.c.slot i).obj).id) ⟨rfl,rfl⟩ (Ob.iso_id _)]
    intro P
    rw [Ob.map_id, inf_eq_left.mpr (a.ker_le _)]
  · rw [src_mul, e.integral.on.src, src_id, ← gen_mul]
    exact d.diag_le _
  · rw [src_id]

lemma len_play (hT : T.Basic) (hS : S.Basic) (e : TapeIso T S)
    {K : J → W.G.Cut} (hK : ∀ j, K j ≤ host T.obj) (hM : M ≤ host v.obj)
    {C : J → W.G.Cut} (hC : ∀ j, C j ≤ host v.obj) :
    len (v.play T K M C) =
      len (v.play S (fun j => e.f.map (K j)) M C) := by
  have on := e.integral.on
  have hm := (W.η.ob v.obj).flat.mono_mul_id e.iso.mono
  rw [← hm.len_map (by rw [src_mul, on.src, src_id, full_mul]; exact v.play_le _ _ hM _)]
  congr 1
  rw [v.play_meets hT _ hM, v.play_meets hS _ hM,
      hm.map_meets, hm.map_meets]
  simp_rw [v.map_beam hT hS e]
  rw [map_mul_cut (by rw [on.src]) (by rw [src_id]; exact hM), map_full on.src, e.iso.epi.im, on.tgt, Ob.map_id, inf_eq_left.mpr hM]
  congr 1
  funext j
  have g := e.iso.epi.map_mul_cross (U := K j) (V := C j) (W.η.ob v.obj).epi_id
    (by rw [on.src]; exact hK j) (by rw [src_id]; exact hC j)
  rw [on.src, src_id, on.tgt, tgt_id, Ob.map_id, inf_eq_left.mpr (hC j)] at g
  exact g

end Venue
end Conjectures.Bsd.SpineP677.C09.Raw.Masks

/- C09/Masks/Reel -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}
variable [W.Core] {R : Rotor W G} {T : Kernel W G} {n : ℕ}

/-- Data to make masks on center tape `T`, at mesh level `n`. -/
structure Reel (R : Rotor W G) (T : Kernel W G) (n : ℕ) where
  center : T.Normal R
  tape : Spot n → Kernel W G
  profile : Spot n → Profile G
  normal (i : Spot n) : (tape i).Normal R
  apart : Pairwise fun i j => (tape i).obj.Apart (tape j).obj
  separated : T.obj.Apart (Finset.univ.ten fun i => (tape i).obj)
  basic : (T.amplify (Finset.univ.ten fun i => (tape i).obj)).Basic
  absorb : TapeIso (T.amplify (Finset.univ.ten fun i => (tape i).obj)) T
  lsc (i : Spot n) : (profile i).Lsc
  cell (z : Z G) (i : Spot n) :
    Conjectures.Bsd.SeedC03.C09.SoftHard.Cell z.R (step n) (tape i).obj ((tape i).ker ((profile i).rt z))

namespace Reel
variable (a : Reel R T n)

def tile (i : Spot n) : W.C.Ob := (a.tape i).obj

/-- Product of the auxiliaries. -/
def obj : W.C.Ob := Finset.univ.ten a.tile

def rest (i : Spot n) : W.C.Ob := Conjectures.Bsd.SeedC03.C09.SoftHard.rest a.tile i

/-- Amplified center. -/
abbrev thick : Kernel W G := T.amplify a.obj

def iso : TapeIso a.thick T := a.absorb

omit [W.Core] in lemma thick_basic : a.thick.Basic := a.basic

omit [W.Core] in lemma sep : T.obj.Apart a.obj := a.separated

/-- Edge diagonal on the amplified center. -/
def edge (i : Spot n) : W.G.Cut :=
  T.diag (a.tape i) (a.profile i) * host (a.rest i)

/-- Mask at a portion, on the amplified center. -/
def piece (l r : ℝ) : W.G.Cut :=
  meets (host a.thick.obj)
    fun i : {i : Spot n // pos i ∈ Set.Ico l r} => a.edge i

/-- Mask on T. -/
def mask (l r : ℝ) : W.G.Cut := a.iso.f.map (a.piece l r)

/-- Opposite cut for an auxiliary edge. -/
def kernel (z : Z G) (i : Spot n) : W.G.Cut := (a.tape i).ker ((a.profile i).rt z)

/-- Its cylinder on the auxiliary product. -/
def slab (z : Z G) (i : Spot n) : W.G.Cut := a.kernel z i * host (a.rest i)

lemma gen_sep : (W.η.ob T.obj).Apart (W.η.ob a.obj) :=
  W.η.apart_ob (W.η.dom_all _) (W.η.dom_all _) a.sep

lemma thick_obj : a.thick.obj = T.obj * a.obj :=
  a.sep.symm.commute.eq

lemma neutral : W.Neutral a.obj :=
  W.neutral_ten (fun i _ => (a.normal i).neutral)

lemma neutral_rest (i) : W.Neutral (a.rest i) :=
  W.neutral_ten (fun j _ => (a.normal j).neutral)

lemma peel (i) : a.obj = (a.tape i).obj * a.rest i := by
  have hs : insert i (Finset.univ.filter (· ≠ i)) = Finset.univ := by
    ext j
    simp [em]
  unfold obj
  rw [← hs, Finset.ten_insert (by simp)]
  · unfold rest Conjectures.Bsd.SeedC03.C09.SoftHard.rest
    congr 2
    ext j
    simp
  exact fun _ _ _ _ h => (a.apart h).commute

lemma slab_le (z i) : a.slab z i ≤ host a.obj := by
  rw [a.peel i, host_mul]
  exact mul_le_mul' ((a.normal i).ker_le _) le_rfl

lemma edge_le (i) : a.edge i ≤ host a.thick.obj := by
  rw [a.thick_obj, a.peel i, ← mul_assoc, host_mul]
  exact mul_le_mul' ((kerAlg a.center.toBasic (a.normal i).toBasic).diag_le _) le_rfl

lemma piece_le (l r) : a.piece l r ≤ host a.thick.obj :=
  meets_le_self ..

lemma mask_anti {l r l' r'} (h : Set.Ico l' r' ⊆ Set.Ico l r) :
    a.mask l r ≤ a.mask l' r' := by
  unfold mask
  apply Arr.map_mono
  unfold piece
  rw [le_meets_iff]
  refine ⟨meets_le_self .., fun i => ?_⟩
  exact meets_le (host a.thick.obj)
    (fun j : {j : Spot n // pos j ∈ Set.Ico l r} => a.edge j) ⟨i.val, h i.2⟩

lemma clear_mask [W.Scaled] [R.Law] [HasTapes R] (l r) :
    W.Clear T.obj (a.mask l r) := by
  refine Coh.Clear.map ?_ a.iso.integral a.center.neutral
  refine a.thick_basic.neutral.clear_full.meets fun i => ?_
  rw [a.thick_obj, a.peel i, ← mul_assoc]
  exact (clearDiag a.center (a.normal i).toInput _).mul
    (a.neutral_rest i).clear_full

variable {B : W.C.Ob}

lemma cyl_piece {C : W.G.Cut} (hc : C ≤ host B) (l r) :
    W.cyl a.thick.obj B (a.piece l r) C =
      meets (host a.thick.obj * host B)
        (fun i : {i : Spot n // pos i ∈ Set.Ico l r} =>
          W.cyl a.thick.obj B (a.edge i) C) := by
  unfold Coh.cyl piece host
  rw [cross_meets_left le_rfl _ hc, cross_full_left _ hc, full_mul]
  exact fun i => a.edge_le i

variable {C : J → W.G.Cut}

/-- Portion constraints across cells. -/
lemma distribute (p : Portions J) {U : W.G.Cut}
    (hu : U ≤ host a.thick.obj * host B) (hc : ∀ j, C j ≤ host B) :
    meets U (fun j => W.cyl a.thick.obj B (a.piece (p.l j) (p.r j)) (C j)) =
      meets U (fun i => W.cyl a.thick.obj B (a.edge i) (p.targets n B C i)) := by
  apply eq_of_forall_le_iff
  intro Y
  rw [le_meets_iff, le_meets_iff]
  unfold Portions.targets
  refine and_congr_right fun h => ⟨fun d i => ?_, fun d j => ?_⟩
  · by_cases e : ∃ j, pos i ∈ p.part j
    · obtain ⟨j, hj⟩ := e
      rw [p.spread_mem _ _ hj]
      have dj := d j
      rw [a.cyl_piece (hc j), le_meets_iff] at dj
      exact dj.2 ⟨i, hj⟩
    · rw [p.spread_out _ _ (not_exists.mp e), Coh.cyl, cross_full_right (a.edge_le _),
        full_mul]
      exact h.trans hu
  · rw [a.cyl_piece (hc j), le_meets_iff]
    refine ⟨h.trans hu, ?_⟩
    rintro ⟨i, hi⟩
    have di := d i
    rw [p.spread_mem _ _ (j := j) hi] at di
    exact di

variable [L.Ready] [Finite I] (v : Venue L I)

/-- Amplified trial in grouped form, with an arbitrary target per cell. -/
def augmented (M : W.G.Cut) (E : Spot n → W.G.Cut) : W.G.Cut :=
  meets (meets (host a.thick.obj * M) (v.beam a.thick))
    (fun i => W.cyl a.thick.obj v.obj (a.edge i) (E i))

lemma len_play (p : Portions J) {M : W.G.Cut} (hm : M ≤ host v.obj)
    (hc : ∀ j, C j ≤ host v.obj) :
    len (v.play T (fun j => a.mask (p.l j) (p.r j)) M C) =
      len (a.augmented v M (p.targets n v.obj C)) := by
  rw [show (fun j => a.mask (p.l j) (p.r j)) =
      (fun j => a.iso.f.map (a.piece (p.l j) (p.r j))) from rfl,
    ← v.len_play a.thick_basic a.center.toBasic a.iso
      (K := fun j => a.piece (p.l j) (p.r j)) (fun _ => a.piece_le ..) hm hc,
    v.play_meets a.thick_basic _ hm]
  exact congrArg len (a.distribute p ((meets_le_self ..).trans (mul_le_mul' le_rfl hm)) hc)

lemma beam_thick (i) :
    v.beam a.thick i = host a.obj * v.beam T i := by
  unfold Venue.beam thick
  have eq : (T.amplify a.obj).diag (v.c.slot i) (v.p i) =
      host a.obj * T.diag (v.c.slot i) (v.p i) :=
    (kerAlg a.center.toBasic (v.c.basic i)).amplify _ _
  rw [eq, mul_assoc]

end Reel
end Conjectures.Bsd.SpineP677.C09.Raw.Masks

/- C09/Masks/Fan -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}
variable [W.Core] {R : Rotor W G} {T : Kernel W G} {n : ℕ}

namespace Reel
variable (a : Reel R T n) [Finite I] (v : Venue L I)

def profiles : I ⊕ Spot n → Profile G := Sum.elim v.p a.profile

omit [W.Core] [Finite I] in
lemma profiles_lsc : ∀ i, (a.profiles v i).Lsc
  | .inl i => v.lsc i
  | .inr i => a.lsc i

def net (M : W.G.Cut) (E : Spot n → W.G.Cut) : KNet W G (I ⊕ Spot n) where
  obj := a.obj * v.obj
  mask := host a.obj * M
  tape := Sum.elim v.c.slot a.tape
  side := Sum.elim (fun i => v.rem i * a.obj)
    (fun i => a.rest i * W.post v.obj (E i))
  arrow := Sum.elim (fun _ => (W.η.ob a.obj).swap (W.η.ob v.obj))
    (fun i => (W.η.ob a.obj).id * (W.η.ob v.obj).proj (E i))

variable [L.Ready] {M : W.G.Cut} {E : Spot n → W.G.Cut}

lemma net_input (hL : L.Normal R) (hx : W.Bundle v.X)
    (hm : W.Reg v.obj M) (he : ∀ i, W.Reg v.obj (E i)) :
    (a.net v M E).Input R := by
  have A := a.neutral.bundle
  have tape : ∀ i, ((a.net v M E).tape i).Input R
    | .inl i => (v.c.normal hL i).toInput
    | .inr i => (a.normal i).toInput
  refine ⟨⟨A.reg_full.mul hm, fun i => (tape i).toBasic, ?_, ?_⟩, tape⟩
  · rintro (i | i)
    · exact (v.bundle_rem hx i).mul A
    · exact (a.neutral_rest i).bundle.mul (he i).bundle_post
  · rintro (i | i) <;> simp only [net, Sum.elim_inl, Sum.elim_inr, ← mul_assoc]
    · rw [← v.peel i]
      exact (W.isom_swap A hm.bundle).toIntegral
    · rw [← a.peel i]
      exact (W.integral_id A).mul (he i).integral_proj

lemma net_clear (hx : W.Neutral v.X)
    (hm : W.Clear v.obj M) (he : ∀ i, W.Clear v.obj (E i)) :
    (a.net v M E).Clear where
  mask := a.neutral.clear_full.mul hm
  side
    | .inl i => (v.neutral_rem hx i).mul a.neutral
    | .inr i => (a.neutral_rest i).mul (he i).neutral_post

omit [W.Core] in
private lemma comap_proj {A B : W.G.Ob} {X Y}
    (hx : X ≤ A.full) (hy : Y ≤ B.full) :
    (A.id * B.proj Y).comap (X * (B.quot Y).full) = A.cross B X Y := by
  simpa only [tgt_proj, src_proj, ker_proj hy] using (B.epi_proj Y).comap_id_mul_cyl hx

lemma net_kernel (hm : M ≤ host v.obj) (he : ∀ i, W.Reg v.obj (E i)) (z) :
    (a.net v M E).kernel (a.profiles v) z =
      ((W.η.ob a.obj).swap (W.η.ob v.obj)).comap
        (Conjectures.Bsd.SeedC03.C09.SoftHard.hard v.obj E a.tile (a.kernel z) (v.domain M z)) := by
  unfold KNet.kernel Conjectures.Bsd.SeedC03.C09.SoftHard.hard
  rw [show Conjectures.Bsd.RadcomMegaC07C08.meets (α := W.G.Cut) (ι := I ⊕ Spot n) =
    Conjectures.Bsd.SeedC03.meets from rfl, meets_sum]
  change _ = (_ : W.G.Arr).comap (meets (v.domain M z * host a.obj)
    (fun i => W.cyl v.obj a.obj (E i) (a.slab z i)))
  rw [comap_meets, comap_swap_mul le_rfl (v.domain_le hm z), v.domain_meets hm,
    mul_meets_cut le_rfl hm (v.ray_le z)]
  simp only [net, profiles, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · congr 1
    funext i
    rw [gen_mul, full_mul, ← mul_assoc]
    exact comap_swap_mul le_rfl (v.ray_le z i)
  · funext i
    rw [gen_mul, full_mul, ← mul_assoc, Coh.cyl,
      comap_swap_cross (a.slab_le z i) (he i).le,
      (he i).eta_post]
    exact comap_proj (a.slab_le z i) (he i).le

lemma cap_net (hm : W.Reg v.obj M) (he : ∀ i, W.Reg v.obj (E i)) (z) (q t : ℝ) :
    W.capAt q (a.net v M E).obj ((a.net v M E).kernel (a.profiles v) z) t =
      W.capAt q (v.obj * a.obj)
        (Conjectures.Bsd.SeedC03.C09.SoftHard.hard v.obj E a.tile (a.kernel z) (v.domain M z)) t := by
  rw [a.net_kernel v hm.le he]
  unfold Coh.capAt
  congr 1
  exact (W.isom_swap a.neutral.bundle hm.bundle).cap_comap _ _

omit [W.Core] in
private lemma swap_bigger {A B H : W.G.Ob} (h : H.Apart A) :
    H.id * A.swap B = A.swap (H * B) := by
  rw [swap_mul_right, h.symm.swap, ← id_mul, h.symm.commute.eq,
    mul_assoc, comp_id]
  rw [src_mul, src_id, src_swap]

lemma net_diag (he : ∀ i, W.Reg v.obj (E i)) :
    (a.net v M E).diag T (host T.obj) (a.profiles v) = a.augmented v M E := by
  unfold KNet.diag augmented
  rw [show Conjectures.Bsd.RadcomMegaC07C08.meets (α := W.G.Cut) (ι := I ⊕ Spot n) =
    Conjectures.Bsd.SeedC03.meets from rfl, meets_sum]
  simp only [net, profiles, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · congr 1
    · rw [a.thick_obj, host_mul, mul_assoc]
    funext i
    rw [gen_mul, full_mul, ← mul_assoc, a.beam_thick v,
        swap_bigger a.gen_sep]
    exact comap_swap_mul le_rfl ((v.beam_le a.center.toBasic i).trans_eq (full_mul ..).symm)
  · funext i
    rw [gen_mul, full_mul, ← mul_assoc, ← mul_assoc, ← id_mul,
        ← gen_mul, ← a.thick_obj, (he i).eta_post]
    exact comap_proj (a.edge_le i) (he i).le

end Reel
end Conjectures.Bsd.SpineP677.C09.Raw.Masks

/- C09/Masks/Comparison -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}
open Filter Topology
variable [W.Core] {R : Rotor W G} {T : Kernel W G} {m n : ℕ}
variable [Finite I] [Fintype J]

namespace Portions
variable (p : Portions J) (v : Venue L I)

/-- Select masks of the portions. -/
def select (d : ℝ → ℝ → W.G.Cut) (j : J) := d (p.l j) (p.r j)

/-- Rank of trial selection. -/
def trial (T : Kernel W G) (d : ℝ → ℝ → W.G.Cut) (M : W.G.Cut) (C : J → W.G.Cut) :=
  len (v.play T (p.select d) M C)

/-- True pressure, using opposite domain with shift z and
the corresponding scale. -/
def target (M : W.G.Cut) (C : J → W.G.Cut) (t : ℝ) (z : Z G) :=
  p.value z.R v.obj (v.domain M z) C t

variable [L.Ready] (a : Reel R T n)

/-- Capacity at finite mesh, with the same shift. -/
private def cap (M : W.G.Cut) (C : J → W.G.Cut) (z : Z G) :=
  let N := a.net v M (p.targets n v.obj C)
  W.capAt z.R N.obj (N.kernel (a.profiles v) z) T.width

variable {M : W.G.Cut} {C : J → W.G.Cut}

private lemma cap_le [Conjectures.Bsd.SeedC03.C09.SoftHard.Service.{0}]
    (hm : W.Reg v.obj M) (z : Z G) (hb : Light v.obj (host v.obj) z.R)
    (hc : ∀ j, Light v.obj (C j) z.R) :
    |p.cap v a M C z - p.target v M C T.width z| ≤
      p.err T.width n * W.r v.obj := by
  have he : ∀ i, W.Reg v.obj (p.targets n v.obj C i) :=
    p.spread_all hb.reg (fun j => (hc j).reg)
  simp only [cap]
  rw [a.cap_net v hm he]
  exact p.estimate z.R_pos (v.domain_le hm.le z) hb hc
    (T := a.tile) (Z := a.kernel z) a.apart (a.cell z) _

private lemma cap_late [Conjectures.Bsd.SeedC03.C09.SoftHard.Service.{0}]
    (hm : W.Reg v.obj M) (hc : ∀ j, W.Reg v.obj (C j)) :
    ∀ᶠ t in atTop,
      |p.cap v a M C (Z.tau t) - p.target v M C T.width (Z.tau t)| ≤
        p.err T.width n * W.r v.obj := by
  have hz : Tendsto (fun t => (Z.tau t : Z G).R) atTop atTop := Real.tendsto_exp_atTop
  filter_upwards [hz.eventually (eventually_light hm.bundle.reg_full),
    hz.eventually (eventually_all.mpr fun j => eventually_light (hc j))]
  exact fun t => p.cap_le v a hm _


omit [Fintype J] in
private lemma rank_eq (hm : W.Reg v.obj M) (hc : ∀ j, W.Reg v.obj (C j)) :
    p.trial v T a.mask M C =
      len ((a.net v M (p.targets n v.obj C)).diag T (host T.obj) (a.profiles v)) := by
  have he : ∀ i, W.Reg v.obj (p.targets n v.obj C i) :=
    p.spread_all hm.bundle.reg_full hc
  rw [a.net_diag v he]
  exact a.len_play v p hm.le (fun j => (hc j).le)

variable [W.Scaled] [R.Law] [HasTapes R]

omit [Fintype J] in
private lemma cap_tendsto (hL : L.Normal R) (hx : W.Bundle v.X)
    (hm : W.Reg v.obj M) (hc : ∀ j, W.Reg v.obj (C j)) :
    Tendsto (fun t => p.cap v a M C (Z.tau t)) atTop (𝓝 (p.trial v T a.mask M C)) := by
  have he : ∀ i, W.Reg v.obj (p.targets n v.obj C i) :=
    p.spread_all hm.bundle.reg_full hc
  have h := (star_spec a.center).late Profile.lsc_zero
    (by rw [a.center.ker_zero]; exact a.center.neutral.bundle.reg_full)
    (a.net_input v hL hx hm he) (a.profiles_lsc v)
  rw [a.center.ker_zero,
      show len (W.η.ob T.obj).full = T.width from a.center.rank_eq] at h
  rw [p.rank_eq v a hm hc]
  exact h

variable [Conjectures.Bsd.SeedC03.C09.SoftHard.Service.{0}]

lemma clear_compare (hL : L.Normal R) (hx : W.Neutral v.X)
    (hm : W.Clear v.obj M) (hc : ∀ j, W.Clear v.obj (C j)) :
    |p.trial v T a.mask M C - p.target v M C T.width 1| ≤ p.err T.width n * W.r v.obj := by
  have hb := hm.neutral.clear_full
  have he : ∀ i, W.Clear v.obj (p.targets n v.obj C i) := p.spread_all hb hc
  have h : p.cap v a M C 1 = p.trial v T a.mask M C := by
    rw [p.rank_eq v a hm.reg (fun j => (hc j).reg)]
    exact (star_spec a.center).clear (a.net_input v hL hx.bundle hm.reg (fun i => (he i).reg))
      (a.net_clear v hx hm he) (a.profiles_lsc v) 1
  have e : (1 : Z G).R = 1 := by simp
  rw [← h]
  exact p.cap_le v a hm.reg _ (e.symm ▸ light_one hb) (e.symm ▸ fun j => light_one (hc j))

variable (b : Reel R T m)

private lemma regular_compare (hL : L.Normal R) (hx : W.Bundle v.X)
    (hm : W.Reg v.obj M) (hc : ∀ j, W.Reg v.obj (C j)) :
    |p.trial v T a.mask M C - p.trial v T b.mask M C| ≤
      (p.err T.width n + p.err T.width m) * W.r v.obj := by
  apply le_of_tendsto (((p.cap_tendsto v a hL hx hm hc).sub
    (p.cap_tendsto v b hL hx hm hc)).abs)
  filter_upwards [p.cap_late v a hm hc, p.cap_late v b hm hc] with t ha hb
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ha ((abs_sub_comm ..).trans_le hb))

lemma mesh_compare [W.Dense] (hL : L.Normal R) (hx : W.Bundle v.X)
    (hm : M ≤ host v.obj) (hc : ∀ j, C j ≤ host v.obj) :
    |p.trial v T a.mask M C - p.trial v T b.mask M C| ≤
      (p.err T.width n + p.err T.width m) * W.r v.obj := by
  have approx {X} (h : X ≤ host v.obj) :
      ∃ x, (∀ k : ℕ, W.Reg v.obj (x k)) ∧ Tendsto x atTop (𝓝 X) :=
    mem_closure_iff_seq_limit.mp (Coh.Dense.visible ⟨v.bundle hx, h⟩).mem_closure
  obtain ⟨x, hx', hxM⟩ := approx hm
  choose c hc' hcC using fun j => approx (hc j)
  have cont (d) :
      Tendsto (fun k => p.trial v T d (x k) (fun j => c j k))
        atTop (𝓝 (p.trial v T d M C)) := by
    unfold trial Venue.play Weaver.trialCut Coh.cyl
    refine (continuous_len.tendsto _).comp ?_
    apply Conjectures.Bsd.SeedC03._tendsto_meets
    · exact tendsto_const_nhds.inf_nhds (tendsto_const_nhds.mul hxM)
    · exact fun j => Ob.tendsto_obCross _ _ tendsto_const_nhds (hcC j)
  exact le_of_tendsto' ((cont _).sub (cont _)).abs fun k =>
    p.regular_compare v a b hL hx (hx' k) (fun j => hc' j k)

end Portions
end Conjectures.Bsd.SpineP677.C09.Raw.Masks

/- C09/Masks/Exact -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}
open Filter Topology
variable [W.Core]

/-- Exact pressure masks at a single center. -/
structure Ideal (L : Weaver W G) (T : Kernel W G)
    (d : ℝ → ℝ → W.G.Cut) : Prop where
  clear (l r) : W.Clear T.obj (d l r)
  anti {l r l' r'} : Set.Ico l' r' ⊆ Set.Ico l r → d l r ≤ d l' r'
  trial {I J : Type} [Finite I] [Fintype J]
      (p : Portions J) (v : Venue L I) (hx : W.Neutral v.X)
      {M} {C : J → W.G.Cut} (hm : W.Clear v.obj M)
      (hc : ∀ j, W.Clear v.obj (C j)) :
    p.trial v T d M C = p.target v M C T.width 1

variable {R : Rotor W G} {T : Kernel W G} {U : Ultrafilter ℕ}

private structure Fixed (L : Weaver W G) (a : ∀ n, Reel R T n)
    (F : Coh.Strong W W) : Prop where
  center : F.c.ob T.obj = T.obj
  tape (d w) : F.c.ob (L.tape d w).obj = (L.tape d w).obj
  diag (d w P) : F.g.cut (T.diag (L.tape d w) P) = T.diag (L.tape d w) P
  mask (n l r) : F.g.cut ((a n).mask l r) = (a n).mask l r

private lemma near_fixed (L : Weaver W G) (a : ∀ n, Reel R T n) :
    ∀ᶠ F in near W, Fixed L a F := by
  have tape : ∀ᶠ F in near W, ∀ d w, F.c.ob (L.tape d w).obj = (L.tape d w).obj :=
    near_forall W fun _ => near_forall W fun _ => near_c_ob W _
  have diag : ∀ᶠ F in near W, ∀ d w P,
      F.g.cut (T.diag (L.tape d w) P) = T.diag (L.tape d w) P :=
    near_forall W fun _ => near_forall W fun _ => near_forall W fun _ => near_g_cut W _
  have mask : ∀ᶠ F in near W, ∀ n l r,
      F.g.cut ((a n).mask l r) = (a n).mask l r :=
    near_forall W fun _ => near_forall W fun _ => near_forall W fun _ => near_g_cut W _
  filter_upwards [near_c_ob W T.obj, tape, diag, mask]
  exact fun _ => Fixed.mk

variable [Finite I]
variable {a : ∀ n, Reel R T n} {F : Coh.Strong W W}

private lemma Fixed.center_gen (h : Fixed L a F) :
    F.g.ob (W.η.ob T.obj) = W.η.ob T.obj := by
  rw [← F.eta_ob, h.center]

private lemma Fixed.cloth (h : Fixed L a F) (c : L.Cloth I) :
    F.g.ob (W.η.ob c.obj) = W.η.ob c.obj := by
  rw [← F.eta_ob]
  congr 1
  unfold Weaver.Cloth.obj Weaver.batch
  exact Finset.ten_induction (fun X => F.c.ob X = X)
    (fun X Y hx hy => by rw [F.c.ob_mulT, hx, hy]) F.c.ob_one (fun _ _ => h.tape ..)

private lemma Fixed.full (h : Fixed L a F) (c : L.Cloth I) :
    F.g.cut c.full = c.full := by
  unfold Weaver.Cloth.full
  rw [F.g.cut_fullT, h.cloth]

private lemma Fixed.incident [L.Ready]
    (h : Fixed L a F) (c : L.Cloth I) (P) :
    F.g.cut (c.incident T P) = c.incident T P := by
  rw [c.incident_meets, map_meets_finite F.g.cut]
  · rw [F.g.cut_mul, F.g.cut_fullT, h.center_gen, h.full]
    congr 1
    funext i
    rw [F.g.cut_mul, h.full]
    unfold Weaver.Cloth.slot
    rw [h.diag]
  · intro i Z hz
    apply F.g.cut_infT (show Z ≤ host (T.obj * c.obj) from hz.trans_eq (host_mul ..).symm)
    rw [c.obj_peel (Weaver.removesSubtype i), ← mul_assoc, gen_mul, full_mul]
    exact mul_le_mul' ((kerAlg (a 0).center.toBasic (c.basic i)).diag_le _) le_rfl

private lemma fold_inf {κ : Type} [Fintype κ]
    {A : Type*} [ConditionallyCompleteLattice A] [OrderBot A] (x : A) (f : κ → A) :
    Finset.univ.fold min x f = meets x f := by
  apply eq_of_forall_le_iff
  intro y
  have h (s : Finset κ) : y ≤ s.fold min x f ↔ y ≤ x ∧ ∀ i ∈ s, y ≤ f i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih => simp [ih, and_left_comm]
  simp [h, le_meets_iff]

private lemma spect_trial (v : Venue L I) {k} (e : Fin k ≃ J)
    (T : Kernel W G) (K : J → W.G.Cut) (M : W.G.Cut) (C : J → W.G.Cut) :
    spectCut (W.η.ob T.obj) (W.η.ob v.c.obj) (v.c.incident T v.p) (K ∘ e)
        (W.η.ob v.X) M (C ∘ e) =
      v.play T K M C := by
  unfold spectCut Venue.play Weaver.trialCut Coh.cyl
  rw [fold_inf, gen_mul]
  exact meets_comp_surjective _ (fun j => (W.η.ob T.obj).cross
    (W.η.ob v.c.obj * W.η.ob v.X) (K j) (C j)) e.surjective

variable [L.Ready] [Fintype J] [W.Scaled] [W.Trimmed] [W.Dense]
variable [R.Law] [HasTapes R]
variable [Conjectures.Bsd.SeedC03.C09.SoftHard.Service.{0}]

private theorem test (hL : L.Normal R) (a : ∀ n, Reel R T n)
    (p : Portions J) (v : Venue L I) {k} (e : Fin k ≃ J) (n m : ℕ) :
    SpectBound (W.η.ob T.obj) (W.η.ob v.c.obj) (v.c.incident T v.p)
      (p.select (a n).mask ∘ e) (p.select (a m).mask ∘ e)
      ((p.err T.width n + p.err T.width m) * W.r v.c.obj) := by
  refine W.spectBound_of_bundle ((v.c.incident_le ..).trans_eq (full_mul ..).symm)
    (fun _ => ((a n).clear_mask ..).reg.le)
    (fun _ => ((a m).clear_mask ..).reg.le) ?_
  intro X hX M Z
  obtain ⟨C, rfl⟩ : ∃ C, Z = C ∘ e := ⟨Z ∘ e.symm, by ext; simp⟩
  intro hM hC
  let w := { v with X := X }
  have eq : (W.η.ob v.c.obj * W.η.ob X).full = host w.obj := by
    rw [← gen_mul]; rfl
  rw [eq] at hM hC
  have hc (j) : C j ≤ host w.obj := by simpa using hC (e.symm j)
  rw [show (W.η.ob X).rk = W.r X from rfl, mul_assoc, ← W.r_mul]
  have h := p.mesh_compare w (a n) (a m) hL hX hM hc
  unfold Portions.trial at h
  rw [← spect_trial w e, ← spect_trial w e] at h
  exact h

private theorem returned_compare (hL : L.Normal R) (a : ∀ n, Reel R T n)
    [FreeUl U] (P : Coh.Pan W U) (f : Fixed L a P.ret) (d)
    (hd : ∀ l r, P.Rep (W.η.ob T.obj) (fun n => (a n).mask l r) (d l r))
    (p : Portions J) (v : Venue L I)
    {M} (hm : M ≤ host v.obj) {C} (hc : ∀ j, C j ≤ host v.obj) (m : ℕ) :
    |p.trial v T d M C - p.trial v T (a m).mask M C| ≤
      p.err T.width m * W.r v.obj := by
  let e := (Fintype.equivFin J).symm
  have spec : SpectBound (W.η.ob T.obj) (W.η.ob v.c.obj) (v.c.incident T v.p)
      (p.select d ∘ e) (p.select (a m).mask ∘ e)
      (p.err T.width m * W.r v.c.obj) := by
    rw [← f.center_gen, ← f.cloth v.c]
    refine P.spect (k := fun n => p.select (a n).mask ∘ e)
      (k' := fun _ => p.select (a m).mask ∘ e)
      ((a m).center.neutral.bundle) v.c.bundle
      (P.fixed ((v.c.incident_le ..).trans_eq (full_mul ..).symm) (f.incident ..))
      (fun _ => hd ..) (fun _ => P.fixed (((a m).clear_mask ..).reg.le) (f.mask ..))
      ?_ (.of_forall fun n => test hL a p v e n m)
    have t := (p.err_tendsto T.width).mono_left (Conjectures.Bsd.C08Opt.FreeUl.le_atTop U)
    simpa only [zero_add] using (t.add_const (p.err T.width m)).mul_const (W.r v.c.obj)
  have full : host v.obj = (W.η.ob v.c.obj * W.η.ob v.X).full :=
    congrArg Ob.full (gen_mul _ _)
  have h := spec.bound (W.η.ob v.X) M (C ∘ e)
    (hm.trans_eq full) (fun j => (hc (e j)).trans_eq full)
  rw [spect_trial v e, spect_trial v e] at h
  rw [Venue.obj, W.r_mul, ← mul_assoc]
  exact h

lemma ideal [Monster W] [Coh.Pan.Theory]
    (hL : L.Normal R) (a : ∀ n, Reel R T n) : ∃ d, Ideal L T d := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have : FreeUl u := ⟨id, tendsto_id.mono_left (Ultrafilter.of_le _)⟩
  obtain ⟨P, f⟩ := Coh.Pan.Theory.exists_pan W u (near_fixed L a)
  have h (l r) : W.Cheap T.obj u (fun n => (a n).mask l r) := by
    unfold Coh.Cheap
    exact tendsto_const_nhds.congr (fun n => ((a n).clear_mask l r).chargeDist.symm)
  choose d hd cd using fun l r => P.cheap (a 0).center.neutral
    (h l r) (.of_forall fun n => ((a n).clear_mask ..).reg.le)
  refine ⟨d, ?_, ?_, ?_⟩
  · simpa only [f.center] using cd
  · exact fun h' => P.mono (hd ..) (hd ..) (.of_forall fun n => (a n).mask_anti h')
  · intro I J _ _ p v hx M C hm hc
    have t : Tendsto (fun m => p.err T.width m * W.r v.obj) atTop (𝓝 0) := by
      simpa using (p.err_tendsto T.width).mul_const (W.r v.obj)
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    rw [← add_zero (0 : ℝ)]
    apply ge_of_tendsto' (t.add t)
    intro m
    exact (abs_sub_le _ _ _).trans (add_le_add
      (returned_compare hL a P f d hd p v hm.reg.le (fun j => (hc j).reg.le) m)
      (p.clear_compare v (a m) hL hx hm hc))

end Conjectures.Bsd.SpineP677.C09.Raw.Masks

/- C09/Masks/Fit -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup} {L : Weaver W G} {I J : Type}
variable {T : Kernel W G} {d : ℝ → ℝ → W.G.Cut}

namespace Ideal

private lemma value_nonpos [Fintype J] (p : Portions J)
    {B : W.C.Ob} (hb : W.Neutral B) (Y : W.G.Cut) (C : J → W.G.Cut)
    {t : ℝ} (ht : t ≤ 0) :
    p.value 1 B Y C t = 0 := by
  rw [p.value_one]
  have g := hb.bundle.good.restrict_le Y
  refine le_antisymm (g.feasible.P_le_iff.mpr ?_) (g.P_nonneg ..)
  intro x hx
  have hp : (p.fee C).Nonneg := fun _ => le_max_right ..
  exact sub_nonpos.mpr ((add_nonpos (hb.le hx.1)
    (mul_nonpos_of_nonpos_of_nonneg ht (Cut.len_nonneg x))).trans (hp.loss_nonneg _))

lemma press [Finite I] [Fintype J] (h : Ideal L T d) {w} (hw : T.width = max w 0)
    (p : Portions J) (v : Venue L I) (hx : W.Neutral v.X)
    {M} {C : J → W.G.Cut} (hm : W.Clear v.obj M)
    (hc : ∀ j, W.Clear v.obj (C j)) :
    p.trial v T d M C =
      ((W.D v.obj).restrict (· ≤ M ⊓ v.c.kernels v.p * host v.X)).P (p.fee C) w := by
  rw [h.trial p v hx hm hc, Portions.target, hw, Z.R_one, Venue.domain]
  simp_rw [Profile.rt_one]
  rw [← p.value_one]
  rcases le_total 0 w with e|e
  · rw [max_eq_left e]
  · rw [max_eq_right e, value_nonpos p hm.neutral _ _ le_rfl, value_nonpos p hm.neutral _ _ e]

private def emptyVenue (L : Weaver W G) : Venue L Empty :=
  ⟨⟨⟨Empty.elim, fun {x} => x.elim⟩, Empty.elim⟩, Empty.elim, (fun i => i.elim), 1⟩

private def portion (l r : ℝ) : Portions Unit :=
  ⟨fun _ => l, fun _ => r, fun _ _ e => (e rfl).elim⟩

private lemma unit_pressure (l r w : ℝ) :
    ((W.D 1).restrict (· ≤ host 1)).P ((portion l r).fee (fun _ => ⊥)) w =
      max (w - max (r-l) 0) 0 := by
  let D := (W.D 1).restrict (· ≤ host 1)
  let p := (portion l r).fee (fun _ => (⊥ : W.G.Cut))
  have obj (x) : D.pObj p w x = W.deg 1 x + (w - max (r-l) 0) * len x := by
    rw [Deg.pObj, sub_mul, ← add_sub_assoc]
    have loss : p.loss x = max (r-l) 0 * len x := by
      simp [p, portion, Weaver.fees, Pens.loss]
    rw [loss]
    rfl
  have ln : len (host (1 : W.C.Ob)) = 1 := W.r_one
  have n := W.neutral_one
  have g : D.Good := n.bundle.good.restrict_le _
  refine le_antisymm (g.feasible.P_le_iff.mpr ?_) (max_le ?_ (g.P_nonneg ..))
  · intro x hx
    rw [obj]
    refine (add_le_of_nonpos_left (n.le hx.1)).trans ?_
    exact (mul_le_mul (le_max_left ..) ((len_mono hx.2).trans_eq ln)
      (Cut.len_nonneg x) (le_max_right ..)).trans_eq (mul_one _)
  · have f := n.clear_full
    have hh := g.feasible.pObj_le_P p w ⟨f.reg, le_rfl⟩
    rwa [obj, f.eq, zero_add, ln, mul_one] at hh

lemma length (h : Ideal L T d) {w} (hw : T.width = max w 0) (l r) :
    len (d l r) = max (w - max (r-l) 0) 0 := by
  let v := emptyVenue L
  have o : v.c.obj = 1 := v.c.obj_empty
  have x : v.X = 1 := rfl
  have o' : v.obj = 1 := by rw [Venue.obj, o, x, mul_one]
  have one : host (1 : W.C.Ob) = 1 := by unfold host; rw [W.η.ob_one, full_one]
  have n : W.Neutral v.obj := o'.symm ▸ W.neutral_one
  have ker : v.c.kernels v.p = 1 := Weaver.batch_empty _
  have inc : v.c.incident T v.p = host T.obj := by
    rw [v.c.incident_meets, meets_empty, v.c.full_empty, mul_one]
  have t := h.press hw (portion l r) v W.neutral_one
    n.clear_full (C := fun _ => ⊥) (fun _ => n.clear_bot)
  unfold Portions.trial Venue.play Weaver.trialCut at t
  rw [inc, ker, x, o, o', mul_one] at t
  simp only [host, W.η.ob_one, full_one, mul_one, inf_idem, Portions.select,
    portion, meets_const, Coh.cyl, cross_bot_right] at t
  have u := unit_pressure (W := W) l r w
  rw [one] at u
  rw [inf_eq_right.mpr (h.clear l r).reg.le] at t
  exact t.trans u

variable [L.Ready]

lemma transfer (h : Ideal L T d) {S} (e : TapeIso T S)
    (hT : T.Basic) (hS : S.Basic) (hw : T.width = S.width) :
    Ideal L S (fun l r => e.f.map (d l r)) where
  clear l r := (h.clear l r).map e.integral hS.neutral
  anti hi := e.f.map_mono (h.anti hi)
  trial p v hx _ _ hm hc := by
    rw [← hw, ← h.trial p v hx hm hc]
    exact (v.len_play hT hS e (K := p.select d)
      (fun _ => (h.clear ..).reg.le) hm.reg.le (fun j => (hc j).reg.le)).symm

lemma install (base : ∀ w, (L.base w).Basic) (m : ℝ → ℝ → ℝ → W.G.Cut)
    (h : ∀ w, Ideal L (L.base w) (m w)) :
    Weaver.Masked { L with maskBase := m } := by
  let L' := { L with maskBase := m }
  have g (c w) : Ideal L (L.tape c w) (L'.mask c w) := by
    have iso := W.isom_enter (base w).neutral.bundle c
    let e : TapeIso (L.base w) (L.tape c w) :=
      ⟨_, iso.toIntegral, iso.iso, fun _ => rfl⟩
    exact (h w).transfer e (base w) (L.basic ..) rfl
  exact
    { clear_mask := fun c w => (g c w).clear
      mask_anti := fun c w => (g c w).anti
      len_mask := fun c w => (g c w).length rfl
      pressure d w _ _ _ _ c P hp X hx _ hm l r hd _ hc :=
        (g d w).press rfl ⟨l, r, hd⟩ ⟨⟨c.color, c.width⟩, P, hp, X⟩ hx hm hc }

end Ideal
end Conjectures.Bsd.SpineP677.C09.Raw.Masks

/- C09/Masks/Supply -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Core] {G : QGroup}

private lemma tapeIso {A X : W.C.Ob} {f : W.G.Arr}
    (h : W.Isom (A * X) X f)
    {S : Kernel W G} (hS : S.Basic) :
    Nonempty (TapeIso ((S.amplify X).amplify A) (S.amplify X)) := by
  have m := h.mul (W.isom_id hS.neutral.bundle)
  rw [mul_assoc] at m
  refine ⟨⟨_, m.toIntegral, m.iso, fun P => ?_⟩⟩
  simp only [Kernel.amplify_ker]
  rw [← mul_assoc, ← full_mul, ← gen_mul,
      map_mul_cut, Ob.map_id, inf_eq_left.mpr (hS.ker_le P),
      map_full h.on.src, h.iso.epi.im, h.on.tgt]
  · rw [h.on.src]
  · rw [src_id]; exact hS.ker_le P

variable (R : Rotor W G) [HasTapes R]

/-- The rank-one absorption statement used for all the auxiliary tapes. -/
def Absorption : Prop :=
  ∀ [UPTheory] {W : Coh} [W.Core] [Monster W] {G : QGroup}
    (_R : Rotor W G) [HasTapes _R]
    (A : ℕ → W.C.Ob), (∀ n, W.Neutral (A n)) → (∀ n, W.r (A n) = 1) →
    ∃ Y : W.C.Ob, let X := Y.tag 0
      W.Neutral X ∧ W.r X = 1 ∧ ∀ n, ∃ f, W.Isom (A n * X) X f

private def auxTape {n} (i : Spot n) : Kernel W G :=
  (Conjectures.Bsd.RadcomC08Spine.tape R 1).tag (Real.exp i.val)

private def product (n : ℕ) : W.C.Ob :=
  Finset.univ.ten fun i : Spot n => (auxTape R i).obj

variable [W.Scaled] [R.Law] [Monster W]
variable [UPTheory] [Conjectures.Bsd.SeedC03.C08.CoreTheory] [Conjectures.Bsd.SeedC03.C08.SectionTheory]

private lemma supply (absorber : Absorption) : ∃ L : Weaver W G, (∀ w, (L.base w).Normal R) ∧
    ∀ w n, Nonempty (Reel R (L.base w) n) := by
  have k {n} (i : Spot n) : (auxTape R i).Normal R :=
    ⟨(Rotor.tape_input R 1).tag _, rfl⟩
  have width {n} (i : Spot n) : (auxTape R i).width = 1 := max_eq_left zero_le_one
  have pn (n) : W.Neutral (product R n) :=
    W.neutral_ten (fun i _ => (k i).neutral)
  have pr (n) : W.r (product R n) = 1 := by
    unfold product
    exact Finset.ten_induction (fun A => W.r A = 1)
      (fun _ _ h h' => by rw [W.r_mul, h, h', mul_one])
      W.r_one (fun i _ => (k i).rank_eq.trans (width i))
  obtain ⟨Y, nx, rx, absorb⟩ := absorber R _ pn pr
  let X := Y.tag 0
  let S w := (Conjectures.Bsd.RadcomC08Spine.tape R w).tag 0
  have s (w) : (S w).Input R := (Rotor.tape_input R w).tag 0
  have u (w) : ((S w).amplify X).ρ = 1 := congrArg₂ (· * ·) rx
    (show (S w).ρ = 1 from rfl) |>.trans (one_mul _)
  let L : Weaver W G :=
    { spool := fun w => ((S w).amplify X).obj
      ker := fun w => ((S w).amplify X).ker
      second := fun _ _ => ⊥
      maskBase := fun _ _ _ => ⊥ }
  have center (w) : ((S w).amplify X).Normal R :=
    ⟨(s w).amplify nx (rx.symm ▸ zero_lt_one), u w⟩
  have base (w) : L.base w = (S w).amplify X :=
    Kernel.ext rfl rfl rfl (u w).symm
  refine ⟨L, fun w => by rw [base]; exact center w, fun w n => ?_⟩
  rw [base]
  obtain ⟨f, hf⟩ := absorb n
  obtain ⟨iso⟩ := tapeIso hf (s w).toBasic
  have := Conjectures.Bsd.SeedC03.C08.SectionTheory.scaling R
  choose prof lsc cell using
    fun i : Spot n => (k i).exists_cell (width i) (step_pos n).le
  refine ⟨{
    center := center w
    tape := auxTape R
    profile := prof
    normal := k
    apart := ?_
    separated := ?_
    basic := ((center w).amplify (pn n) ((pr n).symm ▸ zero_lt_one)).toBasic
    absorb := iso
    lsc := lsc
    cell := fun z i => cell i z }⟩
  · intro i j h
    exact tag_apart _ _ (fun e =>
      h (Subtype.ext (Int.cast_injective (Real.exp_injective e))))
  · refine Finset.ten_induction (Apart (X * (S w).obj))
      (fun _ _ => Apart.mul_right) (by simp [Apart]) ?_
    intro i _
    have ne : (0 : ℝ) ≠ Real.exp i.val := (Real.exp_pos _).ne
    exact (tag_apart _ _ ne).mul_left (tag_apart _ _ ne)

end Conjectures.Bsd.SpineP677.C09.Raw.Masks

namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks

theorem maskService_of_absorption
    [Conjectures.Bsd.SeedC03.Sheet.UPTheory] [Coh.Pan.Theory]
    [Conjectures.Bsd.SeedC03.C08.CoreTheory] [Conjectures.Bsd.SeedC03.C08.SectionTheory]
    [Conjectures.Bsd.SeedC03.C09.SoftHard.Service.{0}] (absorber : Absorption) :
    Weaver.MaskService where
  masks _ R _ _ _ _ _ := by
    obtain ⟨L, b, reels⟩ := supply R absorber
    have h : L.Normal R := ⟨fun d w => ⟨(b w).tag d, rfl⟩⟩
    have := Weaver.ready_of_normal h
    choose m good using fun w => ideal h (fun n => (reels w n).some)
    let L' := { L with maskBase := m }
    have h' : L'.Normal R := ⟨h.normal⟩
    exact ⟨L', b, h', Weaver.ready_of_normal h', Ideal.install (fun w => (b w).toBasic) m good⟩

end Conjectures.Bsd.SpineP677.C09.Raw.Masks

namespace Conjectures.Bsd.SpineP677.C09.Raw

/-- Assemble the geometric link before applying any finite room construction. -/
theorem weaver_of_pan_absorption [UPTheory] (pan : Coh.Pan.Theory)
    (absorb : Masks.Absorption) : Weaver.Service := by
  have : Coh.Pan.Theory := pan
  have : Conjectures.Bsd.SeedC03.C08.CoreTheory := optimizer_core
  have : TensorPressureTheory := Conjectures.Bsd.SeedC03.tensorPressureTheory
  have : Conjectures.Bsd.SeedC03.C08.SectionTheory :=
    Conjectures.Bsd.SeedC03.C08.sectionTheory
  have : Conjectures.Bsd.SeedC03.C09.SoftHard.Service.{0} :=
    Conjectures.Bsd.SeedC03.C09.SoftHard.service
  have := Masks.maskService_of_absorption absorb
  have := Weaver.Formula.baseService
  exact Weaver.service

/-- The returned sky already has all the numerical and matrix laws.
    Its masked tapes are the ones in its link. -/
theorem linked_sky [UPTheory] (pan : Coh.Pan.Theory) (absorb : Masks.Absorption)
    {W : Coh} [W.Core] [W.Scaled] [W.Dense] [W.Trimmed] [Monster W]
    {G : QGroup} (hG : G.Full) (R : Rotor W G) [R.Law] [HasTapes R]
    {a : ℕ} (ha : 0 < a) (hb : PacketBound a (price R).cost) :
    ∃ (L : Weaver W G) (S : Sky G a),
      L.Link R S ∧ L.Masked ∧ S.Basic ∧ S.Laws ∧ S.MatrixLaw := by
  have := weaver_of_pan_absorption pan absorb
  obtain ⟨L,S,link,mask,basic⟩ := Weaver.Service.exists_link hG R ha hb
  have laws := lawServiceProof.proveLaws link
  exact ⟨L,S,link,mask,basic,laws,S.matrixLaw_of_laws⟩

end Conjectures.Bsd.SpineP677.C09.Raw

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open Conjectures.Bsd.SpineP677 Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.SeedC04 (EvalTheory)

/-- Assemble the original quantified task with all three remaining inputs explicit. -/
theorem roomTask_of_pan_absorption_leaf
    (pan : ∀ [EvalTheory] [UPTheory], Coh.Pan.Theory)
    (absorb : Masks.Absorption)
    (leaf : Conjectures.Bsd.SpineP677.C10.Room.LeafService) :
    SpineP677.RoomTask := by
  apply roomTask_of_actual
  intro ev up W _ _ _ _ _ _ G hG R _ _ a ha hp
  obtain ⟨L,S,link,masked,basic,_,matrix⟩ := linked_sky (@pan ev up) absorb hG R ha hp
  obtain ⟨room,action,sky,actual⟩ := leaf.actual hG R L S link
  exact ⟨room,action,actual,sky.symm ▸ matrix⟩

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNIncl)
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet instUPTensor)
open Conjectures.Bsd.DiagFirst (uob uarr uarr_on uarr_len uob_rk uob_mul fitsArr_of_on fits_mul)
open Conjectures.Bsd.C08Opt (FreeUl)

namespace Conjectures.Bsd.SeedC03.Sheet

variable {ι : Type} [UPTheory] (C : Sheet) [C.Length] [C.Reg]
  [C.Tensor] [C.Rectangle] [C.ProductLength]
local instance returnTensor (U : Ultrafilter ι) : (upSheet U (fun _ => C)).Tensor :=
  instUPTensor

/- Cat/Saturation/Defs -/
structure Ret (U : Ultrafilter ι) where
  φ : (upSheet U (fun _ => C)).Map C
  [total : φ.Total]
  [pp : φ.PP]
  [len : φ.LengthPreserving]
  [sym : φ.Sym]
  unit : φ.unit = 1
  Fixed : C.Ob → Prop
  ob_eq {X} : Fixed X → φ.ob (uob (C := fun _ => C) U (fun _ => X)) = X
  split_eq {X Y} : Fixed X → Fixed Y →
    φ.split (uob (C := fun _ => C) U (fun _ => X))
      (uob (C := fun _ => C) U (fun _ => Y)) = (X * Y).id

variable {C} {U : Ultrafilter ι}

structure Ret.Keeps (r : C.Ret U) (f : C.Arr) : Prop where
  src : r.Fixed f.src
  tgt : r.Fixed f.tgt
  arr_eq : r.φ.arr (uarr (C := fun _ => C) U (fun _ => f)) = f

variable (C)

class Sat : Prop where
  pin {ι : Type} (U : Ultrafilter ι) [FreeUl U] (Z : Set C.Arr) [Small.{0} Z] :
    ∃ r : C.Ret U, ∀ f ∈ Z, r.Keeps f

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Coh
class NSatTheory : Prop where
  sat [UPTheory] (W : Coh) [W.Core] [Monster W] : (cohN W).Sat
end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SeedC03.Sheet.Sat
open Ob Arr
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.ProductLength]
private theorem powers {X : C.Ob} (hX : X.rk = 1) (Z : C.Ob) (n : ℕ) :
    ∃ B : C.Ob, B.rk = n * Z.rk ∧ ∃ f, Arr.On f (Z.plus (X * B)) B ∧ len f = B.rk := by
  induction n with
  | zero => exact ⟨0, by simp [Ob.rk_zero], Ob.zero (Z.plus (X * 0)) 0, ⟨rfl,rfl⟩, by simp [Ob.rk_zero]⟩
  | succ n ih =>
    obtain ⟨B,hB,f,hf,h⟩ := ih
    refine ⟨Z.plus (X * B), ?_, Z.id.plus (X.id * f), (show Arr.On Z.id Z Z from ⟨rfl,rfl⟩).plus ((show Arr.On X.id X X from ⟨rfl,rfl⟩).mul hf), ?_⟩
    · rw [Ob.rk_plus, Ob.rk_mul, hX, hB, Nat.cast_succ]
      ring
    · rw [Arr.len_plus, Arr.len_mul, Ob.len_id, Ob.len_id, h, Ob.rk_plus, Ob.rk_mul]

/-- Approximately absorbing via an arrow of given image rank. -/
private def Weak (X U : C.Ob) (r : ℝ) :=
  ∃ f, Arr.On f (X * U) U ∧ len f = r

variable (supply : ∀ r : ℝ, 0 < r → ∃ X : C.Ob, X.rk = r)

include supply in
private theorem single {X : C.Ob} (hX : X.rk = 1) (n : ℕ) :
    ∃ U : C.Ob, U.rk = 1 ∧ Weak X U (1 - ((n:ℝ)+1)⁻¹) := by
  obtain ⟨Z,hZ⟩ := supply (((n:ℝ)+1)⁻¹) (by positivity)
  obtain ⟨B,hB,f,hf,h⟩ := powers hX Z n
  refine ⟨Z.plus (X * B), ?_, Arr.comp (Z.inr (X * B)) (X.id * f), (show Arr.On (Z.inr (X * B)) (X * B) (Z.plus (X * B)) from ⟨rfl,rfl⟩).comp ((show Arr.On X.id X X from ⟨rfl,rfl⟩).mul hf), ?_⟩
  · rw [Ob.rk_plus, Ob.rk_mul, hX, hB, hZ]
    field_simp
    ring
  · rw [(Ob.mono_inr (X := Z) (Y := X * B)).len_comp (by rw [tgt_mul, tgt_id, hf.tgt]; rfl), Arr.len_mul, Ob.len_id, h, hX, hB, hZ]
    field_simp
    ring

private theorem Weak.right {X U V : C.Ob} {r : ℝ}
    (h : Weak X U r) (hr : V.rk = 1) : Weak X (U * V) r := by
  obtain ⟨f,hf,e⟩ := h
  refine ⟨f * V.id, ?_, ?_⟩
  · rw [← mul_assoc]
    exact hf.mul (show Arr.On V.id V V from ⟨rfl,rfl⟩)
  · rw [Arr.len_mul, Ob.len_id, e, hr, mul_one]

private theorem Weak.left {X U V : C.Ob} {r : ℝ}
    (h : Weak X U r) (hr : V.rk = 1) : Weak X (V * U) r := by
  obtain ⟨f,hf,e⟩ := h.right hr
  have h0 := (show Arr.On X.id X X from ⟨rfl,rfl⟩).mul (V.swap_on U)
  refine ⟨Arr.comp (U.swap V) (Arr.comp f (X.id * V.swap U)),
    (U.swap_on V).comp (hf.comp h0), ?_⟩
  have i : (X.id * (V.swap U)).Iso := by
    have t := V.iso_swap U
    constructor
    · apply mono_of_left_inv (g := X.id * (V.swap U).inv)
      rw [← comp_mul_comp, t.inv_comp, src_mul, id_mul, id_comp]
      all_goals simp
    · apply epi_of_right_inv (g := X.id * (V.swap U).inv)
      rw [← comp_mul_comp, t.comp_inv, tgt_mul, id_mul, id_comp]
      all_goals simp
  rw [(U.iso_swap _).mono.len_comp (by rw [(hf.comp h0).tgt, (U.swap_on V).src]), i.epi.len_comp (by rw [hf.src, h0.tgt]), e]

include supply in
private theorem simultaneous {ι : Type} (X : ι → C.Ob) (hX : ∀ i, (X i).rk = 1)
    (n : ℕ) (s : Finset ι) :
    ∃ U : C.Ob, U.rk = 1 ∧ ∀ i ∈ s, Weak (X i) U (1 - ((n:ℝ)+1)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, Ob.rk_one, by simp⟩
  | insert i s _ ih =>
    obtain ⟨U,hu,f⟩ := ih
    obtain ⟨V,hv,g⟩ := single supply (hX i) n
    refine ⟨U * V, by rw [Ob.rk_mul, hu, hv, one_mul], ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact g.left hu
    · exact (f j hj).right hv


variable [UPTheory] [C.Reg]
local instance {κ : Type} (p : Ultrafilter κ) : (upSheet p (fun _ => C)).Tensor :=
  instUPTensor

private theorem up {κ : Type} {p : Ultrafilter κ}
    (X : C.Ob) (hX : X.rk = 1)
    (U : κ → C.Ob) (hU : ∀ i, (U i).rk = 1)
    {r : κ → ℝ} (hr : Tendsto r p (𝓝 1))
    (h : ∀ᶠ i in p, Weak X (U i) (r i)) :
    ∃ f, Arr.On f (uob (C := fun _ => C) p (fun _ => X) *
      uob (C := fun _ => C) p U) (uob (C := fun _ => C) p U) ∧ f.Iso := by
  have hx : UP.Fits (C := fun _ => C) p (fun _ => X) := ⟨1, .of_forall fun _ => hX.le⟩
  have hu : UP.Fits (C := fun _ => C) p U := ⟨1, .of_forall fun i => (hU i).le⟩
  rw [← uob_mul hx hu]
  let f i := Classical.epsilon fun a => Arr.On a (X * U i) (U i) ∧ len a = r i
  have hf : ∀ᶠ i in p, Arr.On (f i) (X * U i) (U i) ∧ len (f i) = r i :=
    h.mono fun _ hi => Classical.epsilon_spec hi
  have hon := hf.mono fun _ hi => hi.1
  have t := uarr_on (C := fun _ => C) (U := p) hon
  have hl : len (uarr (C := fun _ => C) p f) = 1 :=
    tendsto_nhds_unique (uarr_len (fitsArr_of_on (fits_mul hx hu) hu hon))
      (hr.congr' (hf.mono fun _ hi => hi.2.symm))
  refine ⟨_, t, Arr.mono_iff_len.mpr ?_, Arr.epi_iff_len.mpr ?_⟩
  · rw [t.src, hl]
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr fun i => by rw [Ob.rk_mul, hX, hU, mul_one]) (uob_rk (fits_mul hx hu))
  · rw [t.tgt, hl]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun i => (hU i).symm) (uob_rk hu)
variable [C.Sat]

include supply

theorem absorb {ι : Type} (X : ι → C.Ob) (hX : ∀ i, (X i).rk = 1) :
    ∃ U : C.Ob, U.rk = 1 ∧ ∀ i, ∃ f, Arr.On f (X i * U) U ∧ f.Iso := by
  classical
  let p : Ultrafilter (ℕ × Finset ι) := Ultrafilter.of (atTop ×ˢ atTop)
  have ph : (p : Filter (ℕ × Finset ι)) ≤ atTop ×ˢ atTop := Ultrafilter.of_le _
  have pf : Tendsto (@Prod.fst ℕ (Finset ι)) p atTop := tendsto_fst.mono_left ph
  have ps : Tendsto (@Prod.snd ℕ (Finset ι)) p atTop := tendsto_snd.mono_left ph
  have : FreeUl p := ⟨Prod.fst, pf⟩
  have hr : Tendsto (fun j : ℕ × Finset ι => 1 - ((j.1:ℝ)+1)⁻¹) p (𝓝 1) := by
    have hn : Tendsto (fun j : ℕ × Finset ι => (j.1:ℝ)) p atTop :=
      tendsto_natCast_atTop_atTop.comp pf
    simpa using tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_atTop_add_const_right _ 1 hn).inv_tendsto_atTop)

  choose B hB h using fun j : ℕ × Finset ι => simultaneous supply X hX j.1 j.2
  have b := uob_rk (C := fun _ => C) (U := p) (X := B) ⟨1, .of_forall fun i => (hB i).le⟩

  obtain ⟨R,hpin⟩ := Sat.pin (C := C) p (Set.range fun i => (X i).id)
  have hR (i) : R.Fixed (X i) := (hpin _ ⟨i,rfl⟩).src
  have total := R.total
  letI pp := R.pp
  letI keep : R.φ.LengthPreserving := R.len
  have sym := R.sym
  refine ⟨R.φ.ob (uob (C := fun _ => C) p B), ?_, fun i => ?_⟩
  · rw [R.φ.rk_ob (R.φ.dom_all _)]
    exact tendsto_nhds_unique b (tendsto_const_nhds.congr fun i => (hB i).symm)

  obtain ⟨f,hf,fi⟩ := up (X i) (hX i) B hB hr (by
    filter_upwards [ps.eventually (eventually_ge_atTop ({i} : Finset ι))] with j hj
    exact h j i (hj (Finset.mem_singleton_self i)))
  rw [← R.ob_eq (hR i)]
  have t := R.φ.arr_on hf
  have s := R.φ.iso_arr fi (R.φ.dom_all _)
  have st := R.φ.splits.split_on (uob (C := fun _ => C) p fun _ => X i) (uob (C := fun _ => C) p B)
  have si := R.φ.splits.split_iso (uob (C := fun _ => C) p fun _ => X i) (uob (C := fun _ => C) p B)
    (R.φ.dom_all _) (R.φ.dom_all _)
  exact ⟨_, t.comp (f := (R.φ.split _ _).inv) ⟨by simp [st.tgt], by simp [st.src]⟩, s.comp si.inv (by simp [st.src,t.src,hf.src])⟩


end Conjectures.Bsd.SeedC03.Sheet.Sat

namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks
open Conjectures.Bsd.RadcomMegaC07C08 (cohNuEta)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr widenCut widenOb)
open Conjectures.Bsd.RadcomMegaC07C08 (pullCharge_apply pp_cut_full)

private theorem widen_rank {W : Coh} [W.Core] (A : (cohN W).Ob) :
    W.r A.val = A.rk := by
  change (W.η.ob A.val).rk =
    Conjectures.Bsd.RadcomMegaC07C08.pullCharge (cohNuEta W) (Length.charge W.G) A.full
  rw [pullCharge_apply _ _ (X := A) le_rfl, pp_cut_full]
  rfl

theorem absorption_of_nsat (sat : Coh.NSatTheory) : Absorption := by
  intro _ W _ _ G R _ A hne hr
  have supply (r : ℝ) (hr : 0 < r) : ∃ S : (cohN W).Ob, S.rk = r := by
    refine ⟨⟨_, (Rotor.tape_normal R r).neutral⟩, ?_⟩
    refine (widen_rank (W := W) ⟨_, (Rotor.tape_normal R r).neutral⟩).symm.trans ?_
    exact (Rotor.tape_normal R r).rank_eq.trans (Rotor.tape_width_of_nonneg R hr.le)
  have := sat.sat W
  obtain ⟨U, rU, hU⟩ := Conjectures.Bsd.SeedC03.Sheet.Sat.absorb supply
    (fun n => ⟨A n,hne n⟩) (fun n => (widen_rank _).symm.trans (hr n))
  have neu := U.property
  have tag := W.isom_enter neu.bundle 0
  refine ⟨U.val, neu.of_iso (Tag.enter_on ..) (Tag.enter_iso ..),
    tag.r.symm.trans ((widen_rank U).trans rU), fun n => ?_⟩
  obtain ⟨f, hf, hi⟩ := hU n
  have on : Arr.On (widenArr f) (A n * U.val) U.val :=
    ⟨congrArg (fun X : (cohN W).Ob => X.val) hf.src,
     congrArg (fun X : (cohN W).Ob => X.val) hf.tgt⟩
  have iso : (widenArr f).Iso :=
    ⟨congrArg widenCut hi.1, congrArg widenCut hi.2⟩
  have e : W.Isom (A n * U.val) U.val (W.η.arr (widenArr f)) :=
    W.isom_eta ((hne _).bundle.mul neu.bundle) on iso
  exact ⟨_, (tag.comp e).comp ((W.isom_id (hne n).bundle).mul tag.inv)⟩

end Conjectures.Bsd.SpineP677.C09.Raw.Masks

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open Conjectures.Bsd.SpineP677.C09.Raw
open Conjectures.Bsd.SeedC04 (EvalTheory)

/-- Only the two return constructions and the finite room service are inputs here.
    The link, its numerical laws and its matrix law are produced on the same rotor. -/
theorem roomTask_of_pan_nsat_leaf
    (pan : ∀ [EvalTheory] [UPTheory], Coh.Pan.Theory)
    (nsat : ∀ [EvalTheory] [UPTheory], Coh.NSatTheory)
    (leaf : SpineP677.C10.Room.LeafService) :
    SpineP677.RoomTask := by
  apply roomTask_of_actual
  intro ev up W _ _ _ _ _ _ G hG R _ _ a ha hp
  have absorb : Masks.Absorption := Masks.absorption_of_nsat (@nsat ev up)
  obtain ⟨L,S,link,masked,basic,_,matrix⟩ := linked_sky (@pan ev up) absorb hG R ha hp
  obtain ⟨room,action,sky,actual⟩ := leaf.actual hG R L S link
  exact ⟨room,action,actual,sky.symm ▸ matrix⟩

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed

end
