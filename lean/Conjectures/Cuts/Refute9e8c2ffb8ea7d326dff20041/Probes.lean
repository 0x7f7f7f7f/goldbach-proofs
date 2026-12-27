import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Regions

/- Joint legal families of regions and samples. A single support bound works on each probe. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open GermKit
open scoped Classical

namespace WriteObstruction

namespace Deck

variable {H : Scale} (D : Deck H) {A : Wire H} {I : Obj.{0}}

/-- Both coordinates are coded level by level, with one support bound for
the entire family and all levels. -/
def Tested {A : I → Wire H} (U : ∀ i, D.Region (A i)) :=
  (∀ n, P751.Coded (fun i => ((U i).lo n).z)) ∧
  (∀ n, P751.Coded (fun i => ((U i).hi n).z)) ∧
  (∃ r : Hy ℝ, 0 ≤ r ∧ H.Mod r ∧ ∀ i n,
    Guards (D.z n) r ((U i).lo n).z ((U i).hi n).z)

def regionSpace : Space.{2} where
  Carrier := ULift.{2} ((ℕ → Z) × (ℕ → Z))
  plot := fun {Q} x =>
    (∀ n, P751.Coded (I := Q.obj) (fun i => (x i).down.1 n)) ∧
    (∀ n, P751.Coded (I := Q.obj) (fun i => (x i).down.2 n)) ∧
    (∃ r : Hy ℝ, 0 ≤ r ∧ H.Mod r ∧ ∀ i n,
      Guards (D.z n) r ((x i).down.1 n) ((x i).down.2 n))
  empty := by
    intro Q h x
    have emptyCode (f : Q → Z) : P751.Coded (I := Q.obj) f := by
      rw [show f = fun _ => P751.zero from funext fun i => (h ⟨i⟩).elim]
      exact Coded.const _ _
    exact ⟨fun _ => emptyCode _, fun _ => emptyCode _, 0, le_rfl, mod_zero H,
      fun i => (h ⟨i⟩).elim⟩
  reindex := by
    rintro Q L x ⟨hl, hr, r, hn, hm, hg⟩ u
    exact ⟨fun n => (hl n).pull u, fun n => (hr n).pull u, r, hn, hm,
      fun i => hg (ieval u i)⟩
  patch := by
    rintro Q p x y z ⟨xl, xr, r, rn, rm, gx⟩ ⟨yl, yr, s, sn, sm, gy⟩ hl hr
    have splice (f : ULift.{2} ((ℕ → Z) × (ℕ → Z)) → Z)
        (hx : P751.Coded (I := Q.obj) (fun i => f (x i)))
        (hy : P751.Coded (I := Q.obj) (fun i => f (y i))) :
        P751.Coded (I := Q.obj) (fun i => f (z i)) := by
      have he (i : Q) : f (z i) = if Truth (ieval p i) then f (x i) else f (y i) := by
        split
        · exact congrArg f (hl i ‹_›)
        · exact congrArg f (hr i ‹_›)
      unfold Coded
      simp only [he, apply_ite]
      exact Enc.patch p hx hy
    refine ⟨fun n => splice (fun w => w.down.1 n) (xl n) (yl n),
      fun n => splice (fun w => w.down.2 n) (xr n) (yr n),
      r + s, add_nonneg rn sn, mod_add rm sm, ?_⟩
    intro i n
    by_cases hi : Truth (ieval p i)
    · rw [hl i hi]
      exact (gx i n).enlarge (le_add_of_nonneg_right sn)
    · rw [hr i hi]
      exact (gy i n).enlarge (le_add_of_nonneg_left rn)

instance regionLaw (A : Wire H) : Law (D.Region A) D.regionSpace :=
  ⟨fun U => ULift.up (fun n => (U.lo n).z, fun n => (U.hi n).z)⟩

theorem region_plot {Q : Probe} {A : Q → Wire H} (U : ∀ i, D.Region (A i)) :
    Plot U ↔ D.Tested (I := Q.obj) U := Iff.rfl

instance allRegions (A : Wire H) : AllLegal (D.Region A) where
  legal_all U Q := by
    apply (D.region_plot (Q := Q) (fun _ => U)).mpr
    obtain ⟨r, hn, hm, hg⟩ := U.bound
    exact ⟨fun n => Coded.const _ (U.lo n).z, fun n => Coded.const _ (U.hi n).z,
      r, hn, hm, fun _ => hg⟩

theorem tested_of (hi : H.Small I) {A : I → Wire H} {U : ∀ i, D.Region (A i)}
    (hu : LegalFam U) : D.Tested U := by
  have ht := (D.region_plot (Q := ⟨I, test hi⟩) (fun i => U (ieval (iid I) i))).mp
    (hu ⟨I, test hi⟩ (iid I))
  rw [show ieval (iid I) = fun i => i from funext (idEval I)] at ht
  exact ht

end Deck

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open GermKit
open scoped Classical

namespace WriteObstruction

namespace Deck

variable {H : Scale} (D : Deck H) {A : Wire H} {I : Obj.{0}}

/-- The graph probe supplies one bound across every row and every level. -/
theorem tested_rows {Q : Probe} {F : Q → Obj.{0}}
    (h : XTR.EnginePlot.IndexPlot F) (sm : ∀ p, H.Small (F p))
    {W : ∀ p, F p → Wire H} {U : ∀ p i, D.Region (W p i)}
    (hu : XTR.EnginePlot.Row (P := Q) (I := F) U) :
    (∀ n, P751.Rows (Q := Q) (F := F) (fun p i => ((U p i).lo n).z)) ∧
    (∀ n, P751.Rows (Q := Q) (F := F) (fun p i => ((U p i).hi n).z)) ∧
    ∃ r : Hy ℝ, 0 ≤ r ∧ H.Mod r ∧ ∀ p i n,
      Guards (D.z n) r ((U p i).lo n).z ((U p i).hi n).z := by
  have each (L : Probe) (u : Arr L.obj Q.obj) (k : ∀ q, F (ieval u q))
      (hk : XTR.EnginePlot.BoxedU (P := L) (I := fun q => F (ieval u q)) k) :=
    (D.region_plot (Q := L) (fun q => U (ieval u q) (k q))).mp (hu L u k hk)
  refine ⟨fun n L u k hk => (each L u k hk).1 n,
    fun n L u k hk => (each L u k hk).2.1 n, ?_⟩
  exact row_bound h sm
    (fun p i r => ∀ n, Guards (D.z n) r ((U p i).lo n).z ((U p i).hi n).z)
    (fun L u k hk => (each L u k hk).2.2)

end Deck

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open GermKit
open scoped Classical

namespace WriteObstruction

namespace Deck

variable {H : Scale} (D : Deck H) {Q : Probe} {A B : Q → Wire H}
  {U : ∀ i, D.Region (A i)} {V : ∀ i, D.Region (B i)} {f : ∀ i, Hom (A i) (B i)}

theorem plot_null (A : Q → Wire H) : Plot (I := Q) (fun i => D.nullRegion (A i)) := by
  apply (D.region_plot (Q := Q) _).mpr
  exact ⟨fun _ => Coded.const Q.obj P751.zero, fun _ => Coded.const Q.obj P751.zero,
    0, le_rfl, mod_zero H, fun _ n => Guards.bottom (D.z n)⟩

theorem plot_image (hu : Plot U) (hf : Plot f) :
    Plot (I := Q) (fun i => D.image (U i) (f i)) := by
  obtain ⟨hl, hr, r, hn, hm, hg⟩ := (D.region_plot U).mp hu
  have hc := (arrPlot f).mp hf
  apply (D.region_plot (Q := Q) _).mpr
  simp only [Tested, image, Factor.image_z]
  exact ⟨fun n => (hl n).map₂ (coded_amp (D.dl n).z hc) P751.Std.im,
    fun n => (hr n).map₂ (coded_amp (D.dr n).z hc) P751.Std.im,
    r, hn, hm, fun i n => (hg i n).image (f i).val⟩

theorem plot_kernel (hu : Plot U) (hf : Plot f) :
    Plot (I := Q) (fun i => D.kernel (U i) (f i)) := by
  obtain ⟨hl, hr, r, hn, hm, hg⟩ := (D.region_plot U).mp hu
  have hc := (arrPlot f).mp hf
  apply (D.region_plot (Q := Q) _).mpr
  simp only [Tested, kernel, Factor.cut_z]
  exact ⟨fun n => (hl n).map₂ (coded_amp (D.dl n).z hc) P751.Std.cut,
    fun n => (hr n).map₂ (coded_amp (D.dr n).z hc) P751.Std.cut,
    r, hn, hm, fun i n => (hg i n).kernel (f i).val⟩

private theorem plot_region_sum {W : ∀ i, D.Region (A i)} (hu : Plot U) (hw : Plot W) :
    Plot (I := Q) (fun i => D.sum (U i) (W i)) := by
  obtain ⟨ul, ur, r, rn, rm, ug⟩ := (D.region_plot U).mp hu
  obtain ⟨wl, wr, t, tn, tm, wg⟩ := (D.region_plot W).mp hw
  apply (D.region_plot (Q := Q) _).mpr
  exact ⟨fun n => (ul n).map₂ (wl n) P751.Std.join,
    fun n => (ur n).map₂ (wr n) P751.Std.join,
    r + t, add_nonneg rn tn, mod_add rm tm, fun i n => (ug i n).join (wg i n)⟩

theorem plot_product (ha : Plot A) (hb : Plot B) (hu : Plot U) (hv : Plot V) :
    Plot (I := Q) (fun i => D.product (U i) (V i)) := by
  have hl : Plot (I := Q) (fun i => P751.inl (A i) (B i)) :=
    (P751.wrapCoherent H).legal_inl (P := Q) (A := A) (B := B) ha hb
  have hr : Plot (I := Q) (fun i => P751.inr (A i) (B i)) :=
    (P751.wrapCoherent H).legal_inr (P := Q) (A := A) (B := B) ha hb
  exact D.plot_region_sum (D.plot_image hu hl) (D.plot_image hv hr)

theorem plot_measure (ha : Plot A) (hu : Plot U) :
    Global (I := Q.obj) (fun i => D.measure (U i)) := by
  obtain ⟨hl, hr, _⟩ := (D.region_plot U).mp hu
  exact D.cost_global (fun i => (U i).lo) (fun i => (U i).hi) ha hl hr

end Deck

end WriteObstruction

end

noncomputable section

open P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX
open scoped Classical

namespace WriteObstruction.Deck

variable {H : Scale} (D : Deck H) {s : Obs H}

/-- Each weight has two independent pin coordinates at the same observation. -/
def sampleSpace (s : Obs H) : Space.{2} where
  Carrier := ∀ n, (pins (D.scale s n)).Carrier × (pins (D.scale s n)).Carrier
  plot x := ∀ n, (pins (D.scale s n)).plot (fun i => (x i n).1) ∧
    (pins (D.scale s n)).plot (fun i => (x i n).2)
  empty h x n := ⟨(pins _).empty h _, (pins _).empty h _⟩
  reindex h r n := ⟨(pins _).reindex (h n).1 r, (pins _).reindex (h n).2 r⟩
  patch := by
    intro I p x y z hx hy hl hr n
    constructor
    · apply (pins (D.scale s n)).patch p (hx n).1 (hy n).1
      · intro i hi
        rw [hl i hi]
      · intro i hi
        rw [hr i hi]
    · apply (pins (D.scale s n)).patch p (hx n).2 (hy n).2
      · intro i hi
        rw [hl i hi]
      · intro i hi
        rw [hr i hi]

instance sampleLaw (s : Obs H) (A : Wire H) : Law (D.Samples s A) (D.sampleSpace s) where
  code x n := (Law.code (x n).1, Law.code (x n).2)

theorem sample_plot {Q : Probe} {A : Q → Wire H} (x : ∀ i, D.Samples s (A i)) :
    Plot x ↔ ∀ n, Plot (I:=Q) (fun i => (x i n).1) ∧ Plot (I:=Q) (fun i => (x i n).2) :=
  Iff.rfl

instance allSamples (s : Obs H) (A : Wire H) : AllLegal (D.Samples s A) where
  legal_all x Q := (D.sample_plot (Q:=Q) (A:=fun _ => A) (fun _ => x)).mpr fun n =>
    ⟨AllLegal.legal_all (x n).1 Q, AllLegal.legal_all (x n).2 Q⟩

theorem sampleZero {Q : Probe} (s : Obs H) (A : Q → Wire H) :
    Plot (I:=Q) (fun i => (0 : D.Samples s (A i))) := by
  apply (D.sample_plot _).mpr
  intro n
  exact ⟨pinZero (D.scale s n) (fun i => (D.dl n).wire (A i)),
    pinZero (D.scale s n) (fun i => (D.dr n).wire (A i))⟩

theorem sampleAdd {Q : Probe} {A : Q → Wire H} {x y : ∀ i, D.Samples s (A i)}
    (hx : Plot x) (hy : Plot y) : Plot (I:=Q) (fun i => x i + y i) := by
  apply (D.sample_plot _).mpr
  intro n
  have a := (D.sample_plot x).mp hx n
  have b := (D.sample_plot y).mp hy n
  exact ⟨pinAdd a.1 b.1, pinAdd a.2 b.2⟩

theorem sampleAct {Q : Probe} {A B : Q → Wire H} {f : ∀ i, Hom (A i) (B i)}
    {x : ∀ i, D.Samples s (A i)} (ha : Plot A) (hb : Plot B) (hf : Plot f) (hx : Plot x) :
    Plot (I:=Q) (fun i => D.applyTo (f i) (x i)) := by
  apply (D.sample_plot _).mpr
  intro n
  have a := (D.sample_plot x).mp hx n
  exact ⟨pinAct ((D.dl n).arrows_plot ha hb hf) a.1,
    pinAct ((D.dr n).arrows_plot ha hb hf) a.2⟩

end WriteObstruction.Deck

end

noncomputable section

open P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX
open scoped Classical

namespace WriteObstruction.Deck

variable {H : Scale} (D : Deck H) {s : Obs H}

open XTR.EnginePlot (IndexPlot Row)

private theorem sample_small {I : Obj.{0}} (hs : s.q.Small I) (n : ℕ) :
    (D.scale s n).q.Small I := by
  rw [D.scale_q]
  exact hs

def gather {I : Obj.{0}} {W : I → Wire H} (hs : s.q.Small I)
    (x : ∀ i, D.Samples s (W i)) : D.Samples s (box W) :=
  fun n =>
    ((D.dl n).collect (W:=W) (D.sample_small hs n) (fun i => (x i n).1),
     (D.dr n).collect (W:=W) (D.sample_small hs n) (fun i => (x i n).2))

theorem gather_eval {I : Obj.{0}} (hs : s.q.Small I) {A : I → Wire H} (hA : LegalFam A)
    {x : ∀ i, D.Samples s (A i)} (hx : LegalFam x) (i : I) :
    D.applyTo (P751.eval A i) (D.gather (W:=A) hs x) = x i := by
  have hi := coarse s hs
  have hw := good_of hi hA
  funext n
  apply Prod.ext
  · exact (D.dl n).collect_eval (D.sample_small hs n) hw (x:=fun j => (x j n).1)
      (pin_of hi (x:=fun j => (x j n).1) (fun Q r => (hx Q r n).1)) i
  · exact (D.dr n).collect_eval (D.sample_small hs n) hw (x:=fun j => (x j n).2)
      (pin_of hi (x:=fun j => (x j n).2) (fun Q r => (hx Q r n).2)) i

theorem gather_ext {I : Obj.{0}} (hs : s.q.Small I) {A : I → Wire H} (hA : LegalFam A)
    (x y : D.Samples s (box A))
    (h : ∀ i, D.applyTo (P751.eval A i) x = D.applyTo (P751.eval A i) y) : x = y := by
  have hw := good_of (coarse s hs) hA
  funext n
  apply Prod.ext
  · exact (D.dl n).collect_ext (D.sample_small hs n) hw (x n).1 (y n).1
      (fun i => congrArg Prod.fst (congrFun (h i) n))
  · exact (D.dr n).collect_ext (D.sample_small hs n) hw (x n).2 (y n).2
      (fun i => congrArg Prod.snd (congrFun (h i) n))

theorem gather_plot {P : Probe} {I : P → Obj.{0}} (h : IndexPlot I)
    (hs : ∀ p, s.q.Small (I p)) {A : ∀ p, I p → Wire H}
    {x : ∀ p i, D.Samples s (A p i)} (hA : Row (P:=P) (I:=I) A)
    (hx : Row (P:=P) (I:=I) x) :
    Plot (I:=P) (fun p => D.gather (W:=A p) (hs p) (x p)) := by
  apply (D.sample_plot _).mpr
  intro n
  have hn := fun p => D.sample_small (hs p) n
  exact ⟨(D.dl n).collect_plot (W':=A) (x:=fun p i => (x p i n).1) h hn hA
      (fun Q u k hk => (hx Q u k hk n).1),
    (D.dr n).collect_plot (W':=A) (x:=fun p i => (x p i n).2) h hn hA
      (fun Q u k hk => (hx Q u k hk n).2)⟩

end WriteObstruction.Deck

end

noncomputable section

open P751
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX
open scoped Classical

namespace WriteObstruction.Deck

variable {H : Scale} (D : Deck H)

theorem lift_image {s : Obs H} {I : Probe} {A B : I → Wire H}
    {U : ∀ i, D.Region (A i)} {f : ∀ i, Hom (A i) (B i)} {y : ∀ i, D.Samples s (B i)}
    (ha : LegalFam A) (hb : LegalFam B) (hu : LegalFam U) (hf : LegalFam f) (hy : LegalFam y)
    (h : ∀ i, y i ∈ D.sees s (D.image (U i) (f i))) :
    ∃ x : ∀ i, D.Samples s (A i), LegalFam x ∧
      ∀ i, x i ∈ D.sees s (U i) ∧ D.applyTo (f i) (x i) = y i := by
  have arrows (b : Factor H) : LegalFam (I:=I.obj) (fun i => b.arrow (f i)) := by
    intro Q r
    exact b.arrows_plot (Q:=Q) (A:=fun j => A (ieval r j)) (B:=fun j => B (ieval r j))
      (f:=fun j => f (ieval r j)) (ha Q r) (hb Q r) (hf Q r)
  have regions (Q : Probe) (r : Arr Q.obj I.obj) :=
    (D.region_plot (Q:=Q) (fun j => U (ieval r j))).mp (hu Q r)
  have samples (Q : Probe) (r : Arr Q.obj I.obj) :=
    (D.sample_plot (Q:=Q) (fun j => y (ieval r j))).mp (hy Q r)
  choose l hl el using fun n =>
    P751.liftImage (Q:=I) (s:=D.scale s n) (U:=fun i => (U i).lo n)
      (f:=fun i => (D.dl n).arrow (f i)) (y:=fun i => (y i n).1)
      (fun Q r => (zonePlot (Q:=Q) (fun j => (U (ieval r j)).lo n)).mpr ((regions Q r).1 n))
      (arrows (D.dl n)) (fun Q r => (samples Q r n).1) (fun i => (h i n).1)
  choose r hr er using fun n =>
    P751.liftImage (Q:=I) (s:=D.scale s n) (U:=fun i => (U i).hi n)
      (f:=fun i => (D.dr n).arrow (f i)) (y:=fun i => (y i n).2)
      (fun Q t => (zonePlot (Q:=Q) (fun j => (U (ieval t j)).hi n)).mpr ((regions Q t).2.1 n))
      (arrows (D.dr n)) (fun Q t => (samples Q t n).2) (fun i => (h i n).2)
  let x : ∀ i, D.Samples s (A i) := fun i n => (l n i, r n i)
  refine ⟨x, ?_, fun i => ⟨fun n => ⟨(el n i).1, (er n i).1⟩, ?_⟩⟩
  · intro Q t
    exact (D.sample_plot (Q:=Q) (fun j => x (ieval t j))).mpr
      (fun n => ⟨hl n Q t, hr n Q t⟩)
  · exact funext fun n => Prod.ext (el n i).2 (er n i).2

end WriteObstruction.Deck

end
