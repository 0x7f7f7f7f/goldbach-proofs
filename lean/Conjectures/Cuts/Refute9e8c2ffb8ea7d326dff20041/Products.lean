import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Probes

/- The global engine, with support costs additive over every moderate product. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

open FiniteModel
namespace Guards

variable {I : Obj.{0}}

abbrev Cell := P751.Std.Flat × P751.Std.Flat
abbrev Params := Board × ℝ

def aligned (a : Params) (p : Cell) : Prop :=
  Guard a.1 a.2 p.1 p.2 ∧ ∀ x ∈ p.2.val, copy a.1.c.B 1 x = x

def result (a : Params) (m : ℕ) (x y : E) : Prop :=
  Guard a.1 (m * a.2) (part x) (part y)

def cellL (a : Params) (d e : E) (p : Cell) := entry a.1.p.D d e p.1
def cellR (a : Params) (d e : E) (p : Cell) := entry a.1.c.B d e p.2

theorem finite_result (a : Params) (ι : Type) [Fintype ι] (d e : ι → E)
    (eq : ∀ i k, d i * e k = if i=k then 1 else 0) (h : ι → Cell)
    (k : ∀ i, aligned a (h i)) :
    result a (Fintype.card ι) (∑ i, cellL a (d i) (e i) (h i))
      (∑ i, cellR a (d i) (e i) (h i)) :=
  guard_block a.1 a.2 d e (fun i => (h i).1) (fun i => (h i).2) eq
    (fun i => (k i).2) (fun i => (k i).1)

theorem align {z : Hy Board} {r : Hy ℝ} {X Y : Z} (h : Guards z r X Y)
    (e : amp (secondSpace z) 1 * P Y = P Y) :
    hyPred₂ aligned (hyMap₂ Prod.mk z r) (hyMap₂ Prod.mk X Y) := by
  obtain ⟨j,a,b,c,d,rfl,rfl,rfl,rfl⟩ := rep4 z r X Y
  change amp _ (std 1) * _ = _ at e
  rw [← germ_const j] at e
  simp only [Guards,hyMap₂_germ,hyPred₂_iff,amp,secondSpace,hyMap_germ,P,gmul,germ_eq] at h e ⊢
  filter_upwards [h,e] with i hi he
  refine ⟨hi,fun x hx => ?_⟩
  have k := DFunLike.congr_fun he x
  rw [mul_apply_eq_comp,P751.Std.pf (d i) hx] at k
  exact k

theorem cell_eq (z : Hy Board) (r : Hy ℝ) (X Y : Z) (d e : M) :
    stdTerm cellL (hyMap₂ Prod.mk z r) d e (hyMap₂ Prod.mk X Y) =
      amp (firstSpace z) e * P X * amp (firstSpace z) d ∧
    stdTerm cellR (hyMap₂ Prod.mk z r) d e (hyMap₂ Prod.mk X Y) =
      amp (secondSpace z) e * P Y * amp (secondSpace z) d := by
  obtain ⟨j,a,b,c,q,t,u,rfl,rfl,rfl,rfl,rfl,rfl⟩ := rep6 z r X Y d e
  simp only [stdTerm,amp,firstSpace,secondSpace,P,hyMap_germ,hyMap₂_germ,gmul]
  exact ⟨rfl,rfl⟩

theorem read_result {z : Hy Board} {r : Hy ℝ} {m : Hy ℕ} {x y : M}
    (h : hyPred₂ (fun a b => result a.1 a.2 b.1 b.2)
      (hyMap₂ Prod.mk (hyMap₂ Prod.mk z r) m) (hyMap₂ Prod.mk x y)) :
    Guards z (hnatToReal m * r) (spaceOf x) (spaceOf y) := by
  obtain ⟨j,a,b,c,t,u,rfl,rfl,rfl,rfl,rfl⟩ := rep5 z r m x y
  simp only [Guards,spaceOf,hnatToReal,gmul,hyMap_germ,hyMap₂_germ,hyPred₂_iff] at h ⊢
  exact h

theorem indexed {z : Hy Board} {r : Hy ℝ} {X Y : I → Z}
    (hi : IsHFinite I) (l : Coded X) (k : Coded Y)
    (g : ∀ i, Guards z r (X i) (Y i)) (e : ∀ i, amp (secondSpace z) 1 * P (Y i) = P (Y i)) :
    Guards z (hnatToReal (hcard I) * r)
      (spaceOf (total I fun i => amp (firstSpace z) (P751.e i) * P (X i) * amp (firstSpace z) (d i)))
      (spaceOf (total I fun i => amp (secondSpace z) (P751.e i) * P (Y i) * amp (secondSpace z) (d i))) := by
  have h := sum_transfer (hyMap₂ Prod.mk z r) aligned result cellL cellR finite_result hi
    (fun i => hyMap₂ Prod.mk (X i) (Y i)) (l.map₂ k Prod.mk) (fun i => align (g i) (e i))
  simp only [(fun i => (cell_eq z r (X i) (Y i) (d i) (P751.e i)).1),
    (fun i => (cell_eq z r (X i) (Y i) (d i) (P751.e i)).2)] at h
  exact read_result h

end Guards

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
open scoped Classical

namespace WriteObstruction


namespace Deck
variable {H : Scale} (D : Deck H) {A B C : Wire H} {I : Obj.{0}} {s : Obs H}

variable {A : I → Wire H} {U : ∀ i, D.Region (A i)}

theorem uniform_product (hi : H.Small I) (ha : good A)
    (hl : ∀ n, Coded (fun i => ((U i).lo n).z))
    (hr : ∀ n, Coded (fun i => ((U i).hi n).z))
    {r : Hy ℝ} (g : ∀ i n, Guards (D.z n) r ((U i).lo n).z ((U i).hi n).z) (n : ℕ) :
    Guards (D.z n) (hnatToReal (hcard I) * r)
      ((D.dl n).packZone hi (fun i => (U i).lo n)).z
      ((D.dr n).packZone hi (fun i => (U i).hi n)).z := by
  rw [(D.dl n).packZone_eq hi ha (hl n),(D.dr n).packZone_eq hi ha (hr n)]
  exact Guards.indexed hi.1 (hl n) (hr n) (fun i => g i n)
    (fun i => (D.dr n).unital ((U i).hi n))

def simultaneous (hi : H.Small I) (U : ∀ i, D.Region (A i)) : D.Region (box A) :=
  if h : good A ∧ D.Tested U then
    { lo := fun n => (D.dl n).packZone hi (fun i => (U i).lo n)
      hi := fun n => (D.dr n).packZone hi (fun i => (U i).hi n)
      bound := by
        obtain ⟨ha,hl,hr,r,p,m,g⟩ := h
        exact ⟨_,mul_nonneg (XTR.Player.real_nat_nn _) p,mod_mul hi.2 m,
          D.uniform_product hi ha hl hr g⟩ }
  else D.nullRegion _

theorem coordL (hi : H.Small I) (ha : good A) (hu : D.Tested U) (n : ℕ) :
    (D.simultaneous hi U).lo n = (D.dl n).packZone hi (fun i => (U i).lo n) := by
  rw [simultaneous,dite_eq_left (And.intro ha hu)]

theorem coordR (hi : H.Small I) (ha : good A) (hu : D.Tested U) (n : ℕ) :
    (D.simultaneous hi U).hi n = (D.dr n).packZone hi (fun i => (U i).hi n) := by
  rw [simultaneous,dite_eq_left (And.intro ha hu)]

theorem seen_pi (hs : s.q.Small I) (hi : H.Small I) (ha : LegalFam A)
    (hu : LegalFam U) (x : D.Samples s (box A)) :
    x ∈ D.sees s (D.simultaneous hi U) ↔
      ∀ i, D.applyTo (P751.eval A i) x ∈ D.sees s (U i) := by
  have w := good_of hi ha
  have h := D.tested_of hi hu
  have row (n : ℕ) : (D.scale s n).q.Small I := by rw [D.scale_q]; exact hs
  have le (n : ℕ) := (D.dl n).packZone_repr (row n) hi w (U:=fun i => (U i).lo n)
    (h.1 n) (x n).1
  have ri (n : ℕ) := (D.dr n).packZone_repr (row n) hi w (U:=fun i => (U i).hi n)
    (h.2.1 n) (x n).2
  constructor
  · intro e i n
    have a := e n
    rw [D.coordL hi w h,D.coordR hi w h] at a
    exact ⟨(le n).mp a.1 i,(ri n).mp a.2 i⟩
  · intro k n
    rw [D.coordL hi w h,D.coordR hi w h]
    exact ⟨(le n).mpr fun i => (k i n).1,(ri n).mpr fun i => (k i n).2⟩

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
open scoped Classical

namespace WriteObstruction


namespace Deck
variable {H : Scale} (D : Deck H) {A B C : Wire H} {I : Obj.{0}} {s : Obs H}

open XTR.EnginePlot

theorem plot_pi {Q : Probe} {F : Q → Obj.{0}}
    (h : IndexPlot F) (sm : ∀ q, H.Small (F q))
    {W : ∀ q, F q → Wire H} {U : ∀ q i, D.Region (W q i)}
    (hw : Row (P:=Q) (I:=F) W) (hu : Row (P:=Q) (I:=F) U) :
    Plot (I:=Q) (fun q => D.simultaneous (sm q) (U q)) := by
  obtain ⟨l,r,c,pos,mc,g⟩ := D.tested_rows h sm hu
  have goodW (q : Q) : good (W q) := Rows.each h sm (rwires hw) q
  have testU (q : Q) : D.Tested (U q) :=
    ⟨fun n => Rows.each h sm (l n) q,fun n => Rows.each h sm (r n) q,_,pos,mc,g q⟩
  apply (D.region_plot _).mpr
  refine ⟨?_,?_,?_⟩
  · intro n
    simp only [fun q => D.coordL (sm q) (goodW q) (testU q) n]
    exact (D.dl n).packZone_plot h sm hw (U:=fun q i => (U q i).lo n) (l n)
  · intro n
    simp only [fun q => D.coordR (sm q) (goodW q) (testU q) n]
    exact (D.dr n).packZone_plot h sm hw (U:=fun q i => (U q i).hi n) (r n)
  · obtain ⟨a,pa,ma,e⟩ := arity_bound h sm
    refine ⟨a*c,mul_nonneg pa pos,mod_mul ma mc,fun q n => ?_⟩
    rw [D.coordL (sm q) (goodW q) (testU q),D.coordR (sm q) (goodW q) (testU q)]
    exact (D.uniform_product (sm q) (goodW q) (testU q).1 (testU q).2.1 (g q) n).enlarge
      (mul_le_mul_of_nonneg_right (e q) pos)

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
open scoped Classical

namespace WriteObstruction

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal (HXSysGlobal)
open Conjectures.Bsd.R12EngineLift (EngineHxLaws)

namespace Deck
variable {H : Scale} (D : Deck H) {A B C : Wire H} {I : Obj.{0}} {s : Obs H}

/- The signature acts on the first tensor factor. A region can use any
finite support cost of moderate size, uniformly over the tests. -/
set_option maxHeartbeats 4000000 in
def system : HXSysGlobal H (P751.sig H) where
  Pin := D.Samples
  group s A := inferInstanceAs (AddCommGroup (D.Samples s A))
  Zone := D.Region
  repr := D.sees
  length := D.measure
  act := D.applyTo
  act_add := D.apply_add
  act_id := D.apply_id
  act_comp := D.apply_comp
  act_add_map := D.apply_add_map
  ext := D.seen_ext
  length_mono := D.mono
  detect := D.detects
  botZone := D.nullRegion
  imageZone := D.image
  cutZone := D.kernel
  prodZone := D.product
  repr_bot := D.seen_bot
  repr_image {_ _} U f {_} := D.seen_image U f
  repr_cut {_ _} U f {_} := D.seen_kernel U f
  repr_prod {_ _} U V {_} := D.seen_product U V
  rank_length := D.rank_length
  pinSpace := D.sampleSpace
  zoneSpace := D.regionSpace
  pinLaw := D.sampleLaw
  zoneLaw := D.regionLaw
  pinAll := D.allSamples
  zoneAll := D.allRegions
  legal_zero s {Q} A _ := D.sampleZero (Q:=Q) s A
  legal_add s {Q} A x y _ hx hy :=
    D.sampleAdd (s:=s) (Q:=Q) (A:=A) (x:=x) (y:=y) hx hy
  legal_act s {Q} A B f x ha hb hf hx :=
    D.sampleAct (s:=s) (Q:=Q) (A:=A) (B:=B) (f:=f) (x:=x) ha hb hf hx
  legal_length {Q} A U ha hu := D.plot_measure (Q:=Q) (A:=A) (U:=U) ha hu
  legal_botZone {Q} A _ := D.plot_null (Q:=Q) A
  legal_imageZone {Q} A B U f _ _ hu hf :=
    D.plot_image (Q:=Q) (A:=A) (B:=B) (U:=U) (f:=f) hu hf
  legal_cutZone {Q} A B U f _ _ hu hf :=
    D.plot_kernel (Q:=Q) (A:=A) (B:=B) (U:=U) (f:=f) hu hf
  legal_prodZone {Q} A B U V ha hb hu hv :=
    D.plot_product (Q:=Q) (A:=A) (B:=B) (U:=U) (V:=V) ha hb hu hv
  lift_image {s I A B U f y} := D.lift_image (s:=s) (I:=I) (A:=A) (B:=B) (U:=U) (f:=f) (y:=y)
  tuple {s _} hs {A} x := D.gather (s:=s) (W:=A) hs x
  piZone {_} hi {A} U := D.simultaneous (A:=A) hi U
  legal_tuple {s Q I} h hs {A x} ha hx :=
    D.gather_plot (s:=s) (P:=Q) (I:=I) (A:=A) (x:=x) h hs ha hx
  legal_piZone {Q I} h sm {A U} ha hu :=
    D.plot_pi (Q:=Q) (F:=I) (W:=A) (U:=U) h sm ha hu
  tuple_eval {s I} hs {A} ha {x} hx := D.gather_eval (s:=s) (I:=I) hs (A:=A) ha (x:=x) hx
  tuple_ext {s I} hs {A} ha := D.gather_ext (s:=s) (I:=I) hs (A:=A) ha
  repr_pi {s I} hs hi {A} ha {U} hu := D.seen_pi (s:=s) (I:=I) (A:=A) (U:=U) hs hi ha hu

theorem engine : EngineHxLaws D.system :=
  EngineHxLaws.ofCoherent (P751.wrapCoherent H)

end Deck

end WriteObstruction

end
