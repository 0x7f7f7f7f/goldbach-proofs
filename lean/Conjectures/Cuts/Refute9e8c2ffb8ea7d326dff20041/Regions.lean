import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.TestLattice

/- Componentwise observations, inclusions and length for regions of moderate support. -/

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

/-- Joint bound on the dimension of supports. A family of regions uses
one bound across the entire parameter probe. -/
structure Region (A : Wire H) : Type 1 where
  lo : ∀ n, Zone ((D.dl n).wire A)
  hi : ∀ n, Zone ((D.dr n).wire A)
  bound : ∃ r : Hy ℝ, 0 ≤ r ∧ H.Mod r ∧ ∀ n,
    Guards (D.z n) r (lo n).z (hi n).z

def scale (s : Obs H) (n : ℕ) : Obs H :=
  zoom s (D.weights.w n) (D.weights.pos n)

theorem scale_q (n : ℕ) : (D.scale s n).q = s.q := zoom_q ..

theorem scale_top (n : ℕ) : D.scale ⊤ n = ⊤ := zoom_top ..

abbrev Samples (s : Obs H) (A : Wire H) :=
  ∀ n, Pin (D.scale s n) ((D.dl n).wire A) × Pin (D.scale s n) ((D.dr n).wire A)

def sees (s : Obs H) (U : D.Region A) : AddSubgroup (D.Samples s A) :=
  AddSubgroup.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk
        {x | ∀ n, (x n).1 ∈ P751.repr (D.scale s n) (U.lo n) ∧
            (x n).2 ∈ P751.repr (D.scale s n) (U.hi n)}
        (fun hx hy n => ⟨AddSubgroup.add_mem _ (hx n).1 (hy n).1,
          AddSubgroup.add_mem _ (hx n).2 (hy n).2⟩))
      (fun _ => ⟨AddSubgroup.zero_mem _,AddSubgroup.zero_mem _⟩))
    (fun hx n => ⟨AddSubgroup.neg_mem _ (hx n).1,AddSubgroup.neg_mem _ (hx n).2⟩)

def measure (U : D.Region A) : H.R :=
  D.weights.mass (D.cost U.lo U.hi)

def applyTo (f : Hom A B) (x : D.Samples s A) : D.Samples s B :=
  fun n => (act ((D.dl n).arrow f) (x n).1,act ((D.dr n).arrow f) (x n).2)

def nullRegion (A : Wire H) : D.Region A where
  lo _ := bot _
  hi _ := bot _
  bound := ⟨0,le_rfl,mod_zero H,fun _ => Guards.bottom _⟩

theorem same {U V : D.Region A} (l : ∀ n, (U.lo n).z = (V.lo n).z)
    (r : ∀ n, (U.hi n).z = (V.hi n).z) : U = V := by
  have sl : U.lo = V.lo := funext fun n => Zone.eq_of_z (l n)
  have sr : U.hi = V.hi := funext fun n => Zone.eq_of_z (r n)
  cases U
  cases V
  cases sl
  cases sr
  rfl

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

namespace Factor
variable {H : Scale} (b : Factor H) {A B C : Wire H} {I : Obj.{0}} {s : Obs H}

theorem restrict_congr (U : Z) (f g : M) (eq : f * P U = g * P U) :
    im U f = im U g ∧ cut U f = cut U g := by
  obtain ⟨j,u,v,w,rfl,rfl,rfl⟩ := hy_triple_germ U f g
  simp only [im,cut,P,gmul,hyMap₂_germ,hyMap_germ,germ_eq] at *
  constructor
  · filter_upwards [eq] with i hi
    apply Subtype.ext
    rw [← P751.Std.im_range,← P751.Std.im_range,hi]
  · filter_upwards [eq] with i hi
    apply Subtype.ext
    apply SetLike.ext
    intro x
    change x ∈ (u i).val ∧ v i x = 0 ↔ x ∈ (u i).val ∧ w i x = 0
    refine and_congr_right fun hx => ?_
    have hx' := DFunLike.congr_fun hi x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,P751.Std.pf (u i) hx] at hx'
    rw [hx']

theorem image_z (U : Zone (b.wire A)) (f : Hom A B) :
    (P751.image U (b.arrow f)).z = im U.z (amp b.z f.val) :=
  (restrict_congr _ _ _ (b.restrict f U)).1

theorem cut_z (U : Zone (b.wire A)) (f : Hom A B) :
    (P751.kernel U (b.arrow f)).z = cut U.z (amp b.z f.val) :=
  (restrict_congr _ _ _ (b.restrict f U)).2

theorem wires_plot {Q : Probe} {A : Q → Wire H} (ha : Plot A) :
    Plot (I:=Q) (fun q => b.wire (A q)) :=
  (wirePlot _).mpr ((coded_amp b.z ((wirePlot A).mp ha).proj).map part)

theorem arrows_plot {Q : Probe} {A B : Q → Wire H} {f : ∀ i, Hom (A i) (B i)}
    (ha : Plot A) (hb : Plot B) (hf : Plot f) : Plot (I:=Q) (fun q => b.arrow (f q)) :=
  (arrPlot _).mpr ((((wirePlot _).mp (b.wires_plot hb)).proj.mul
    (coded_amp b.z ((arrPlot f).mp hf))).mul ((wirePlot _).mp (b.wires_plot ha)).proj)

end Factor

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

def image (U : D.Region A) (f : Hom A B) : D.Region B where
  lo n := P751.image (U.lo n) ((D.dl n).arrow f)
  hi n := P751.image (U.hi n) ((D.dr n).arrow f)
  bound := by
    obtain ⟨r,h,m,g⟩ := U.bound
    refine ⟨r,h,m,fun n => ?_⟩
    rw [Factor.image_z,Factor.image_z]
    exact (g n).image f.val

def kernel (U : D.Region A) (f : Hom A B) : D.Region A where
  lo n := P751.kernel (U.lo n) ((D.dl n).arrow f)
  hi n := P751.kernel (U.hi n) ((D.dr n).arrow f)
  bound := by
    obtain ⟨r,h,m,g⟩ := U.bound
    refine ⟨r,h,m,fun n => ?_⟩
    rw [Factor.cut_z,Factor.cut_z]
    exact (g n).kernel f.val

def sum (U V : D.Region A) : D.Region A where
  lo n := merge (U.lo n) (V.lo n)
  hi n := merge (U.hi n) (V.hi n)
  bound := by
    obtain ⟨r,h,m,g⟩ := U.bound
    obtain ⟨t,k,p,u⟩ := V.bound
    exact ⟨_,add_nonneg h k,mod_add m p,fun n => (g n).join (u n)⟩

def meet (U V : D.Region A) : D.Region A where
  lo n := overlap (U.lo n) (V.lo n)
  hi n := overlap (U.hi n) (V.hi n)
  bound := by
    obtain ⟨r,h,m,g⟩ := U.bound
    obtain ⟨t,k,p,u⟩ := V.bound
    exact ⟨_,add_nonneg h k,mod_add m p,fun n => (g n).inter (u n)⟩

def product (U : D.Region A) (V : D.Region B) : D.Region (pair A B) :=
  D.sum (D.image U (P751.inl A B)) (D.image V (P751.inr A B))

theorem apply_zero (f : Hom A B) : D.applyTo (s:=s) f 0 = 0 := by
  funext n
  apply Prod.ext <;> apply pin_ext
  · exact mul_zero (obs _ _)
  · exact mul_zero (obs _ _)

theorem apply_add (f : Hom A B) (x y : D.Samples s A) :
    D.applyTo f (x + y) = D.applyTo f x + D.applyTo f y :=
  funext fun _ => Prod.ext (act_add ..) (act_add ..)

theorem apply_id (x : D.Samples s A) : D.applyTo (P751.id A) x = x :=
  funext fun n => Prod.ext ((D.dl n).act_id _) ((D.dr n).act_id _)

theorem apply_comp (g : Hom B C) (f : Hom A B) (x : D.Samples s A) :
    D.applyTo (comp g f) x = D.applyTo g (D.applyTo f x) :=
  funext fun n => Prod.ext ((D.dl n).act_comp ..) ((D.dr n).act_comp ..)

theorem apply_add_map (f g : Hom A B) (x : D.Samples s A) :
    D.applyTo (f+g) x = D.applyTo f x + D.applyTo g x :=
  funext fun n => Prod.ext ((D.dl n).act_add_map ..) ((D.dr n).act_add_map ..)

theorem seen_bot (A : Wire H) (s : Obs H) : D.sees s (D.nullRegion A) = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [AddSubgroup.mem_bot]
  funext n
  have h := hx n
  change (x n).1 ∈ P751.repr _ (bot _) ∧ (x n).2 ∈ P751.repr _ (bot _) at h
  rw [P751.repr_bot,P751.repr_bot,AddSubgroup.mem_bot,AddSubgroup.mem_bot] at h
  exact Prod.ext h.1 h.2

theorem seen_image (U : D.Region A) (f : Hom A B) (y : D.Samples s B) :
    y ∈ D.sees s (D.image U f) ↔ ∃ x ∈ D.sees s U, D.applyTo f x = y := by
  constructor
  · intro h
    choose u hu eu using fun n => (P751.repr_image _ _ _).mp (h n).1
    choose v hv ev using fun n => (P751.repr_image _ _ _).mp (h n).2
    exact ⟨fun n => (u n,v n),fun n => ⟨hu n,hv n⟩,funext fun n => Prod.ext (eu n) (ev n)⟩
  · rintro ⟨x,hx,rfl⟩
    exact fun n => ⟨(P751.repr_image ..).mpr ⟨_,(hx n).1,rfl⟩,
      (P751.repr_image ..).mpr ⟨_,(hx n).2,rfl⟩⟩

theorem seen_kernel (U : D.Region A) (f : Hom A B) (x : D.Samples s A) :
    x ∈ D.sees s (D.kernel U f) ↔ x ∈ D.sees s U ∧ D.applyTo f x = 0 := by
  constructor
  · intro h
    have l := fun n => (P751.repr_cut ..).mp (h n).1
    have r := fun n => (P751.repr_cut ..).mp (h n).2
    exact ⟨fun n => ⟨(l n).1,(r n).1⟩,funext fun n => Prod.ext (l n).2 (r n).2⟩
  · rintro ⟨h,e⟩ n
    exact ⟨(P751.repr_cut ..).mpr ⟨(h n).1,congrArg Prod.fst (congrFun e n)⟩,
      (P751.repr_cut ..).mpr ⟨(h n).2,congrArg Prod.snd (congrFun e n)⟩⟩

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

theorem seen_sum (s : Obs H) (U V : D.Region A) :
    D.sees s (D.sum U V) = D.sees s U ⊔ D.sees s V := by
  have e (x : D.Samples s A) : x ∈ D.sees s (D.sum U V) ↔
      ∀ n, (x n).1 ∈ (P751.repr (D.scale s n) (U.lo n) ⊔ P751.repr (D.scale s n) (V.lo n)) ∧
        (x n).2 ∈ (P751.repr (D.scale s n) (U.hi n) ⊔ P751.repr (D.scale s n) (V.hi n)) := by
    simp only [← merge_repr]
    rfl
  apply le_antisymm
  · intro x hx
    have h := (e x).mp hx
    choose a ha b hb ab using fun n => AddSubgroup.mem_sup.mp (h n).1
    choose c hc d hd cd using fun n => AddSubgroup.mem_sup.mp (h n).2
    exact AddSubgroup.mem_sup.mpr ⟨fun n => (a n,c n),fun n => ⟨ha n,hc n⟩,
      fun n => (b n,d n),fun n => ⟨hb n,hd n⟩,funext fun n => Prod.ext (ab n) (cd n)⟩
  · apply sup_le
    · intro x hx
      exact (e _).mpr fun n => ⟨AddSubgroup.mem_sup.mpr ⟨_,(hx n).1,0,AddSubgroup.zero_mem _,add_zero _⟩,
        AddSubgroup.mem_sup.mpr ⟨_,(hx n).2,0,AddSubgroup.zero_mem _,add_zero _⟩⟩
    · intro x hx
      exact (e _).mpr fun n => ⟨AddSubgroup.mem_sup.mpr ⟨0,AddSubgroup.zero_mem _,_,(hx n).1,zero_add _⟩,
        AddSubgroup.mem_sup.mpr ⟨0,AddSubgroup.zero_mem _,_,(hx n).2,zero_add _⟩⟩

theorem seen_meet (s : Obs H) (U V : D.Region A) :
    D.sees s (D.meet U V) = D.sees s U ⊓ D.sees s V := by
  apply SetLike.ext
  intro x
  change (∀ n, (x n).1 ∈ P751.repr (D.scale s n) (overlap (U.lo n) (V.lo n)) ∧
    (x n).2 ∈ P751.repr (D.scale s n) (overlap (U.hi n) (V.hi n))) ↔
    x ∈ D.sees s U ∧ x ∈ D.sees s V
  simp only [overlap_repr,AddSubgroup.mem_inf]
  exact ⟨fun h => ⟨fun n => ⟨(h n).1.1,(h n).2.1⟩,fun n => ⟨(h n).1.2,(h n).2.2⟩⟩,
    fun h n => ⟨⟨(h.1 n).1,(h.2 n).1⟩,⟨(h.1 n).2,(h.2 n).2⟩⟩⟩

theorem zero_apply (x : D.Samples s A) : D.applyTo (0 : Hom A B) x = 0 := by
  have e := D.apply_add_map (0 : Hom A B) 0 x
  rw [add_zero] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem seen_product (U : D.Region A) (V : D.Region B) (x : D.Samples s (pair A B)) :
    x ∈ D.sees s (D.product U V) ↔
      D.applyTo (P751.fst A B) x ∈ D.sees s U ∧
      D.applyTo (P751.snd A B) x ∈ D.sees s V := by
  have ll : comp (P751.fst A B) (P751.inl A B) = P751.id _ := (coherent H).fst_inl A B
  have lr : comp (P751.fst A B) (P751.inr A B) = 0 := (coherent H).fst_inr A B
  have rl : comp (P751.snd A B) (P751.inl A B) = 0 := (coherent H).snd_inl A B
  have rr : comp (P751.snd A B) (P751.inr A B) = P751.id _ := (coherent H).snd_inr A B
  rw [product,D.seen_sum,AddSubgroup.mem_sup]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (D.seen_image ..).mp ha
    obtain ⟨v,hv,rfl⟩ := (D.seen_image ..).mp hb
    simp only [D.apply_add,← D.apply_comp,ll,lr,rl,rr,D.apply_id,D.zero_apply,zero_add,add_zero]
    exact ⟨hu,hv⟩
  · rintro ⟨ha,hb⟩
    refine ⟨_,(D.seen_image ..).mpr ⟨_,ha,rfl⟩,_,(D.seen_image ..).mpr ⟨_,hb,rfl⟩,?_⟩
    rw [← D.apply_comp,← D.apply_comp,← D.apply_add_map,pair_total,D.apply_id]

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

theorem rank_length (U : D.Region A) (f : Hom A B) :
    D.measure (D.kernel U f) + D.measure (D.image U f) = D.measure U := by
  let K := D.kernel U f
  let Y := D.image U f
  have e : (fun n => D.cost K.lo K.hi n + D.cost Y.lo Y.hi n) = D.cost U.lo U.hi := by
    funext n
    dsimp only [cost]
    rw [add_add_add_comm]
    exact congrArg₂ (· + ·) (P751.rank_length (U.lo n) ((D.dl n).arrow f))
      (P751.rank_length (U.hi n) ((D.dr n).arrow f))
  change D.weights.mass (D.cost K.lo K.hi) + D.weights.mass (D.cost Y.lo Y.hi) = _
  rw [← D.weights.add (D.cost_bounded K.lo K.hi) (D.cost_bounded Y.lo Y.hi),e]
  rfl

theorem measure_bot (A : Wire H) : D.measure (D.nullRegion A) = 0 := by
  have e : D.cost (A:=A) (fun _ => P751.bot _) (fun _ => P751.bot _) = fun _ => 0 := by
    funext n
    change res H (dim P751.zero) + res H (dim P751.zero) = 0
    rw [dim_zero,show res H 0 = 0 from res_val (0:H.R),add_zero]
  exact (congrArg D.weights.mass e).trans D.weights.zero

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

variable {H : Scale} (D : Deck H) {A : Wire H}

theorem seen_le (s : Obs H) (U V : D.Region A) :
    D.sees s U ≤ D.sees s V ↔ ∀ n,
      P751.repr (D.scale s n) (U.lo n) ≤ P751.repr (D.scale s n) (V.lo n) ∧
      P751.repr (D.scale s n) (U.hi n) ≤ P751.repr (D.scale s n) (V.hi n) := by
  constructor
  · intro h n
    have liftPair (x : Pin (D.scale s n) ((D.dl n).wire A))
        (y : Pin (D.scale s n) ((D.dr n).wire A))
        (hx : x ∈ P751.repr (D.scale s n) (U.lo n))
        (hy : y ∈ P751.repr (D.scale s n) (U.hi n)) :
        x ∈ P751.repr (D.scale s n) (V.lo n) ∧ y ∈ P751.repr (D.scale s n) (V.hi n) := by
      have hu : Function.update (0 : D.Samples s A) n (x, y) ∈ D.sees s U := by
        intro k
        by_cases hk : k = n
        · subst k
          rw [Function.update_self]
          exact ⟨hx, hy⟩
        · rw [Function.update_of_ne hk]
          exact ⟨AddSubgroup.zero_mem _, AddSubgroup.zero_mem _⟩
      have hv := h hu n
      rwa [Function.update_self] at hv
    exact ⟨fun _ hx => (liftPair _ 0 hx (AddSubgroup.zero_mem _)).1,
      fun _ hy => (liftPair 0 _ (AddSubgroup.zero_mem _) hy).2⟩
  · intro h x hx n
    exact ⟨(h n).1 (hx n).1, (h n).2 (hx n).2⟩

private theorem top_components (U V : D.Region A) :
    D.sees ⊤ U ≤ D.sees ⊤ V ↔ ∀ n,
      P751.repr ⊤ (U.lo n) ≤ P751.repr ⊤ (V.lo n) ∧
      P751.repr ⊤ (U.hi n) ≤ P751.repr ⊤ (V.hi n) := by
  rw [D.seen_le]
  refine forall_congr' fun n => ?_
  rw [D.scale_top n]

theorem seen_top (U V : D.Region A) :
    D.sees ⊤ U ≤ D.sees ⊤ V ↔ ∀ n,
      P (V.lo n).z * P (U.lo n).z = P (U.lo n).z ∧
      P (V.hi n).z * P (U.hi n).z = P (U.hi n).z := by
  simp only [D.top_components, P751.rep_top]

theorem seen_ext (U V : D.Region A) (h : D.sees ⊤ U = D.sees ⊤ V) : U = V := by
  have uv := (D.seen_top U V).mp h.le
  have vu := (D.seen_top V U).mp h.ge
  exact D.same (fun n => anti _ _ (vu n).1 (uv n).1) (fun n => anti _ _ (vu n).2 (uv n).2)

private theorem cost_le (U V : D.Region A) (h : D.sees ⊤ U ≤ D.sees ⊤ V) (n : ℕ) :
    D.cost U.lo U.hi n ≤ D.cost V.lo V.hi n := by
  obtain ⟨hl, hr⟩ := (D.top_components U V).mp h n
  exact add_le_add (len_mono _ _ hl) (len_mono _ _ hr)

theorem mono (U V : D.Region A) (h : D.sees ⊤ U ≤ D.sees ⊤ V) :
    D.measure U ≤ D.measure V :=
  D.weights.mono (D.cost_bounded U.lo U.hi) (D.cost_bounded V.lo V.hi) (D.cost_le U V h)

theorem detects (s : Obs H) (U V : D.Region A) (h : D.sees ⊤ U ≤ D.sees ⊤ V) :
    D.sees s V ≤ D.sees s U ↔ s.Vanish (D.measure V - D.measure U) := by
  rw [D.seen_le, measure, measure, D.weights.detect s (D.cost_bounded U.lo U.hi)
    (D.cost_bounded V.lo V.hi) (D.cost_le U V h)]
  refine forall_congr' fun n => ?_
  obtain ⟨hl, hr⟩ := (D.top_components U V).mp h n
  rw [P751.detect _ _ _ hl, P751.detect _ _ _ hr, cost, cost, add_sub_add_comm]
  exact (zoom_vanish s (D.weights.w n) (D.weights.pos n)
    (sub_nonneg.mpr (len_mono _ _ hl)) (sub_nonneg.mpr (len_mono _ _ hr))).symm

end Deck

end WriteObstruction

end
