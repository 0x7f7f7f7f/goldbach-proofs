import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B003
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B009
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B018
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B014
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.Geometry.Convex.FiniteSimplex
section
namespace OAI
def finiteSimplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}
def finiteSimplex.vertex {I : Type*} [Fintype I] [DecidableEq I] (i : I) : finiteSimplex I :=
  ⟨Pi.single i 1, by
    constructor
    · intro j
      by_cases h : j = i <;> simp [h]
    · simp⟩
instance {I : Type*} [Fintype I] [Nonempty I] : Nonempty (finiteSimplex I) := by
  classical
  exact ⟨finiteSimplex.vertex (Classical.arbitrary I)⟩
theorem convex_finiteSimplex (I : Type*) [Fintype I] : Convex ℝ (finiteSimplex I) := by
  intro f hf g hg a b ha hb hab
  change (∀ i, 0 ≤ a * f i + b * g i) ∧ ∑ i, (a * f i + b * g i) = 1
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hf.1 i)) (mul_nonneg hb (hg.1 i)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf.2, hg.2, mul_one, mul_one, hab]⟩
theorem isCompact_finiteSimplex (I : Type*) [Fintype I] : IsCompact (finiteSimplex I) := by
  have h := isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at h
  convert h using 1
  ext f
  simp only [finiteSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
end OAI
end
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.FullHouse
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y Z : C.Obj}
set_option synthInstance.maxSize 2048 in
lemma sold_out {R T : ((OAI.NumberTheory.RankCircuits.HX.Obj.prod X Y)).Sub} {sample : X.El ⊤ → Prop}
    (zero : sample 0)
    (gen : ∀ U : X.Sub, (∀ a, sample a → ((U).contains a)) → U = ⊤)
    (agree : ∀ {a : X.El ⊤} {b}, sample a → ((R).contains (a.pair b)) → ((T).contains (a.pair b)))
    (fee : T.vert.dim + X.dim ≤ R.dim) :
    R = T := by
  have v : R.vert ≤ T.vert := by
    rw [Sub.le_iff]
    exact fun _ h => Sub.mem_vert.mpr (agree zero (Sub.mem_vert.mp h))
  have dom : R.dom = ⊤ :=
    Sub.eq_of_le_of_dim_ge le_top (by
      rw [Sub.dim_top]
      linarith only [fee,R.dim_vert_add_dom,Sub.dim_mono v])
  let S := R ⊓ T
  have sd : S.dom = ⊤ := by
    refine gen _ fun a h => ?_
    have : ((R.dom).contains a) := by rw [dom]; simp
    obtain ⟨b,m⟩ := Sub.mem_dom.mp this
    exact Sub.mem_dom.mpr ⟨b,Sub.mem_inf.mpr ⟨m,agree h m⟩⟩
  have sv : R.vert ≤ S.vert := by
    rw [Sub.le_iff]
    exact fun _ h => Sub.mem_vert.mpr (Sub.mem_inf.mpr
      ⟨Sub.mem_vert.mp h, Sub.mem_vert.mp (v h)⟩)
  have rs : S = R := Sub.eq_of_le_of_dim_ge inf_le_left (by
    rw [←S.dim_vert_add_dom,←R.dim_vert_add_dom,sd,dom]
    exact add_le_add (Sub.dim_mono sv) le_rfl)
  apply Sub.eq_of_le_of_dim_ge (rs.symm.le.trans inf_le_right)
  rw [←T.dim_vert_add_dom]
  exact (add_le_add le_rfl T.dom.dim_le).trans fee
set_option synthInstance.maxSize 2048 in
lemma mask_fee {R T : ((OAI.NumberTheory.RankCircuits.HX.Obj.prod X Y)).Sub} (f : (OAI.NumberTheory.RankCircuits.HX.Hom Y Z)) (epi : f.Surjective)
    (vert : T.vert = f.ker) (dim : X.dim + Y.dim - Z.dim ≤ R.dim) :
    T.vert.dim + X.dim ≤ R.dim := by
  rw [vert]
  have d := f.dim_ker_add_range
  rw [epi.range,Sub.dim_top] at d
  linarith only [d,dim]
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Menu.Baskets
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
theorem baskets (K ι κ σ : Type*) [Field K] [NumberField K]
    [Finite ι] [Finite κ] [Finite σ] (r : ℝ) :
    {A : σ → Matrix ι κ K | commonPrice A < r}.Finite := by
  let := Fintype.ofFinite κ
  have s := NumberField.Embeddings.finite_of_norm_le K ℂ (Real.exp r)
  have t := Set.Finite.image2 (· / ·) s s
  refine (Set.Finite.pi' fun _ : σ => Set.Finite.pi' fun _ : ι =>
    Set.Finite.pi' fun _ : κ => t).subset ?_
  intro A h j i a
  obtain ⟨d,b⟩ := commonPrice_exists (F := A) h
  refine ⟨(d • A j : Matrix ι κ K) i a, ⟨(b j).integral _ _, ?_⟩,
    d, ⟨(b j).whole, ?_⟩, mul_div_cancel_left₀ _ (b j).ne⟩
  · intro v
    exact (Finset.single_le_sum (f := fun x => ‖v ((d • A j) i x)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans
        ((le_rowHt _ v i).trans (Real.exp_le_exp.mpr (b j).row))
  · exact fun v => (le_house v d).trans (Real.exp_le_exp.mpr (b j).house)
end OAI.NumberTheory.EllipticRank.Casting
end
end
-- OAI.NumberTheory.EllipticRank.Desk.Carry
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth (AlmostEq Much)
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth
variable {G H : Scale}
set_option synthInstance.maxSize 2048 in
def Carry (x : H.R) (a : G.R) : Prop := (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq G.v x.val a.val)
namespace Carry
variable {x y : H.R} {a b : G.R}
set_option synthInstance.maxSize 2048 in
lemma sub (p : Carry x a) (q : Carry y b) : Carry (x-y) (a-b) := by
  unfold Carry; rw [Scale.R.val_sub,Scale.R.val_sub]
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much _ (_ - _) 1)
  rw [sub_sub_sub_comm]
  exact Scale.Tiny.sub p q
set_option synthInstance.maxSize 2048 in
lemma add (p : Carry x a) (q : Carry y b) : Carry (x+y) (a+b) := by
  unfold Carry; rw [Scale.R.val_add,Scale.R.val_add]
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much _ (_ - _) 1)
  rw [add_sub_add_comm]
  exact Scale.Tiny.add p q
set_option synthInstance.maxSize 2048 in
lemma mul (p : Carry x a) (q : Carry y b) : Carry (x*y) (a*b) := by
  unfold Carry at *
  have h₁ : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq G.v (x.val*y.val) (a.val*y.val)) := by
    change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much _ (_ - _) 1); rw [←sub_mul]; exact Scale.Tiny.mul_mod p (Growth.AlmostEq.bounded q b.mod)
  have : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq G.v (a.val*y.val) (a.val*b.val)) := by
    change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much _ (_ - _) 1); rw [←mul_sub]; rw [mul_comm]; exact Scale.Tiny.mul_mod q a.mod
  exact Growth.AlmostEq.trans h₁ this
set_option synthInstance.maxSize 2048 in
lemma res (le : G ≤ H) {r : (fixed ℝ)} (hr : G.Mod r) :
    Carry (H.res r) (G.res r) := by 
    unfold Carry
    have a : H.Tiny ((H.res r).val - r) := Growth.AlmostEq.symm (Scale.res_approx (hr.mono le))
    exact Growth.AlmostEq.trans (y := r) (a.mono le) (Scale.res_approx hr)
set_option synthInstance.maxSize 2048 in
lemma one : Carry (1 : H.R) (1 : G.R) := by unfold Carry; rw [Scale.R.val_one,Scale.R.val_one]; exact Growth.AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
lemma zero : Carry (0 : H.R) (0 : G.R) := by unfold Carry; rw [Scale.R.val_zero,Scale.R.val_zero]; exact Growth.AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
lemma ofNat (n : ℕ) [n.AtLeastTwo] :
    Carry (ofNat(n) : H.R) (ofNat(n) : G.R) := by unfold Carry; rw [Scale.R.val_ofNat,Scale.R.val_ofNat]; exact Growth.AlmostEq.refl _
set_option synthInstance.maxSize 2048 in
lemma tiny (p : Carry x a) (h : G.Tiny x.val) : a = 0 := by unfold Carry at *; apply Scale.R.eq_iff.mpr; exact Growth.AlmostEq.trans (Growth.AlmostEq.symm p) (by change G.Tiny (x.val - (0 : G.R).val); rwa [Scale.R.val_zero, sub_zero])
set_option synthInstance.maxSize 2048 in
lemma mono (p : Carry x a) (q : Carry y b) (h : x ≤ y) : a ≤ b := by
  unfold Carry at *; exact Scale.R.le_iff.mpr ((Growth.AlmostEq.congr_le p q).mp (Growth.AlmostLE.of_le h))
set_option synthInstance.maxSize 2048 in
lemma transit {L : Scale} {c : L.R} (le : L ≤ G) (p : Carry x a) (q : Carry a c) :
    Carry x c := by unfold Carry at *; exact Growth.AlmostEq.trans (y := a.val) (Scale.Tiny.mono (x := x.val - a.val) p le) q
set_option synthInstance.maxSize 2048 in
lemma div (p : Carry x a) (q : Carry y b) (h : b ≠ 0) : Carry (x / y) (a / b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply p.mul
  unfold Carry at *
  rw [Scale.R.val_inv, Scale.R.val_inv]
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much _ (_ - _) 1)
  have nt : ¬ G.Tiny y.val := fun t => h (tiny q t)
  have nb : ¬ G.Tiny b.val := fun t => h (tiny (x := b) (a := b) (Growth.AlmostEq.refl _) t)
  have hy : y.val ≠ 0 := (not_not.mp (show ¬ ¬ Grow G.v 1 y.val from nt)).nonzero one_ne_zero
  have hb : b.val ≠ 0 := (not_not.mp (show ¬ ¬ Grow G.v 1 b.val from nb)).nonzero one_ne_zero
  rw [inv_sub_inv hy hb]
  rw [div_eq_mul_inv,mul_inv]
  exact Scale.Tiny.mul_mod (G := G) (x := b.val - y.val) (Growth.AlmostEq.symm q)
    ((Scale.mod_inv_of_nontiny nt).mul (Scale.mod_inv_of_nontiny nb))
end Carry
end OAI.NumberTheory.EllipticRank.Desk
end
end
-- OAI.NumberTheory.EllipticRank.Desk.Result
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX
open XTR Square
set_option synthInstance.maxSize 2048 in
def Arranges :=
  ∃ k : ℝ, 10^12 ≤ k ∧
    ∀ z : Filing, z.K0 = std k → ∀ p : Concert,
      ∃ d : Dock z.params, Nonempty (Album d.station p) ∧ History d.station.toTrial
end OAI.NumberTheory.EllipticRank.Desk
end
end
-- OAI.NumberTheory.EllipticRank.HX.IncGraph
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj}
namespace Obj.Sub
variable (U : X.Sub) (V : Y.Sub)
set_option synthInstance.maxSize 2048 in
theorem zone_inc_image (W : U.obj.Sub) : (U.inc.image W).zone = W.zone := by
  refine (U.desc_inc.zone_image W).trans ?_
  have e : W.zone.image (Knobs.id _) = W.zone := by apply Zone.ext; intro x; simp [Zone.mem_image]
  exact (congrArg (fun Z => Z ⊔ U.obj.den) e).trans (sup_eq_left.mpr W.lo)

set_option synthInstance.maxSize 2048 in
theorem inc_prod : U.inc.prod V.inc = (U.prod V).inc := by
  apply Hom.ext; intro x
  induction x using El.ind
  rename_i p h
  refine Eq.trans ?_ ((U.prod V).inc_view p h).symm
  apply El.ext
  · simp; rfl
  · simp; rfl
end Obj.Sub
namespace Hom
variable {U : X.Sub} {V : Y.Sub} (g : (OAI.NumberTheory.RankCircuits.HX.Hom U.obj V.obj))
set_option synthInstance.maxSize 2048 in
def billboard : ((OAI.NumberTheory.RankCircuits.HX.Obj.prod X Y)).Sub := (U.inc.prod V.inc).image g.graph
set_option synthInstance.maxSize 2048 in
theorem legal_billboard : Legal (@billboard G kx C) := by
  refine legal_fun fun _ _ hx => plot_fun fun _ r _ hy => plot_fun fun _ s _ hu =>
    plot_fun fun _ t _ hv => plot_fun fun I u _ hg => ?_
  have x := (((hx.reindex r).reindex s).reindex t).reindex u
  have y := ((hy.reindex s).reindex t).reindex u
  have a := (hu.reindex t).reindex u
  have b := hv.reindex u
  have ax := ((Obj.Sub.legal_obj (C:=C) I).app x).app a
  have by' := ((Obj.Sub.legal_obj (C:=C) I).app y).app b
  have ia := ((Obj.Sub.legal_inc (C:=C) I).app x).app a
  have ib := ((Obj.Sub.legal_inc (C:=C) I).app y).app b
  have p := ((((((Hom.legal_prod (C:=C) I).app ax).app x).app by').app y).app ia).app ib
  exact ((((Hom.legal_image (C:=C) I).app (((Obj.legal_prod (C:=C) I).app ax).app by')).app
    (((Obj.legal_prod (C:=C) I).app x).app y)).app p).app hg
set_option synthInstance.maxSize 2048 in
theorem zone_billboard : g.billboard.zone = g.graph.zone := by
  rw [billboard,Sub.inc_prod]
  exact (U.prod V).zone_inc_image g.graph
set_option synthInstance.maxSize 2048 in
theorem mem_billboard {s} (x : X.El s) (y : Y.El s) :
    ((g.billboard).contains (x.pair y)) ↔ ∃ a, U.inc a = x ∧ V.inc (g a) = y := by
  simp [billboard,mem_image,El.exists_pair,El.ext_iff]
set_option synthInstance.maxSize 2048 in
@[simp] theorem inc_mem_billboard {s} (a : U.obj.El s) (b : V.obj.El s) :
    ((g.billboard).contains ((U.inc a).pair (V.inc b))) ↔ g a = b := by simp [mem_billboard]
set_option synthInstance.maxSize 2048 in
theorem billboard_graph (f : (OAI.NumberTheory.RankCircuits.HX.Hom X Y)) (h : V.inc.comp g = f.comp U.inc) :
    g.billboard = f.graph ⊓ U.prod V := by
  apply Obj.Sub.ext; intro z
  obtain ⟨x,y,rfl⟩ : ∃ x y, x.pair y = z := ⟨z.fst,z.snd,by apply El.ext <;> simp⟩
  simp [mem_billboard]
  constructor
  · rintro ⟨a,rfl,rfl⟩
    simpa using (congr h a).symm
  · rintro ⟨rfl,hx,-⟩
    obtain ⟨a,rfl⟩ : ∃ a, U.inc a = x := mem_range.mp (by rwa [Sub.inc_range])
    exact ⟨a,rfl, by simpa using congr h a⟩
set_option synthInstance.maxSize 2048 in
theorem zone_graph_restrict (f : (OAI.NumberTheory.RankCircuits.HX.Hom X Y)) (h : V.inc.comp g = f.comp U.inc) :
    g.graph.zone = f.graph.zone ⊓ U.zone.prod V.zone := by
  rw [← g.zone_billboard, g.billboard_graph f h]; rfl
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end
-- OAI.NumberTheory.EllipticRank.HX.ZoneImage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}
variable {A B D H : kx.Wire}
namespace Zone
open Knobs
set_option synthInstance.maxSize 2048 in
theorem image_comp (U : C.Zone A) (g : kx.Arr B D) (f : kx.Arr A B) :
    U.image (g.comp f) = (U.image f).image g := by
  apply Zone.ext; intro z; simp [mem_image, HX.act_comp]
set_option synthInstance.maxSize 2048 in
@[simp] theorem image_id (U : C.Zone A) : U.image (Knobs.id _) = U := by
  apply Zone.ext; intro z; simp [mem_image]
set_option synthInstance.maxSize 2048 in
theorem image_prod (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A D) (g : kx.Arr B H) :
    (U.prod V).image (f.prod g) = (U.image f).prod (V.image g) := by
  apply Zone.ext; intro z
  simp only [mem_image,mem_prod,act_prod]
  constructor
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨_,hx,by simp⟩,⟨_,hy,by simp⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨x.pair y, by simp [hx,hy,ex,ey]⟩
end Zone
set_option synthInstance.maxSize 2048 in
theorem IsWeight.image_retract {w : ∀ {A}, C.Zone A → G.R} (hw : IsWeight (@w))
    (U : C.Zone A) (f : kx.Arr A B) (g : kx.Arr B A)
    (h : g.comp f = Knobs.id _) : w (U.image f) = w U := by
  apply le_antisymm (hw.image_le ..)
  simpa only [←Zone.image_comp,h,Zone.image_id] using hw.image_le (U.image f) g
namespace Zone
variable [G.Small I] {W Z : I → kx.Wire}
  (U : ∀ i, C.Zone (W i)) (f : ∀ i, kx.Arr (W i) (Z i))
set_option synthInstance.maxSize 2048 in
theorem ker_block (hW : Legal W := by solve_by_elim [legal_auto]) (hZ : Legal Z := by solve_by_elim [legal_auto])
    (hU : Legal U := by solve_by_elim [legal_auto]) (hf : Legal f := by solve_by_elim [legal_auto]) :
    (pi U).ker (Knobs.block f) = pi (fun i => (U i).ker (f i)) := by
  apply Zone.ext; intro x
  have lk : Legal (fun i => (U i).ker (f i)) :=
    legal_fun fun _ _ a => (((Zone.legal_ker.map (hW.map a)).app (hZ.map a)).app
      (hU.map a)).app (hf.map a)
  rw [mem_ker,mem_pi hW hU,mem_pi hW lk]
  simp only [mem_ker]
  constructor
  · rintro ⟨hx,e⟩ i
    have := congrArg (fun p => p.eval i) e
    exact ⟨hx i,by simpa only [Pin.eval_act_block hW hZ hf,Pin.eval_zero] using this⟩
  · exact fun h => ⟨fun i => (h i).1, Pin.pi_ext (fun i => by
      rw [Pin.eval_act_block hW hZ hf, Pin.eval_zero]; exact (h i).2) hZ⟩
set_option synthInstance.maxSize 2048 in
theorem image_block (hW : Legal W := by solve_by_elim [legal_auto]) (hZ : Legal Z := by solve_by_elim [legal_auto])
    (hU : Legal U := by solve_by_elim [legal_auto]) (hf : Legal f := by solve_by_elim [legal_auto]) :
    (pi U).image (Knobs.block f) = pi (fun i => (U i).image (f i)) := by
  have lk : Legal (fun i => (U i).ker (f i)) :=
    legal_fun fun _ _ a => (((Zone.legal_ker.map (hW.map a)).app (hZ.map a)).app
      (hU.map a)).app (hf.map a)
  have li : Legal (fun i => (U i).image (f i)) :=
    legal_fun fun _ _ a => (((Zone.legal_image.map (hW.map a)).app (hZ.map a)).app
      (hU.map a)).app (hf.map a)
  apply eq_of_le_of_dim_ge
  · rw [image_le_iff]
    intro x hx; rw [mem_pi hZ li]; intro i; rw [Pin.eval_act_block hW hZ hf]
    exact act_mem_image _ ((mem_pi hW hU).mp hx i)
  · apply le_of_eq
    have ht := (pi U).dim_ker_add_image (Knobs.block f)
    rw [ker_block U f hW hZ hU hf] at ht
    apply add_left_cancel (a := (pi fun i => (U i).ker (f i)).dim)
    rw [ht]
    rw [dim_pi _ hW hU,dim_pi _ hW lk,dim_pi _ hZ li]
    have ldk : Legal (fun i => ((U i).ker (f i)).dim) :=
      legal_fun fun _ _ a => (Zone.legal_dim.map (hW.map a)).app (lk.map a)
    have ldi : Legal (fun i => ((U i).image (f i)).dim) :=
      legal_fun fun _ _ a => (Zone.legal_dim.map (hZ.map a)).app (li.map a)
    rw [←Scale.sum_add ldk ldi]
    simp [dim_ker_add_image]
end Zone
end HX
end RankCircuits
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Laminate
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA Classical Filter NSA.ShelfModel
variable (k : NF) {I : Obj.{0}}
set_option synthInstance.maxSize 2048 in
def panelMask (p : IPred I) : k.mat I I :=
  Prog.read _ (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 (Square.StationField.K ρ.1.2))
    (fun ρ => Matrix.diagonal (fun i => if ρ.2 i then 1 else 0))
    (Prog.push _ (fun ρ => ρ.1.2 → Prop) _
      (Prog.push _ (fun _ => Square.StationField) _ (Prog.push Unit (fun _ => Type) _ Prog.empty I) k) p)
    (Square.NF.mat k I I) (by
      obtain ⟨j,K,A,hk,ha⟩ := pair_rep_hy k I
      obtain ⟨r,P,hp⟩ := (rep_arr ha (rep_std j Prop)).exists_rep p
      exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
        (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty
          (ha.reidx r)) (hk.reidx r)) hp) (rep_mat (hk.reidx r) (ha.reidx r) (ha.reidx r)))
set_option maxHeartbeats 800000 in
private theorem repPanel {j : Stage} {K : Sample → StationField} {A : Sample → Type}
    {p : IPred I} {P : ∀ i, A i → Prop}
    (hk : Rep j k K) (ha : Rep j I A) (hp : Rep j p P) :
    Rep j (k.panelMask p) (fun t => Matrix.diagonal
      (fun i : A t => if P t i then (1 : (K t).K) else 0)) := by
  unfold panelMask
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty ha) hk) hp)
set_option synthInstance.maxSize 2048 in
theorem ok_panelMask (p : IPred I) : OK (k.panelMask p) := by
  obtain ⟨j,K,A,hk,ha⟩ := pair_rep_hy k I
  obtain ⟨r,P,hp⟩ := (rep_arr ha (rep_std j Prop)).exists_rep p
  have h := k.repPanel (hk.reidx r) (ha.reidx r) hp
  apply (rep_OK (hk.reidx r) (ha.reidx r) (ha.reidx r) h).mpr
  apply Eventually.of_forall
  intro t
  intro i j; by_cases h : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]; split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Matrix.diagonal_apply_ne _ h]; exact isIntegral_zero
variable [hf : HFinite I]
set_option synthInstance.maxSize 2048 in
theorem ht_panelMask (p : IPred I) : ht (k.panelMask p) = 0 := by
  obtain ⟨j,K,A,hk,ha⟩ := pair_rep_hy k I
  obtain ⟨r,P,hp⟩ := (rep_arr ha (rep_std j Prop)).exists_rep p
  have h := k.repPanel (hk.reidx r) (ha.reidx r) hp
  apply ((rep_ht (hk.reidx r) (ha.reidx r) (ha.reidx r) h).eq_iff (pz _)).mpr
  filter_upwards [(rep_finite (ha.reidx r)).mp hf.out] with t ht
  let := Fintype.ofFinite (A (r t))
  refine le_antisymm (rowHt_le.mpr ⟨le_rfl, fun φ i => ?_⟩) (rowHt_nonneg _)
  by_cases h : P t i <;> simp [Matrix.diagonal_apply,apply_ite,h]
set_option synthInstance.maxSize 2048 in
theorem price_panelMask (p : IPred I) : price (k.panelMask p) = 0 := by
  have ok := k.ok_panelMask p
  exact le_antisymm ((price_le_row ok).trans_eq (k.ht_panelMask p))
    (price_nonneg _)


end OAI.NumberTheory.RankCircuits.Square.NF
end
end
-- OAI.NumberTheory.EllipticRank.Oscillator.Sampling
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth (AlmostEq)
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
open ShelfModel Transfer Filter
universe su sv
-- The distribution representation follows the averaging proof in p743 V012.
private def sampleProb (A : Type su) [Finite A] [Nonempty A] : FProb A :=
  letI := Fintype.ofFinite A
  FProb.uniform Finset.univ Finset.univ_nonempty
private theorem sampleUnif {A : Obj.{su}} [HFinite A] [Nonempty A]
    {j : Stage} {B : Sample → Type su} (h : Rep j A B)
    (fi : ∀ i, Finite (B i)) (ne : ∀ i, Nonempty (B i)) :
    Rep j (HDist.unif A) (fun i => @sampleProb (B i) (fi i) (ne i)) := by
  have e := HFinset.rep_allS h (inferInstance : HFinite A).out fi
  exact HDist.rep_uniform h e ⟨Classical.ofNonempty,HFinset.mem_univ _⟩ (fun i => by
    letI := fi i
    letI := ne i
    letI := Fintype.ofFinite (B i)
    exact Finset.univ_nonempty)
private theorem sampleFinite {I : Type su} {J : Type sv} [Finite I] [Finite J]
    [Nonempty I] [Nonempty J] (u : I → J) (g : J → ℝ) (inj : Function.Injective u) :
    ∃ j, (Nat.card I : ℝ) / Nat.card J * ((sampleProb I).eval (fun i => g (u i)) - g j) ≤
      (sampleProb J).eval g - g j := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  obtain ⟨j,_,m⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  refine ⟨j,?_⟩
  have h : ∑ i, (g (u i) - g j) ≤ ∑ y, (g y - g j) := by
    classical
    have d : ∑ y ∈ Finset.univ.image u, (g y - g j) ≤ ∑ y, (g y - g j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => sub_nonneg.mpr (m y (Finset.mem_univ _)))
    rwa [Finset.sum_image (Function.Injective.injOn inj)] at d
  simp [Finset.sum_sub_distrib] at h
  simp [sampleProb,FProb.eval_uniform,Nat.card_eq_fintype_card]
  have i0 : (0 : ℝ) < Fintype.card I := by positivity
  have j0 : (0 : ℝ) < Fintype.card J := by positivity
  field_simp
  linarith
variable {G : Scale} {I J : Obj}
  [Testable I] [Testable J] [HFinite I] [ni : Nonempty I] [HFinite J] [nj : Nonempty J]
variable (u : (Arr I J)) (inj : Function.Injective u)
    (dense : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq G.v ((hcard I : (fixed ℝ)) / (hcard J : (fixed ℝ))) 1))
    {f : J → G.R}
include inj dense
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
private theorem sample_le (l : Legal f) : ravg (fun i => f (u i)) ≤ ravg f := by
  obtain ⟨g,r⟩ := l.approxRes
  have a := reval_approx (HDist.measure (HDist.unif I)) (f:=fun i => f (u i))
    (g:=fun i => g (u i)) (legal_fun fun _ _ h => (legal_ieval_const g).map ((legal_ieval_const u).map h)) (fun i => r _)
  have b := reval_approx (HDist.measure (HDist.unif J)) (legal_ieval_const g) r
  let ρ := (hcard I : (fixed ℝ)) / (hcard J : (fixed ℝ))
  obtain ⟨j,e⟩ : ∃ j, ρ * (heval (HDist.measure (HDist.unif I)) (fun i => g (u i)) - g j) ≤
      heval (HDist.measure (HDist.unif J)) g - g j := by
    obtain ⟨s,A,B,hi,hj⟩ := pair_rep_hy I J
    obtain ⟨r,U,hu⟩ := (rep_arr hi hj).exists_rep u
    have hi := hi.reidx r
    have hj := hj.reidx r
    obtain ⟨t,F,hg⟩ := (rep_arr hj (rep_std _ ℝ)).exists_rep g
    have hi := hi.reidx t
    have hj := hj.reidx t
    have hu := hu.reidx t
    have fin := (((rep_finite hi).mp (inferInstance : HFinite I).out).and
      ((tr_nonempty I _ hi).mp ni)).and
      (((rep_finite hj).mp (inferInstance : HFinite J).out).and
        ((tr_nonempty J _ hj).mp nj))
    obtain ⟨w,_,z⟩ := reindex_of_eventually fin
    have hi := hi.reidx w
    have hj := hj.reidx w
    have hu := hu.reidx w
    have hg := hg.reidx w
    have inj' := (tr_all I _ (fun x => ∀ y, u x = u y → x = y)
        (fun i x => ∀ y, U (t (w i)) x = U (t (w i)) y → x = y) hi (by
      intro x p X hx
      refine tr_all I _ _ _ (hi.reidx p) ?_
      intro y q Y hy
      exact tr_arrow _ _ _ _ (((rep_ieval (hi.reidx p) (hj.reidx p) (hu.reidx p) hx).reidx q).eq_iff
        (rep_ieval ((hi.reidx p).reidx q) ((hj.reidx p).reidx q) ((hu.reidx p).reidx q) hy))
        ((hx.reidx q).eq_iff hy))).mp (fun _ _ h => inj h)
    have mi := HDist.rep_measure hi (sampleUnif hi (fun i => (z i).1.1) (fun i => (z i).1.2))
    have mj := HDist.rep_measure hj (sampleUnif hj (fun i => (z i).2.1) (fun i => (z i).2.2))
    have first := rep_heval hi mi (fun i => g (u i)) (fun i x => F (w i) (U (t (w i)) x))
      (fun _ p _ hx => rep_ieval (hj.reidx p) (rep_std _ ℝ) (hg.reidx p)
        (rep_ieval (hi.reidx p) (hj.reidx p) (hu.reidx p) hx))
    have last := rep_heval hj mj (fun i => g i) (fun i => F (w i))
      (fun _ p _ hx => rep_ieval (hj.reidx p) (rep_std _ ℝ) (hg.reidx p) hx)
    have ratio := pd (phnat (α := ℝ) (rep_hcard hi)) (phnat (rep_hcard hj))
    apply (tr_ex J _ (fun j => ρ * (heval (HDist.measure (HDist.unif I)) (fun i => g (u i)) - g j) ≤
      heval (HDist.measure (HDist.unif J)) g - g j)
      (fun i j => (Nat.card (A (r (t (w i)))) : ℝ) / Nat.card (B (r (t (w i)))) *
        ((@sampleProb _ (z i).1.1 (z i).1.2).eval (fun x => F (w i) (U (t (w i)) x)) - F (w i) j) ≤
        (@sampleProb _ (z i).2.1 (z i).2.2).eval (F (w i)) - F (w i) j) hj (by
      intro k p y hy
      have m := rep_ieval (hj.reidx p) (rep_std _ ℝ) (hg.reidx p) hy
      exact ple (pm (ratio.reidx p) (ps (first.reidx p) m)) (ps (last.reidx p) m))).mpr
    filter_upwards [inj'] with i h
    exact @sampleFinite _ _ (z i).1.1 (z i).2.1 (z i).1.2 (z i).2.2 _ _ (fun _ _ => h _ _)

















  unfold ravg rexpect
  let A := heval (HDist.measure (HDist.unif I)) (fun i => g (u i))
  have v : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq G.v (ρ * (A - g j)) (A - g j)) := by
    conv_rhs => rw [← one_mul (A - g j)]
    exact Growth.AlmostEq.mul_right dense
      (Scale.Mod.sub (G := G) (a.bounded (Scale.R.mod _)) ((r j).bounded (f j).mod))
  unfold A at v
  apply Scale.R.le_iff.mpr
  apply (Growth.AlmostEq.congr_le a b).mp
  apply B35.combine (B35.right (g := G) le_rfl v) (B35.le e)
  apply le_of_eq
  ring
set_option synthInstance.maxSize 2048 in
theorem ravg_sample (l : Legal f) : ravg (fun i => f (u i)) = ravg f := by
  apply le_antisymm (sample_le u inj dense l)
  have v := sample_le u inj dense (f:=fun j => 0 - f j)
    (legal_fun fun _ _ h => (Scale.legal_sub.map (legal_all (0:G.R)).plot).app (l.map h))
  have lp : Legal (fun i => f (u i)) := legal_fun fun _ _ h => l.map ((legal_ieval_const u).map h)
  have zi : Legal (fun _ : I => (0:G.R)) := legal_fun fun _ _ _ => (legal_all _).plot
  have zj : Legal (fun _ : J => (0:G.R)) := legal_fun fun _ _ _ => (legal_all _).plot
  rwa [ravg_sub zi lp,ravg_sub zj l,
    ravg_const,ravg_const,sub_le_sub_iff_left] at v
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.EllipticRank.Rebase.Hem
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
variable {G : Scale} {P : NSA.Obj.{0}} {labels : HFinset P} {D : G.R} {κ : Sig G}
variable (q : QBar G P labels D κ) {w : κ.Wire} {p} (hp : p ∈ labels)
include hp
set_option synthInstance.maxSize 2048 in
theorem red_join (A B : q.C.Zone w)
    (i : q.red p (A ⊓ B) = q.red p A ⊓ q.red p B) :
    q.red p (A ⊔ B) = q.red p A ⊔ q.red p B := by
  symm
  apply Zone.eq_of_le_of_dim_ge (sup_le (q.red_mono _ le_sup_left) (q.red_mono _ le_sup_right))
  have d := Zone.dim_inf_add_sup (q.red p A) (q.red p B)
  rw [← i,q.dim_red_pos hp,q.dim_red_pos hp,q.dim_red_pos hp,
    ← mul_add,← Zone.dim_inf_add_sup,mul_add] at d
  rw [q.dim_red_pos hp,add_left_cancel d]
set_option synthInstance.maxSize 2048 in
theorem red_hem {L U E T : q.C.Zone w} {l u e t : q.H.Zone w}
    (cold : L = U ⊓ E) (hot : l = u ⊓ e) (den : q.red p E = e)
    (lo : q.red p (L ⊓ T) = l ⊓ t) (hi : q.red p (U ⊓ T) = u ⊓ t) :
    q.red p ((U ⊓ T) ⊔ E) = (u ⊓ t) ⊔ e := by
  rw [red_join q hp,hi,den]
  rw [hi,den,inf_right_comm U,← cold,lo,hot,inf_right_comm]
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Probe
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth (AlmostLE)
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Arena
variable {g : Scale} {A : Arena g} {V : A.Obj}
variable (X Y T F : V.Pt) {m s opt cost : g.R}
theorem probe_evi (hm : 0 ≤ m) (modm : (Grow s m 1)) (modt : (Grow s (X.d T) 1))
    (probe : ∀ t ∈ Set.Icc (0:g.R) 1,
      (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE s opt ((1-t)*(opt - m/2 * Y.d X ^ 2) + t*cost + m/2 * (Y.seg F t).d X ^ 2))) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE s (opt + m/2 * (T.d Y ^ 2 - T.d X ^ 2 - Y.d X ^ 2)) (cost + m/2 * F.d T ^ 2)) := by
  let δ := (opt + m/2 * (T.d Y ^ 2 - T.d X ^ 2 - Y.d X ^ 2))
    - (cost + m/2 * F.d T ^ 2)
  by_contra h
  have pos : 0 < δ := lt_of_not_ge fun e =>
    h (Growth.AlmostLE.of_le (sub_nonpos.mp e))
  have nd : Grow s 1 δ := by
    have b : Grow s 1 (max δ 0) := not_not.mp h
    rwa [max_eq_left pos.le] at b
  have denom : 0 < 2*m*X.d T ^ 2+1 := by positivity
  let t := min (1/2) (δ/(2*m*X.d T ^ 2+1))
  have tp : 0 ≤ t := le_min (by norm_num) (div_nonneg pos.le denom.le)
  have th : t ≤ 1/2 := min_le_left ..
  have ts : t*(2*m*X.d T ^ 2+1) ≤ δ :=
    (le_div_iff₀ denom).mp (min_le_right ..)
  have divide {u v : g.R} (hu : Grow s 1 u) (hv : Grow s v 1) (nv : 0 < v) :
      Grow s 1 (u/v) := by
    have e := hv.mul (Grow.refl (g := s) (u/v))
    rw [mul_div_cancel₀ _ nv.ne',one_mul] at e
    exact hu.trans e
  have two : Grow s 2 1 := by
    simpa only [one_add_one_eq_two] using (Grow.refl (g := s) (1:g.R)).add (Grow.refl 1)
  have nt : Grow s 1 t := by
    unfold t
    rcases min_choice (1/2:g.R) (δ/(2*m*X.d T ^ 2+1)) with e|e <;> rw [e]
    · exact divide (Grow.refl 1) two (by norm_num)
    · apply divide nd _ denom
      have b := (two.mul modm).mul (modt.pow 2)
      rw [one_pow,mul_one,mul_one] at b
      exact b.add (Grow.refl 1)
  have a : F.d X ^ 2 + T.d Y ^ 2 - T.d X ^ 2 - Y.d X ^ 2 -
      F.d T ^ 2 - (1-t)*Y.d F ^ 2 ≤ 2*t*X.d T ^ 2 := by
    have e := F.d_quad Y T X
    rw [Y.d_comm T, F.d_comm Y,T.d_comm X] at e
    rw [T.d_comm X]
    have : 0 ≤ 1 - 2*t := by nlinarith
    linear_combination e + (1-2*t)*sq_nonneg (Y.d F-X.d T) +
      t*sq_nonneg (Y.d F-2*X.d T)
  have b : (1-t)*(opt - m/2 * Y.d X ^ 2) + t*cost + m/2 * (Y.seg F t).d X ^ 2
      ≤ opt - t*δ/2 := by
    unfold δ
    unfold δ at ts
    linear_combination
      (m/2) * Y.d_seg_sq F X tp (by nlinarith) +
      (m/2*t) * a + (t/2) * ts + 1/2 * sq_nonneg t
  have j := Growth.AlmostLE.trans (probe t ⟨tp,by nlinarith⟩) (Growth.AlmostLE.of_le b)
  apply j
  rw [sub_sub_cancel, max_eq_left (div_nonneg (mul_nonneg tp pos.le) (by norm_num))]
  apply divide _ two (by norm_num)
  simpa only [one_mul] using nt.mul nd
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Assembly.Recipe
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open scoped Topology
structure Recipe where
  rank : Bool
  N : ℕ
  η : ℝ
  pos : 1 ≤ N
  test : rank = false → N = 1
  jitter : 0 < η
  small : η ≤ 1/10
  integer : ∃ k : ℕ, η = (2 * k : ℝ)⁻¹
namespace Recipe
variable (d : Recipe)
theorem casts : 1 ≤ (d.N : ℝ) := by exact_mod_cast d.pos
def fee : ℝ := if d.rank then d.η^2 else 1
end Recipe
structure Strip where
  x : ℝ
  ℓ : ℝ
  m : ℝ
  C : ℝ
  b : ℝ
  σ : ℝ
  pos : 0 < ℓ
  short : ℓ ≤ 1/10
  weight : 0 < m
  clip : 0 < C
  bank : 1000 * (1+C) ≤ b
  sign : σ = 1 ∨ σ = -1
namespace Strip
variable (q : Strip)
def s := exp q.x
def band := Set.Ioc q.x (q.x + q.ℓ)
def amp := 8 * q.b * q.m * √q.s
def taxLog (d : Recipe) := log (2 * d.N / (d.η * q.ℓ))
def tail := ((1+q.C)^2)⁻¹
def diag (d : Recipe) := q.ℓ * (q.b*q.m)^2 * q.taxLog d
def lin (d : Recipe) := q.ℓ * q.m * q.b * (q.b/d.N + q.tail + √d.η)
def cost (d : Recipe) := d.N * q.diag d + q.lin d + d.fee
theorem bank_one : 1 ≤ q.b := by linarith [q.bank, q.clip]
theorem s_pos : 0 < q.s := exp_pos _
theorem amp_pos : 0 < q.amp := by
  unfold amp
  have hb : 0 < q.b := lt_of_lt_of_le zero_lt_one q.bank_one
  exact mul_pos (mul_pos (mul_pos (by norm_num) hb) q.weight) (Real.sqrt_pos.mpr q.s_pos)
end Strip
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.RankCircuits.Crystal.SumMist
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
namespace SumMist
lemma plus (x y : ℕ) :
    ((x+y:ℕ):ℝ) ≤ 2 * max (x:ℝ) (y:ℝ) ∧
    (x:ℝ) ≤ ((x+y:ℕ):ℝ) ∧
    (y:ℝ) ≤ ((x+y:ℕ):ℝ) := by
  push_cast
  exact ⟨by linarith [le_max_left (x:ℝ) (y:ℝ),le_max_right (x:ℝ) (y:ℝ)],
    le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩
lemma add (x y : ℤ) :
    ((x+y:ℤ):ℝ) ≤ 2 * max (x:ℝ) (y:ℝ) ∧
    2 * min (x:ℝ) (y:ℝ) ≤ ((x+y:ℤ):ℝ) := by
  push_cast
  exact ⟨by linarith [le_max_left (x:ℝ) (y:ℝ),le_max_right (x:ℝ) (y:ℝ)],
    by linarith [min_le_left (x:ℝ) (y:ℝ),min_le_right (x:ℝ) (y:ℝ)]⟩
lemma sub (x y : ℤ) :
    ((x-y:ℤ):ℝ) = ((x + -y : ℤ):ℝ) := by rw [sub_eq_add_neg]
end SumMist
end OAI.NumberTheory.RankCircuits.Crystal
end
end
-- OAI.NumberTheory.RankCircuits.EC.Overhead
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job
open Real Module
variable {E : Env} (J : Job E)
lemma degree_log : log (finrank ℚ J.K) ≤ (J.k:ℝ)^4 := by
  have c := E.C_pos
  have r : 0 < E.ℓ := E.ell.prop.pos
  refine (log_le_log (by exact_mod_cast Module.finrank_pos) (Nat.cast_le.mpr
    (Nat.le_of_dvd (by positivity) J.degree))).trans ?_
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_mul]
  have t := log_le_self (show 0 ≤ (E.C:ℝ) by positivity)
  have m : J.k * (E.C:ℝ) * log E.ℓ ≤ (J.k:ℝ)^3 := by
    have e : (E.C:ℝ) ≤ J.k := by exact_mod_cast J.large
    have u : (E.ℓ:ℝ) ≤ J.k := by exact_mod_cast J.ell_le_k
    calc
      _ ≤ J.k * (E.C:ℝ) * (E.ℓ:ℝ) :=
        mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
      _ ≤ (J.k:ℝ) * J.k * J.k := by gcongr
      _ = _ := by ring
  have e : (E.C:ℝ) ≤ J.k := by exact_mod_cast J.large
  have k : (100:ℝ) ≤ J.k := by exact_mod_cast J.k_large
  have a : (J.k:ℝ) ≤ (J.k:ℝ)^3 := le_self_pow₀ (by linarith) (by decide)
  nlinarith [mul_le_mul_of_nonneg_right k (show 0 ≤ (J.k:ℝ)^3 by positivity)]
variable [PlaceAPI]
lemma clean_unram {p : Nat.Primes} (clean : p ∉ E.bad) : Unram J.K p := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp p))
  exact (PlaceAPI.unram_iff (e.toRingHom.comp J.incl)).mpr (J.unr clean _)
lemma rdLog_bound : rdLog J.K ≤ (J.k:ℝ)^5 := by
  refine (PlaceAPI.rdLog_le _ E.bad (fun _ ↦ J.clean_unram)).trans ?_
  have b : E.bad.card ≤ E.C := by have := E.C_dom; omega
  have s : (∑ p ∈ E.bad, log p.val) ≤ (J.k:ℝ)^2 := by
    refine (Finset.sum_le_card_nsmul _ _ (J.k:ℝ)
      (fun p hp ↦ (log_le_self (by positivity)).trans (by exact_mod_cast (E.bad_le _ hp).trans J.large))).trans ?_
    rw [nsmul_eq_mul]
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b.trans J.large) (by positivity)
  have k : (100:ℝ) ≤ J.k := by exact_mod_cast J.k_large
  have m : (J.k:ℝ)^2 ≤ (J.k:ℝ)^4 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith [J.degree_log,mul_le_mul_of_nonneg_right k (show 0 ≤ (J.k:ℝ)^4 by positivity)]
lemma adelicCost_bound : adelicCost J.K ≤ (J.k:ℝ)^12 := by
  unfold adelicCost
  have t : 0 ≤ log (finrank ℚ J.K) := log_nonneg (by
    exact_mod_cast show 1 ≤ finrank ℚ J.K from Module.finrank_pos)
  have u : 1 + log (finrank ℚ J.K) ≤ 2*(J.k:ℝ)^4 := by
    have k : (100:ℝ) ≤ J.k := by exact_mod_cast J.k_large
    linarith [J.degree_log,one_le_pow₀ (show 1 ≤ (J.k:ℝ) by linarith) (n := 4)]
  have e : 100 * (1 + log (finrank ℚ J.K))^2 ≤ (J.k:ℝ)^11 := by
    have k : (100:ℝ) ≤ J.k := by exact_mod_cast J.k_large
    have q : (400:ℝ) ≤ (J.k:ℝ)^3 :=
      le_trans (by norm_num : (400:ℝ) ≤ (100:ℝ)^3) (by gcongr)
    have a := pow_le_pow_left₀ (by linarith) u 2
    nlinarith only [a,mul_le_mul_of_nonneg_left q (show 0 ≤ (J.k:ℝ)^8 by positivity)]
  have k : (100:ℝ) ≤ J.k := by exact_mod_cast J.k_large
  have a : (J.k:ℝ)^5 ≤ (J.k:ℝ)^11 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith only [e,J.rdLog_bound,a,mul_le_mul_of_nonneg_right k (show 0 ≤ (J.k:ℝ)^11 by positivity),
    show 0 ≤ (J.k:ℝ)^11 by positivity]
end OAI.NumberTheory.RankCircuits.EC.Job
end
end
-- OAI.NumberTheory.RankCircuits.EC.Read
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job
variable {E : Env} (J : Job E)
def Ratio (n : ℤ) (z : Z) (a : Grid J.d → J.K) : Prop :=
  ∃ t f g, E.T.Sec n (t+z) f ∧ E.T.Sec n t g ∧
    ∀ x u, pr u = x.val → f u ≠ 0 ∧ g u ≠ 0 ∧ J.incl (a x) = f u / g u
variable {J} {n m z w} {a b : Grid J.d → J.K}
lemma ratio_of {t f g} (hf : E.T.Sec n (t+z) f) (hg : E.T.Sec n t g)
    (ne : ∀ x, a x ≠ 0)
    (e : ∀ x, J.incl (a x) = f x.val.up / g x.val.up) :
    J.Ratio n z a := by
  refine ⟨t,f,g,hf,hg,?_⟩
  intro x u hx
  have h : pr x.val.up = pr u := by simp [hx]
  have eq := e x
  rw [hf.per.congr h,hg.per.congr h,mul_div_mul_left _ _ (zpow_ne_zero _ (mult_ne _ _))] at eq
  have d := (map_ne_zero J.incl).mpr (ne x)
  rw [eq, div_ne_zero_iff] at d
  exact ⟨d.1,d.2,eq⟩
lemma Ratio.ne (h : J.Ratio n z a) (x) : a x ≠ 0 := by
  obtain ⟨_,_,_,_,_,e⟩ := h
  obtain ⟨p,q,r⟩ := e x _ x.pr_up
  rw [← map_ne_zero J.incl,r]
  exact div_ne_zero p q
lemma Ratio.mul (ha : J.Ratio n z a) (hb : J.Ratio m w b) :
    J.Ratio (n+m) (z+w) fun x ↦ a x * b x := by
  obtain ⟨s,_,_,af,ag,ae⟩ := ha
  obtain ⟨t,_,_,bf,bg,be⟩ := hb
  refine ⟨s+t,_,_, (af.mul bf).adjust rfl (by abel), ag.mul bg, ?_⟩
  intro x u hx
  obtain ⟨p,q,r⟩ := ae x u hx
  obtain ⟨p',q',r'⟩ := be x u hx
  exact ⟨mul_ne_zero p p',mul_ne_zero q q', by rw [map_mul,r,r',mul_div_mul_comm]⟩
lemma Ratio.inv (ha : J.Ratio n z a) :
    J.Ratio n (-z) fun x ↦ (a x)⁻¹ := by
  obtain ⟨t,_,_,hf,hg,e⟩ := ha
  refine ⟨t+z,_,_, hg.adjust rfl (by simp), hf, ?_⟩
  intro x u h
  obtain ⟨p,q,r⟩ := e x u h
  exact ⟨q,p,by rw [map_inv₀,r,inv_div]⟩
lemma Ratio.div (ha : J.Ratio n z a) (hb : J.Ratio m w b) :
    J.Ratio (n+m) (z-w) fun x ↦ a x / b x := by
  simpa only [sub_eq_add_neg,div_eq_mul_inv] using ha.mul hb.inv
lemma Ratio.pull (ha : J.Ratio n z a) (k : ℤ) :
    J.Ratio (k^2*n) (k • z) fun x ↦ a (k • x) := by
  obtain ⟨t,_,_,hf,hg,e⟩ := ha
  exact ⟨k • t,_,_,(hf.pull k).adjust rfl (smul_add ..), hg.pull k,
    fun x u h ↦ e _ _ (by rw [map_zsmul,h]; rfl)⟩
lemma Ratio.pull_nat (ha : J.Ratio n z a) (k : ℕ) :
    J.Ratio ((k:ℤ)^2*n) (k • z) fun x ↦ a (k • x) := by simpa using ha.pull k
variable (J)
lemma lamp_ratio (hz : pr z ∈ J.main) : J.Ratio 1 z (fun x ↦ J.lamp z x.val) :=
  ratio_of ((E.T.sec_psi (z-J.b.up)).adjust rfl (by abel : _ = -J.b.up+z)) (E.T.sec_psi _)
    (fun x ↦ J.lamp_ne hz (J.grid_main x)) (fun x ↦
      J.incl_candle (J.main_full hz) (by rw [pr_up]; exact J.main_full (J.grid_main x)))
end OAI.NumberTheory.RankCircuits.EC.Job
end
end
-- OAI.NumberTheory.RankCircuits.EC.SmallSeed
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Base
variable (E : Base)
lemma small_seed : ∃ P ∈ E.seed, 0 < E.height P ∧ E.height P ≤ (3*(E.C:ℝ))^2 := by
  have c : 0 < (E.C:ℝ) := by exact_mod_cast E.C_pos
  let v : EuclideanSpace ℝ (Fin E.r) := EuclideanSpace.single ⟨0,E.r_pos⟩ (2*E.C)
  have nv : ‖v‖ = 2*E.C := by simp [v]
  obtain ⟨P,hp,h⟩ := E.dense v
  rw [dist_eq_norm] at h
  have d := abs_le.mp ((abs_norm_sub_norm_le (E.vec P) v).trans h)
  exact ⟨P,hp,pow_pos (by linarith) _,sq_le_sq' (by linarith) (by linarith)⟩
lemma zsmul_ne_of_height {P} (hp : 0 < E.height P) {n : ℤ} (hn : n ≠ 0) : n • P ≠ 0 := by
  intro e
  have h : 0 < E.height (n • P) := by rw [height_zsmul]; positivity
  simp [e] at h
lemma infinite_of_seeds : Set.Infinite (E.seed : Set Pt) := by
  obtain ⟨P,p,h,-⟩ := E.small_seed
  refine (Set.infinite_range_of_injective (f := fun n : ℤ => n • P) ?_).mono ?_
  · intro m n eq
    by_contra ne
    exact E.zsmul_ne_of_height h (sub_ne_zero.mpr ne) (by rwa [sub_smul,sub_eq_zero])
  · rintro _ ⟨n,rfl⟩
    exact E.seed.zsmul_mem p _
end OAI.NumberTheory.RankCircuits.EC.Base
end
end
-- OAI.NumberTheory.RankCircuits.Glaze.Congruence
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena.Pt
open NSA Growth HX
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.View g} (x : V.Pt) (y : W.Pt)
variable {f k : (OAI.NumberTheory.RankCircuits.HX.Hom V.carrier W.carrier)}
set_option synthInstance.maxSize 2048 in
theorem leak_zero_of_obs (h : ∀ a : V.carrier.El V.obs, f a = 0) :
    x.leak f y = 0 := by
  have t : LeAt V.obs f.range ⊥ := by
    intro b e
    obtain ⟨a,rfl⟩ := Hom.mem_range.mp e
    simp [h]
  rw [HX.Obj.Sub.leAt_iff_vanish,HX.Obj.Sub.leak_bot, ← Hom.rank,
    Obs.Vanish] at t
  change Much g.v f.rank.val V.unit.val at t
  obtain ⟨X,hx⟩ := x.lift_raw
  obtain ⟨Y,hy⟩ := y.lift_raw
  obtain ⟨b,_,m,Xb,Yb⟩ := hx.fits.both hy.fits
  have r := hx.leak f hy
  have l : V.unit ≤ (V.jointUnit W).unit := le_max_left ..
  have v := V.le
  let J := V.jointUnit W
  have j0 : 0 < J.unit.val := by simpa only [Scale.R.val_lt,Scale.R.val_zero] using
    (Scale.R.val_lt.mpr J.pos)
  have v0 : 0 < V.unit.val := by
    have z := Scale.R.val_lt.mpr V.pos
    rwa [Scale.R.val_zero] at z
  have w := Xb.leak_le_rank f Yb (m.neg.mono v) (m.mono v)
  have d : g.Mod (max (G.res b - G.res (-b)) 0 : G.R).val := by
    rw [Scale.R.val_max,Scale.R.val_sub,Scale.R.val_zero]
    exact ((B35.resMod v m).sub (B35.resMod v m.neg)).max g.mod_zero
  have u : Grow g.v (X.leak f Y).val f.rank.val := by
    have k := Grow.mul d (Grow.refl f.rank.val)
    rw [one_mul] at k
    refine Grow.trans (Grow.of_abs_le ?_) k
    have n := Scale.R.val_le.mpr (X.leak_nonneg f Y)
    rw [Scale.R.val_zero] at n
    rw [abs_of_nonneg n]
    exact (Scale.R.val_le.mpr w).trans (le_abs_self _)
  have q : J.Tiny (X.leak f Y) := by
    intro e
    have k := Grow.mul e (Grow.refl J.unit.val)
    rw [one_mul,Chart.rel,Scale.R.val_div,div_mul_cancel₀ _ j0.ne'] at k
    apply t
    refine Grow.trans (Grow.of_abs_le ?_) (k.trans u)
    rw [abs_of_pos v0,abs_of_pos j0]
    exact Scale.R.val_le.mpr l
  exact r.eq ((J.reads_zero_iff).mpr q) rfl
set_option synthInstance.maxSize 2048 in
private theorem leak_le_obs (h : ∀ a : V.carrier.El V.obs, f a = k a) :
    x.leak f y ≤ x.leak k y := by
  have e : x.leak (f-k) y = 0 := leak_zero_of_obs _ _ fun a => by simp [h]
  simpa [e] using x.leak_add (f-k) y k
set_option synthInstance.maxSize 2048 in
theorem leak_congr_obs (h : ∀ a : V.carrier.El V.obs, f a = k a) :
    x.leak f y = x.leak k y :=
  le_antisymm (leak_le_obs x y h) (leak_le_obs x y fun a => (h a).symm)
end OAI.NumberTheory.RankCircuits.Arena.Pt
end
end
-- OAI.NumberTheory.RankCircuits.Glissando.Refund
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glissando
open NSA Growth Square Curve Curve.Bundle HX HX.Obj
variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y : C.Obj} {X' Y' Y₀ : HPrime → H.Obj}
set_option synthInstance.maxSize 2048 in
theorem refund_lower [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y') (f : (OAI.NumberTheory.RankCircuits.HX.Hom X Y))
    (U : X.Sub) (V : Y.Sub) {p : HPrime} (hp : p ∈ t.primes) :
    (b.red p (f.image U ⊔ V)).leak (b.red p (f.image U) ⊔ b.red p V) ≤ a.refund b f U V p := by
  unfold refund
  refine Sub.leak_anti_right _ (sup_le_sup ?_ le_rfl)
  exact (a.spec_snd b hp).red_maps (by simp)
set_option synthInstance.maxSize 2048 in
theorem projection_bound {A B : H.Obj} (f : (OAI.NumberTheory.RankCircuits.HX.Hom A B)) (U R V : A.Sub) :
    (f.image U).dim - (f.image V).dim - (f.image R).leak (f.image V) ≤
      U.leak (R ⊔ V) := by
  refine le_trans ?_ (f.leak_image_le ..)
  rw [f.image_sup, Sub.leak_eq]
  nlinarith [Sub.dim_le_add_leak (f.image U) (f.image R ⊔ f.image V)]
variable [C.Compact] [W.Graded]
set_option synthInstance.maxSize 2048 in
theorem rebate_upper
    {a : W.Bundle X X'} {b : W.Bundle Y Y'} {b₀ : W.Bundle Y Y₀}
    {i : ∀ p, (OAI.NumberTheory.RankCircuits.HX.Hom (Y₀ p) (Y' p))} {f : (OAI.NumberTheory.RankCircuits.HX.Hom X Y)}
    {D : (fixed ℝ)} {U : X.Sub} {V : Y.Sub}
    (md : σ.Mod D) (cost : a.Budget σ b f D) (sh : b.Shrink b₀ i)
    (xa : ∀ L, OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (σ.v) ((a.d L : (fixed ℝ))) (D)) (xb : ∀ L, OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (σ.v) ((b₀.d L : (fixed ℝ))) (D))
    (ua : OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (σ.v) (-D) ((a.d U : (fixed ℝ)))) (vb : OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (σ.v) (-D) ((b₀.d V : (fixed ℝ)))) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res σ.v) (a.rebate b f U V) (5 * G.res D + (b.fee i (f.pass U V) - b.fee i V)) := by
  have mb := (sh.mod_degree V).mp ((B35.bounded md.neg md vb (xb V)).mono cost.1)
  have md' : t.r.Mod D := md.mono cost.1
  have ma := (B35.bounded md.neg md ua (xa U)).mono cost.1
  have mp : t.r.Mod (b.d (f.pass U V)) := by
    let L := (a.d U).val + (b.d V).val - D - D
    let P := (b.d (f.pass U V)).val
    have lo : Growth.AlmostLE σ.v L P := by
      apply B35.combine (cost.grade U V) (xa (f.stop U V))
      unfold L P
      apply le_of_eq
      ring
    have mL : t.r.Mod L := ((ma.add mb).sub md').sub md'
    have e : t.r.Mod (max (L-P) 0) := (Scale.Tiny.mod (G := σ) lo).mono cost.1
    exact B35.bounded (mL.sub e) (b.d_upper (f.pass U V))
      (B35.le (sub_le_comm.mp (le_max_left (L-P) 0))) (B35.le (le_max_left ..))
  have h := a.grade_rebate b f U V ma mb (cost.afford md')
  have u := cost.1.trans (t.gaps.2.1.le.trans t.gaps.2.2.le)
  have k := B35.plus (B35.plus (B35.weaken cost.1 h) cost.2)
    (B35.plus (B35.plus ua vb) (B35.plus (xa (f.stop U V)) (xb (f.pass U V))))
  have m := B35.plus k (B35.plus (B35.left cost.1 (sh.degree mb))
    (B35.right cost.1 (sh.degree mp)))
  have o : Growth.AlmostLE σ.v (a.rebate b f U V).val
      (5 * D + ((b.fee i (f.pass U V)).val - (b.fee i V).val)) := by
    apply B35.move m
    apply le_of_eq
    ring
  have e := B35.left u (Scale.res_approx (md.mono u))
  have e2 := B35.plus e e
  have e5 := B35.plus (B35.plus e2 e2) e
  intro j
  rw [RTrop.grow,Scale.R.val_one,Scale.R.val_max,Scale.R.val_zero,
    Scale.R.val_sub,Scale.R.val_add,Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_sub] at j
  have z : Growth.AlmostLE σ.v (a.rebate b f U V).val
      (5 * (G.res D).val + ((b.fee i (f.pass U V)).val - (b.fee i V).val)) := by
    apply B35.combine o e5
    apply le_of_eq
    ring
  exact z (Grow.change j (B35.resMod u (B35.selfMod σ)))
end OAI.NumberTheory.RankCircuits.Glissando
end
end
-- OAI.NumberTheory.RankCircuits.HGridMap
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open NSA NSA.Pin21
def HGridEnd (n : (fixed ℕ)) : Obj := (Prog.readType _ (fun ρ => (EC.Grid ρ.2) →+ (EC.Grid ρ.2)) (Prog.push Unit (fun ρ => ℕ) _ Prog.empty n))
def HGridAut (n : (fixed ℕ)) : Obj := (Prog.readType _ (fun ρ => AddAut (EC.Grid ρ.2)) (Prog.push Unit (fun ρ => ℕ) _ Prog.empty n))
variable {n : (fixed ℕ)}
def HGridEnd.eval (f : HGridEnd n) (x : HGrid n) : HGrid n := (by refine (im (ad (ad (ad start n) f) x) (HGrid n)).pick ?_; exact fun ρ => ρ.1.2 ρ.2)
def HGridAut.eval (f : HGridAut n) (x : HGrid n) : HGrid n := (by refine (im (ad (ad (ad start n) f) x) (HGrid n)).pick ?_; exact fun ρ => ρ.1.2 ρ.2)
instance : CoeFun (HGridEnd n) (fun _ => HGrid n → HGrid n) := ⟨HGridEnd.eval⟩
instance : CoeFun (HGridAut n) (fun _ => HGrid n → HGrid n) := ⟨HGridAut.eval⟩
instance : Zero (HGridEnd n) := ⟨(by refine (im (ad start n) (HGridEnd n)).pick ?_; exact fun ρ => 0)⟩
instance : Add (HGridEnd n) := ⟨fun f g => (by refine (im (ad (ad (ad start n) f) g) (HGridEnd n)).pick ?_; exact fun ρ => ρ.1.2 + ρ.2)⟩
instance : Neg (HGridEnd n) := ⟨fun f => (by refine (im (ad (ad start n) f) (HGridEnd n)).pick ?_; exact fun ρ => -ρ.2)⟩
instance : Sub (HGridEnd n) := ⟨fun f g => (by refine (im (ad (ad (ad start n) f) g) (HGridEnd n)).pick ?_; exact fun ρ => ρ.1.2 - ρ.2)⟩
instance : Add (HGridAut n) := ⟨fun f g => (by refine (im (ad (ad (ad start n) f) g) (HGridAut n)).pick ?_; exact fun ρ => ρ.1.2 + ρ.2)⟩
instance : Zero (HGridAut n) := ⟨(by refine (im (ad start n) (HGridAut n)).pick ?_; exact fun ρ => 0)⟩
instance : Neg (HGridAut n) := ⟨fun f => (by refine (im (ad (ad start n) f) (HGridAut n)).pick ?_; exact fun ρ => -ρ.2)⟩
def gridComp (f g : HGridEnd n) : HGridEnd n := (by refine (im (ad (ad (ad start n) f) g) (HGridEnd n)).pick ?_; exact fun ρ => AddMonoidHom.comp ρ.1.2 ρ.2)
def gridEnd (f : HGridAut n) : HGridEnd n := (by refine (im (ad (ad start n) f) (HGridEnd n)).pick ?_; exact fun ρ => AddEquiv.toAddMonoidHom ρ.2)
def zscale (k : (fixed ℤ)) : HGridEnd n :=
  (by refine (im (ad (ad start n) k) (HGridEnd n)).pick ?_; exact fun ρ => ρ.2 • (AddMonoidHom.id (EC.Grid ρ.1.2)))
@[simp] theorem zscale_zero : zscale (n:=n) 0 = 0 := by
  refine (ask (ad start n) _).use ?_
  rintro ⟨_,a⟩
  exact zero_smul ℤ (AddMonoidHom.id (Grid a))
theorem zscale_add (k l : (fixed ℤ)) : zscale (n:=n) (k+l) = zscale k + zscale l := by
  refine (ask (ad (ad (ad start n) k) l) _).use ?_
  rintro ⟨⟨⟨_,a⟩,u⟩,v⟩
  exact add_smul u v (AddMonoidHom.id (Grid a))
theorem gridComp_apply (f g : HGridEnd n) (x : HGrid n) : gridComp f g x = f (g x) := by
  refine (ask (ad (ad (ad (ad start n) f) g) x) _).use ?_
  rintro ⟨⟨⟨⟨_,a⟩,u⟩,v⟩,w⟩
  rfl
theorem gridEnd_apply (f : HGridAut n) (x : HGrid n) : gridEnd f x = f x := by
  refine (ask (ad (ad (ad start n) f) x) _).use ?_
  rintro ⟨⟨⟨_,a⟩,u⟩,w⟩
  rfl
theorem HGridAut.add_apply (f g : HGridAut n) (x : HGrid n) :
    (f+g) x = f (g x) := by
  refine (ask (ad (ad (ad (ad start n) f) g) x) _).use ?_
  rintro ⟨⟨⟨⟨_,a⟩,u⟩,v⟩,w⟩
  rfl
theorem HGridEnd.add_apply (f g : HGridEnd n) (x : HGrid n) :
    (f+g) x = f x + g x := by
  refine (ask (ad (ad (ad (ad start n) f) g) x) _).use ?_
  rintro ⟨⟨⟨⟨_,a⟩,u⟩,v⟩,w⟩
  rfl
end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.Lens.SlotShare
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth (AlmostEq AlmostLE)
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Slot
set_option synthInstance.maxSize 2048 in
def ShareBracket (s : Slot) (g : Scale)
    (minus plus q w : (fixed ℝ)) : Prop :=
  0 ≤ q ∧
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g.v ((1-q)*minus) (s.b*w)) ∧
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE g.v (s.a*w) ((1+q)*plus))
set_option synthInstance.maxSize 2048 in
structure TightShare (s : Slot) (g : Scale) (minus plus : (fixed ℝ)) : Prop where
  ell : g.Mod s.ell⁻¹
  mu : g.Mod s.mu⁻¹
  close : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq g.v minus plus)
  size : (Grow 2 plus s.mu)
variable {s : Slot} {g : Scale} {m p q w : (fixed ℝ)}
private lemma shareBound {x y : fixed ℝ} (h : 0 ≤ x) (le : x ≤ y) : Grow 2 x y :=
  Grow.of_abs_le ((abs_of_nonneg h).le.trans (le.trans (le_abs_self _)))
private lemma shareSub {x y z : fixed ℝ} (h : Grow 2 x z) (k : Grow 2 y z) :
    Grow 2 (x-y) z := by
  rw [sub_eq_add_neg]
  exact h.add ((Grow.of_abs_le (abs_neg y).le).trans k)
private lemma shareRatio {x y : fixed ℝ} (s : Slot) (h : Grow 2 (s.a*x) (s.mu*y)) :
    Grow 2 x (s.nu*y) := by
  have p := (div_le_iff₀ s.b_pos).mp s.nu_bounds.1
  have e : s.a⁻¹*s.mu ≤ s.nu+s.nu := by
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ s.a_pos).mpr
    exact p.trans ((mul_le_mul_of_nonneg_left s.b_le s.nu_pos.le).trans_eq (by ring))
  have k := (shareBound (mul_nonneg (inv_nonneg.mpr s.a_pos.le) s.mu_pos.le) e).trans
    ((Grow.refl s.nu).add (Grow.refl s.nu))
  have z := (Grow.refl s.a⁻¹).mul h
  rw [inv_mul_cancel_left₀ s.a_pos.ne',← mul_assoc] at z
  exact z.trans (k.mul (Grow.refl y))
private lemma TightShare.small (t : s.TightShare g m p) {x y : fixed ℝ}
    (h : g.Tiny x) (l : s.ell ≤ y) : Grow 2 x (s.mu*y) := by
  have d := Much.abs_lt (Scale.Tiny.mul_mod h (t.mu.mul t.ell))
  rw [abs_one,← mul_inv,← div_eq_mul_inv,abs_div,
    abs_of_pos (mul_pos s.mu_pos s.ell_pos)] at d
  have e := (div_lt_iff₀ (mul_pos s.mu_pos s.ell_pos)).mp d
  rw [one_mul] at e
  exact Grow.of_abs_le (e.le.trans ((mul_le_mul_of_nonneg_left l s.mu_pos.le).trans
    (le_abs_self _)))
private lemma TightShare.leftSize (t : s.TightShare g m p) : Grow 2 m s.mu := by
  have e := (t.small t.close s.ell_lt.le).add (t.size.trans (by rw [mul_one]; exact Grow.refl _))
  rwa [sub_add_cancel,mul_one] at e
set_option synthInstance.maxSize 2048 in
theorem TightShare.cost (t : s.TightShare g m p) (b : s.ShareBracket g m p q w) :
    (Grow 2 w (s.nu * (1+q))) := by
  have pos := b.1
  have le : s.ell ≤ 1+q := s.ell_lt.le.trans (le_add_of_nonneg_right pos)
  apply shareRatio s
  rcases le_total 0 w with hw|hw
  · have h := (t.size.mul (Grow.refl (1+q))).add (t.small b.2.2 le)
    apply Grow.trans _ h
    apply shareBound (mul_nonneg s.a_pos.le hw)
    linarith only [le_max_left (s.a*w-(1+q)*p) 0]
  · have e : Grow (2 : fixed ℝ) (1-q) (1+q) :=
      Grow.of_abs_le ((abs_le.mpr ⟨by linarith,by linarith⟩ : |1-q| ≤ 1+q).trans (le_abs_self _))
    have h := shareSub (t.leftSize.mul e) (t.small b.2.1 le)
    refine Grow.trans (Grow.of_abs_le ?_) h
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos s.a_pos.le hw)]
    apply le_trans _ (neg_le_abs _)
    linarith only [le_max_left ((1-q)*m-s.b*w) 0,
      mul_le_mul_of_nonpos_right s.lt.le hw]

set_option synthInstance.maxSize 2048 in
theorem TightShare.at_left (t : s.TightShare g m p) (b : s.ShareBracket g m p q w) :
    (Grow 2 (s.a*w - p) (s.mu * (s.ell+q))) := by
  have pos := b.1
  have l : s.ell ≤ s.ell + q := le_add_of_nonneg_right pos
  have y : Grow 2 q (s.ell+q) := shareBound pos (le_add_of_nonneg_left s.ell_pos.le)
  have d : Grow 2 ((s.b-s.a)*w) (s.mu*(s.ell+q)) := by
    have bν : s.b*s.nu ≤ 2*s.mu := by
      have h := (le_div_iff₀ s.a_pos).mp s.nu_bounds.2
      linarith only [h,mul_le_mul_of_nonneg_right s.b_le s.nu_pos.le]
    have h : Grow 2 (s.b*s.nu) s.mu := by
      rw [two_mul] at bν
      exact (shareBound (mul_nonneg s.b_pos.le s.nu_pos.le) bν).trans
        ((Grow.refl s.mu).add (Grow.refl s.mu))
    have k : Grow 2 (s.ell*(1+q)) (s.ell+q) := by
      refine shareBound (mul_nonneg s.ell_pos.le (by linarith)) ?_
      linarith only [mul_le_mul_of_nonneg_right s.ell_lt.le pos]
    have e := (shareBound (sub_nonneg.mpr s.lt.le) s.rel_width.2).mul (t.cost b)
    rw [show s.b*s.ell*(s.nu*(1+q)) = s.b*s.nu*(s.ell*(1+q)) by ring] at e
    exact e.trans (h.mul k)
  rcases le_total 0 (s.a*w-p) with hp|hp
  · refine Grow.trans (shareBound hp ?_) ((t.size.mul y).add (t.small b.2.2 l))
    linarith only [le_max_left (s.a*w-(1+q)*p) 0]
  · have lo := shareSub (shareSub (shareSub (t.small t.close l) (t.leftSize.mul y)) d)
      (t.small b.2.1 l)
    refine Grow.trans (Grow.of_abs_le ?_) lo
    rw [abs_of_nonpos hp]
    apply le_trans _ (neg_le_abs _)
    linarith only [le_max_left ((1-q)*m-s.b*w) 0]


set_option synthInstance.maxSize 2048 in
theorem TightShare.compare (t : s.TightShare g m p) (b : s.ShareBracket g m p q w)
    {w' : (fixed ℝ)} (b' : s.ShareBracket g m p 0 w') :
    (Grow 2 (w - w') (s.nu * (s.ell+q))) := by
  apply shareRatio s
  have j := t.at_left b'
  rw [add_zero] at j
  have y := shareBound s.ell_pos.le (le_add_of_nonneg_right b.1)
  have h := shareSub (t.at_left b) (j.trans ((Grow.refl s.mu).mul y))
  rwa [sub_sub_sub_cancel_right,← mul_sub] at h
set_option synthInstance.maxSize 2048 in
theorem ShareBracket.from_rank {r : (fixed ℝ)} (nr : 0 ≤ r) (l : m ≤ r) (u : r ≤ p) :
    s.ShareBracket g m p 0 (s.nu * (r / s.mu)) := by
  have ratios : s.a*s.nu ≤ s.mu ∧ s.mu ≤ s.b*s.nu := by
    rw [← nuOn_full,← muOn_full]
    exact s.full.ratio
  have : m ≤ s.b * (s.nu * (r/s.mu)) ∧ s.a * (s.nu * (r/s.mu)) ≤ p := by
    have q := div_nonneg nr s.mu_pos.le
    have e : s.mu*(r/s.mu) = r := mul_div_cancel₀ r s.mu_pos.ne'
    rw [← mul_assoc,← mul_assoc]
    exact ⟨l.trans (e.ge.trans (mul_le_mul_of_nonneg_right ratios.2 q)),
      (mul_le_mul_of_nonneg_right ratios.1 q).trans (e.le.trans u)⟩
  rw [ShareBracket,sub_zero,add_zero,one_mul,one_mul]
  exact ⟨le_rfl,B35.le this.1,B35.le this.2⟩
set_option synthInstance.maxSize 2048 in
theorem TightShare.estimate (t : s.TightShare g m p) {K z D : (fixed ℝ)}
    (b : s.ShareBracket g m p q (z/K))
    (hk : 0 < K) (defD : D = K*s.nu) {r : (fixed ℝ)}
    (hr : s.ShareBracket g m p 0 (s.nu * r)) :
    (Grow 2 (z - D*r) (D * (s.ell+q))) := by
  rw [defD,show z - K*s.nu*r = K*(z/K - s.nu*r) by rw [mul_sub,mul_div_cancel₀ _ hk.ne',mul_assoc]]
  rw [mul_assoc K s.nu]
  exact (Grow.refl K).mul (t.compare b hr)
end Slot
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Lens.StableSlot
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z : Station} {g : Scale} {s t : Slot}
variable {U : (z.X s).Sub} {V : (z.X t).Sub}
namespace ScalarStable
set_option synthInstance.maxSize 2048 in
theorem of_whole (hs : z.Live s) (gd : g ≤ z.d)
    (stable : ∀ c : z.k.K, NF.Whole c → g.Mod (NF.home c / z.n) →
      HX.LeAt (Scale.eye g _) ((z.ver s (z.scalar c)).image U) U) :
    z.ScalarStable s g U :=
  ScalarStableFor.of_whole (z.action hs).toVertAction gd stable
set_option synthInstance.maxSize 2048 in
theorem br_image (h : z.ScalarStable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) {A} (a : z.CheapB A) :
    z.ScalarStable s g ((z.br s A).image U) :=
  h.image fun _ hc => (z.br_scalar_comm hs (hc.mono gd) a).symm
set_option synthInstance.maxSize 2048 in
theorem br_preimage (h : z.ScalarStable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) {A} (a : z.CheapB A) :
    z.ScalarStable s g ((z.br s A).preimage U) :=
  h.preimage fun _ hc => (z.br_scalar_comm hs (hc.mono gd) a).symm
set_option synthInstance.maxSize 2048 in
theorem res_image (h : z.ScalarStable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) (ht : t ≤ s) :
    z.ScalarStable t g ((z.res s t).image U) :=
  h.image fun _ hc => (z.res_ver hs ht (hc.mono gd)).symm
set_option synthInstance.maxSize 2048 in
theorem res_preimage (h : z.ScalarStable t g V)
    (hs : z.Live s) (gd : g ≤ z.d) (ht : t ≤ s) :
    z.ScalarStable s g ((z.res s t).preimage V) :=
  h.preimage fun _ hc => (z.res_ver hs ht (hc.mono gd)).symm
end ScalarStable
namespace Stable
set_option synthInstance.maxSize 2048 in
theorem br_image (h : z.Stable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) {A} (a : z.CheapB A) :
    z.Stable s g ((z.br s A).image U) :=
  h.image (z.rad_br hs a) fun _ hc => (z.br_scalar_comm hs (hc.mono gd) a).symm
set_option synthInstance.maxSize 2048 in
theorem br_preimage (h : z.Stable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) {A} (a : z.CheapB A) :
    z.Stable s g ((z.br s A).preimage U) :=
  h.preimage (z.rad_br hs a) fun _ hc => (z.br_scalar_comm hs (hc.mono gd) a).symm
set_option synthInstance.maxSize 2048 in
theorem res_image (h : z.Stable s g U)
    (hs : z.Live s) (gd : g ≤ z.d) (ht : t ≤ s) :
    z.Stable t g ((z.res s t).image U) :=
  h.image (fun x => (z.res_rad hs ht x).symm) fun _ hc => (z.res_ver hs ht (hc.mono gd)).symm
set_option synthInstance.maxSize 2048 in
theorem res_preimage (h : z.Stable t g V)
    (hs : z.Live s) (gd : g ≤ z.d) (ht : t ≤ s) :
    z.Stable s g ((z.res s t).preimage V) :=
  h.preimage (fun x => (z.res_rad hs ht x).symm) fun _ hc => (z.res_ver hs ht (hc.mono gd)).symm
end Stable
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Lens.VLHot
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
set_option synthInstance.maxSize 2048 in
private theorem error_bound (s : Slot) (p : HPrime) (m : Mode) :
    0 ≤ s.t * p.log * m.flag ∧ s.t * p.log * m.flag ≤ s.t * p.log := by
  have e : 0 ≤ s.t * p.log := mul_nonneg s.t_pos.le p.log_pos.le
  unfold Mode.flag; split <;> simp [e]
variable (z : Station) {s : Slot} {p : HPrime} {m : Mode}
set_option synthInstance.maxSize 2048 in
theorem vlShape (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m) :
    VLShape z s p (s.t * p.log * m.flag) (z.radY s p m) (z.powY s p m) where
  live := hs
  has := hp
  error := error_bound ..
  legal := ((z.legal_powY.app (legal_all s)).app (legal_all p)).app (legal_all m)
  add := z.powY_add hs hp hm
  zero := z.powY_zero hs hp hm
  window {i} mi := by
    have mf : z.G.Mod (z.fare p i) := mi.mono z.dg35
    have me : z.G.Mod (s.t * p.log * m.flag) := by
      exact (B35.down (hs.mod.2.2.mul ((z.log_mod p hp).mono z.gaps_d.1.le))
        (error_bound s p m).1 (error_bound s p m).2).mono z.dg35
    rw [← Scale.res_sub mf me, ← Scale.res_add mf me]
    have rad := z.radY_on hs hp hm
    constructor
    · intro x
      rw [Hom.image_le_iff]; intro a ha
      obtain ⟨b,rfl⟩ := Hom.mem_range.mp ha
      rw [← Hom.comp_apply,z.radY_powY hs hp hm,Hom.comp_apply]
      exact Hom.apply_mem_range ..
    · intro x l r
      have x0 := (s.a_pos.trans_le l).ne'
      have mx : z.G.Mod x⁻¹ := (B35.down hs.mod.2.1 (inv_nonneg.mpr (s.a_pos.le.trans l))
        (inv_anti₀ s.a_pos l)).mono z.dg35
      rw [← rad.slice_left, ← Scale.res_mul (mf.sub me) mx]
      apply z.slice_powY_le hs hp hm ⟨le_rfl,l,r⟩ ((mf.sub me).mul mx)
      rw [mul_assoc _ x⁻¹,inv_mul_cancel₀ x0,mul_one]
      exact B35.le le_rfl
    · intro x l r
      have x0 := (s.a_pos.trans_le l).ne'
      have mx : z.G.Mod x⁻¹ := (B35.down hs.mod.2.1 (inv_nonneg.mpr (s.a_pos.le.trans l))
        (inv_anti₀ s.a_pos l)).mono z.dg35
      rw [← rad.right, ← RadialView.slice, ← Scale.res_mul (mf.add me) mx]
      apply z.slice_le_powY hs hp hm ⟨l,r,le_rfl⟩ ((mf.add me).mul mx)
      rw [mul_assoc _ x⁻¹,inv_mul_cancel₀ x0,mul_one]
      exact B35.le le_rfl
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Lens.VLProduct
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {s : Slot}
set_option synthInstance.maxSize 2048 in
theorem VLWindow.prod {G : Scale} {κH : HX.Sig G} {H : HX G κH} [H.Rolls] {Y Z : H.Obj}
    {E : RadialView Y} {F : RadialView Z} {Q : Y.Sub} {Q' : Z.Sub} {lo hi : G.R}
    (h : VLWindow s E Q lo hi) (k : VLWindow s F Q' lo hi) :
    VLWindow s (E.prod F) (Q.prod Q') lo hi where
  stable x := by
    rw [RadialView.prod, Product.image_prod]
    exact Product.mono (h.stable x) (k.stable x)
  lower ax xb := by
    rw [RadialView.prod, Product.image_prod, Obj.rollIm_prod]
    exact Product.mono (h.lower ax xb) (k.lower ax xb)
  upper ax xb := by
    rw [RadialView.prod, Product.id_sub_prod, Obj.rollIm_prod, Product.image_prod]
    exact Product.mono (h.upper ax xb) (k.upper ax xb)
variable {z : Station} {p : HPrime} {θ : (fixed ℝ)} {Y Z : z.H.Obj}
set_option synthInstance.maxSize 2048 in
theorem VLShape.prod
    {E : RadialView Y} {F : RadialView Z}
    {f : (fixed ℕ) → (OAI.NumberTheory.RankCircuits.HX.Hom Y Y)} {g : (fixed ℕ) → (OAI.NumberTheory.RankCircuits.HX.Hom Z Z)}
    (h : VLShape z s p θ E f) (k : VLShape z s p θ F g) :
    VLShape z s p θ (E.prod F) (fun i => (f i).prod (g i)) where
  live := h.live
  has := h.has
  error := h.error
  legal := legal_fun fun _ _ u =>
    (((((Hom.legal_prod.map (legal_all Y).plot).app (legal_all Y).plot).app
      (legal_all Z).plot).app (legal_all Z).plot).app (h.legal.map u)).app (k.legal.map u)
  add i j := by rw [Product.comp_prod, h.add, k.add]
  zero := by rw [h.zero,k.zero]; apply Hom.ext; intro a; simp
  window m := by
    rw [Product.range_prod]
    exact (h.window m).prod (k.window m)
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.MW.Past
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth IPred NSA.Pin21
variable {I : Obj.{0}} {G : Scale}
set_option synthInstance.maxSize 2048 in
def past (i : I) : IPred I :=
  (Prog.read _ (fun ρ => ρ.1.2 → Prop) (fun ρ => fun j => WellOrderingRel j ρ.2) (Prog.push _ (fun ρ => ρ.2) _ (Prog.push Unit (fun ρ => Type) _ Prog.empty I) i) (IPred I) (doneClose _ _ (fun j2 => dischargeFixed _ _ _ I _ (rep_std _ Type) (fun y3 h4 => discharge _ _ _ i _ h4 (fun r5 y6 h7 => doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r5)) h7) (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h4 r5)) (rep_std _ Prop)))))))))
set_option synthInstance.maxSize 2048 in
@[simp] theorem not_past (i : I) : i ∉ past i := by
  refine (ask (ad (ad start I) i) _).use ?_
  rintro ⟨⟨_,A⟩,a⟩
  classical
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  change ¬ a < a
  exact lt_irrefl a
set_option synthInstance.maxSize 2048 in
theorem past_total {i j : I} (h : i ≠ j) : i ∈ past j ↔ j ∉ past i := by
  revert h
  refine (ask (ad (ad (ad start I) i) j) _).use ?_
  rintro ⟨⟨⟨_,I⟩,i⟩,j⟩ h
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  change i < j ↔ ¬ j < i
  rw [not_lt,lt_iff_le_and_ne]
  simp [h]
set_option synthInstance.maxSize 2048 in
theorem telescope [G.Small I] (f : IPred I → G.R) (hf : Legal f := by solve_by_elim [legal_auto]) :
    Scale.sum (fun i => f (plus i (past i)) - f (past i)) = f fullP - f emptyP := by
  have lp : Legal (@past I) := by
    let p : Arr I (IPred I) := (im (ad start I) _).pick (fun _ i j => WellOrderingRel j i)
    have e : past = ieval p := by
      funext i
      unfold p
      refine (ask (ad (ad start I) i) _).use ?_
      rintro ⟨⟨_,A⟩,a⟩
      rfl
    rw [e]
    exact legal_ieval_const p
  refine sum_chain past not_past ?_ ?_ f lp hf
  · intro i j k
    refine (ask (ad (ad (ad (ad start I) i) j) k) _).use ?_
    rintro ⟨⟨⟨⟨_,A⟩,a⟩,b⟩,c⟩
    classical
    let : LinearOrder A := linearOrderOfSTO WellOrderingRel
    change a < b → b < c → a < c
    exact lt_trans
  · intro i j h g; by_contra ne; exact h ((past_total ne).mpr g)
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Shade
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth (AlmostEq AlmostLE)
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth
variable {G g : Scale}
def Shade (x : G.R) (a : g.R) : Prop :=
  g ≤ G ∧ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq g.v x.val a.val)
namespace Shade
open OAI.NumberTheory.EllipticRank.Desk
variable {x y : G.R} {a b : g.R}
private lemma asCarry (p : Shade x a) : Carry x a := p.2
private lemma changeBase {s t : fixed ℝ} (m : G.Mod s) (h : G.Tiny (t-s)) :
    Grow s t 1 := by
  have e : Growth.AlmostEq s t s := fun k => h (Grow.change k m)
  exact e.bounded (Grow.base_of_le le_rfl)
theorem read (le : g ≤ G) (m : g.Mod x.val) : Shade x (g.res x.val) := ⟨le,Scale.res_approx m⟩
theorem res (le : g ≤ G) {v : (fixed ℝ)} (m : g.Mod v) : Shade (G.res v) (g.res v) := ⟨le,Carry.res le m⟩
theorem zero (le : g ≤ G) : Shade (0:G.R) (0:g.R) := ⟨le,Carry.zero⟩
theorem one (le : g ≤ G) : Shade (1:G.R) (1:g.R) := ⟨le,Carry.one⟩
theorem two (le : g ≤ G) : Shade (2:G.R) (2:g.R) := ⟨le,Carry.ofNat 2⟩
theorem le (p : Shade x a) (q : Shade y b) :
    a ≤ b ↔ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) x y) := by
  have m : G.Mod g.v := Scale.le_def.mp p.1
  have r := Scale.res_approx m
  have f : Grow g.v (G.res g.v).val 1 := changeBase m (Growth.AlmostEq.symm r)
  have b' : Grow (G.res g.v).val g.v 1 := changeBase (G.res g.v).mod r
  rw [Scale.R.le_iff, ← Growth.AlmostEq.congr_le p.2 q.2]
  change (¬ Grow g.v 1 (max (x.val-y.val) 0)) ↔ ¬ Grow (G.res g.v) 1 (max (x-y) 0)
  rw [RTrop.grow,Scale.R.val_one,Scale.R.val_max,Scale.R.val_sub,Scale.R.val_zero]
  exact not_congr ⟨fun h => Grow.change h b',fun h => Grow.change h f⟩
theorem add (p : Shade x a) (q : Shade y b) : Shade (x+y) (a+b) := ⟨p.1,p.asCarry.add q.asCarry⟩
theorem sub (p : Shade x a) (q : Shade y b) : Shade (x-y) (a-b) := ⟨p.1,p.asCarry.sub q.asCarry⟩
theorem half (p : Shade x a) : Shade (x/2) (a/2) := ⟨p.1,p.asCarry.div (two p.1).asCarry (by norm_num)⟩
theorem max (p : Shade x a) (q : Shade y b) :
    Shade (max x y) (max a b) := by
  refine ⟨p.1,?_⟩
  rw [Scale.R.val_max,Scale.R.val_max]
  exact Growth.AlmostEq.max p.2 q.2
theorem mul (p : Shade x a) (q : Shade y b) : Shade (x*y) (a*b) := by
  exact ⟨p.1,p.asCarry.mul q.asCarry⟩

theorem square (p : Shade x a) : Shade (x^2) (a^2) := by rw [sq,sq]; exact p.mul p
end Shade
end OAI.NumberTheory.RankCircuits.MW
end
-- OAI.NumberTheory.RankCircuits.MW.VerPrice
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees
variable {z : Station} (k : SQ.Setup z)
set_option synthInstance.maxSize 2048 in
theorem ver_price {s : Slot} {x M} (hs : s.Mod z.u) (hx : z.u.Mod x)
    (ready : k.Ready M) {A} (hp : z.u.Mod (z.price A)) :
    (k.slot s x M).Budget z.u (k.slot s x M) (z.ver s A) (z.price A * s.nu) := by
  have live : z.Live s := z.live hs
  obtain ⟨b,n,w,u,b₁,b₂⟩ := z.clear A
  have ok := z.ok_scalar w
  rw [← z.ht_scalar_eq] at b₁
  have t := (B35.nLarge z.bounds.1 z.bounds.2 (trop_hnatCast _)).mono (z.ug35.trans z.sharp_ge)
  have c : z.Cheap (z.scalar b) := by
    rw [one_div] at b₁
    exact B35.down ((hp.add t.mod).mono z.gaps_d.1.le) (z.price_nonneg _) ((z.price_le ok).trans b₁)
  have a : z.Cheap A := hp.mono z.gaps_d.1.le
  let i : (z.X s).Aut := ⟨_,z.ver_scalar_bijective live c n⟩
  have y : z.u.Mod (x + z.price A) := hx.add hp
  have bound {P} (h : z.OK P) (p : z.ht P ≤ z.price A + 1/z.n) :=
    k.slot_ver hs hx y ready ready h (B35.bound t (by rw [one_div] at p; linarith only [p])) (fun _ _ => h.flies ..)
  have inv := (bound ok b₁).inverse i.symm
    (show i.hom.comp i.symm.hom = _ by apply Hom.ext; intro y; simp)
    (show i.symm.hom.comp i.hom = _ by apply Hom.ext; intro y; simp)
  rw [show z.ver s A = i.symm.hom.comp (z.ver s (b • A)) by
    rw [z.ver_smul live c a]
    change _ = i.symm.hom.comp (i.hom.comp _); apply Hom.ext; intro y; simp]
  refine (inv.comp (bound u b₂)).relax ?_
  have v := (k.slot_price_width hs y hx ready).change ⊤
  rw [add_sub_cancel_left,max_eq_right (z.price_nonneg A)] at v
  rw [Bundle.d_top, Bundle.d_top] at v
  apply B35.move v
  apply le_of_eq
  ring
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.Place.PadicAbsoluteValue
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
def cpAbsoluteValue (p : Nat.Primes) : AbsoluteValue (Cp p) ℝ :=
  NormedField.toAbsoluteValue _
theorem cpAbsoluteValue_nat_le_one (p : Nat.Primes) (n : ℕ) :
    cpAbsoluteValue p (n : Cp p) ≤ 1 := by
  have norm_eq {F : Type} [NormedField F] (x : F) :
      NormedField.toAbsoluteValue F x = ‖x‖ := rfl
  rw [cpAbsoluteValue, norm_eq, cp_norm_nat]
  simpa using Padic.norm_int_le_one (p := p.val) n
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Por.Scaling
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA
open Arena HX HX.Obj
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} (A B : X.Flag)
  {ε k : (fixed ℝ)} {d : ℝ}
set_option synthInstance.maxSize 2048 in
private lemma res {x : (fixed ℝ)} (m : G.Mod x) : HasSt (G.res x) d ↔ HasSt x d := by
  have e : AlmostEq 2 x (G.res x).val := fun q => Scale.res_approx m q.weaken
  exact ⟨fun h => HasSt.of_approx (HasSt.val.mpr h) e,
    fun h => HasSt.val.mp (h.of_approx e.symm)⟩
set_option synthInstance.maxSize 2048 in
private lemma mul_val (x : G.R) (m : G.Mod k) :
    HasSt (G.res k * x) d ↔ HasSt (x.val * k) d := by
  rw [← res (G := G) (x.mod.mul m),Scale.res_mul x.mod m,Scale.res_val,mul_comm]
variable (p : 0 < ε) (m : G.Mod ε⁻¹)
include p
set_option synthInstance.maxSize 2048 in
lemma sq_scale :
    HasSt ((A.scale ε⁻¹ m).nd (B.scale ε⁻¹ m) ^ 2) d ↔
      HasSt ((A.nd B ^ 2).val/ε^2) d := by
  rw [Flag.nd,Flag.unitPt_scale,Flag.unitPt_scale,Pt.d_smul,
      max_eq_left (by rw [← G.res_zero]; exact (Scale.res_le_iff G.mod_zero m).mpr (AlmostLE.of_le (inv_nonneg.mpr p.le))),mul_pow,← Scale.res_pow m,div_eq_mul_inv,← inv_pow]
  exact mul_val _ (m.pow 2)
set_option synthInstance.maxSize 2048 in
lemma tail_scale (k' : G.Mod (k*ε)) :
    HasSt ((A.scale ε⁻¹ m).ntail (B.scale ε⁻¹ m) (G.res k)) d ↔
      HasSt ((A.ntail B (G.res (k*ε))).val/ε) d := by
  have e : G.res k = G.res ε⁻¹ * G.res (k*ε) := by
    rw [← Scale.res_mul m k',mul_comm k,inv_mul_cancel_left₀ p.ne']
  rw [Flag.ntail,Flag.unitPt_scale,Flag.unitPt_scale,e,Pt.tail_smul _ _ _ (by rw [← G.res_zero]; exact (Scale.res_le_iff G.mod_zero m).mpr (AlmostLE.of_le (inv_nonneg.mpr p.le))),
      div_eq_mul_inv]
  exact mul_val _ m
end OAI.NumberTheory.RankCircuits.Por
end
end
-- OAI.NumberTheory.RankCircuits.Ports
section
namespace OAI.NumberTheory.RankCircuits
open Finset
open scoped BigOperators
structure PortGraph (n D : ℕ) where
  perm : Fin D → Equiv.Perm (Fin n)
  symmetric (i j : Fin n) :
    #{k | perm k i = j} = #{k | perm k j = i}
  loopless (k : Fin D) (i : Fin n) : perm k i ≠ i
  connected (i j : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ k, perm k x = y) i j
abbrev TableClass := ∀ (S : Type) [Fintype S], (S → S → ℝ) → Prop
def PortGraph.Expands {n D : ℕ} (G : PortGraph n D) (admiss : TableClass) (C : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] (d : S → S → ℝ), admiss S d → ∀ f : Fin n → S,
    (𝔼 i, 𝔼 j, d (f i) (f j) ^ 2) ≤ C * 𝔼 i, 𝔼 k, d (f i) (f (G.perm k i)) ^ 2
def Ports (admiss : TableClass) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, 0 < D ∧ ∀ K : ℕ, ∃ k ≥ K,
    ∃ G : PortGraph (2 ^ k) D, G.Expands admiss C
def NoPorts (admiss : TableClass) : Prop := ¬ Ports admiss
end OAI.NumberTheory.RankCircuits
end
-- OAI.NumberTheory.RankCircuits.Ramp.Inset
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA
variable {E : EC.Env}
namespace Rack
variable {r : Rack} (u : EC.Job E) (a : r.Row) (c : r.Col) (z : EC.Grid u.d)
set_option synthInstance.maxSize 2048 in
theorem letter_single (p : r.Packet u) :
    (advance (Pi.single (a,c) z) p).2.2.1 a =
      p.2.2.1 a + signal p.1 p.2.1 c • r.chop u a.1 z := by
  have e (b : r.Col) :
      (Pi.single (a,c) z : r.Registry u) (a,b) = if b = c then z else 0 := by
    simp [Pi.single_apply]
  change _ + r.chop u a.1 (∑ b : r.Col,
    signal p.1 p.2.1 b • (Pi.single (a,c) z : r.Registry u) (a,b)) = _
  simp only [e,smul_ite,smul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),map_zsmul]
set_option synthInstance.maxSize 2048 in
theorem letter_single_other (p : r.Packet u) (b : r.Row) (h : b ≠ a) :
    (advance (Pi.single (a,c) z) p).2.2.1 b = p.2.2.1 b := by
  change _ + r.chop u b.1 (∑ d : r.Col,
    signal p.1 p.2.1 d • (Pi.single (a,c) z : r.Registry u) (b,d)) = _
  simp [h]
end Rack
open NSA.Pin21
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1000000 in
def inset (r : Row) (c : Col) (z : GridM E) : Registry E :=
  by
    refine (im (ad (ad (ad (crJ E) r) c) z) _).pick ?_
    exact fun ρ => Pi.single (ρ.1.1.2,ρ.1.2) ρ.2
end OAI.NumberTheory.RankCircuits.Igneous
end
end
-- OAI.NumberTheory.RankCircuits.Rectangle.Handling
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open Real NumberField Module
namespace Kit
variable {K : Type} [Field K] [NumberField K] (k : Kit K)
def surcharge : ℝ := log (finrank ℚ K) + k.cost + 1
theorem surcharge_nonneg : 0 ≤ k.surcharge := by
  have p : 1 ≤ (finrank ℚ K : ℝ) := by exact_mod_cast finrank_pos
  unfold surcharge; linarith [log_nonneg p,k.nonneg]
theorem size_fwd {x : 𝓞 K} {w : ℝ} (h : ∀ i, |(k.b.repr x i : ℝ)| ≤ exp w) (i : Arch K) :
    ‖i x‖ ≤ exp (k.surcharge + w) := by
  apply (k.arch_size h i).trans
  unfold surcharge
  rw [exp_add,exp_add,exp_add,exp_log (by exact_mod_cast finrank_pos)]
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by norm_num))
theorem size_bwd {x : 𝓞 K} {w : ℝ} (h : ∀ i : Arch K, ‖i x‖ ≤ exp w) (i : Arch K) :
    |(k.b.repr x i : ℝ)| ≤ exp (k.surcharge + w) := by
  apply (k.repr_size h i).trans
  unfold surcharge
  rw [exp_add,exp_add,exp_add,exp_log (by exact_mod_cast finrank_pos)]
  simp only [←mul_assoc]
  gcongr
  linarith [add_one_le_exp 1]
set_option maxHeartbeats 900000 in
theorem size_act {L D : Type} [Fintype L] [Finite D] {A : Matrix D L K} (h : Integral A)
    {x : L → 𝓞 K} {w : ℝ} (hw : ∀ i, |(k.coord L x i : ℝ)| ≤ exp w) (i : D × Arch K) :
    |(k.coord D (Track.act A x) i : ℝ)| ≤ exp (w + rowHt A + 2*k.surcharge) := by
  rw [show w + rowHt A + 2*k.surcharge =
    k.surcharge + (rowHt A + (k.surcharge + w)) by ring]
  obtain ⟨i,r⟩ := i
  change |(k.b.repr (Track.act A x i) r : ℝ)| ≤ _
  refine k.size_bwd (x := Track.act A x i) (w := rowHt A + (k.surcharge + w)) ?_ r
  intro s
  have e := congrFun (Track.coe_act h x) i
  change ((Track.act A x i : 𝓞 K) : K) = ∑ j, A i j * x j at e
  rw [exp_add, e, map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_rowHt A s i) (exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [map_mul,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact k.size_fwd (x := x j) (w := w) (fun b => hw (j,b)) s
end Kit
namespace Params
variable (z : Params)
def overhead : (fixed ℝ) := (Prog.read _ (fun ρ => ℝ) (fun ρ => Square.Kit.surcharge ρ.2) (Prog.push _ (fun ρ => Square.Kit (Square.StationField.K ρ.2)) _ (Prog.push Unit (fun ρ => Square.StationField) _ Prog.empty ((Square.Params.toAmbient z).1)) ((Square.Params.toAmbient z).2)) (fixed ℝ) (doneClose _ _ (fun j1 => dischargeFixed _ _ _ ((Square.Params.toAmbient z).1) _ (rep_std _ Square.StationField) (fun y2 h3 => discharge _ _ _ ((Square.Params.toAmbient z).2) _ (rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h3)) (fun r4 y5 h6 => doneBase _ _ (Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (Rep.reidx h3 r4)) h6) (rep_std _ ℝ)))))))
open NSA.Pin21
set_option maxHeartbeats 320000 in
theorem overhead_mod : 0 ≤ z.overhead ∧ z.u.Mod z.overhead := by
  constructor
  · refine (ask (ad (ad start z.k) z.kit) _).use ?_
    rintro ⟨⟨_,K⟩,w⟩
    exact w.surcharge_nonneg
  have e : z.overhead = hlog z.k.dg + z.k.kitCost z.kit + 1 := by
    refine (ask (ad (ad start z.k) z.kit) _).use ?_
    rintro ⟨⟨_,K⟩,w⟩
    rfl
  rw [e]
  exact (z.fits.log_dg.add z.fits.kit).add z.u.mod_one
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Rich.Paint
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA
set_option synthInstance.maxSize 2048 in
theorem rich_paint (z : Station) {I : NSA.Obj.{3}} {s : I → Slot}
    {p : I → HPrime} {m : I → Mode} {U : ∀ i, (z.X (s i)).Sub}
    (hs : Petit s) (hp : Petit p) (hm : Petit m) (hu : Richly U) :
    Richly (fun i => z.paint (s i) (p i) (m i) (U i)) := by
  have x : Petit (fun i => z.X (s i)) :=
    ⟨legal_fun fun _ _ a => z.legal_X.map (hs.legal.map a),
      hs.small.mp fun i j e => by rw [eq_of_heq e]⟩
  have y : Petit (fun i p => z.Y (s i) p (m i)) :=
    ⟨legal_fun fun _ _ a => plot_fun fun _ r _ b =>
      ((z.legal_Y.map ((hs.legal.map a).reindex r)).app b).app ((hm.legal.map a).reindex r),
      (hs.small.and hm.small).mp fun i j e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
  have d : Petit (fun i => z.home (s i) (m i)) :=
    ⟨legal_fun fun _ _ a => (z.legal_home.map (hs.legal.map a)).app (hm.legal.map a),
      (hs.small.and hm.small).mp fun i j e => by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
  exact Curve.Bundle.rich_red x y d hp hu
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.RankCircuits.SQ.Eng.Marker
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Eng
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z : Station} {I : Type}
set_option synthInstance.maxSize 2048 in
structure Marker (z : Station) (m : Scale) where
  matrix : z.mat
  cheap : m.Mod (z.price matrix)
  atSlot (s : Slot) : (z.X s).Aut
  eq_ver {s} : z.Live s → (atSlot s).hom = z.ver s matrix
namespace Marker
variable {m : Scale} (M : Marker z m)
set_option synthInstance.maxSize 2048 in
abbrev glob (k : Setup z) := M.atSlot k.B
set_option synthInstance.maxSize 2048 in
abbrev localFlags {Q : Board z I} (x : Q.Flags) : Q.Flags :=
  fun i => (M.atSlot (Q.s i)).move (x i)
end Marker
end OAI.NumberTheory.RankCircuits.SQ.Eng
end
end
-- OAI.NumberTheory.RankCircuits.Sharp.Protocols.IField
section
namespace OAI.NumberTheory.RankCircuits.Sharp.Protocols
open NumberField
open Polynomial
variable {F : Type} [Field F]
theorem tc_of_i (h : ∃ x : F, x^2 = -1) : IsTotallyComplex F where
  isComplex _ := by
    obtain ⟨x,hx⟩ := h
    refine InfinitePlace.not_isReal_iff_isComplex.mp fun hr => ?_
    let e := InfinitePlace.embedding_of_isReal hr
    have hh := sq_nonneg (e x)
    rw [← map_pow, hx, map_neg, map_one] at hh
    norm_num at hh
theorem common_field :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      (∃ x : K, x^2 = -1) ∧
      ∀ {F : Type} [Field F] [NumberField F], (∃ x : F, x^2 = -1) → Nonempty (K →+* F) := by
  let p : ℚ[X] := X^2 + 1
  refine ⟨p.SplittingField, inferInstance, {}, ?_, ?_, ?_⟩
  · refine { to_normal := ?_ }
    convert SplittingField.instNormal p
  · have h := SplittingField.splits p
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one, ← C_1] at h
    obtain ⟨x,hx⟩ := h.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by decide)]; decide)
    exact ⟨x, eq_neg_of_add_eq_zero_left (by simpa using hx)⟩
  · rintro F _ _ ⟨x,hx⟩
    refine ⟨(SplittingField.lift p ?_).toRingHom⟩
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one,
      show X^2 + 1 = (X-C x)*(X+C x) by
        rw [mul_comm, ← sq_sub_sq, ← C_pow, hx, map_neg, C_1, sub_neg_eq_add]]
    exact (Splits.X_sub_C _).mul (Splits.X_add_C _)
end OAI.NumberTheory.RankCircuits.Sharp.Protocols
end
-- OAI.NumberTheory.RankCircuits.Torque.Probe.Correct
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj
variable (z : Station)
set_option synthInstance.maxSize 2048 in
abbrev prismY (s : Slot) (p : HPrime) :=
  (z.changeY s p .canon .sep).range
set_option synthInstance.maxSize 2048 in
lemma fliesBSep {p : HPrime} {A : z.branch} (ha : z.OkLocal (z.atPrime p A)) (s) :
    z.FliesB s p .sep .sep A :=
  z.flies_sep ha le_rfl le_rfl le_rfl _
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Probe.CutTest
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
lemma Frame.Marks.le_of_high {F : V.Frame} {a b} {p} (h : F.Marks a p)
    (k : ∀ i, ¬p i → b ≤ F.high i) : b ≤ a := by
  have h' : F.Marks (a ⊔ b) p :=
    ⟨h.legal, fun t => (h.yes t).trans le_sup_left, fun t => sup_le (h.no t) (k _ t)⟩
  exact le_sup_right.trans ((h'.le_iff h).mpr (fun _ _ x => x))
lemma Flag.le_cut_add_test {X Y : V.Flag} {u : V.Sub} {t} :
    u ≤ (X + Y).cut t ↔ ∀ a b, a+b ≤ t → u ≤ X.cut a ⊔ Y.cut b := by
  constructor
  · intro h a b e
    refine h.trans (cut_add_le.mpr ?_)
    intro x y l
    rcases le_total a x with r|r
    · exact inf_le_left.trans ((X.antitone r).trans le_sup_left)
    · exact inf_le_right.trans ((Y.antitone (show b ≤ y by linarith)).trans le_sup_right)
  · intro h
    obtain ⟨F,x,y,_⟩ := X.frame Y
    apply ((x.add y).marks t).le_of_high
    intro i strict
    have m : x.val i + y.val i < t := lt_of_not_ge strict
    obtain ⟨a,xa,e⟩ := exists_between (lt_sub_iff_add_lt.mpr m)
    exact (h a (t-a) (by linarith)).trans (sup_le (x.high xa) (y.high (by linarith)))
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Probe.PivotOk
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth EC Square
namespace Keys
variable {E : Env} {j : Job E} {L : Type*} (a : Action j L)
lemma chip_ok (q : Board j) : Integral (mat a (chip j q)) := by
  classical
  intro i k
  rw [mat_chip]
  split
  · exact isIntegral_one
  · exact isIntegral_zero
lemma chip_ht [Finite L] (q : Board j) : rowHt (mat a (chip j q)) ≤ 0 := by
  classical
  let := Fintype.ofFinite L
  refine rowHt_le.mpr ⟨le_rfl, fun σ i => ?_⟩
  have eq (k : L) : i = a.go q k ↔ a.go (-q) i = k := by
    constructor
    · rintro rfl
      rw [← a.add, neg_add_cancel, a.zero]
    · rintro rfl
      rw [← a.add, add_neg_cancel, a.zero]
  simp [mat_chip, eq, apply_ite norm]
end Keys
namespace Torch
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable {z : Archive} (T : Torch z)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
set_option maxHeartbeats 190000 in
private lemma actionRep {E : EC.Env} {j : Stage} {B : Obj.{0}}
    {J : Sample → Job E} {L : Sample → Type}
    (hj : Rep j (job E) J) (hl : Rep j B L) :
    Rep j (console E B) (fun i => Keys.Action (J i) (L i)) := by
  let c := Pin21.ad (Pin21.ad start (job E)) B
  have g : c.valid j (fun i => ⟨⟨(),J i⟩,L i⟩) := ⟨⟨rfl,hj⟩,hl⟩
  exact (Pin21.im c (console E B)).val.get g
set_option maxHeartbeats 420000 in
private lemma repPivot {j : Stage} {J : Sample → Job z.E} {S : Sample → Type}
    (hj : Rep j (job z.E) J) (hs : Rep j z.Spect S)
    {Y : Sample → Fin z.E.r → Z} (hy : Rep j T.y Y)
    {k : Steps z} {K : ∀ i, S i → ℤ} (hk : Rep j k K) :
    Rep j (T.pivot k) (fun i σ x => Keys.chip (J i) (K i x • Keys.gauge (J i) (Y i) σ)) := by
  unfold pivot Image.pick
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hj) hs) hy) hk)
set_option maxHeartbeats 420000 in
private lemma repBranch {j : Stage} {J : Sample → Job z.E} {S L : Sample → Type}
    (hj : Rep j (job z.E) J) (hs : Rep j z.Spect S) (hl : Rep j (Rest z) L)
    {A : ∀ i, Keys.Action (J i) (L i)} (ha : Rep j T.keys A)
    {u : Swarm z} {U : ∀ i, (J i).Gal → S i → Keys.Board (J i) → (J i).K}
    (hu : Rep j u U) :
    Rep j (T.branch u) (fun i σ => Pas.bundle (fun x => Keys.mat (A i) (U i σ x))) := by
  unfold branch Image.pick
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := j)) hj) hs) hl) ha) hu)
set_option maxHeartbeats 520000 in
private lemma pivotFacts (k : Steps z) :
    z.main.OkB (T.branch (T.pivot k)) ∧ NF.heightAll (T.branch (T.pivot k)) ≤ 0 := by
  obtain ⟨j,J,S,hj,hs⟩ := pair_rep_hy (job z.E) z.Spect
  obtain ⟨r,L,hr⟩ := (rep_std j (Type 0)).exists_rep (Rest z)
  obtain ⟨t,A,ha⟩ := (actionRep (hj.reidx r) hr).exists_rep T.keys
  obtain ⟨p,Y,hy⟩ := (rep_arr (rep_std t.stage (Dot z.E)) (rep_std t.stage Z)).exists_rep T.y
  have hs := ((hs.reidx r).reidx t).reidx p
  obtain ⟨w,K,hk⟩ := (rep_arr hs (rep_std p.stage ℤ)).exists_rep k
  have hs := hs.reidx w
  have hj := (((hj.reidx r).reidx t).reidx p).reidx w
  have hr := ((hr.reidx t).reidx p).reidx w
  have hp := T.repPivot hj hs (hy.reidx w) hk
  have rep := T.repBranch hj hs hr ((ha.reidx p).reidx w) hp
  have hf : Rep w.stage (field z.E) (fun i => Job.nf (J (r (t (p (w i)))))) := by
    unfold field Image.pick
    exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j := w.stage)) hj)
  have hl := rep_prod hs hr
  constructor
  · intro σ
    obtain ⟨v,y,hv⟩ := (NF.rep_Gal hf).exists_rep σ
    have q := rep_ieval ((NF.rep_Gal hf).reidx v) ((NF.rep_mat hf hl hl).reidx v)
      (rep.reidx v) hv
    apply (NF.rep_OK (hf.reidx v) (hl.reidx v) (hl.reidx v) q).mpr
    exact Eventually.of_forall fun i =>
      Pas.integral_bundle (fun x => Keys.chip_ok (A (p (w (v i)))) _)
  · apply (ple (NF.rep_heightAll hf hl rep) (pz _)).mpr
    filter_upwards [(rep_finite hs).mp (inferInstance : HFinite z.Spect).out,
      (rep_finite hr).mp (inferInstance : HFinite (Rest z)).out] with i fi fr
    exact ciSup_le fun σ => Pas.rowHt_bundle le_rfl (fun x => Keys.chip_ht (A (p (w i))) _)

lemma pivot_ok (k : Steps z) : z.main.OkB (T.branch (T.pivot k)) := by
  exact (T.pivotFacts k).1


lemma pivot_ht (k : Steps z) : z.main.htB (T.branch (T.pivot k)) = 0 := by
  refine le_antisymm ?_ (z.main.htB_nonneg _)
  unfold Params.htB
  exact div_nonpos_of_nonpos_of_nonneg (T.pivotFacts k).2 (trop_hnatCast _)




end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
end
end
-- OAI.NumberTheory.RankCircuits.VF.Entry
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Fixture
open NSA Growth Square Square.Curve HX HX.Obj
variable {z : Station} (a : Fixture z) {s : Slot}
set_option synthInstance.maxSize 2048 in
lemma sec_base (h : s.Mod z.u) :
    (z.sec s.mu).Budget z.u (z.slot s 0 a.base) (Hom.id _) (s.mu * s.nu) := by
  have l : z.Live s := z.live h
  have m : z.u.Mod s.mu := Slot.mu35 h
  have u := (z.slot_shrink l 0 z.worn_canon a.worn_base (a.under_base s)).bill
  have v := z.slot_price_width l m z.u.mod_zero z.worn_canon
  have e := z.slot_ev h l.mu m (B35.le le_rfl)
  rw [z.ev_self l] at e
  rw [sub_zero,max_eq_right s.mu_pos.le] at v
  simpa only [Hom.id_comp,zero_add,add_zero] using (u.comp v).comp e
set_option synthInstance.maxSize 2048 in
lemma base_sec (h : s.Mod z.u) :
    (z.slot s 0 a.base).Budget z.u (z.sec s.mu) (Hom.id _) (a.tax s) := by
  have l : z.Live s := z.live h
  have m : z.u.Mod s.mu := Slot.mu35 h
  have v := z.slot_width h z.u.mod_zero m z.worn_canon (AlmostLE.of_le s.mu_pos.le)
  have b := a.bill_canon l z.u.mod_zero
  rw [a.tax_add,add_comm]
  simpa only [Hom.id_comp,add_zero] using (z.slot_critical h).comp (v.comp b)
set_option synthInstance.maxSize 2048 in
lemma vol_tax (s : Slot) : s.mu * s.nu ≤ a.tax s := by
  rw [a.tax_add]
  have k : 0 ≤ z.K0 := by linarith [z.bound_K0.1]
  exact (le_add_of_nonneg_left (mul_nonneg k s.self_pos.le)).trans
    ((z.tax_covers s).trans (le_add_of_nonneg_right (mul_nonneg a.extra_bounds.1 s.self_pos.le)))
end OAI.NumberTheory.RankCircuits.SQ.Fixture
end
end
-- OAI.NumberTheory.RankCircuits.WFlags.PassagePlus
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth (AlmostLE)
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
namespace SQ
open Square Square.Curve
open scoped Square.CastFees
set_option synthInstance.maxSize 2048 in
class PassagePlus : Prop where
  le {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U}
      (ha : k.W.Mod ((z.slot s x k.base).d U)) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE k.f.v ((k.body s x).d U) ((z.slot s x k.base).d U))
  ge {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {x} (hx : k.f.Mod x) {U} (hu : z.Stable s k.Ω U)
      (ha : k.W.Mod ((z.slot s x k.base).d U)) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE k.f.v ((z.slot s x k.base).d U) ((k.body s x).d U))
end SQ
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical
def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0
structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size
namespace Label
variable (l : Label)
instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩
abbrev Index := ↥l.S → Fin l.size
def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _
def tensor : l.Index → ℤ :=
  shared _ _ _
def cost : ℝ :=
  width l.S * Real.logb 2 l.size
end Label
structure Target where
  n : ℕ
  label : Fin n → Label
namespace Target
variable (t : Target)
abbrev Index := ∀ i, (t.label i).Index
def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout
def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor
def cost : ℝ := ∑ i, (t.label i).cost
def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)
end Target
lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact ite_eq_left ‹_›
  · exact (hi rfl).elim
lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
-- OAI.NumberTheory.Transcendence.Tensor.Price.Power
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
-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x
def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x
def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)
def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))
def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j
structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T
structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))
def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0
abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v
def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial
structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
-- OAI.NumberTheory.Transcendence.Tensor.Price.Sums
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I : Type} {n : ℕ}
def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn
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
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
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
