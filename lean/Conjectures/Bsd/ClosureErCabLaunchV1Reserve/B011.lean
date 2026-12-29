import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace OAI.NumberTheory.RankCircuits
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → lP, AlmostEq → eP, Much → mP
open Growth renaming Grow → gP
open NSA renaming legal_fun → lF, legal_all → lA, legal_auto → lZ, Legal → Lg, plot_fun → pF
namespace NSA
private alias Plot.rP := Plot.reindex
private alias Plot.aP := Plot.app
private alias Legal.aP := Legal.app
end NSA
open OAI.NumberTheory.RankCircuits.NSA NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- Assembly.Bar
noncomputable section
section
section
open NSA Growth HX HX.Obj
namespace HX
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} [C.Rolls]
variable {X Y Z:C.Obj} {s:Obs G} {a b:G.R}
namespace Obj
def bar (X:C.Obj) (a:G.R):=(X.rollIm a).quo
def toBar (X:C.Obj) (a:G.R):(HX.Hom X (X.bar a)):=(X.rollIm a).proj
set_option maxHeartbeats 850000 in
theorem legal_bar:Lg (@bar G _ C _):=by
 exact lF fun _ _ hx=>pF fun _ ra _ ha=>
   ((Sub.legal_quo.map (hx.rP ra)).aP ((Obj.legal_rollIm.map (hx.rP ra)).aP ha))
set_option maxHeartbeats 850000 in
theorem legal_toBar:Lg (@toBar G _ C _):=by
 exact lF fun _ _ hx=>pF fun _ ra _ ha=>
   ((Sub.legal_proj.map (hx.rP ra)).aP ((Obj.legal_rollIm.map (hx.rP ra)).aP ha))
theorem bar_dim (X:C.Obj) (a:G.R):(X.bar a).dim=X.depth a :=
 Sub.dim_quo _
theorem Free.bar {B m} (h:X.Free B m) (lo:0≤ a) (hi:a≤ B) :
   (X.bar a).Free a m:=h.quo_prefix lo hi
theorem Sub.Free.image_toBar {B m v} {U:X.Sub} (h:U.Free B v)
   (hX:X.Free B m) (lo:0≤ a) (hi:a≤ B) :
   ((X.toBar a).image U).Free a v:=h.proj_prefix hX lo hi
@[simp] theorem toBar_surjective (X:C.Obj) (a:G.R) :
   (X.toBar a).Surjective:=Sub.proj_surjective _
@[simp] theorem toBar_ker (X:C.Obj) (a:G.R) :
   (X.toBar a).ker=X.rollIm a:=Sub.proj_ker _
theorem toBar_ext {f g:(HX.Hom (X.bar a) Y)}
   (h:∀ x:X.El ⊤,f (X.toBar a x)=g (X.toBar a x)):f=g:=by
 apply Hom.ext; intro x
 obtain ⟨x,rfl⟩:=X.toBar_surjective a x; exact h x
theorem toBar_eq_zero (x:X.El s) :
   X.toBar a x=0↔((X.rollIm a).contains x):=Sub.proj_eq_zero _
end Obj
namespace Hom
variable (f:(HX.Hom X Y))
def barDesc (h:X.rollIm a≤ f.ker):(HX.Hom (X.bar a) Y):=f.desc _ h
set_option maxHeartbeats 850000 in
theorem legal_barDesc:Lg (@barDesc G _ C _):=by
 exact lF fun _ _ hx=>pF fun _ ry _ hy=>pF fun _ ra _ ha=>pF fun _ rf _ hf=>pF fun _ rk _ hk=>
   (((((legal_desc.map ((((hx.rP ry).rP ra).rP rf).rP rk)).aP (((hy.rP ra).rP rf).rP rk)).aP (hf.rP rk)).aP ((Obj.legal_rollIm.map ((((hx.rP ry).rP ra).rP rf).rP rk)).aP ((ha.rP rf).rP rk))).aP hk)
@[simp] theorem barDesc_toBar (h:X.rollIm a≤ f.ker) (x:X.El s) :
   f.barDesc h (X.toBar a x)=f x:=f.desc_proj ..
def bar (a:G.R):(HX.Hom (X.bar a) (Y.bar a)) :=
 f.quoMap _ _ (by rw [image_rollIm]; exact Sub.roll_le_rollIm ..)
set_option maxHeartbeats 850000 in
theorem legal_bar:Lg (@bar G _ C _):=by
 exact lF fun _ _ hx=>pF fun _ ry _ hy=>pF fun _ rf _ hf=>pF fun _ ra _ ha=>
   ((((((legal_quoMap.map (((hx.rP ry).rP rf).rP ra)).aP ((hy.rP rf).rP ra)).aP (hf.rP ra)).aP ((Obj.legal_rollIm.map (((hx.rP ry).rP rf).rP ra)).aP ha)).aP ((Obj.legal_rollIm.map ((hy.rP rf).rP ra)).aP ha)).aP (plot_proof _))
@[simp] theorem bar_toBar (a:G.R) (x:X.El s) :
   f.bar a (X.toBar a x)=Y.toBar a (f x):=f.quoMap_proj ..
theorem bar_comp_toBar (a:G.R) :
   (f.bar a).comp (X.toBar a)=(Y.toBar a).comp f:=by apply Hom.ext; intro x; simp
theorem bar_image_toBar (a:G.R) (U) :
   (f.bar a).image ((X.toBar a).image U)=(Y.toBar a).image (f.image U):=by
 rw [← image_comp,bar_comp_toBar,image_comp]
theorem bar_comp (g:(HX.Hom Y Z)) (a:G.R) :
   (g.comp f).bar a=(g.bar a).comp (f.bar a):=toBar_ext (by simp)
@[simp] theorem bar_id (a:G.R):(Hom.id X).bar a=Hom.id _:=toBar_ext (by simp)
@[simp] theorem bar_zero (a:G.R):(0:(HX.Hom X Y)).bar a=0:=toBar_ext (by simp)
theorem bar_add (g:(HX.Hom X Y)) (a:G.R):(f+g).bar a=f.bar a+g.bar a :=
 toBar_ext (by simp)
theorem Surjective.bar {f:(HX.Hom X Y)} (h:f.Surjective) (a:G.R) :
   (f.bar a).Surjective:=by
 intro s y
 obtain ⟨y,rfl⟩:=Y.toBar_surjective a y
 obtain ⟨x,rfl⟩:=h y
 exact ⟨_,bar_toBar ..⟩
end Hom
namespace Obj.Iso
def bar (f:(HX.Obj.Iso X Y)) (a:G.R):(HX.Obj.Iso (X.bar a) (Y.bar a)) :=
 ⟨f.hom.bar a,Hom.bijective_of_inverse (f.symm.hom.bar a)
   (by intro x; obtain ⟨x,rfl⟩:=X.toBar_surjective a x; simp)
   (by intro y; obtain ⟨y,rfl⟩:=Y.toBar_surjective a y; simp)⟩
set_option maxHeartbeats 850000 in
theorem legal_bar:Lg (@bar G _ C _):=by
 exact lF fun _ _ hx=>pF fun _ ry _ hy=>pF fun _ rf _ hf=>pF fun _ ra _ ha=>
   ((((legal_mk.map ((Obj.legal_bar.map (((hx.rP ry).rP rf).rP ra)).aP ha)).aP ((Obj.legal_bar.map ((hy.rP rf).rP ra)).aP ha)).aP ((((Hom.legal_bar.map (((hx.rP ry).rP rf).rP ra)).aP ((hy.rP rf).rP ra)).aP (((legal_hom.map (((hx.rP ry).rP rf).rP ra)).aP ((hy.rP rf).rP ra)).aP (hf.rP ra))).aP ha)).aP (plot_proof _))
theorem bar_hom (f:(HX.Obj.Iso X Y)) (a:G.R):(f.bar a).hom=f.hom.bar a:=rfl
@[simp] theorem bar_toBar (f:(HX.Obj.Iso X Y)) (a:G.R) (x:X.El s) :
   f.bar a (X.toBar a x)=Y.toBar a (f x):=Hom.bar_toBar ..
end Obj.Iso
namespace Obj
def barCut (X:C.Obj) (h:a≤ b):(HX.Hom (X.bar b) (X.bar a)) :=
 (X.toBar a).barDesc (by rw [toBar_ker]; exact X.rollIm_anti h)
set_option maxHeartbeats 850000 in
theorem legal_barCut:Lg (@barCut G _ C _):=by
 exact lF fun _ _ ha=>pF fun _ rb _ hb=>pF fun _ rx _ hx=>pF fun _ rk _ hk=>
   (((((Hom.legal_barDesc.map (hx.rP rk)).aP ((Obj.legal_bar.map (hx.rP rk)).aP (((ha.rP rb).rP rx).rP rk))).aP ((hb.rP rx).rP rk)).aP ((legal_toBar.map (hx.rP rk)).aP (((ha.rP rb).rP rx).rP rk))).aP (plot_proof _))
variable (X) (h:a≤ b)
@[simp] theorem barCut_toBar (x:X.El s) :
   X.barCut h (X.toBar b x)=X.toBar a x:=Hom.barDesc_toBar ..
theorem barCut_comp_toBar :
   (X.barCut h).comp (X.toBar b)=X.toBar a:=by apply Hom.ext; intro x; simp
@[simp] theorem barCut_image_toBar (U) :
   (X.barCut h).image ((X.toBar b).image U)=(X.toBar a).image U:=by
 rw [← Hom.image_comp,barCut_comp_toBar]
@[simp] theorem barCut_surjective:(X.barCut h).Surjective:=by
 intro s y
 obtain ⟨x,rfl⟩:=X.toBar_surjective a y
 exact ⟨_,barCut_toBar ..⟩
@[simp] theorem barCut_ker:(X.barCut h).ker=(X.bar b).rollIm a:=by
 apply Sub.ext; intro y
 rw [Hom.mem_ker,mem_rollIm]
 constructor
 · obtain ⟨x,rfl⟩:=X.toBar_surjective b y
   rw [barCut_toBar,toBar_eq_zero,mem_rollIm]
   rintro ⟨x,rfl⟩; rw [Hom.apply_roll]; exact ⟨_,rfl⟩
 · rintro ⟨y,rfl⟩
   obtain ⟨x,rfl⟩:=X.toBar_surjective b y
   rw [← Hom.apply_roll,barCut_toBar,toBar_eq_zero]
   exact roll_mem_rollIm x a
end Obj
end HX
end
end
end
-- Assembly.Capped
noncomputable section
section
namespace Assembly
open Filter Real
open NSA Growth
open scoped Topology
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
open OAI.NumberTheory.RankCircuits.NSA.EmbedStd (up)
def Capped (x:K) (a:ℝ):=(lP 2 x (up a))
namespace Capped
variable {x y:K} {a b:ℝ}
lemma refl (a:ℝ):Capped (up a:K) a:=AlmostLE.refl _
lemma zero:Capped (0:K) 0:=by rw [Capped,EmbedStd.zero]; exact AlmostLE.refl _
lemma st (h:HasSt x a):Capped x a:=AlmostEq.le h
lemma mono (h:Capped x a) (k:a≤ b):Capped x b :=
 AlmostLE.trans h (.of_le ((EmbedStd.le ..).mpr k))
lemma down (h:Capped x a) (k:(lP 2 y x)):Capped y a:=AlmostLE.trans k h
lemma add (h:Capped x a) (k:Capped y b):Capped (x+y) (a+b):=by
 rw [Capped,EmbedStd.add]
 exact AlmostLE.add h k
lemma sum {ι:Type*} (s:Finset ι) {f:ι→ K} {g:ι→ℝ}
   (h:∀ i∈ s,Capped (f i) (g i)):Capped (∑ i∈ s,f i) (∑ i∈ s,g i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>rw [Finset.sum_empty,Finset.sum_empty]; exact zero
 | @insert i s hi ih=>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   exact add (h _ (Finset.mem_insert_self ..))
     (ih (fun _ hj=>h _ (Finset.mem_insert_of_mem hj)))
lemma mul (h:Capped x a) (k:HasSt y b) (hy:0≤ y):Capped (y*x) (b*a) :=
 down (st (k.mul (.of_up _))) (AlmostLE.mul_left_nonneg h hy k.bdd)
lemma scale (h:Capped x a) (hb:0≤ b):Capped (up b*x) (b*a) :=
 h.mul (.of_up _) (EmbedStd.zero (K:=K) ▸ EmbedStd.mono.monotone hb)
lemma div (h:Capped x a) (hb:0≤ b):Capped (x/up b) (a/b):=by
 rw [div_eq_inv_mul,div_eq_inv_mul,← EmbedStd.inv]
 exact h.scale (inv_nonneg.mpr hb)
lemma back (h:Capped x a) (k:HasSt x b):b≤ a:=(k.le (.of_up _)).mpr h
lemma nonneg (h:Capped (0:K) a):0≤ a:=h.back .zero
end Capped
end Assembly
end
end
-- Assembly.Duo
noncomputable section
section
namespace HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
namespace Duo
variable {u u':V.Sub} {v v':W.Sub}
theorem mono (hu:u≤ u') (hv:v≤ v'):u.prod v≤ u'.prod v' :=
 fun _ _ h=>Sub.mem_prod.mpr ⟨hu (Sub.mem_prod.mp h).1,hv (Sub.mem_prod.mp h).2⟩
theorem top:(⊤:V.Sub).prod (⊤:W.Sub)=⊤:=by apply Sub.ext; intro p; simp
theorem bot:(⊥:V.Sub).prod (⊥:W.Sub)=⊥:=by
 refine le_bot_iff.mp ?_
 intro s x
 simp
 intro h k
 apply El.ext <;> simp [h,k]
theorem inl (u:V.Sub) (v:W.Sub):(Hom.inl V W).preimage (u.prod v)=u:=by
 apply Sub.ext; intro p; simp
theorem snd (u:V.Sub) (v:W.Sub):(Hom.snd V W).image (u.prod v)=v:=by
 apply Sub.ext; intro x; simp [Hom.mem_image]
 constructor
 · rintro ⟨p,⟨_,b⟩,rfl⟩; exact b
 · intro b; exact ⟨El.pair 0 x,by simp [b]⟩
theorem left_zero (z:((HX.Obj.prod V W)).Sub) :
   ((Hom.inl V W).preimage z).prod (⊥:W.Sub)=z⊓(Hom.snd V W).ker:=by
 apply Sub.ext; intro p
 simp
 intro h; simp [← h]
theorem dim (z:((HX.Obj.prod V W)).Sub) :
   ((Hom.inl V W).preimage z).dim+((Hom.snd V W).image z).dim=z.dim:=by
 have:=(Hom.snd V W).dim_inf_ker_add_image z
 rwa [← left_zero,Sub.dim_prod,Sub.dim_bot,add_zero] at this
theorem inf (u u':V.Sub) (v v':W.Sub) :
   (u⊓u').prod (v⊓v')=u.prod v⊓u'.prod v':=by
 apply Sub.ext; intro p; simp; tauto
end Duo
variable (X X':V.Flag) (Y Y':W.Flag) (Z Z':((HX.Obj.prod V W)).Flag)
set_option maxHeartbeats 750000 in
def prod:((HX.Obj.prod V W)).Flag:=X.zip Y Sub.prod ⟨fun h k=>Duo.mono h k,Duo.bot,Duo.top⟩ ((Sub.legal_prod.aP (lA V)).aP (lA W))
set_option maxHeartbeats 750000 in
def leftMap (V W:C.Obj):CutMap ((HX.Obj.prod V W)) V :=
 ⟨(Hom.inl V W).preimage,fun _ _=>Hom.preimage_mono _,by rw [← Duo.bot,Duo.inl],
   by rw [← Duo.top,Duo.inl],(((Hom.legal_preimage.aP (lA V)).aP (lA (Obj.prod V W))).aP (lA (Hom.inl V W)))⟩
set_option maxHeartbeats 750000 in
def rightMap (V W:C.Obj):CutMap ((HX.Obj.prod V W)) W :=
 ⟨(Hom.snd V W).image,fun _ _=>Hom.image_mono _,by rw [← Duo.bot,Duo.snd],
   by rw [← Duo.top,Duo.snd],(((Hom.legal_image.aP (lA (Obj.prod V W))).aP (lA W)).aP (lA (Hom.snd V W)))⟩
def left:=(leftMap V W).map Z
def right:=(rightMap V W).map Z
set_option maxHeartbeats 750000 in
theorem legal_prod:Lg (@prod G _ C):=by
 exact lF fun _ _ hv=>pF fun _ rw _ hw=>pF fun _ rx _ hx=>pF fun _ ry _ hy=>
   ((((((((legal_zip.map (((hv.rP rw).rP rx).rP ry)).aP ((hw.rP rx).rP ry)).aP ((Obj.legal_prod.map (((hv.rP rw).rP rx).rP ry)).aP ((hw.rP rx).rP ry))).aP (hx.rP ry)).aP hy).aP ((Sub.legal_prod.map (((hv.rP rw).rP rx).rP ry)).aP ((hw.rP rx).rP ry))).aP (plot_proof _)).aP (plot_proof _))
set_option maxHeartbeats 750000 in
theorem legal_leftMap:Lg (@leftMap G _ C):=by
 exact lF fun _ _ hv=>pF fun _ rw _ hw=>
   (((Hom.legal_preimage.map (hv.rP rw)).aP ((Obj.legal_prod.map (hv.rP rw)).aP hw)).aP ((Hom.legal_inl.map (hv.rP rw)).aP hw))
set_option maxHeartbeats 750000 in
theorem legal_rightMap:Lg (@rightMap G _ C):=by
 exact lF fun _ _ hv=>pF fun _ rw _ hw=>
   (((Hom.legal_image.map ((Obj.legal_prod.map (hv.rP rw)).aP hw)).aP hw).aP ((Hom.legal_snd.map (hv.rP rw)).aP hw))
set_option maxHeartbeats 750000 in
theorem legal_left:Lg (@left G _ C):=by
 exact lF fun _ _ hv=>pF fun _ rw _ hw=>pF fun _ rz _ hz=>
   ((((CutMap.legal_map.map ((Obj.legal_prod.map ((hv.rP rw).rP rz)).aP (hw.rP rz))).aP ((hv.rP rw).rP rz)).aP ((legal_leftMap.map ((hv.rP rw).rP rz)).aP (hw.rP rz))).aP hz)
set_option maxHeartbeats 750000 in
theorem legal_right:Lg (@right G _ C):=by
 exact lF fun _ _ hv=>pF fun _ rw _ hw=>pF fun _ rz _ hz=>
   ((((CutMap.legal_map.map ((Obj.legal_prod.map ((hv.rP rw).rP rz)).aP (hw.rP rz))).aP (hw.rP rz)).aP ((legal_rightMap.map ((hv.rP rw).rP rz)).aP (hw.rP rz))).aP hz)
@[simp] theorem cut_prod (t):(X.prod Y).cut t=(X.cut t).prod (Y.cut t):=rfl
@[simp] theorem cut_left (t):Z.left.cut t=(Hom.inl V W).preimage (Z.cut t):=rfl
@[simp] theorem cut_right (t):Z.right.cut t=(Hom.snd V W).image (Z.cut t):=rfl
@[simp] theorem left_prod:(X.prod Y).left=X:=by apply Flag.ext; intro t; exact Duo.inl ..
@[simp] theorem right_prod:(X.prod Y).right=Y:=by apply Flag.ext; intro t; exact Duo.snd ..
@[simp] theorem shift_prod (a ma) :
   (X.prod Y).shift a ma=(X.shift a ma).prod (Y.shift a ma):=by apply Flag.ext; intro t; simp
theorem prod_const (a ma) :
   (V.const a ma).prod (W.const a ma)=((HX.Obj.prod V W)).const a ma:=by
 apply Flag.ext; intro t
 simp; split <;> simp [Duo.bot,Duo.top]
@[simp] theorem prod_zero:(0:V.Flag).prod (0:W.Flag)=0:=prod_const ..
@[simp] theorem left_shift (a ma) :
   (Z.shift a ma).left=Z.left.shift a ma:=(leftMap V W).map_shift ..
@[simp] theorem left_const (a ma) :
   (((HX.Obj.prod V W)).const a ma).left=V.const a ma:=(leftMap V W).map_const ..
@[simp] theorem left_zero:(0:((HX.Obj.prod V W)).Flag).left=0:=(leftMap V W).map_zero
@[simp] theorem left_scale (a ma) :
   (Z.scale a ma).left=Z.left.scale a ma:=(leftMap V W).map_scale ..
@[simp] theorem right_shift (a ma) :
   (Z.shift a ma).right=Z.right.shift a ma:=(rightMap V W).map_shift ..
@[simp] theorem right_const (a ma) :
   (((HX.Obj.prod V W)).const a ma).right=W.const a ma:=(rightMap V W).map_const ..
@[simp] theorem right_zero:(0:((HX.Obj.prod V W)).Flag).right=0:=(rightMap V W).map_zero
@[simp] theorem right_scale (a ma) :
   (Z.scale a ma).right=Z.right.scale a ma:=(rightMap V W).map_scale ..
section
variable {X X' Y Y' Z Z'} {s:Grain G} {a b:(fixed ℝ)}
theorem prod_mono (hx:X≤ X') (hy:Y≤ Y'):X.prod Y≤ X'.prod Y' :=
 fun t=>Duo.mono (hx t) (hy t)
theorem On.prod (hx:X.On s) (hy:Y.On s):(X.prod Y).On s:=hx.zip hy
theorem Within.prod (hx:X.Within a b) (hy:Y.Within a b):(X.prod Y).Within a b:=hx.zip hy
theorem box.prod (hx:X.box b) (hy:Y.box b):(X.prod Y).box b:=Within.prod hx hy
theorem left_mono (h:Z≤ Z'):Z.left≤ Z'.left:=(leftMap V W).map_mono h
theorem On.left (h:Z.On s):Z.left.On s:=h.map (leftMap ..)
theorem Within.left (h:Z.Within a b):Z.left.Within a b:=h.map (leftMap ..)
theorem box.left (h:Z.box b):Z.left.box b:=Within.left h
theorem right_mono (h:Z≤ Z'):Z.right≤ Z'.right:=(rightMap V W).map_mono h
theorem On.right (h:Z.On s):Z.right.On s:=h.map (rightMap ..)
theorem Within.right (h:Z.Within a b):Z.right.Within a b:=h.map (rightMap ..)
theorem box.right (h:Z.box b):Z.right.box b:=Within.right h
end
@[simp] theorem tr_prod:(X.prod Y).tr=X.tr+Y.tr:=by
 simp only [tr_layer,← Piece.integral_add]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 simp only [Piece.add_val,density_val]
 rw [← prod_zero,cut_prod,cut_prod,Sub.dim_prod,Sub.dim_prod]
 ring
theorem tr_left_right:Z.left.tr+Z.right.tr=Z.tr:=by
 simp only [tr_layer,← Piece.integral_add]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 simp only [Piece.add_val,density_val]
 rw [← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
 simp only [cut_left,cut_right]
 rw [sub_add_sub_comm,Duo.dim,Duo.dim]
@[simp] theorem over_prod:(X.prod Y).over (X'.prod Y')=X.over X'+Y.over Y':=by
 simp only [over_layer,← Piece.integral_add]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 simp only [Piece.add_val,overDensity_val]
 exact Sub.leak_prod ..
@[simp] theorem d₁_prod:(X.prod Y).d₁ (X'.prod Y')=X.d₁ X'+Y.d₁ Y':=by
 simp [d₁]; ring
theorem over_left_right :
   Z.left.over Z'.left+Z.right.over Z'.right≤ Z.over Z':=by
 rw [over_eq,over_eq,over_eq,sub_add_sub_comm,tr_left_right]
 apply sub_le_sub_right
 rw [← tr_left_right (Z⊔Z')]
 exact add_le_add
   (tr_mono (sup_le (left_mono le_sup_left) (left_mono le_sup_right)))
   (tr_mono (sup_le (right_mono le_sup_left) (right_mono le_sup_right)))
theorem d₁_left_right :
   Z.left.d₁ Z'.left+Z.right.d₁ Z'.right≤ Z.d₁ Z':=by
 unfold d₁
 rw [add_add_add_comm]
 exact add_le_add (over_left_right ..) (over_left_right ..)
private theorem duo_iff {u:V.Sub} {v:W.Sub} {w:((HX.Obj.prod V W)).Sub} :
   u.prod v≤ w↔u≤(Hom.inl V W).preimage w∧v≤(Hom.inr V W).preimage w:=by
 constructor
 · intro h
   constructor <;> intro _ _ hx <;> apply Hom.mem_preimage.mpr <;> apply h <;> simp [hx]
 · rintro ⟨h,k⟩ s p hp
   obtain ⟨a,b⟩:=Sub.mem_prod.mp hp
   have e:Hom.inl V W p.fst+Hom.inr V W p.snd=p:=by apply El.ext <;> simp
   rw [← e]
   exact w.add_mem (Hom.mem_preimage.mp (h a)) (Hom.mem_preimage.mp (k b))
theorem add_prod:X.prod Y+X'.prod Y'=(X+X').prod (Y+Y'):=by
 apply Flag.ext; intro t
 apply eq_of_forall_ge_iff
 intro
 simp only [cut_add_le,cut_prod,← Duo.inf,duo_iff,forall_and]
theorem inf_prod:X.prod Y⊓X'.prod Y'=(X⊓X').prod (Y⊓Y'):=by
 apply Flag.ext; intro t; simp [Duo.inf]
theorem sup_prod:X.prod Y⊔X'.prod Y'=(X⊔X').prod (Y⊔Y'):=by
 apply Flag.ext; intro t
 apply eq_of_forall_ge_iff
 intro
 simp only [cut_sup,cut_prod,sup_le_iff,duo_iff]
 tauto
theorem scale_prod (a ma) :
   (X.prod Y).scale a ma=(X.scale a ma).prod (Y.scale a ma):=by
 rcases le_or_gt a 0 with h | h
 · simp [scale_of_nonpos h]
 · apply Flag.ext; intro t; simp only [cut_prod]; rw [cut_scale h,cut_scale h,cut_scale h]; rfl
theorem seg_prod (t) :
   (X.prod Y).seg (X'.prod Y') t=(X.seg X' t).prod (Y.seg Y' t):=by
 rw [seg,seg,seg,scale_prod,scale_prod,add_prod]
@[simp] theorem moment_prod (u v) :
   (X.prod Y).moment (u.prod v)=X.moment u+Y.moment v:=by
 unfold moment
 simp only [lift_layer _ _ (legal_dim_at _),← Piece.integral_add]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 simp only [Piece.add_val,density_val]
 rw [← prod_zero (V:=V) (W:=W)]
 simp only [cut_prod,← Duo.inf,Sub.dim_prod]
 ring
@[simp] theorem pair_prod :
   (X.prod Y).pair (X'.prod Y')=X.pair X'+Y.pair Y':=by
 unfold pair
 simp only [lift_layer _ _ (legal_moment_at _),← Piece.integral_add]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 simp only [Piece.add_val,density_val]
 rw [← prod_zero (V:=V) (W:=W)]
 simp only [cut_prod,moment_prod]
 ring
private theorem nest {f:CutMap V W} {a b:V.Sub} (h:a≤ b∨b≤ a) :
   f a⊓f b=f (a⊓b):=by
 rcases h with h|h
 · rw [inf_of_le_left h,inf_of_le_left (f.mono h)]
 · rw [inf_of_le_right h,inf_of_le_right (f.mono h)]
private theorem color (a b:((HX.Obj.prod V W)).Sub) (h:a≤ b∨b≤ a) :
   ((leftMap V W) a⊓(leftMap V W) b).dim +
     ((rightMap V W) a⊓(rightMap V W) b).dim=(a⊓b).dim:=by
 rw [nest h,nest h]; exact Duo.dim _
private theorem nest_zero (a:V.Sub) (t) :
   a≤(0:V.Flag).cut t∨(0:V.Flag).cut t≤ a:=by rw [cut_zero]; split <;> simp
private theorem moment_nest (a) (h:∀ t,a≤ Z.cut t∨Z.cut t≤ a) :
   Z.left.moment (leftMap V W a)+Z.right.moment (rightMap V W a)=Z.moment a:=by
 unfold moment
 simp only [lift_layer _ _ (legal_dim_at _),← Piece.integral_add]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 simp only [Piece.add_val,density_val]
 rw [sub_add_sub_comm,← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
 exact congrArg₂ (·-·) (color _ _ (h t)) (color _ _ (nest_zero a t))
theorem pair_self_left_right :
   Z.left.pair Z.left+Z.right.pair Z.right=Z.pair Z:=by
 unfold pair
 simp only [lift_layer _ _ (legal_moment_at _),← Piece.integral_add]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 simp only [Piece.add_val,density_val]
 rw [sub_add_sub_comm,← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
 exact congrArg₂ (·-·) (moment_nest Z (Z.cut t) fun r=>(le_total r t).imp
   (fun h=>Z.antitone h) (fun h=>Z.antitone h))
   (moment_nest Z (cut 0 t) fun _=>(nest_zero ..).symm)
theorem moment_left_right (a) :
   Z.moment a≤ Z.left.moment (leftMap V W a)+Z.right.moment (rightMap V W a):=by
 unfold moment
 simp only [lift_layer _ _ (legal_dim_at _),← Piece.integral_add]
 apply Piece.integral_le; intro t
 simp only [Piece.add_val,density_val]
 rw [sub_add_sub_comm,← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
 apply sub_le_sub _ (color _ _ (nest_zero a t)).le
 rw [← Duo.dim (a⊓_)]
 exact add_le_add (Sub.dim_mono ((leftMap V W).mono.map_inf_le ..))
   (Sub.dim_mono ((rightMap V W).mono.map_inf_le ..))
theorem pair_left_right :
   Z.pair Z'≤ Z.left.pair Z'.left+Z.right.pair Z'.right:=by
 unfold pair
 simp only [lift_layer _ _ (legal_moment_at _),← Piece.integral_add]
 apply Piece.integral_le; intro t
 simp only [Piece.add_val,density_val]
 rw [sub_add_sub_comm,← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
 exact sub_le_sub (moment_left_right Z' (Z.cut t))
   (moment_nest Z' (cut 0 t) fun _=>(nest_zero ..).symm).le
end HX.Obj.Flag
end
end
-- Assembly.ExchangeGate
noncomputable section
section
namespace Assembly
open Filter Real
open NSA Growth
open scoped Topology
open HX HX.Obj
namespace Exchange
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W:C.Obj}
theorem gate (X:V.Flag) (u:V.Sub) (t:(fixed ℝ)) {k:(fixed ℝ)} (hk:0<k)
   (mk:G.Mod k:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :
   (X+u.flag.scale k mk).cut t=X.cut t⊔X.cut (t-k)⊓u:=by
 apply le_antisymm
 · apply Flag.cut_add_le.mpr
   intro x y h
   rw [Flag.cut_scale hk,Sub.cut_flag]
   split_ifs with p q
   · simp
   · rw [inf_top_eq]
     rw [div_le_iff₀ hk] at q
     exact (X.antitone (by linarith:t≤ x)).trans le_sup_left
   · rw [not_lt,div_le_one hk] at p
     exact (inf_le_inf_right _ (X.antitone (by linarith:t-k≤ x))).trans le_sup_right
 apply sup_le
 · have h:=Flag.le_cut_add (X:=X) (Y:=u.flag.scale k) (by simp:t≤ t+0)
   rw [Flag.cut_scale hk] at h
   simpa [not_lt_of_ge zero_le_one] using h
 · have h:=Flag.le_cut_add (X:=X) (Y:=u.flag.scale k) (by simp:t≤ t-k+k)
   rw [Flag.cut_scale hk] at h
   simpa [hk.ne',not_le_of_gt one_pos] using h
theorem kernel (u:(HX.Obj.Iso V W)) (A A':V.Sub) {B B':W.Sub} (b:B≤ B') :
   (Hom.inl _ _).preimage (A.prod B⊔(A'.prod B')⊓u.graph)
    =A⊔u.symm.image B⊓A':=by
 rw [u.image_symm]
 apply Sub.ext; intro x
 simp [Sub.mem_sup]
 constructor
 · rintro ⟨p,⟨a,i⟩,q,⟨⟨a',_⟩,e⟩,h⟩
   have s:=congrArg El.snd h
   simp at s
   refine ⟨p.fst,a,q.fst,⟨?_,a'⟩,by simpa using congrArg El.fst h⟩
   rw [e,eq_neg_of_add_eq_zero_right s]
   exact B.neg_mem i
 · rintro ⟨p,a,q,⟨i,a'⟩,rfl⟩
   exact ⟨p.pair (-(u q)),by simp [a,i],q.pair (u q),by simp [a',b i],by apply El.ext <;> simp⟩
theorem projection (u:(HX.Obj.Iso V W)) (A A':V.Sub) (B B':W.Sub) :
   (Hom.snd _ _).image (A.prod B⊔(A'.prod B')⊓u.graph)
    =B⊔u.image A'⊓B':=by
 rw [Hom.image_sup]
 congr 1
 · apply Sub.ext; intro x; simp [Hom.mem_image]
   constructor
   · rintro ⟨p,⟨_,b⟩,rfl⟩; exact b
   · intro b; exact ⟨El.pair 0 x,by simp [b]⟩
 · apply Sub.ext; intro p; simp [Hom.mem_image]
   constructor
   · rintro ⟨p,⟨⟨a,b⟩,e⟩,rfl⟩; exact ⟨⟨_,a,e⟩,b⟩
   · rintro ⟨⟨p,a,rfl⟩,b⟩; exact ⟨p.pair (u p),by simp [a,b]⟩
end Exchange
end Assembly
end
end
-- Assembly.Grab
noncomputable section
section
namespace Arena.Pt
open NSA Growth
variable {g:Scale} {A:Arena g} {V:A.Obj}
variable (X Y Z:V.Pt) (c:g.R)
def oweCut:=X.owe Y 0 - X.owe Y (-max c 0)
def gap:=X.oweCut Y c+Y.oweCut X c
def grab:V.Pt:=(X.shift (-c))⊔(Y⊓X.shift c)
set_option maxHeartbeats 950000 in
theorem legal_oweCut:Lg (@oweCut _ A):=by
 exact lF fun _ _ hv=>pF fun _ rx _ hx=>pF fun _ ry _ hy=>pF fun _ rc _ hc=>
   ((Scale.legal_sub.map ((((legal_owe.map (((hv.rP rx).rP ry).rP rc)).aP ((hx.rP ry).rP rc)).aP (hy.rP rc)).aP (lZ (0:g.R) _))).aP ((((legal_owe.map (((hv.rP rx).rP ry).rP rc)).aP ((hx.rP ry).rP rc)).aP (hy.rP rc)).aP (Scale.legal_neg.map ((Scale.legal_max.map hc).aP (lZ (0:g.R) _)))))
set_option maxHeartbeats 950000 in
theorem legal_gap:Lg (@gap _ A):=by
 exact lF fun _ _ hv=>pF fun _ rx _ hx=>pF fun _ ry _ hy=>pF fun _ rc _ hc=>
   ((Scale.legal_add.map ((((legal_oweCut.map (((hv.rP rx).rP ry).rP rc)).aP ((hx.rP ry).rP rc)).aP (hy.rP rc)).aP hc)).aP ((((legal_oweCut.map (((hv.rP rx).rP ry).rP rc)).aP (hy.rP rc)).aP ((hx.rP ry).rP rc)).aP hc))
set_option maxHeartbeats 950000 in
theorem legal_grab:Lg (@grab _ A):=by
 exact lF fun _ _ hv=>pF fun _ rx _ hx=>pF fun _ ry _ hy=>pF fun _ rc _ hc=>
   (((A.legal_sup.map (((hv.rP rx).rP ry).rP rc)).aP (((legal_shift.map (((hv.rP rx).rP ry).rP rc)).aP ((hx.rP ry).rP rc)).aP (Scale.legal_neg.map hc))).aP (((A.legal_inf.map (((hv.rP rx).rP ry).rP rc)).aP (hy.rP rc)).aP (((legal_shift.map (((hv.rP rx).rP ry).rP rc)).aP ((hx.rP ry).rP rc)).aP hc)))
set_option maxHeartbeats 950000 in
theorem oweCut_left:X.oweCut Y c=(X⊓Y.shift (max c 0)).owe Y 0:=by
 let j:=X.joint Y
 apply j.stat_eq (j.stat_sub (j.stat_owe 0 j.rep_X j.rep_Y) (j.stat_owe (-max c 0) j.rep_X j.rep_Y))
   (j.stat_owe 0 (j.rep_inf j.rep_X (j.rep_shift (max c 0) j.rep_Y)) j.rep_Y)
 apply j.of_all; intro x y
 simp only [add_zero]; grind
set_option maxHeartbeats 950000 in
theorem oweCut_right:X.oweCut Y c=X.owe (Y⊔X.shift (-max c 0)) 0:=by
 let j:=X.joint Y
 apply j.stat_eq (j.stat_sub (j.stat_owe 0 j.rep_X j.rep_Y) (j.stat_owe (-max c 0) j.rep_X j.rep_Y))
   (j.stat_owe 0 j.rep_X (j.rep_sup j.rep_Y (j.rep_shift (-max c 0) j.rep_X)))
 apply j.of_all; intro x y
 simp only [add_zero]; grind
theorem oweCut_nonneg:0≤ X.oweCut Y c:=by rw [oweCut_left]; exact owe_nonneg ..
theorem gap_nonneg:0≤ X.gap Y c:=by exact add_nonneg (oweCut_nonneg ..) (oweCut_nonneg ..)
theorem oweCut_inf:(X⊓Z).oweCut (Y⊓Z) c≤ X.oweCut Y c:=by
 rw [oweCut_left,oweCut_left]
 apply le_trans _ (owe_inf (X⊓Y.shift (max c 0)) Y Z le_rfl)
 apply owe_mono _ _ _ _ _ le_rfl le_rfl
 exact le_inf (le_inf (inf_le_left.trans inf_le_left)
   (inf_le_right.trans (shift_mono inf_le_left le_rfl))) (inf_le_left.trans inf_le_right)
theorem oweCut_sup:(X⊔Z).oweCut (Y⊔Z) c≤ X.oweCut Y c:=by
 rw [oweCut_right,oweCut_right]
 apply le_trans _ (owe_sup X (Y⊔X.shift (-max c 0)) Z le_rfl)
 apply owe_mono _ _ _ _ le_rfl _ le_rfl
 exact sup_le (sup_le (le_sup_left.trans le_sup_left)
   ((shift_mono le_sup_left le_rfl).trans le_sup_right)) (le_sup_right.trans le_sup_left)
theorem oweCut_mono {X Y Z W:V.Pt} {a b:g.R} (h:X≤ Z) (j:W≤ Y) (k:a≤ b) :
   X.oweCut Y a≤ Z.oweCut W b:=by
 apply le_trans (b:=Z.oweCut Y b)
 · rw [oweCut_left,oweCut_left]
   exact owe_mono _ _ _ _ (inf_le_inf h (shift_mono le_rfl (max_le_max k le_rfl))) le_rfl le_rfl
 · rw [oweCut_right,oweCut_right]
   exact owe_mono _ _ _ _ le_rfl (sup_le_sup j le_rfl) le_rfl
theorem oweCut_eq_owe (h:X≤ Y.shift c):X.oweCut Y c=X.owe Y 0:=by
 rw [oweCut_left,inf_eq_left.mpr (h.trans (shift_mono le_rfl (le_max_left ..)))]
theorem oweCut_triangle:X.oweCut Z c≤ X.oweCut Y c+Y.oweCut Z c:=by
 rcases le_total c 0 with h|h
 · apply le_trans (b:=0) _ (add_nonneg (oweCut_nonneg ..) (oweCut_nonneg ..))
   simp [oweCut,max_eq_right h]
 let K:=Z.shift c
 let X':=(X⊓K)⊔Z
 let Y':=(Y⊓K)⊔Z
 have m (A:V.Pt):A.oweCut Z c=((A⊓K)⊔Z).owe Z 0:=by
   rw [oweCut_left,max_eq_left h]
   let j:=A.joint Z
   have e:=j.rep_inf j.rep_X (j.rep_shift c j.rep_Y)
   apply j.stat_eq (j.stat_owe 0 e j.rep_Y) (j.stat_owe 0 (j.rep_sup e j.rep_Y) j.rep_Y)
   apply j.of_all; intro x y
   simp only [add_zero]; grind
 rw [m X,m Y]
 have l:X'.oweCut Y' c≤ X.oweCut Y c:=(oweCut_sup ..).trans (oweCut_inf ..)
 have d:X'≤ Y'.shift c :=
   (sup_le inf_le_right (show Z≤ K by simpa using (shift_mono (le_refl Z) h))).trans
     (shift_mono le_sup_right le_rfl)
 rw [oweCut_eq_owe _ _ _ d] at l
 have t:=X'.owe_triangle Y' Z 0 0
 rw [zero_add] at t
 exact t.trans (add_le_add l le_rfl)
theorem gap_comm:X.gap Y c=Y.gap X c:=add_comm ..
theorem gap_triangle:X.gap Z c≤ X.gap Y c+Y.gap Z c:=by
 unfold gap; nlinarith [oweCut_triangle X Y Z c,oweCut_triangle Z Y X c]
theorem gap_inf:(X⊓Z).gap (Y⊓Z) c≤ X.gap Y c:=add_le_add (oweCut_inf ..) (oweCut_inf ..)
theorem gap_sup:(X⊔Z).gap (Y⊔Z) c≤ X.gap Y c:=add_le_add (oweCut_sup ..) (oweCut_sup ..)
theorem gap_mono {a b:g.R} (h:a≤ b):X.gap Y a≤ X.gap Y b:=add_le_add (oweCut_mono le_rfl le_rfl h) (oweCut_mono le_rfl le_rfl h)
theorem gap_le_d₁:X.gap Y c≤ X.d₁ Y:=by
 unfold gap oweCut d₁
 exact add_le_add (sub_le_self _ (owe_nonneg ..)) (sub_le_self _ (owe_nonneg ..))
set_option maxHeartbeats 950000 in
theorem gap_mul {b:g.R} (hb:1≤ b):X.gap Y (b*c)≤ b*X.gap Y c:=by
 suffices h:∀ X Y:V.Pt,X.oweCut Y (b*c)≤ b*X.oweCut Y c by
   unfold gap; rw [mul_add]; exact add_le_add (h ..) (h ..)
 intro U W
 let j:=U.joint W
 apply j.stat_le (j.stat_sub (j.stat_owe 0 j.rep_X j.rep_Y) (j.stat_owe (-max (b*c) 0) j.rep_X j.rep_Y))
   (j.stat_mul b (j.stat_sub (j.stat_owe 0 j.rep_X j.rep_Y) (j.stat_owe (-max c 0) j.rep_X j.rep_Y)))
 apply j.of_all; intro x y
 simp only [add_zero]
 by_cases hc:c≤0
 · rw [max_eq_right hc,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hb) hc)]
   simp
 have bp:=zero_le_one.trans hb
 rw [max_eq_left (le_of_not_ge hc),max_eq_left (mul_nonneg bp (le_of_not_ge hc))]
 have h1:=le_mul_of_one_le_left (le_of_not_ge hc) hb
 rcases le_total x y with u|u
 · simp [max_eq_right (sub_nonpos.mpr u),max_eq_right (show x-y+-c≤0 by linarith),
     max_eq_right (show x-y+-(b*c)≤0 by linarith)]
 have h2:=le_mul_of_one_le_left (sub_nonneg.mpr u) hb
 rw [max_eq_left (sub_nonneg.mpr u)]
 simp only [max_def] <;> split_ifs <;> nlinarith
theorem gap_eq_d₁ (h:X≤ Y.shift c) (j:Y≤ X.shift c):X.gap Y c=X.d₁ Y :=
 congrArg₂ (·+·) (oweCut_eq_owe _ _ _ h) (oweCut_eq_owe _ _ _ j)
theorem gap_grab (k:g.R) :
   (Z.grab X k).gap (Z.grab Y k) c≤ X.gap Y c:=by
 unfold grab
 rw [sup_comm,sup_comm (Z.shift _)]
 exact (gap_sup ..).trans (gap_inf ..)
theorem grab_le (h:0≤ c):X.grab Y c≤ X.shift c:=by exact sup_le (shift_mono le_rfl (neg_le_self h)) inf_le_right
theorem le_grab:X.shift (-c)≤ X.grab Y c:=le_sup_left
theorem grab_close (h:0≤ c):Z.grab X c≤(Z.grab Y c).shift (2*c):=by
 apply (Z.grab_le _ _ h).trans
 have e:=shift_mono (Z.le_grab Y c) (le_refl (2*c))
 rwa [shift_shift,show -c+2*c=c by ring] at e
theorem d₁_grab_gap (h:0≤ c) :
   (Z.grab X c).d₁ (Z.grab Y c)≤ X.gap Y (2*c):=by
 rw [← gap_eq_d₁ (c:=2*c) _ _ (grab_close _ _ _ _ h) (grab_close _ _ _ _ h)]
 apply gap_grab
theorem d_grab:(Z.grab X c).d (Z.grab Y c)≤ X.d Y:=by
 unfold grab
 rw [sup_comm,sup_comm (Z.shift _)]
 exact (d_sup ..).trans (d_inf ..)
set_option maxHeartbeats 950000 in
theorem d_sq_le_d₁ (h:X≤ Y.shift c) (j:Y≤ X.shift c) :
   X.d Y^2≤ c*X.d₁ Y:=by
 let w:=X.joint Y
 apply w.stat_le (w.stat_d w.rep_X w.rep_Y) (w.stat_mul c (w.stat_d₁ w.rep_X w.rep_Y))
 have p:=(w.rep_le w.rep_X (w.rep_shift c w.rep_Y)).mp h
 have q:=(w.rep_le w.rep_Y (w.rep_shift c w.rep_X)).mp j
 refine w.ae_mono (w.ae_and.mpr ⟨p,q⟩) ?_
 rintro x y ⟨u,v⟩
 rw [← sq_abs]
 rw [sq]
 exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
theorem d_grab_gap (h:0≤ c):(Z.grab X c).d (Z.grab Y c)^2≤2*c*X.gap Y (2*c) :=
 (d_sq_le_d₁ _ _ _ (grab_close _ _ _ _ h) (grab_close _ _ _ _ h)).trans
   (mul_le_mul_of_nonneg_left (d₁_grab_gap _ _ _ _ h) (mul_nonneg zero_le_two h))
set_option maxHeartbeats 950000 in
theorem miss_grab (h:0≤ c) :
   (X.grab Y c).d Y^2=X.tail Y (-c)^2+Y.tail X (-c)^2:=by
 let j:=X.joint Y
 apply j.stat_eq (j.stat_d (j.rep_sup (j.rep_shift (-c) j.rep_X) (j.rep_inf j.rep_Y (j.rep_shift c j.rep_X))) j.rep_Y)
   (j.stat_add (j.stat_tail (-c) j.rep_X j.rep_Y) (j.stat_tail (-c) j.rep_Y j.rep_X))
 apply j.of_all; intro x y
 rcases le_total y (x+ -c) with u|u
 · rw [min_eq_left (by linarith),max_eq_left u,max_eq_left (by linarith),max_eq_right (by linarith)]
   ring
 rcases le_total y (x+c) with v|v
 · rw [min_eq_left v,max_eq_right u,max_eq_right (by linarith),max_eq_right (by linarith)]
   ring
 · rw [min_eq_right v,max_eq_right (by linarith),max_eq_right (by linarith),max_eq_left (by linarith)]
   ring
set_option maxHeartbeats 950000 in
theorem miss₁_grab (h:0≤ c):c*(X.grab Y c).d₁ Y≤ X.d Y^2:=by
 let j:=X.joint Y
 apply j.stat_le (j.stat_mul c (j.stat_d₁ (j.rep_sup (j.rep_shift (-c) j.rep_X) (j.rep_inf j.rep_Y (j.rep_shift c j.rep_X))) j.rep_Y)) (j.stat_d j.rep_X j.rep_Y)
 apply j.of_all; intro x y
 simp only [min_def,max_def,abs_eq_max_neg]; split_ifs <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x-y-c),sq_nonneg (x-y+c)]
end Arena.Pt
end
end
-- Assembly.Height
noncomputable section
section
section
open NSA Growth HX HX.Obj Square
namespace Square.Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V':HPrime→ H.Obj}
def height (a:w.Bundle V V') (X:V.Flag):G.R:=-a.dg X/V.volumeUnit
set_option maxHeartbeats 850000 in
theorem legal_height [C.Compact]:Lg (@height G _ C _ H t w):=by
 unfold height
 simp_rw [div_eq_mul_inv]
 exact lF fun _ V hv=>pF fun _ ry _ hy=>pF fun _ ra _ ha=>pF fun _ rx _ hx=>
   ((Scale.legal_mul.map (Scale.legal_neg.map (((((legal_dg.map (((hv.rP ry).rP ra).rP rx)).aP ((hy.rP ra).rP rx)).aP (ha.rP rx)).aP hx).aP (lZ t.fast _)))).aP ((Scale.legal_invNZ.map (Obj.legal_volumeUnit.map (((hv.rP ry).rP ra).rP rx))).aP (plot_proof fun i=>(V (ry (ra (rx i)))).volumeUnit_pos.ne')))
end Square.Curve.Bundle
end
end
end
-- Assembly.Indicator
noncomputable section
section
namespace HX.Obj.Sub
open NSA Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
set_option maxHeartbeats 850000 in
theorem indicator_lift (u:V.Sub) (f:V.Sub→ G.R) (l:Lg f:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
   u.flag.lift f=f u - f ⊥:=by
 have k:=Piece.integral_stair (G:=G) 1 G.mod_one (f u - f ⊥)
 rw [Scale.res_one,one_mul] at k
 rw [← k]
 rw [Flag.lift_layer _ _ l]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 rw [Flag.density_val,Piece.stair_val]
 rw [cut_flag,Flag.cut_zero]
 split_ifs <;> first | (solve | ring) | linarith
theorem indicator_tr (u:V.Sub):u.flag.tr=u.dim:=by
 rw [Flag.tr,u.indicator_lift _ (legal_dim.aP (lZ V)),dim_bot,sub_zero]
theorem indicator_pair (u:V.Sub) (X:V.Flag):u.flag.pair X=X.moment u:=by
 rw [Flag.pair,u.indicator_lift _ (Flag.legal_moment_at X),Flag.moment_bot,sub_zero]
theorem indicator_inf (u v:V.Sub):(u⊓v).flag=u.flag⊓v.flag:=by
 apply Flag.ext; intro t; simp; split_ifs <;> simp
theorem indicator_over (u v:V.Sub):u.flag.over v.flag=u.leak v:=by
 have:=Flag.tr_sort u.flag v.flag
 rw [← indicator_inf] at this
 rw [Flag.over_eq,leak,← indicator_tr,← indicator_tr]
 linarith
end HX.Obj.Sub
end
end
-- Assembly.Maps
noncomputable section
section
section
open NSA Growth HX HX.Obj
namespace HX.Hom
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y Z:C.Obj}
variable {f:(HX.Hom X Y)}
namespace Surjective
def cutMap (e:f.Surjective):CutMap X Y :=
 ⟨f.image,fun _ _=>f.image_mono,by simp,e.range,((legal_image.aP (lZ X)).aP (lZ Y)).aP (lZ f)⟩
def push (e:f.Surjective):X.Flag→ Y.Flag:=e.cutMap.map
set_option maxHeartbeats 850000 in
theorem legal_cutMap:Lg (@cutMap G _ C):=by
 exact lF fun _ _ hx=>pF fun _ ry _ hy=>pF fun _ rf _ hf=>pF fun _ re _ he=>
   (((legal_image.map (((hx.rP ry).rP rf).rP re)).aP ((hy.rP rf).rP re)).aP (hf.rP re))
set_option maxHeartbeats 850000 in
theorem legal_push:Lg (@push G _ C):=by
 exact lF fun _ _ hx=>pF fun _ ry _ hy=>pF fun _ rf _ hf=>pF fun _ re _ he=>
   (((CutMap.legal_map.map (((hx.rP ry).rP rf).rP re)).aP ((hy.rP rf).rP re)).aP ((((legal_cutMap.map (((hx.rP ry).rP rf).rP re)).aP ((hy.rP rf).rP re)).aP (hf.rP re)).aP he))
variable (e:f.Surjective) (F G':X.Flag) (H:Y.Flag)
@[simp] theorem cut_push (t):(e.push F).cut t=f.image (F.cut t):=rfl
theorem push_mono:Monotone e.push:=e.cutMap.map_mono
theorem push_le:e.push F≤ H↔F.Via f H:=Iff.rfl
theorem via_push:F.Via f (e.push F):=(e.push_le ..).mp le_rfl
theorem push_comp {g:(HX.Hom Y Z)} (e':g.Surjective) :
   (e'.comp e).push F=e'.push (e.push F):=by apply Obj.Flag.ext; intro t; simp [image_comp]
@[simp] theorem push_zero:e.push 0=0:=e.cutMap.map_zero
@[simp] theorem push_const (a m):e.push (X.const a m)=Y.const a m:=e.cutMap.map_const ..
@[simp] theorem push_shift (a m):e.push (F.shift a m)=(e.push F).shift a m :=
 e.cutMap.map_shift ..
@[simp] theorem push_scale (a m):e.push (F.scale a m)=(e.push F).scale a m :=
 e.cutMap.map_scale ..
@[simp] theorem push_sup:e.push (F⊔G')=e.push F⊔e.push G':=by apply Obj.Flag.ext; intro t; simp [image_sup]
theorem push_add_le:e.push (F+G')≤ e.push F+e.push G' :=
 (e.push_le ..).mpr ((e.via_push F).plus (e.via_push G'))
theorem over_push_eq:(e.push F).over H=F.leak f H:=by
 rw [Flag.over_layer,Flag.leak_layer]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 rw [Flag.overDensity_val,Flag.leakDensity_val]; rfl
theorem over_push_le:(e.push F).over (e.push G')≤ F.over G':=by
 rw [Flag.over_layer,Flag.over_layer]
 apply Piece.integral_le; intro t
 rw [Flag.overDensity_val,Flag.overDensity_val]
 rw [cut_push,cut_push]
 exact f.leak_image_le ..
theorem d₁_push_le:(e.push F).d₁ (e.push G')≤ F.d₁ G':=add_le_add (e.over_push_le ..) (e.over_push_le ..)
theorem leak_push {g:(HX.Hom Y Z)} (H:Z.Flag) :
   (e.push F).leak g H=F.leak (g.comp f) H:=by
 rw [Flag.leak_layer,Flag.leak_layer]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 rw [Flag.leakDensity_val,Flag.leakDensity_val]; simp [image_comp]
theorem push_iso (u:(HX.Obj.Iso X Y)):u.surjective.push F=u.move F:=rfl
end Surjective
namespace Injective
def cutMap (i:f.Injective):CutMap Y X :=
 ⟨f.preimage,fun _ _=>f.preimage_mono,i.ker,by simp,((legal_preimage.aP (lZ X)).aP (lZ Y)).aP (lZ f)⟩
def pull (i:f.Injective):Y.Flag→ X.Flag:=i.cutMap.map
set_option maxHeartbeats 850000 in
theorem legal_cutMap:Lg (@cutMap G _ C):=by
 exact lF fun _ _ hx=>pF fun _ ry _ hy=>pF fun _ rf _ hf=>pF fun _ re _ he=>
   (((legal_preimage.map (((hx.rP ry).rP rf).rP re)).aP ((hy.rP rf).rP re)).aP (hf.rP re))
set_option maxHeartbeats 850000 in
theorem legal_pull:Lg (@pull G _ C):=by
 exact lF fun _ _ hx=>pF fun _ ry _ hy=>pF fun _ rf _ hf=>pF fun _ re _ he=>
   (((CutMap.legal_map.map ((hy.rP rf).rP re)).aP (((hx.rP ry).rP rf).rP re)).aP ((((legal_cutMap.map (((hx.rP ry).rP rf).rP re)).aP ((hy.rP rf).rP re)).aP (hf.rP re)).aP he))
variable (i:f.Injective) (F G':Y.Flag) (H:X.Flag)
@[simp] theorem cut_pull (t):(i.pull F).cut t=f.preimage (F.cut t):=rfl
theorem pull_mono:Monotone i.pull:=i.cutMap.map_mono
theorem le_pull:H≤ i.pull F↔H.Via f F:=Flag.via_iff.symm
theorem via_pull:(i.pull F).Via f F:=(i.le_pull ..).mp le_rfl
theorem pull_comp {g:(HX.Hom Z X)} (i':g.Injective) :
   (i.comp i').pull F=i'.pull (i.pull F):=by apply Obj.Flag.ext; intro t; simp [preimage_comp]
@[simp] theorem pull_zero:i.pull 0=0:=i.cutMap.map_zero
@[simp] theorem pull_const (a m):i.pull (Y.const a m)=X.const a m:=i.cutMap.map_const ..
@[simp] theorem pull_shift (a m):i.pull (F.shift a m)=(i.pull F).shift a m :=
 i.cutMap.map_shift ..
@[simp] theorem pull_scale (a m):i.pull (F.scale a m)=(i.pull F).scale a m :=
 i.cutMap.map_scale ..
@[simp] theorem pull_inf:i.pull (F⊓G')=i.pull F⊓i.pull G':=by apply Obj.Flag.ext; intro t; simp [preimage_inf]
theorem le_pull_add:i.pull F+i.pull G'≤ i.pull (F+G') :=
 (i.le_pull ..).mpr ((i.via_pull F).plus (i.via_pull G'))
theorem over_pull_eq:H.over (i.pull F)=H.leak f F:=by
 rw [Flag.over_layer,Flag.leak_layer]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 rw [Flag.overDensity_val,Flag.leakDensity_val]; simp [Hom.leak_image]
theorem over_pull_le:(i.pull F).over (i.pull G')≤ F.over G':=by
 rw [Flag.over_layer,Flag.over_layer]
 apply Piece.integral_le; intro t
 rw [Flag.overDensity_val,Flag.overDensity_val]
 rw [cut_pull,cut_pull]
 exact f.leak_preimage_le ..
theorem d₁_pull_le:(i.pull F).d₁ (i.pull G')≤ F.d₁ G':=add_le_add (i.over_pull_le ..) (i.over_pull_le ..)
theorem leak_pull {g:(HX.Hom Z X)} (H:Z.Flag) :
   H.leak g (i.pull F)=H.leak (f.comp g) F:=by
 rw [Flag.leak_layer,Flag.leak_layer]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 rw [Flag.leakDensity_val,Flag.leakDensity_val]
 rw [cut_pull,← Hom.leak_image,image_comp]
theorem pull_iso (u:(HX.Obj.Iso X Y)):u.injective.pull F=u.symm.move F:=by
 apply Obj.Flag.ext; intro t; simp only [cut_pull,Iso.cut_move,u.image_symm]
end Injective
end HX.Hom
end
end
end
-- Assembly.Param
noncomputable section
section
namespace Assembly
open Filter Real
open scoped Topology
structure Param where
 h:ℝ
 v:ℝ
 θ:ℝ
 c:ℝ
namespace Param
def row (p:Param):=SPD.hv p.h p.v p.θ
def ofRow (row:OAI.NumberTheory.RankCircuits.SPD (Fin 2)) (c:ℝ):Param:=⟨row.logH,row.logV,row.theta,c⟩
variable (r:ℝ)
def dsq (p q:Param):ℝ:=p.row.dsq q.row+r/2*(q.c-p.c)^2
def ρ (p q:Param):ℝ:=√(dsq r p q)
def chord (p q:Param) (t:ℝ):Param :=
 ofRow (p.row.chord q.row t) ((1-t)*p.c+t*q.c)
def J (p:Param):ℝ:=r*exp p.c*p.row.mat 0 0
def L (p:Param):ℝ:=r*p.θ^2*exp (p.v+p.c)
def shear (p:Param) (k:ℝ):Param:={p with θ:=p.θ+k}
def b:=1+2/r
def step (p:Param) (t:ℝ):={p with v:=p.v+t,c:=p.c+2*t/r}
def y (v:ℝ):Param:=⟨0,v,0,0⟩
def x (m v:ℝ):Param:=⟨r/m,v,0,2/m⟩
@[simp]
theorem row_ofRow (row:OAI.NumberTheory.RankCircuits.SPD (Fin 2)) (c:ℝ):(ofRow row c).row=row :=
 row.hv_coords
@[simp]
theorem ofRow_row (p:Param):ofRow p.row p.c=p:=by
 simp [ofRow,row]
variable (p q:Param)
@[simp] theorem dsq_self:dsq r p p=0:=by simp [dsq]
@[simp] theorem ρ_self:ρ r p p=0:=by simp [ρ]
@[simp] theorem dsq_shear (k):dsq r (p.shear k) (q.shear k)=dsq r p q:=by
 simp [dsq,row,shear,← SPD.pull_shear_hv,SPD.dsq_pull]
@[simp] theorem ρ_shear (k):ρ r (p.shear k) (q.shear k)=ρ r p q:=by simp [ρ]
@[simp] theorem chord_zero:chord p q 0=p:=by simp [chord]
@[simp] theorem chord_one:chord p q 1=q:=by simp [chord]
@[simp] theorem shear_zero:shear p 0=p:=by simp [shear]
@[simp] theorem shear_shear (k l):(p.shear k).shear l=p.shear (k+l):=by
 simp [shear,add_assoc]
theorem dsq_comm:dsq r p q=dsq r q p:=by
 rw [dsq,dsq,SPD.dsq_comm]
 ring
theorem ρ_comm:ρ r p q=ρ r q p:=by rw [ρ,ρ,dsq_comm]
theorem ρ_nonneg:0≤ρ r p q:=sqrt_nonneg _
theorem shear_row (k):(p.shear k).row=p.row.pull (SPD.shear k) :=
 (SPD.pull_shear_hv ..).symm
theorem dsq_chord (s t) :
   dsq r (p.chord q s) (p.chord q t)=(t-s)^2*dsq r p q:=by
 rw [chord,chord,dsq,row_ofRow,row_ofRow,SPD.dsq_chord,dsq]
 simp only [ofRow]
 ring
theorem ρ_chord (s t) :
   ρ r (p.chord q s) (p.chord q t)=|t-s| *ρ r p q:=by
 rw [ρ,dsq_chord,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs,ρ]
theorem chord_chord (s t u) :
   chord (p.chord q s) (p.chord q t) u=p.chord q ((1-u)*s+u*t):=by
 unfold chord
 rw [row_ofRow,row_ofRow,OAI.NumberTheory.RankCircuits.SPD.chord_chord]
 congr 1
 simp only [ofRow]
 ring
theorem eq_of_row {p q:Param} (h:p.row=q.row) (k:p.c=q.c):p=q:=by
 rw [← p.ofRow_row,h,k,ofRow_row]
theorem shear_chord (s k) :
   (p.chord q s).shear k=(p.shear k).chord (q.shear k) s :=
 eq_of_row (by simp only [chord,shear_row,row_ofRow,SPD.pull_chord]) rfl
theorem dsq_theta (h:p.θ=q.θ) :
   dsq r p q=(q.h-p.h)^2+(q.v-p.v)^2+r/2*(q.c-p.c)^2:=by
 rw [dsq,row,row,h,SPD.dsq_hv]
theorem dsq_shear_le (k) :
   dsq r p (p.shear k)≤2*exp (p.v-p.h)*k^2:=by
 simpa [dsq,row,shear] using SPD.dsq_shear_le p.h p.v p.θ (p.θ+k)
theorem J_eq:J r p=r*exp (p.h+p.c)+L r p:=by
 simp [J,L,row,SPD.mat_hv,exp_add] <;> ring
theorem J_zero (h:p.θ=0):J r p=r*exp (p.h+p.c):=by simp [J_eq,L,h]
section Positive
variable {R:ℝ} (hr:0<R) (p q:Param)
include hr
theorem b_pos:0<b R:=by
 unfold b
 positivity
theorem J_pos:0<J R p :=
 mul_pos (mul_pos hr (exp_pos _)) p.row.posDef.diag_pos
theorem L_nonneg:0≤ L R p:=by
 unfold L
 positivity
theorem dsq_nonneg:0≤ dsq R p q:=by
 unfold dsq
 exact add_nonneg (p.row.dsq_nonneg q.row) (by positivity)
theorem sq_ρ:ρ R p q^2=dsq R p q:=sq_sqrt (dsq_nonneg hr _ _)
theorem dsq_step (t):dsq R p (step R p t)=b R*t^2:=by
 rw [dsq_theta R p (step R p t) rfl]
 simp [step,b] <;> field_simp [hr.ne'] <;> ring
theorem dsq_xy (m v):dsq R (x R m v) (y v)=b R*(R/m)^2:=by
 rw [dsq_theta R (x R m v) (y v) rfl]
 by_cases hm:m=0
 · simp [x,y,b,hm]
 · simp [x,y,b] <;> field_simp [hr.ne',hm] <;> ring
end Positive
theorem detour (k:ℝ) {e:ℝ} (he:0<e) :
   ∃ q:Param,p.θ=q.θ∧ρ r q (q.shear k)<e:=by
 have h:Tendsto (fun v=>2*exp v*k^2) atBot (𝓝 (2*0*k^2)) :=
   (tendsto_exp_atBot.const_mul 2).mul_const _
 obtain ⟨v,hv⟩:=(h.eventually (gt_mem_nhds (a:=e^2) (by simpa using pow_pos he 2))).exists
 let q:Param:=⟨0,v,p.θ,0⟩
 refine ⟨q,rfl,?_⟩
 apply (sqrt_lt' he).mpr
 apply lt_of_le_of_lt (dsq_shear_le ..)
 simpa [q] using hv
theorem exists_cheap (a:ℝ) {e:ℝ} (he:0<e) :
   ∃ p:Param,p.θ=a∧J r p<e:=by
 have h:Tendsto (fun c=>r*exp c*(SPD.hv 0 0 a).mat 0 0) atBot
     (𝓝 (r*0*(SPD.hv 0 0 a).mat 0 0)) :=
   (tendsto_exp_atBot.const_mul _).mul_const _
 obtain ⟨c,hc⟩:=(h.eventually (gt_mem_nhds (a:=e) (by simpa using he))).exists
 exact ⟨⟨0,0,a,c⟩,rfl,hc⟩
end Param
end Assembly
end
end
-- Echo.Aperture
section
noncomputable section
namespace Square
open NSA HX Growth NSA.Pin35
structure Aperture where
 p:HPrime
 a:(fixed ℝ)
 b:(fixed ℝ)
 w:(fixed ℝ)
 h:(fixed ℝ)
namespace Aperture
abbrev codingSpace (α:Type*) {S:Space} [Law α S]:=S
instance:Law Aperture (codingSpace (HPrime × (fixed ℝ) × (fixed ℝ) × (fixed ℝ) × (fixed ℝ))) :=
 Law.pull (fun r=>(r.p,r.a,r.b,r.w,r.h))
instance:AllLegal Aperture :=
 ⟨fun r I=>⟨lA r.p I,lA r.a I,lA r.b I,
              lA r.w I,lA r.h I⟩⟩
theorem legal_mk:Lg mk:=by
 exact lF fun _ _ hp=>pF fun _ ra _ ha=>pF fun _ rb _ hb=>pF fun _ rw _ hw=>pF fun _ rh _ hh=>
   ⟨((((hp.rP ra).rP rb).rP rw).rP rh),(((ha.rP rb).rP rw).rP rh),((hb.rP rw).rP rh),(hw.rP rh),hh⟩
theorem legal_p:Lg p:=by (apply lF; intro I r hr); exact hr.1
theorem legal_a:Lg a:=by (apply lF; intro I r hr); exact hr.2.1
theorem legal_b:Lg b:=by (apply lF; intro I r hr); exact hr.2.2.1
theorem legal_w:Lg w:=by (apply lF; intro I r hr); exact hr.2.2.2.1
theorem legal_h:Lg h:=by (apply lF; intro I r hr); exact hr.2.2.2.2
variable (r:Aperture) (z:Station) (s:Slot)
def mass:=hlog (r.b/r.a)/r.p.log
def align (a b c d r:(fixed ℝ)):Prop :=
 ∃ k:(fixed ℤ),c=a*r^k∧d=b*r^k
set_option maxHeartbeats 1150000 in
theorem legal_align:Lg align:=by
 rw [show align=fun a b c d r:(fixed ℝ)=>(Truth (NSA.Lift.map₂ (fun η r=>∃ k:ℤ,η.1.2=η.1.1.1*r^k∧η.2=η.1.1.2*r^k) (NSA.Lift.map₂ Prod.mk (NSA.Lift.map₂ Prod.mk (NSA.Lift.map₂ Prod.mk a b) c) d) r))
     by funext a b c d r; apply propext; refine (ask (ad (ad (ad (ad (ad start a) b) c) d) r) _).use ?_; rintro ⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩,r⟩; rfl]
 refine lF fun _ _ u=>pF fun _ i _ v=>pF fun _ j _ w=>
   pF fun _ k _ x=>pF fun _ l _ y=>?_
 apply legal_truth.map
 apply Lift.plot_map₂ _ _ y
 exact Lift.plot_map₂ Prod.mk (Lift.plot_map₂ Prod.mk
   (Lift.plot_map₂ Prod.mk ((((u.rP i).rP j).rP k).rP l)
     (((v.rP j).rP k).rP l)) ((w.rP k).rP l)) (x.rP l)
def Aligned:Prop:=align r.a r.b s.a s.b r.p.num
def OK:Prop:=z.Has r.p∧0<r.a∧r.a≤ r.b∧r.b≤ r.a*r.p.num∧
 0≤ r.w∧r.w≤ z.d.v^4∧0≤ r.h∧r.h≤ z.bar
def Fits:Prop:=r.OK z∧z.Live s∧r.Aligned s∧
 r.w+r.h*s.b≤ s.t*r.p.log
private theorem barMod:z.G.Mod z.bar :=
 z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
private theorem depthMod:z.G.Mod (min z.bar (max 0 r.h)) :=
 (barMod z).of_between (le_min z.gaps.2.2.1.le (le_max_left _ _)) (min_le_left _ _)
def depth:z.G.R:=z.G.res' (min z.bar (max 0 r.h)) (depthMod r z)
private theorem numPlot {I:Probe} {p:I→ HPrime} (h:Plot p):Plot (fun i=>(p i).num) :=
 PV.castN (Lift.plot_map (fun p:Nat.Primes=>p.val) h)
private theorem lePlot {I:Probe} {x y:I→ Hy ℝ} (h:Plot x) (k:Plot y) :
   Plot (fun i=>x i≤ y i):=legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤ b) h k)
private theorem saPlot {I:Probe} {s:I→ Slot} (h:Plot s):Plot (fun i=>(s i).a) :=
 Lift.plot_map Band.a (Lift.plot_map Stamp.toBand h)
private theorem sbPlot {I:Probe} {s:I→ Slot} (h:Plot s):Plot (fun i=>(s i).b) :=
 Lift.plot_map Band.b (Lift.plot_map Stamp.toBand h)
theorem legal_mass:Lg mass:=by
 exact lF fun _ _ hr=>
   PV.div (PV.log (PV.div (legal_b.map hr) (legal_a.map hr))) (PV.log (numPlot (legal_p.map hr)))
theorem legal_Aligned:Lg Aligned:=by
 exact lF fun _ _ hr=>pF fun _ rs _ hs=>
   (((((legal_align.map (legal_a.map (hr.rP rs))).aP (legal_b.map (hr.rP rs))).aP (saPlot hs)).aP (sbPlot hs)).aP (numPlot (legal_p.map (hr.rP rs))))
set_option maxHeartbeats 1150000 in
theorem legal_OK:Lg (fun r=>OK r z):=by
 refine lF fun I R h=>?_
 have u:=legal_p.map h
 have a:=legal_a.map h
 have b:=legal_b.map h
 have w:=legal_w.map h
 have d:=legal_h.map h
 have l:Plot (fun i=>z.Has (R i).p):=by
   apply Transfer.Prog.plot_readProp
   with_reducible repeat' first | assumption | exact (lA _).plot | apply Transfer.Prog.plot_push
 have n:=(lA (0:Hy ℝ)).plot (I:=I)
 have v:=legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a<b) n a)
 exact (legal_and.map l).aP ((legal_and.map v).aP ((legal_and.map (lePlot a b)).app
   ((legal_and.map (lePlot b (PV.mul a (numPlot u)))).aP ((legal_and.map (lePlot n w)).app
   ((legal_and.map (lePlot w (lZ (z.d.v^4) I))).app
   ((legal_and.map (lePlot n d)).aP (lePlot d (lZ z.bar I))))))))
set_option maxHeartbeats 1150000 in
theorem legal_Fits:Lg (fun r=>Fits r z):=by
 refine lF fun _ _ h=>pF fun I i _ s=>?_
 have u:=h.rP i
 have a:=lZ z.slotCap I
 have l:=(legal_and.map (lePlot (sbPlot s) a)).app
   ((legal_and.map (lePlot (PV.inv (saPlot s)) a)).aP (lePlot (Lift.plot_map Stamp.t s) a))
 exact (legal_and.map ((legal_OK z).map u)).aP ((legal_and.map l).app
   ((legal_and.map ((legal_Aligned.map u).aP s)).app
     (lePlot (PV.add (legal_w.map u) (PV.mul (legal_h.map u) (sbPlot s)))
       (PV.mul (Lift.plot_map Stamp.t s) (PV.log (numPlot (legal_p.map u)))))))
theorem legal_depth:Lg (fun r=>depth r z):=by
 exact lF fun I R h=>(z.G.legal_res'.map (PV.lo (lZ z.bar I)
   (PV.hi (lZ (0:Hy ℝ) I) (legal_h.map h)))).aP (plot_proof fun i=>depthMod (R i) z)
section
def blind:(z.Vy r.w r.p).Sub :=
 (z.arc r.p r.w r.a r.b).preimage ((z.Vy r.w r.p).rollIm (r.depth z))
def chamber:z.H.Obj:=(r.blind z).quo
def panel:(HX.Hom (z.Vy r.w r.p) (r.chamber z)):=(r.blind z).proj
set_option maxHeartbeats 1150000 in
theorem legal_blind:Lg (fun r=>blind r z):=by
 exact lF fun _ _ hr=>
   ((((Hom.legal_preimage.map ((z.toSheets.legal_Vy.map (legal_w.map hr)).aP (legal_p.map hr))).aP ((z.toSheets.legal_Vy.map (legal_w.map hr)).aP (legal_p.map hr))).aP ((((z.legal_arc.map (legal_p.map hr)).aP (legal_w.map hr)).aP (legal_a.map hr)).aP (legal_b.map hr))).aP ((Obj.legal_rollIm.map ((z.toSheets.legal_Vy.map (legal_w.map hr)).aP (legal_p.map hr))).aP ((legal_depth z).map hr)))
theorem legal_chamber:Lg (fun r=>chamber r z):=by
 exact lF fun _ _ hr=>
   ((Obj.Sub.legal_quo.map ((z.toSheets.legal_Vy.map (legal_w.map hr)).aP (legal_p.map hr))).aP ((legal_blind z).map hr))
theorem legal_panel:Lg (fun r=>panel r z):=by
 exact lF fun _ _ hr=>
   ((Obj.Sub.legal_proj.map ((z.toSheets.legal_Vy.map (legal_w.map hr)).aP (legal_p.map hr))).aP ((legal_blind z).map hr))
theorem panel_surj:(r.panel z).Surjective:=(r.blind z).proj_surjective
theorem panel_ker:(r.panel z).ker=r.blind z:=by exact (r.blind z).proj_ker
end
variable {r z s}
theorem OK.has (h:r.OK z):z.Has r.p:=h.1
theorem OK.pos (h:r.OK z):0<r.a:=h.2.1
theorem OK.le (h:r.OK z):r.a≤ r.b:=h.2.2.1
theorem OK.band (h:r.OK z):r.b≤ r.a*r.p.num:=h.2.2.2.1
theorem OK.width (h:r.OK z):z.Width r.w:=by
 obtain ⟨_,_,_,_,p,u,_⟩:=h
 exact ⟨p,((B35.selfMod z.d).pow 4).of_between p u⟩
theorem OK.depth (h:r.OK z):r.depth z=z.G.res r.h:=by
 obtain ⟨_,_,_,_,_,_,p,u⟩:=h
 unfold Aperture.depth Scale.res'
 rw [max_eq_right p,min_eq_right u]
theorem depth_nonneg (r z):0≤ depth r z:=by
 rw [← z.G.res_zero]
 exact (Scale.res_le_iff z.G.mod_zero (depthMod r z)).mpr
   (AlmostLE.of_le (le_min z.gaps.2.2.1.le (le_max_left _ _)))
theorem depth_le (r z):depth r z≤ z.B:=by exact
 (Scale.res_le_iff (depthMod r z) (barMod z)).mpr (AlmostLE.of_le (min_le_left _ _))
theorem Fits.ok (h:r.Fits z s):r.OK z:=h.1
theorem Fits.live (h:r.Fits z s):z.Live s:=h.2.1
theorem Fits.aligned (h:r.Fits z s):r.Aligned s:=h.2.2.1
theorem Aligned.ratio (h:r.Aligned s):r.b/r.a=s.b/s.a:=by
 obtain ⟨k,ha,hb⟩:=h
 rw [ha,hb,mul_div_mul_right]
 intro he
 rw [he,mul_zero] at ha; exact s.a_pos.ne' ha
theorem Aligned.mass (h:r.Aligned s):r.mass=s.ell/r.p.log:=by
 unfold Aperture.mass
 rw [h.ratio]
 congr 1
 refine (ask (ad start s) _).use ?_; rintro ⟨_,s⟩; rfl
set_option maxHeartbeats 1150000 in
theorem OK.mass (h:r.OK z):0≤ r.mass∧r.mass≤1:=by
 have lo:1≤ r.b/r.a:=(le_div_iff₀ h.pos).mpr (by simpa using h.le)
 have hi:r.b/r.a≤ r.p.num :=
   (div_le_iff₀ h.pos).mpr (h.band.trans_eq (mul_comm _ _))
 have hp:0<r.p.log:=by exact r.p.log_pos
 unfold Aperture.mass
 generalize r.b/r.a=x at *
 generalize r.p=p at *
 revert lo hi hp; refine (ask (ad (ad start x) p) _).use ?_; rintro ⟨⟨_,x⟩,p⟩ lo hp hi
 exact ⟨div_nonneg (Real.log_nonneg lo) hp.le,
   (div_le_one hp).mpr (Real.log_le_log (zero_lt_one.trans_le lo) hi)⟩
end Aperture
end Square
end
end
-- Pas.Block.Interpolate
section
noncomputable section
namespace Pas
open Matrix
variable {S I R:Type*} [Ring R] [Fintype I]
lemma strand_icast [DecidableEq I] (P:Matrix S S ℤ) :
   strand I (icast R P)=Matrix.comp _ _ _ _ _ (icast (Matrix I I R) P):=by
 rw [strand_comp]
 rfl
lemma Port.interpolate_bundle [Fintype S]
   {m:ℕ} (x:Port S (Fin m))
   (F:S→ℤ→ Matrix I I R) (hF:x.Free F)
   (d:ℕ) (hd:d≤ m) (hdg:∀ s,IsMahler (d+1) (F s)) (t:ℤ) :
   let P:=strand I (icast R (x.infM (shiftM m t)))
   let D:=strand I (icast R (x.infM (passM m d)))
   (P*bundle (fun s=>F s (x.get s)))*D =
     (bundle (fun s=>F s ((x.get s:ℤ)+t))*P)*D:=by
 classical
 dsimp only
 rw [strand_icast,strand_icast,bundle_comp,bundle_comp,
   ← comp_mul,← comp_mul,← comp_mul,← comp_mul]
 rw [x.interpolate_diag F hF d hd hdg t]
end Pas
end
end
-- Pas.Cockpit.Tint
section
noncomputable section
namespace Pas
open Classical
variable {K:Type*} [Field K] {p:Nat.Primes}
def tin (w:FinEmb K p):Subring K :=
 { carrier:={x | ‖w x‖≤1},add_mem':=by
     rintro x y (hx:‖w x‖≤1) (hy:‖w y‖≤1)
     change ‖w (x+y)‖≤_
     rw [map_add]
     exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
   zero_mem':=by simp
   one_mem':=by simp
   mul_mem':=by
     rintro x y (hx:‖w x‖≤1) (hy:‖w y‖≤1)
     change ‖w (x*y)‖≤_
     rw [map_mul,norm_mul]
     exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy
   neg_mem':=by simp }
variable (w:FinEmb K p) (e:ℕ)
lemma tin_iff (x):x∈ tin w↔‖w x‖≤1:=Iff.rfl
def tinIdeal (w:FinEmb K p) (e:ℕ):Ideal (tin w) :=
 { carrier:={x | ‖w (x:K)‖≤(p.val:ℝ)⁻¹^e},add_mem':=by
     intro x y hx hy
     change ‖w ((x:K)+y)‖≤_
     rw [map_add]
     exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
   zero_mem':=by
     simp only [Set.mem_ofPred_eq,ZeroMemClass.coe_zero,map_zero,norm_zero]
     positivity
   smul_mem':=by
     intro x y hy
     change ‖w ((x:K)*y)‖≤_
     rw [map_mul,norm_mul]
     exact (mul_le_of_le_one_left (norm_nonneg _) x.prop).trans hy }
abbrev Tint (w:FinEmb K p) (e:ℕ):=tin w ⧸ tinIdeal w e
def clip (w:FinEmb K p) (e:ℕ) (x:K):Tint w e :=
 if h:x∈ tin w then Ideal.Quotient.mk _ ⟨x,h⟩ else 0
lemma clip_val (x:tin w) :
   clip w e (x:K)=Ideal.Quotient.mk _ x:=by rw [clip,dite_eq_left x.prop]
lemma clip_zero:clip w e 0=0:=(clip_val w e 0).trans (map_zero _)
lemma clip_one:clip w e 1=1:=(clip_val w e 1).trans (map_one _)
lemma clip_natCast (n:ℕ):clip w e n=n :=
 (clip_val w e n).trans (map_natCast _ n)
lemma clip_intCast (n:ℤ):clip w e n=n :=
 (clip_val w e n).trans (map_intCast _ n)
lemma tint_pow:(p.val:Tint w e)^e=0:=by
 rw [← map_natCast (Ideal.Quotient.mk (tinIdeal w e)),← map_pow,
   Ideal.Quotient.eq_zero_iff_mem]
 change ‖w ((p.val:K)^e)‖≤_
 rw [map_pow,map_natCast,norm_pow,cp_norm_p]
variable {w} {x y:K}
lemma clip_eq (hx:x∈ tin w) (hy:y∈ tin w) :
   clip w e x=clip w e y↔‖w (x-y)‖≤(p.val:ℝ)⁻¹^e:=by
 rw [clip,clip,dite_eq_left hx,dite_eq_left hy,Ideal.Quotient.eq]
 rfl
lemma clip_add (hx:x∈ tin w) (hy:y∈ tin w) :
   clip w e (x+y)=clip w e x+clip w e y:=by
 rw [clip,clip,clip,dite_eq_left hx,dite_eq_left hy,dite_eq_left (add_mem hx hy),← map_add]
 rfl
lemma clip_sub (hx:x∈ tin w) (hy:y∈ tin w) :
   clip w e (x-y)=clip w e x - clip w e y:=by
 rw [clip,clip,clip,dite_eq_left hx,dite_eq_left hy,dite_eq_left (sub_mem hx hy),← map_sub]
 rfl
lemma clip_mul (hx:x∈ tin w) (hy:y∈ tin w) :
   clip w e (x*y)=clip w e x*clip w e y:=by
 rw [clip,clip,clip,dite_eq_left hx,dite_eq_left hy,dite_eq_left (mul_mem hx hy),← map_mul]
 rfl
lemma clip_sum {ι:Type*} {f:ι→ K} (hf:∀ i,f i∈ tin w) (s:Finset ι) :
   clip w e (∑ i∈ s,f i)=∑ i∈ s,clip w e (f i):=by
 induction s using Finset.induction with
 | empty=>simp [clip_zero]
 | @insert i s hi ih=>
   rw [Finset.sum_insert hi,Finset.sum_insert hi,
     clip_add e (hf i) (sum_mem (fun i _=>hf i)),ih]
variable {I J D:Type*}
def TinMat (w:FinEmb K p) (A:Matrix I J K):Prop :=
 ∀ i j,A i j∈ tin w
lemma tinMat_iff (A:Matrix I J K):TinMat w A↔∀ i j,‖w (A i j)‖≤1:=Iff.rfl
namespace TinMat
variable {A B:Matrix I J K}
lemma zero:TinMat w (0:Matrix I J K):=fun _ _=>zero_mem _
lemma one [DecidableEq I]:TinMat w (1:Matrix I I K):=by
 intro i j; rw [Matrix.one_apply]; split
 · exact one_mem _
 · exact zero_mem _
lemma add (ha:TinMat w A) (hb:TinMat w B):TinMat w (A+B) :=
 fun _ _=>add_mem (ha ..) (hb ..)
lemma sub (ha:TinMat w A) (hb:TinMat w B):TinMat w (A-B) :=
 fun _ _=>sub_mem (ha ..) (hb ..)
lemma mul [Fintype J] {C:Matrix J D K} (ha:TinMat w A) (hc:TinMat w C) :
   TinMat w (A*C):=by
 intro i j
 rw [Matrix.mul_apply]
 exact sum_mem fun _ _=>mul_mem (ha ..) (hc ..)
end TinMat
def clipMat (w:FinEmb K p) (e:ℕ) (A:Matrix I J K):Matrix I J (Tint w e) :=
 A.map (clip w e)
lemma clipMat_apply (w:FinEmb K p) (e:ℕ) (A:Matrix I J K) (i j) :
   clipMat w e A i j=clip w e (A i j):=rfl
lemma clipMat_zero:clipMat w e (0:Matrix I J K)=0:=by ext; exact clip_zero ..
lemma clipMat_one [DecidableEq I]:clipMat w e (1:Matrix I I K)=1:=by
 ext; simp [clipMat_apply,Matrix.one_apply]; split <;> simp [clip_zero,clip_one]
variable {A B:Matrix I J K}
lemma clipMat_add (ha:TinMat w A) (hb:TinMat w B) :
   clipMat w e (A+B)=clipMat w e A+clipMat w e B:=by
 ext; exact clip_add e (ha ..) (hb ..)
lemma clipMat_sub (ha:TinMat w A) (hb:TinMat w B) :
   clipMat w e (A-B)=clipMat w e A - clipMat w e B:=by
 ext; exact clip_sub e (ha ..) (hb ..)
lemma clipMat_mul [Fintype J] {C:Matrix J D K} (ha:TinMat w A) (hc:TinMat w C) :
   clipMat w e (A*C)=clipMat w e A*clipMat w e C:=by
 ext
 rw [clipMat_apply,Matrix.mul_apply,Matrix.mul_apply,clip_sum]
 · exact Finset.sum_congr rfl fun _ _=>clip_mul e (ha ..) (hc ..)
 · exact fun _=>mul_mem (ha ..) (hc ..)
lemma clipMat_eq (ha:TinMat w A) (hb:TinMat w B) :
   clipMat w e A=clipMat w e B↔∀ i j,‖w (A i j - B i j)‖≤(p.val:ℝ)⁻¹^e:=by
 exact Matrix.ext_iff.symm.trans (forall₂_congr fun i j=>clip_eq e (ha i j) (hb i j))
end Pas
end
end
-- Pas.Cockpit.Trio
section
noncomputable section
namespace Pas
open NSA Growth
open Igneous.Freeze
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
section
variable {S:Obj.{0}} [HIdx S]
variable (b:Board S X) (g m y:Dial S X)
structure Trio:Prop where
 gun:b.Tuned g
 mast:b.Tuned m
 yaw:b.Tuned y
 gun_mast:g.Amity m
 gun_yaw:g.Amity y
 mast_yaw:m.Amity y
 gun_eq {k}:LoadsRaw k→ g k=y k*m k
 gun_zero:g 0=1
 mast_zero:m 0=1
 yaw_zero:y 0=1
 yaw_add (k l):y (k+l)=y k*y l
namespace Trio
variable {b g m y} (h:Trio b g m y)
variable {k l:(NSA.Arr S (fixed ℤ))}
include h
lemma yaw_neg (x):y (-x)=(y x)⁻¹:=by
 rw [eq_inv_iff_mul_eq_one,← h.yaw_add,neg_add_cancel,h.yaw_zero]
lemma yaw_sub (x z):y (x-z)=y x/y z:=by
 rw [sub_eq_add_neg,h.yaw_add,h.yaw_neg,div_eq_mul_inv]
lemma gun_eq' (hk:LoadsRaw k):g k=m k*y k:=by
 rw [h.gun_eq hk,(h.mast_yaw hk hk).eq]
lemma gun_mul (hk:LoadsRaw k) (hl:LoadsRaw l) :
   g k*g l=y (k+l)*(m k*m l):=by
 rw [h.gun_eq hk,h.gun_eq hl,mul_assoc,(h.mast_yaw hk hl).left_comm,h.yaw_add,mul_assoc]
lemma move_zero {n} (x:HP S (HFin n)):b.move g x 0=1:=by
 rw [Board.move_eq,smul_zero,h.gun_zero,one_mul,h.gun.toFueled.wheel_zero]
end Trio
end
variable {z:Archive} {k:Steps z}
lemma LoadsRaw.tunable (h:LoadsRaw k):Tunable k :=
 fun i=>by
   obtain ⟨n,e⟩:=h i
   have k:=K36.cap (K36.pow (Grow.scale_self pasFuel) n)
     (ScaleSeq.Q_gap (show 25000000<80000000 by decide)) (ScaleSeq.Q_pos _)
   rw [abs_of_pos (show 0<Igneous.shearBase from (Igneous.expU_large _).1)] at e
   exact e.trans ((mul_comm ..).le.trans (mul_le_mul_of_nonneg_left k.le (Igneous.expU_large _).1.le))
lemma LoadsRaw.safe_rock (h:LoadsRaw k) (T:Torch z):Safe (T.rock k) :=
 T.rock_safe h.tunable
lemma LoadsRaw.safe_flag (h:LoadsRaw k) (T:Torch z):Safe (uniform (T.flag k)) :=
 T.flag_safe h.tunable
def Harmonic (P:zMat z.Spect) (u v:Swarm z):Prop :=
 ∀ i j,P i j≠0→∀ σ,u σ j=v σ i
variable {P:zMat z.Spect} {l:Steps z} (T:Torch z)
lemma Fits.harmonic_rock (h:Fits P k l):Harmonic P (T.rock k) (T.rock l):=by
 intro i j hij σ
 rw [T.rock_apply,T.rock_apply,h i j hij]
lemma Fits.harmonic_flag (h:Fits P k l):Harmonic P (uniform (T.flag k)) (uniform (T.flag l)):=by
 intro i j hij σ
 rw [uniform_apply,uniform_apply,T.flag_apply,T.flag_apply,h i j hij]
lemma Fits.harmonic_pivot (h:Fits P k l):Harmonic P (T.pivot k) (T.pivot l):=by
 intro i j hij σ
 rw [T.pivot_apply,T.pivot_apply,h i j hij]
structure Rigged (b:Board z.Spect X) (f:Swarm z→ X.Aut):Prop where
 fuel:b.Fueled
 one:f 1=1
 mul {u v}:Safe u→ Safe v→ Safe (u*v)→ f (u*v)=f u*f v
 commute {u v}:Safe u→ Safe v→ Commute (f u) (f v)
 fits {P u v}:LoadsMat P→ Safe u→ Safe v→ Harmonic P u v→
   SemiconjBy (b.seat P) (f u).hom (f v).hom
lemma Rigged.trio {b:Board z.Spect X} {f} (h:Rigged b f)
   (g m y:Dial z.Spect X) (hg:∀ x,g x=f (T.rock x))
   (hm:∀ x,m x=f (uniform (T.flag x)))
   (hy:∀ x,y x=f (T.pivot x)) :
   Trio b g m y where
 gun:=⟨h.fuel,
   fun k l hk hl=>by rw [hg,hg]; exact h.commute (hk.safe_rock T) (hl.safe_rock T),
   fun hp hk hl r=>by rw [hg,hg]; exact h.fits hp (hk.safe_rock T) (hl.safe_rock T) (r.harmonic_rock T)⟩
 mast:=⟨h.fuel,
   fun k l hk hl=>by rw [hm,hm]; exact h.commute (hk.safe_flag T) (hl.safe_flag T),
   fun hp hk hl r=>by rw [hm,hm]; exact h.fits hp (hk.safe_flag T) (hl.safe_flag T) (r.harmonic_flag T)⟩
 yaw:=⟨h.fuel,
   fun k l _ _=>by rw [hy,hy]; exact h.commute (T.pivot_safe _) (T.pivot_safe _),
   fun hp _ _ r=>by rw [hy,hy]; exact h.fits hp (T.pivot_safe _) (T.pivot_safe _) (r.harmonic_pivot T)⟩
 gun_mast _ _ hk hl:=by rw [hg,hm]; exact h.commute (hk.safe_rock T) (hl.safe_flag T)
 gun_yaw _ _ hk _:=by rw [hg,hy]; exact h.commute (hk.safe_rock T) (T.pivot_safe _)
 mast_yaw _ _ hk _:=by rw [hm,hy]; exact h.commute (hk.safe_flag T) (T.pivot_safe _)
 gun_eq hk:=by rw [hg,hy,hm]; exact h.mul (T.pivot_safe _) (hk.safe_flag T) (hk.safe_rock T)
 gun_zero:=by rw [hg,T.rock_zero,h.one]
 mast_zero:=by rw [hm,T.flag_zero,show uniform (1:Vibe z)=1 by simp -failIfUnchanged only [read_impl,readProp_impl,readType_impl,push_impl]; rfl]; exact h.one
 yaw_zero:=by rw [hy,T.pivot_zero,h.one]
 yaw_add k l:=by
   rw [hy,T.pivot_add,hy,hy]
   exact h.mul (T.pivot_safe _) (T.pivot_safe _) (T.pivot_add k l ▸ T.pivot_safe _)
end Pas
end
end
-- Pas.Rhythm.Tag
section
noncomputable section
namespace Pas
variable {K:Type} [Field K] {p:Nat.Primes}
def SamePrime (v w:FinEmb K p):Prop:=∀ x,‖v x‖=‖w x‖
variable [NumberField K]
def verticalAt (v:FinEmb K p) (σ:Gal(K/ℚ)):FinEmb K p :=
 v.comp (σ:K→+* K)
lemma verticalAt_apply (v:FinEmb K p) (σ:Gal(K/ℚ)) (x:K) :
   verticalAt v σ x=v (σ x):=rfl
def tag (v:FinEmb K p) (j:ℤ) (σ:Gal(K/ℚ)):Gal(K/ℚ) :=
 frobeniusAt v^(-j)*σ
lemma tag_zero (v:FinEmb K p) (σ:Gal(K/ℚ)):tag v 0 σ=σ:=by simp [tag]
lemma tag_add (v:FinEmb K p) (i j:ℤ) (σ:Gal(K/ℚ)) :
   tag v (i+j) σ=tag v i (tag v j σ):=by
 rw [tag,neg_add,zpow_add,mul_assoc]
 rfl
lemma tag_raise (v:FinEmb K p) (k:ℕ) (σ:Gal(K/ℚ)) :
   tag v (-(k:ℤ)) σ=frobeniusAt v^k*σ:=by simp [tag]
variable [IsGalois ℚ K] [PlaceAPI]
lemma frob_pow_norm (v:FinEmb K p) (k:ℤ) (x:K) :
   ‖v ((frobeniusAt v^k) x)‖=‖v x‖:=by
 induction k using Int.induction_on with
 | zero=>simp
 | succ k ih=>
   rw [add_comm,zpow_add,zpow_one,AlgEquiv.mul_apply,PlaceAPI.frobeniusAt_norm,ih]
 | pred k ih=>
   rw [← PlaceAPI.frobeniusAt_norm v ((frobeniusAt v^_) x),
     ← AlgEquiv.mul_apply,sub_eq_neg_add,zpow_add,← mul_assoc,zpow_neg,zpow_one,
     mul_inv_cancel,one_mul,ih]
lemma same_tag (v:FinEmb K p) (j:ℤ) (σ:Gal(K/ℚ)) :
   SamePrime (verticalAt v (tag v j σ)) (verticalAt v σ) :=
 fun x=>frob_pow_norm _ (-j) (σ x)
lemma SamePrime.frob {v w:FinEmb K p} (h:SamePrime v w) (hp:Unram K p) :
   frobeniusAt v=frobeniusAt w:=by
 refine PlaceAPI.eq_frobeniusAt hp (fun x hx=>?_)
 rw [← map_pow,← map_sub,← h,map_sub,map_pow]
 exact PlaceAPI.frobeniusAt_spec v x (by rwa [h])
lemma frob_vertical (v:FinEmb K p) (σ:Gal(K/ℚ)) (hp:Unram K p) :
   frobeniusAt (verticalAt v σ)=σ⁻¹*frobeniusAt v*σ:=by
 refine (PlaceAPI.eq_frobeniusAt hp (fun x hx=>?_)).symm
 simpa [verticalAt_apply] using PlaceAPI.frobeniusAt_spec v (σ x) hx
lemma inv_tag_step (v:FinEmb K p) (j:ℤ) (σ:Gal(K/ℚ)) (hp:Unram K p) :
   (tag v (j+1) σ)⁻¹=frobeniusAt (verticalAt v σ)*(tag v j σ)⁻¹:=by
 rw [frob_vertical _ _ hp,tag,neg_add,zpow_add,zpow_neg,zpow_neg,zpow_one,
   mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,tag,zpow_neg,mul_inv_rev,inv_inv]
 group
end Pas
end
end
-- Pool.Dilation
section
noncomputable section
namespace HX.CutMap
open NSA Growth HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κD:HX.Sig G} {D:HX G κD} {V:C.Obj} {W:D.Obj}
structure Dilation (f:CutMap V W) (d:G.R):Prop where
 nonneg:0≤ d
 leak (U T:V.Sub) :
   (f U).leak (f T)/W.volumeUnit≤ d*(U.leak T/V.volumeUnit)
namespace Dilation
variable {f:CutMap V W} {d:G.R} (h:Dilation f d)
include h
variable (X Y:V.Flag)
theorem nowe (t:G.R) :
   (f.map X).nowe (f.map Y) t≤ d*X.nowe Y t:=by
 rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,← f.map_shift]
 rw [Flag.over_layer,Flag.over_layer,← Piece.integral_div,← Piece.integral_div,← Piece.integral_smul]
 apply Piece.integral_le
 intro s
 rw [Piece.div_val,Piece.smul_val,Piece.div_val,Flag.overDensity_val,Flag.overDensity_val]
 simp only [CutMap.cut_map]
 exact h.leak _ _
theorem nd₁ :
   (f.map X).nd₁ (f.map Y)≤ d*X.nd₁ Y:=by
 simpa only [Flag.nowe,Arena.Pt.d₁,Flag.nd₁,mul_add]
   using add_le_add (h.nowe X Y 0) (h.nowe Y X 0)
theorem ntail_sq (t:G.R) :
   (f.map X).ntail (f.map Y) t^2≤ d*X.ntail Y t^2 :=
 Arena.Pt.tail_sq_le_of_owe_le_mul _ _ _ _ h.nonneg _ (fun _ _=>h.nowe ..)
theorem nd_sq :
   (f.map X).nd (f.map Y)^2≤ d*X.nd Y^2 :=
 Arena.Pt.d_sq_le_of_owe_le_mul _ _ _ _ h.nonneg
   (fun _ _=>h.nowe ..) (fun _ _=>h.nowe ..)
theorem dim_upper (U:V.Sub) :
   (f U).dim/W.volumeUnit≤ d*(U.dim/V.volumeUnit):=by
 simpa [f.bot] using h.leak U ⊥
theorem dim_lower (U:V.Sub) :
   (W.dim - (f U).dim)/W.volumeUnit≤ d*((V.dim - U.dim)/V.volumeUnit):=by
 simpa [Sub.leak,f.top] using h.leak ⊤ U
theorem dim (U:V.Sub) (w:W.volumeUnit=W.dim) :
   |(f U).dim/W.volumeUnit - U.dim/V.volumeUnit|≤ d-1:=by
 have a:=h.dim_upper U
 have b:=h.dim_lower U
 have u:V.dim/V.volumeUnit≤1 :=
   (div_le_one V.volumeUnit_pos).mpr V.dim_le_volumeUnit
 have l:0≤ U.dim/V.volumeUnit:=div_nonneg U.dim_nonneg V.volumeUnit_pos.le
 have r:U.dim/V.volumeUnit≤1 :=
   (div_le_one V.volumeUnit_pos).mpr (U.dim_le.trans V.dim_le_volumeUnit)
 rw [sub_div,←w,div_self W.volumeUnit_pos.ne',sub_div] at b
 generalize (f U).dim/W.volumeUnit=x,U.dim/V.volumeUnit=y,V.dim/V.volumeUnit=m at *
 have n:=h.nonneg
 have:1≤ d:=by nlinarith [mul_le_mul_of_nonneg_left u n]
 rw [abs_le]
 constructor <;> nlinarith
end Dilation
end HX.CutMap
end
end
-- Torque.Ink.Potential
section
noncomputable section
section
open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
namespace Square.Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X:C.Obj} {X':HPrime→ H.Obj} {a:W.Bundle X X'}
 {φ:X.Sub→ G.R}
structure Waives (a:W.Bundle X X') (φ:X.Sub→ G.R):Prop where
 legal:Lg φ
 penalty (I:NSA.Obj.{3}) (x:I→ X.Sub):Richly x→ Penalty (fun i=>φ (x i))
 mod (U):t.r.Mod (φ U)
 close {U V}:t.r.Tiny (U.delta V)→ t.r.Tiny (φ U - φ V)
 waive (U V) :
   φ (U⊓V)+φ (U⊔V) - (φ U+φ V)≤ a.rebate a (Hom.id X) U V
variable [C.Compact] [W.Graded]
open scoped HX.Sizes
set_option maxHeartbeats 1000000 in
private theorem reclip_waived (w:Waives a φ) :
   ∃ f,LiftSpec t.h f t.fast.rate∧
     ∀ U,let diff:=f U - a.clip U t.fast+φ U;
          t.r.Mod diff∧(t.r.Mod (a.d U)→ t.r.Tiny diff):=by
 have lx:Lg X':=a.legal_hot
 have lφ:Lg φ:=w.legal
 let score (U V:X.Sub):=a.mark V - t.fast.rate*U.delta V - φ V
 have ls:Lg score:=by
   refine lF fun _ _ h=>pF fun I r _ k=>?_
   exact (Scale.legal_sub.map ((((((legal_score I).aP (lA X I)).aP (lx I)).app
     (lA a I)).aP (h.rP r)).aP k |>.aP (lA t.fast I))).aP (lφ.map k)
 have choose {J:NSA.Obj} [Testable J] (U:J→ X.Sub) (lu:Lg U) :
     ∃ v:J→ X.Sub, Lg v∧∀ i V,score (U i) V≤ score (U i) (v i):=by
   have hx:Lg (fun _:J=>X):=lF fun _ _ _=>lA X _
   have hy:Lg (fun _:J=>X'):=lF fun _ _ _=>a.legal_hot _
   have ha:Lg (fun _:J=>a):=lF fun _ _ _=>lA a _
   have hk:Lg (fun _:J=>t.fast):=lF fun _ _ _=>lA t.fast _
   refine (stocked_sub (fun _:J=>X) hx).max (fun i V=>score (U i) V) ?_
   intro I r hr V hv
   exact (reward_score (hx.petit.pull r hr) (hy.petit.pull r hr) (ha.petit.pull r hr)
     (Sub.rich_petit (hx.petit.pull r hr) (lu.petit.pull r hr)) hv (hk.petit.pull r hr)).sub_penalty
     (w.penalty I V hv)
 have family {J:NSA.Obj.{3}} [Testable J] (U:J→ X.Sub) (lu:Lg U) :
     ∃ v:J→ X.Sub, Lg v∧∀ i V,score (U i) V≤ score (U i) (v i):=by
   have hx:Lg (fun _:J=>X):=lF fun _ _ _=>lA X _
   have hy:Lg (fun _:J=>X'):=lF fun _ _ _=>a.legal_hot _
   have ha:Lg (fun _:J=>a):=lF fun _ _ _=>lA a _
   have hk:Lg (fun _:J=>t.fast):=lF fun _ _ _=>lA t.fast _
   refine (stocked_sub (fun _:J=>X) hx).max (fun i V=>score (U i) V) ?_
   intro I r hr V hv
   exact (reward_score (hx.petit.pull r hr) (hy.petit.pull r hr) (ha.petit.pull r hr)
     (Sub.rich_petit (hx.petit.pull r hr) (lu.petit.pull r hr)) hv (hk.petit.pull r hr)).sub_penalty
     (w.penalty I V hv)
 have best (U):∃ V,∀ V',score U V'≤ score U V:=by
   obtain ⟨v,_,h⟩:=choose (fun _:fixed Unit=>U) (lF fun _ _ _=>lA U _)
   exact ⟨_,h (std ())⟩
 let f (U):=score U (best U).choose
 have le (U V):a.mark V - t.fast.rate*U.delta V - φ V≤ f U :=
   (best U).choose_spec V
 have att (U):∃ V,f U=a.mark V - t.fast.rate*U.delta V - φ V :=
   ⟨_,rfl⟩
 have lf:Lg f:=by
   (apply lF; intro I U lu)
   obtain ⟨v,lv,h⟩:=family U lu.asLegal
   rw [show (fun i=>f (U i))=fun i=>score (U i) (v i)
     from funext fun i=>le_antisymm (h i _) (le ..)]
   exact (ls.map lu).aP ((lv I).aP (plot_id I))
 have gap:=t.gaps
 have afford {U V} (h:f U=a.mark V - t.fast.rate*U.delta V - φ V) :
     t.h.Mod (a.mark V):=by
   obtain ⟨W,b⟩:=a.best U t.fast
   apply D37.mid (x:=a.clip U t.fast - φ W+φ V) (z:=max (a.mark V) 0) _
     ((a.mark_upper V).mono gap.2.1.le) _ (le_max_left ..)
   · exact ((a.mod_clip U t.fast).sub ((w.mod W).mono gap.2.1.le)).add ((w.mod V).mono gap.2.1.le)
   · linarith only [h,b.clip,le U W,mul_nonneg t.fast.nonneg (U.delta_nonneg V)]
 have spec:=a.liftSpec
 refine ⟨f,⟨spec.mono,lf,?_,?_,spec.nonneg,spec.bound⟩,?_⟩
 · intro U V
   obtain ⟨R,hr⟩:=att U
   obtain ⟨S,hs⟩:=att V
   have i_image (Z:X.Sub):(Hom.id X).image Z=Z:=by apply Sub.ext; intro x; simp [Hom.mem_image]
   have i_pre (Z:X.Sub):(Hom.id X).preimage Z=Z:=by apply Sub.ext; intro x; simp
   have g:=Graded.grade_mark a.arrow_id R S (afford hr) (afford hs)
   have d:=mul_le_mul_of_nonneg_left ((Hom.id X).delta_stop_pass U R V S) t.fast.nonneg
   rw [mul_add,mul_add] at d
   simp only [Hom.stop,Hom.pass,i_image,i_pre] at g d
   apply (C38.pass gap.2.2.le).mpr
   apply B35.move g
   change (f U+f V - (f (U⊓V)+f (U⊔V))).val≤
     (a.mark R+a.mark S+a.rebate a (Hom.id X) R S - (a.mark (R⊓S)+a.mark (R⊔S))).val
   apply Scale.R.val_le.mpr
   linarith only [hr,hs,d,w.waive R S,le (U⊓V) (R⊓S),le (U⊔V) (R⊔S)]
 · have lip (U V):f U - f V≤ t.fast.rate*V.delta U:=by
     obtain ⟨R,hr⟩:=att U
     linarith only [hr,le V R,mul_le_mul_of_nonneg_left (V.delta_triangle U R) t.fast.nonneg]
   intro U V
   have h:=lip U V
   rw [V.delta_comm] at h
   change |f U - f V|≤_*U.delta V
   exact abs_sub_le_iff.mpr ⟨h,lip V U⟩
 · intro U
   obtain ⟨R,hr⟩:=att U
   obtain ⟨S,bs⟩:=a.best U t.fast
   have hi:f U+φ R≤ a.clip U t.fast:=by nlinarith [a.le_clip U R t.fast]
   have lo:a.clip U t.fast - φ S≤ f U:=by nlinarith [bs.clip,le U S]
   refine ⟨D37.mid (x:=φ U - φ S) (z:=φ U - φ R)
     ((w.mod U).sub (w.mod S)) ((w.mod U).sub (w.mod R)) (by linarith only [lo]) (by linarith only [hi]),?_⟩
   intro m
   have ur:t.r.Tiny (U.delta R):=by
     unfold d at m
     rw [Scale.R.val_sub] at m
     have mc:=m.add (a.clip_bot_mod t.fast)
     rw [sub_add_cancel] at mc
     have small:t.r.Mod ((G.res t.h.v).val*(U.delta R).val):=by
       apply D37.md (x:=G.res t.h.v*U.delta R) (y:=max (a.mark R) 0-a.clip U t.fast+φ S-φ R)
         ((((a.mark_upper R).sub mc).add (w.mod S)).sub (w.mod R))
       · exact mul_nonneg t.fast.nonneg (U.delta_nonneg R)
       · rw [Roof.rate_fast] at hr; linarith only [lo,hr,le_max_left (a.mark R) 0]
     intro big
     have j:t.r.Mod (G.res t.h.v).val:=by
       simpa only [Scale.Mod,mul_one] using (Grow.mul (Grow.refl (G.res t.h.v).val) big).trans small
     have d:G.Tiny (t.h.v - (G.res t.h.v).val):=G.res_approx t.gaps.2.2.le
     apply t.gaps.2.1.not_ge
     change t.r.Mod t.h.v
     simpa only [sub_add_cancel] using (d.mono (t.gaps.2.1.le.trans t.gaps.2.2.le)).mod.add j
   have p:=w.close ur
   have q:=w.close (bs.close m)
   apply Grow.trans_much _ (p.abs.add q.abs)
   apply Grow.of_abs_le
   refine le_trans ?_ (le_abs_self _)
   apply abs_le.mpr
   have h1:=Scale.R.val_le.mpr hi
   have h2:=Scale.R.val_le.mpr lo
   simp only [Scale.R.val_sub,Scale.R.val_add] at h1 h2 ⊢
   constructor <;> linarith only [h1,h2,
     le_abs_self ((φ U).val - (φ R).val),neg_le_abs ((φ U).val - (φ S).val),
     abs_nonneg ((φ U).val - (φ R).val),abs_nonneg ((φ U).val - (φ S).val)]
set_option maxHeartbeats 950000 in
theorem Waives.add (w:Waives a φ)
   {F H':X.Flag} (ff:F.Fits t.r) (fh:H'.Fits t.r)
   (af:t.r.Mod (a.dg F)) (ah:t.r.Mod (a.dg H'))
   (asum:t.r.Mod (a.dg (F+H'))) :
   lP (G.res t.r.v) (a.dg F - F.lift φ+(a.dg H' - H'.lift φ)) (
         a.dg (F+H') - (F+H').lift φ):=by
 obtain ⟨f,s,gap⟩:=reclip_waived w
 have lx:Lg X':=a.legal_hot
 have lf:Lg f:=s.legal_f
 have lp:Lg φ:=w.legal
 have gaps:=t.gaps
 have rh:=gaps.2.1.le
 have q:=rh.trans gaps.2.2.le
 have bridge {V:X.Flag} (h:V.Fits t.r) (m:t.r.Mod (a.dg V)) :
     eP (G.res t.r.v) (V.lift f) (a.dg V - V.lift φ):=by
   obtain ⟨b,p,l,u⟩:=h.bound
   refine spend_abs le_rfl q (a.reserve V (-b) b (l.neg.mono q) (l.mono q))
     (a.mod_reserve u (neg_le_self p) m l.neg l) ?_
   intro c pc big
   have diff (U):lP (G.res t.r.v) (|f U - a.clip U t.fast+φ U|) (
         c*(a.cap - a.d U)):=by
     by_cases m:t.r.Mod (a.d U)
     · apply (C38.pass q).mpr
       exact B35.bound ((gap U).2 m).abs
         (sub_le_self _ (D37.lo (mul_nonneg pc.le (sub_nonneg.mpr (a.d_le_cap U)))))
     · apply (C38.pass q).mpr
       apply B35.le
       apply le_of_not_ge
       intro bad
       have k:=(gap U).1
       have d:=Grow.mul big (Grow.refl (a.cap-a.d U))
       rw [one_mul] at d
       have n:t.r.Mod (a.cap-a.d U:G.R):=Grow.trans ((C38.changeG q).mp d)
         (B35.down k.abs (D37.lo (mul_nonneg pc.le (sub_nonneg.mpr (a.d_le_cap U)))) bad)
       exact m (by simpa only [Scale.R.val_sub,sub_sub_cancel] using a.mod_cap.sub n)
   have eq (U):a.clip U t.fast=a.d U+a.clip ⊥ t.fast:=by unfold d; ring
   have lk:Lg (fun x=>a.cap - a.d (V.cut x)) :=
     lF fun _ _ y=>(Scale.legal_sub.map (lA a.cap).plot).aP ((a.lc38 V t.fast).map y)
   unfold reserve dg
   constructor
   all_goals
     rw [Flag.lift_layer _ _ lf,Flag.lift_layer _ _ (a.ld38 t.fast),Flag.lift_layer _ _ lp,
       lineInt_layer _ _ _ _ _ lk,← Piece.integral_smul,← Piece.integral_sub,← Piece.integral_add]
     with_reducible_and_instances apply Piece.Layer.both
     intro r
     simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.add_val,Piece.sub_val,Piece.smul_val,Piece.window_val]
   all_goals
     split
     · right
       refine ⟨?_,C38.interval q l.neg l ‹_∧_›⟩
       have z:t.r.Mod (a.d ((0:X.Flag).cut r)):=by
         rw [Flag.cut_zero]
         split
         · rw [d_top]; exact a.mod_vol _
         · rw [d_bot,Scale.R.val_zero]; exact t.r.mod_zero
       have v:=(C38.pass q).mp (diff (V.cut r))
       have zero:=(gap _).2 z
       have e1:=congrArg Scale.R.val (eq (V.cut r))
       have e2:=congrArg Scale.R.val (eq ((0:X.Flag).cut r))
       have y:=Scale.R.val_le.mpr (le_abs_self (f (V.cut r)-a.clip (V.cut r) t.fast+φ (V.cut r)))
       have w':=Scale.R.val_le.mpr (neg_le_abs (f (V.cut r)-a.clip (V.cut r) t.fast+φ (V.cut r)))
       apply (C38.pass q).mpr
       first
       | apply B35.combine v (B35.bound (a:=0) (b:=(f ((0:X.Flag).cut r)-a.clip ((0:X.Flag).cut r) t.fast+φ ((0:X.Flag).cut r)).val) zero.neg (by rw [zero_sub]))
         simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_neg] at e1 e2 y w' ⊢
         linarith only [e1,e2,y,w']
       | apply B35.combine v (B35.bound (b:=0) zero (by rw [sub_zero]))
         simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_neg] at e1 e2 y w' ⊢
         linarith only [e1,e2,y,w']
     · have e:V.cut r=(0:X.Flag).cut r:=by
         rw [Flag.cut_zero]
         split
         · exact u.low (by grind)
         · exact u.high (by grind)
       left; simp [e]
 have k:=(C38.pass gaps.2.2.le).mp (s.add (ff.up rh) (fh.up rh))
 have x:=(C38.same q).mp (bridge ff af)
 have y:=(C38.same q).mp (bridge fh ah)
 have z:=(C38.same q).mp (bridge (ff.add fh) asum)
 exact (C38.pass q).mpr (B35.seq (B35.plus (B35.right le_rfl x) (B35.right le_rfl y))
   (B35.seq (B35.weaken rh k) (B35.left le_rfl z)))
end Square.Curve.Bundle
end
end
end
-- WFlags.Home
section
noncomputable section
section
open NSA Growth Tally HX HX.Obj
namespace Square.Station
variable (z:Station)
variable (s:Slot) (p:HPrime) (m:Mode)
abbrev dyHome (F:(z.X s).Flag):(z.Y s p m).Flag :=
 (z.home s m).dy p F
set_option maxHeartbeats 505000 in
lemma legal_dyHome:Lg z.dyHome:=by
 refine lF fun _ _ s=>pF fun _ r _ p=>pF fun _ u _ m=>
   pF fun I v _ f=>?_
 have i:=((s.rP r).rP u).rP v
 have j:=m.rP v
 exact ((((((Curve.Bundle.legal_dy (W:=z.curve)).map (z.legal_X.map i)).aP (pF fun _ l _ h=>((z.legal_Y.map (i.rP l)).aP h).aP (j.rP l))).app
   ((z.legal_home.map i).aP j)).aP (plot_proof _)).aP ((p.rP u).rP v)).aP f
variable {s p}
lemma cut_dyHome (hp:z.Has p) (F:(z.X s).Flag) (r) :
   (z.dyHome s p m F).cut r=z.paint s p m (F.cut r) :=
 (z.home s m).cut_dy hp _ _
lemma slot_dy {M:Swatch} (hs:z.Live s) (hp:z.Has p) (hm:z.Valid (M p))
   (x) (F:(z.X s).Flag) :
   (z.slot s x M).dy p F=z.dyHome s p (M p) F:=by
 apply Obj.Flag.ext; intro r
 rw [(z.slot s x M).cut_dy hp,z.slot_red hs hp x hm,z.cut_dyHome (M p) hp]
end Square.Station
end
end
end
-- Weave.Arcs
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
def resCutMap {s t:Slot} (hs:z.Live s) (ht:t≤ s) :
   CutMap (z.X s) (z.X t) where
 toFun:=(z.res s t).image
 mono:=fun _ _=>Hom.image_mono _
 bot:=Hom.image_bot _
 top:=(z.res_surj hs ht).range
 legal:=((Hom.legal_image.aP (lA _)).aP (lA _)).aP (lA (z.res s t))
set_option maxHeartbeats 505000 in
theorem legal_resCutMap:Lg (@resCutMap z):=by
 refine lF fun _ _ s=>pF fun _ r _ t=>pF fun _ u _ _=>pF fun _ v _ _=>?_
 have i:=((s.rP r).rP u).rP v
 have j:=(t.rP u).rP v
 exact ((Hom.legal_image.map (z.legal_X.map i)).aP (z.legal_X.map j)).aP ((z.legal_res.map i).aP j)
open Classical in
def arcFlags (s t:Slot) (X:(z.X s).Flag):(z.X t).Flag :=
 if h:z.Live s∧t≤ s then (z.resCutMap h.1 h.2).map X else 0
set_option maxHeartbeats 505000 in
theorem legal_arcFlags:Lg z.arcFlags:=by
 classical
 refine lF fun _ _ s=>pF fun _ r _ t=>pF fun I u _ f=>?_
 have i:=(s.rP r).rP u
 have j:=t.rP u
 have a:=lZ z.slotCap I
 have b:=Lift.plot_map Stamp.toBand i
 have le {x y:I→ Hy ℝ} (p:Plot x) (q:Plot y):Plot (fun i=>x i≤ y i) :=
   legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤ b) p q)
 have h:=(legal_and.map (le (Lift.plot_map Band.b b) a)).app
   ((legal_and.map (le (PV.inv (Lift.plot_map Band.a b)) a)).aP (le (Lift.plot_map Stamp.t i) a))
 have g:=legal_truth.map (Lift.plot_map₂ (fun a b:Stamp=>a≤ b) j i)
 unfold arcFlags
 refine plot_dite ((legal_and.map h).aP g) (pF fun _ k e _=>?_)
   (pF fun _ k _ _=>Obj.Flag.legal_zero.map (z.legal_X.map (j.rP k)))
 have p:=i.rP k
 have q:=j.rP k
 exact (((CutMap.legal_map.map (z.legal_X.map p)).aP (z.legal_X.map q)).app
   ((((z.legal_resCutMap.map p).aP q).aP (plot_proof fun i=>(e i).1)).app
     (plot_proof fun i=>(e i).2))).aP (f.rP k)
variable {s t:Slot}
theorem arcFlags_eq (hs:z.Live s) (ht:t≤ s) :
   z.arcFlags s t=(z.resCutMap hs ht).map :=
 funext fun _=>dite_eq_left ⟨hs,ht⟩
theorem cut_arcFlags (hs:z.Live s) (ht:t≤ s) (X:(z.X s).Flag) (x:(fixed ℝ)) :
   (z.arcFlags s t X).cut x=(z.res s t).image (X.cut x):=by
 rw [z.arcFlags_eq hs ht]; rfl
end Station
end Square
end
end
-- Weave.Intervals
section
noncomputable section
namespace Square
open NSA Growth NSA.Pin35
namespace IntervalBudget
private theorem ordinary {I:Type*} (s:Finset I) (y w t:I→ℝ)
   (e a b:ℝ) (hab:a≤ b+e)
   (first:∀ i∈ s,w i≤ t i - a+e)
   (pair:∀ i∈ s,∀ j∈ s,i≠j→ y j≤ y i→ w i≤ t i - t j+e)
   (cap:∀ i∈ s,t i≤ b+e) :
   ∑ i∈ s,w i≤ b - a+(s.card+1:ℝ)*e:=by
 classical
 induction s using Finset.strongInductionOn generalizing a with
 | _ s ih=>
   rcases s.eq_empty_or_nonempty with h|h
   · subst s; simp; linarith
   obtain ⟨j,jm,m⟩:=s.exists_min_image y h
   have sub:=Finset.erase_ssubset jm
   have recu:=ih _ sub (t j) (cap j jm)
     (by
       intro i l
       obtain ⟨ne,im⟩:=Finset.mem_erase.mp l
       exact pair i im j jm ne (m i im))
     (fun i l k n=>pair i (sub.1 l) k (sub.1 n))
     (fun i l=>cap i (sub.1 l))
   rw [←s.add_sum_erase w jm,←Finset.card_erase_add_one jm,Nat.cast_add,Nat.cast_one]
   linarith only [recu,first j jm]
variable {I:Obj} [Testable I] {g G:Scale} {a b:(fixed ℝ)}
open NSA.Transfer NSA.ShelfModel NSA.Lift Filter
omit [Testable I] in
set_option maxHeartbeats 520000 in
private theorem counted (s:HFinset I) (y w t:Arr I (fixed ℝ))
   (a b e:Hy ℝ) (m:a≤ b+e) (f:∀ i∈ s,w i≤ t i - a+e)
   (p:∀ i∈ s,∀ j∈ s,i≠j→ y j≤ y i→ w i≤ t i - t j+e)
   (h:∀ i∈ s,t i≤ b+e) :
   hsumOn s w≤ b - a+((HFinset.card s:Hy ℝ)+1)*e:=by
 obtain ⟨j,ι,hi⟩:=exists_rep_hy I
 obtain ⟨r,S,hs⟩:=(rep_hFinset hi).exists_rep s
 obtain ⟨u,Y,hy⟩:=(rep_arr (hi.reidx r) (rep_std _ ℝ)).exists_rep y
 obtain ⟨v,W,hw⟩:=(rep_arr ((hi.reidx r).reidx u) (rep_std _ ℝ)).exists_rep w
 obtain ⟨d,T,ht⟩:=(rep_arr (((hi.reidx r).reidx u).reidx v) (rep_std _ ℝ)).exists_rep t
 obtain ⟨k,A,ha⟩:=(rep_std d.stage ℝ).exists_rep a
 obtain ⟨l,B,hb⟩:=(rep_std k.stage ℝ).exists_rep b
 obtain ⟨n,E,he⟩:=(rep_std l.stage ℝ).exists_rep e
 have i:=((((((hi.reidx r).reidx u).reidx v).reidx d).reidx k).reidx l).reidx n
 have s':=(((((hs.reidx u).reidx v).reidx d).reidx k).reidx l).reidx n
 have y':=((((hy.reidx v).reidx d).reidx k).reidx l).reidx n
 have w':=(((hw.reidx d).reidx k).reidx l).reidx n
 have t':=((ht.reidx k).reidx l).reidx n
 have a':=(ha.reidx l).reidx n
 have b':=hb.reidx n
 let D j:=d (k (l (n j)))
 let P j:=S (u (v (D j)))
 let R j:=T (k (l (n j)))
 let Z j:=W (D j)
 let F j:=Y (v (D j))
 have e1:=(ple a' (pa b' he)).mp m
 have e2:=(tr_all _ _ (fun x=>x∈ s→ w x≤ t x - a+e)
   (fun j x=>x∈ P j→ Z j x≤ R j x - A (l (n j))+E j) i (by
     intro x q X hx
     exact tr_arrow _ _ _ _ (HFinset.rep_mem (i.reidx q) (s'.reidx q) hx)
       (ple (rep_ieval (i.reidx q) (rep_std _ ℝ) (w'.reidx q) hx)
         (pa (ps (rep_ieval (i.reidx q) (rep_std _ ℝ) (t'.reidx q) hx) (a'.reidx q)) (he.reidx q))))).mp f
 have e3:=(tr_all _ _ (fun x=>x∈ s→ t x≤ b+e)
   (fun j x=>x∈ P j→ R j x≤ B (n j)+E j) i (by
     intro x q X hx
     exact tr_arrow _ _ _ _ (HFinset.rep_mem (i.reidx q) (s'.reidx q) hx)
       (ple (rep_ieval (i.reidx q) (rep_std _ ℝ) (t'.reidx q) hx) (pa (b'.reidx q) (he.reidx q))))).mp h
 have e4:=(tr_all _ _ (fun x=>x∈ s→∀ z∈ s,x≠z→ y z≤ y x→ w x≤ t x - t z+e)
   (fun j x=>x∈ P j→∀ z∈ P j,x≠z→ F j z≤ F j x→ Z j x≤ R j x - R j z+E j) i (by
     intro x q X hx
     refine tr_arrow _ _ _ _ (HFinset.rep_mem (i.reidx q) (s'.reidx q) hx) ?_
     refine tr_all _ _ _ _ (i.reidx q) ?_
     intro z r Z hz
     have I':=(i.reidx q).reidx r
     have Y':=(y'.reidx q).reidx r
     have T':=(t'.reidx q).reidx r
     have x':=hx.reidx r
     exact tr_arrow _ _ _ _ (HFinset.rep_mem I' ((s'.reidx q).reidx r) hz)
       (tr_arrow _ _ _ _ (tr_not _ _ (x'.eq_iff hz))
         (tr_arrow _ _ _ _ (ple (rep_ieval I' (rep_std _ ℝ) Y' hz) (rep_ieval I' (rep_std _ ℝ) Y' x'))
           (ple (rep_ieval I' (rep_std _ ℝ) ((w'.reidx q).reidx r) x')
             (pa (ps (rep_ieval I' (rep_std _ ℝ) T' x') (rep_ieval I' (rep_std _ ℝ) T' hz))
               ((he.reidx q).reidx r))))))).mp p
 unfold hsumOn; rw [heval_arr]
 apply (ple (HMeasure.rep_eval i (HMeasure.rep_count i s') w')
   (pa (ps b' a') (pm (pa (phnat (HFinset.rep_card i s')) (po _)) he))).mpr
 filter_upwards [e1,e2,e3,e4] with j a1 a2 a3 a4
 rw [FMeasure.eval_count]
 exact ordinary (P j) (F j) (Z j) (R j) _ _ _ a1 a2 a4 a3
omit [Testable I] in
set_option maxHeartbeats 535000 in
private theorem hyper (s:HFinset I) (y w t:(NSA.Arr I ((fixed ℝ))))
   (small:g.Mod (HFinset.card s)) (hab:lP (g.v) (a) (b))
   (first:∀ i∈ s,lP (g.v) (w i) (t i - a))
   (pair:∀ i∈ s,∀ j∈ s,i≠j→ y j≤ y i→ lP (g.v) (w i) (t i - t j))
   (cap:∀ i∈ s,lP (g.v) (t i) (b)) :
   lP (g.v) (hsumOn s w) (b - a):=by
 let d:(fixed ℝ):=(HFinset.card s:(fixed ℝ))+1
 have pd:0<d:=by
   unfold d; refine (ask (ad (ad start I) s) _).use ?_; rintro ⟨⟨_,I⟩,s⟩; positivity
 by_contra bad
 let c:=hsumOn s w - (b - a)
 have cp:0<c∧¬ g.Tiny c:=by
   have p:0<c:=sub_pos.mpr (lt_of_not_ge fun h=>bad (AlmostLE.of_le h))
   exact ⟨p,fun t=>bad (B35.bound t le_rfl)⟩
 let e:=c/d/2
 have ep:0<e∧¬ g.Tiny e:=by
   refine ⟨div_pos (div_pos cp.1 pd) zero_lt_two,fun u=>cp.2 ?_⟩
   have k:=(u.mul_mod (small.add g.mod_one)).mul_mod (show g.Mod 2 from Grow.weaken B35.twice)
   have s:e*d*2=c:=by unfold e; field_simp
   exact s ▸ (show g.Tiny (e*d*2) from k)
 have tol {x y:Hy ℝ} (p:lP g.v x y):x≤ y+e:=by
   by_contra! n
   apply ep.2
   exact Grow.trans_much (K36.rise ep.1.le ((by linarith:e≤ x-y).trans (le_max_left ..))) p
 have m:a≤ b+e:=tol hab
 have f i (mi:i∈ s):w i≤ t i - a+e:=tol (first i mi)
 have p i (mi:i∈ s) j (mj:j∈ s) (ne:i≠j) (l:y j≤ y i) :
     w i≤ t i - t j+e:=tol (pair i mi j mj ne l)
 have h i (mi:i∈ s):t i≤ b+e:=tol (cap i mi)
 have q:hsumOn s w≤ b - a+d*e:=by
   exact counted s y w t a b e m f p h
 have:c≤ d*e:=(sub_le_iff_le_add').mpr q
 have:c≤ c/2:=this.trans_eq (by unfold e; field_simp)
 exact (half_lt_self cp.1).not_ge this
set_option maxHeartbeats 750000 in
theorem residue (s:HFinset I) [G.Light s] (x y:I→(fixed ℝ)) (w:I→ G.R) (f:(fixed ℝ)→ G.R)
   (hab:a≤ b) (small:g.Mod (HFinset.card s))
   (mono:∀ u v,a≤ u→ u≤ v→ v≤ b→ lP (g.v) ((f u).val) ((f v).val))
   (inside:∀ i∈ s,a≤ x i∧x i<y i∧y i≤ b)
   (gap:∀ i∈ s,lP (g.v) ((w i).val) ((f (y i)).val - (f (x i)).val))
   (disj:∀ i∈ s,∀ j∈ s,i≠j→ y i≤ x j∨y j≤ x i)
   (_lx:Lg x:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (ly:Lg y:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot])
   (lw:Lg w:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) (lf:Lg f:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
   lP (g.v) ((Scale.sumOn s w).val) ((f b).val - (f a).val):=by
 obtain ⟨w',hw⟩:=lw.approxRes
 obtain ⟨y,rfl⟩:=ly.internal
 obtain ⟨t,ht⟩:=(show Lg (fun i=>f (y i)) from lF fun _ _ i=>lf.map ((legal_ieval_const y).map i)).approxRes
 have app:=Scale.sumOn_approx s (legal_ieval_const w') (fun i _=>hw i)
 let k:=min g G
 have kg:k≤ g:=min_le_left ..
 have kG:k≤ G:=min_le_right ..
 have sm:k.Mod (HFinset.card s):=by
   rcases le_total g G with h|h
   · simpa [k,min_eq_left h] using small
   · simpa [k,min_eq_right h] using G.light_mod s
 have q:lP (k.v) (hsumOn s w') ((f b).val - (f a).val):=by
   apply hyper s y w' t sm
   · exact B35.weaken kg (mono a b le_rfl hab le_rfl)
   · intro i m
     obtain ⟨l,h,r⟩:=inside i m
     apply B35.combine (B35.plus (B35.left kG (hw i)) (B35.right kG (ht i)))
       (B35.plus (B35.weaken kg (gap i m)) (B35.weaken kg (mono _ _ le_rfl l (h.le.trans r))))
     exact le_of_eq (by abel)
   · intro i m j n ne h
     have xy:=(disj i m j n ne).resolve_left ((inside j n).2.1.trans_le h).not_ge
     have v:=mono _ _ ((inside j n).1.trans (inside j n).2.1.le) xy
       ((inside i m).2.1.le.trans (inside i m).2.2)
     apply B35.combine (B35.plus (B35.left kG (hw i)) (B35.right kG (ht i)))
       (B35.plus (B35.left kG (ht j)) (B35.plus (B35.weaken kg (gap i m)) (B35.weaken kg v)))
     exact le_of_eq (by abel)
   · intro i m
     exact B35.seq (B35.left kG (ht i)) (B35.weaken kg
       (mono _ _ ((inside i m).1.trans (inside i m).2.1.le) (inside i m).2.2 le_rfl))
 rcases le_total g G with h|h
 · have:g≤ k:=le_min le_rfl h
   exact B35.seq (B35.right h app) (B35.weaken this q)
 · have l:G≤ k:=le_min h le_rfl
   have:Scale.sumOn s w≤ f b - f a:=Scale.R.le_iff.mpr
     (B35.seq (B35.right le_rfl app) (B35.weaken l q))
   rw [← Scale.R.val_sub]; exact B35.le (Scale.R.val_le.mpr this)
end IntervalBudget
end Square
end
end
-- Weave.Settled
section
noncomputable section
namespace Square
open NSA HX Growth
def RadialView.Pieced {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} (P:RadialView V)
   (g:Scale) (X:V.Flag):Prop :=
 ∀ t:(fixed ℝ),g.Tiny (X.leak (P t) X).val
variable (z:Station) {V:z.C.Obj}
def ScalarSettledFor (v:z.mat→(HX.Hom V V)) (g:Scale) (X:V.Flag):Prop :=
 ∀ c:z.k.K,g.Mod (z.price (z.scalar c))→ g.Tiny (X.leak (v (z.scalar c)) X).val
structure SettledFor (P:RadialView V) (v:z.mat→(HX.Hom V V))
   (g:Scale) (X:V.Flag):Prop where
 pieced:P.Pieced g X
 scalar:ScalarSettledFor z v g X
abbrev Station.ScalarSettled (s:Slot):=ScalarSettledFor z (z.ver s)
abbrev Station.Settled (s:Slot):=SettledFor z (z.rad s) (z.ver s)
end Square
end
end
-- Weave.Soft
section
noncomputable section
namespace HX.Obj.Flag
open NSA Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
def SoftVia (g:Scale) (X:V.Flag) (f:(HX.Hom V W)) (Y:W.Flag) :=
 g.Tiny (X.leak f Y).val
namespace SoftVia
variable {g:Scale} {X X':V.Flag} {Y Y':W.Flag} {f:(HX.Hom V W)}
private theorem atZero {x:G.R} (e:g≤ G) :
   eP (G.res g.v) x 0↔g.Tiny x.val:=by
 rw [C38.same e,Scale.R.val_zero]
 change g.Tiny (x.val - 0)↔g.Tiny x.val
 rw [sub_zero]
private theorem sm {x y:G.R} (n:0≤ x) (u:x≤ y) (m:g.Tiny y.val):g.Tiny x.val :=
 D37.td m n u
theorem of_via (h:X.Via f Y):X.SoftVia g f Y:=by unfold SoftVia; rw [h.leak,Scale.R.val_zero]; exact g.tiny_zero
theorem weaken (h:X.SoftVia g f Y) {s:Scale} (hs:s≤ g) :
   X.SoftVia s f Y:=by exact Scale.Tiny.mono h hs
theorem comp (h:X.SoftVia g f Y) {q:(HX.Hom W U)} {Z}
   (k:Y.SoftVia g q Z):X.SoftVia g (q.comp f) Z:=by
 exact sm (leak_nonneg ..) (X.leak_comp f Y q Z) (Scale.Tiny.add h k)
theorem congr (h:X.SoftVia g f Y)
   (s:g.Tiny (X.d₁ X').val) (t:g.Tiny (Y.d₁ Y').val) :
   X'.SoftVia g f Y':=by
 have a:=X'.over_le_d₁ X
 rw [X'.d₁_comm X] at a
 exact sm (leak_nonneg ..) (X'.leak_triangle f Y' X Y)
   (Scale.Tiny.add (Scale.Tiny.add (sm (over_nonneg ..) a s) h) (sm (over_nonneg ..) (Y.over_le_d₁ Y') t))
theorem add (h:X.SoftVia g f Y) {q} (k:X.SoftVia g q Y) :
   X.SoftVia g (f+q) Y:=by exact sm (leak_nonneg ..) (X.leak_add f Y q) (Scale.Tiny.add h k)
theorem neg (h:X.SoftVia g f Y):X.SoftVia g (-f) Y:=by
 simpa [SoftVia] using h
theorem sub (h:X.SoftVia g f Y) {q} (k:X.SoftVia g q Y) :
   X.SoftVia g (f-q) Y:=by rw [sub_eq_add_neg]; exact h.add k.neg
theorem inf (h:X.SoftVia g f Y) (k:X'.SoftVia g f Y') :
   (X⊓X').SoftVia g f (Y⊓Y'):=by
 exact sm (leak_nonneg ..) ((le_add_of_nonneg_right (leak_nonneg ..)).trans
   (leak_sort f X X' Y Y')) (Scale.Tiny.add h k)
theorem sup (h:X.SoftVia g f Y) (k:X'.SoftVia g f Y') :
   (X⊔X').SoftVia g f (Y⊔Y'):=by
 exact sm (leak_nonneg ..) ((le_add_of_nonneg_left (leak_nonneg ..)).trans
   (leak_sort f X X' Y Y')) (Scale.Tiny.add h k)
theorem plus (h:X.SoftVia g f Y) (k:X'.SoftVia g f Y') :
   (X+X').SoftVia g f (Y+Y'):=by exact sm (leak_nonneg ..) (X.leak_add_add f Y X' Y') (Scale.Tiny.add h k)
theorem const (a ma):(V.const a ma).SoftVia g f (W.const a ma):=by
 apply of_via; intro t
 rw [cut_const,cut_const]; split <;> simp
theorem zero:(0:V.Flag).SoftVia g f 0:=const 0 G.mod_zero
theorem clip (h:X.SoftVia g f Y) (a ma) :
   (X.clip a ma).SoftVia g f (Y.clip a ma):=by exact sm (leak_nonneg ..) (X.leak_clip f Y a ma) h
theorem shift (h:X.SoftVia g f Y) (a ma) :
   (X.shift a ma).SoftVia g f (Y.shift a ma):=by simpa [SoftVia] using h
theorem scale (h:X.SoftVia g f Y) {a ma} (m:g.Mod a) :
   (X.scale a ma).SoftVia g f (Y.scale a ma):=by
 unfold SoftVia; rw [leak_scale,mul_comm,Scale.R.val_mul]
 refine Scale.Tiny.mul_mod h ?_
 rcases le_total g G with e|e
 · rw [Scale.R.val_max,Scale.R.val_zero]
   exact (B35.resMod e m).max g.mod_zero
 · exact (max (G.res a) 0).mod.mono e
theorem seg (h:X.SoftVia g f Y) (k:X'.SoftVia g f Y') (t) :
   (X.seg X' t).SoftVia g f (Y.seg Y' t) :=
 (h.scale (g.mod_one.sub (factorMod g t))).plus (k.scale (factorMod g t))
theorem id_iff:X.SoftVia g (Hom.id V) X'↔g.Tiny (X.over X').val:=by
 rw [SoftVia,leak_id]
theorem tiny_d₁ (h:X.SoftVia g (Hom.id V) X') (k:X'.SoftVia g (Hom.id V) X) :
   g.Tiny (X.d₁ X').val:=by
 rw [id_iff] at *
 unfold d₁
 exact Scale.Tiny.add h k
set_option maxHeartbeats 630000 in
theorem of_cut (x:X.Fits g) (y:Y.Fits g)
   (h:∀ t,LeAt (g.eye G) (f.image (X.cut t)) (Y.cut t)) :
   X.SoftVia g f Y:=by
 rcases le_total g G with e|e
 · apply (atZero e).mp
   obtain ⟨b,b0,bm,xb,yb⟩:=x.both y
   rw [leak_layer]
   apply Piece.Layer.left
   intro t
   simp only [Piece.Layer.Rule.Goal,Piece.zero_val,leakDensity_val]
   rcases le_total t (-b) with l|l
   · left; rw [yb.1 l]; simp
   rcases lt_or_ge b t with u|u
   · left; rw [xb.2 u]; simp
   right
   refine ⟨(atZero e).mpr (h t).tiny,?_⟩
   have d:g.Mod t:=Z37.absmod bm (abs_le.mpr ⟨l,u⟩)
   exact C38.rise e d
 · apply of_via
   intro t
   apply Sub.leak_eq_zero.mp
   exact vanish_top.mp (Scale.Tiny.mono (h t).tiny e)
end SoftVia
end HX.Obj.Flag
end
end
-- Weave.Trailing
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Trailing
variable {G:Scale}
structure Trail (g:Scale) (f d:G.R→ G.R):Prop where
 legal:Lg f
 legal_d:Lg d
 left:∃ a:G.R,g.Mod a∧∀ x,x≤ a→ f x=0
 smooth:∃ c:G.R,∀ x y,|f y - f x - 2*(y-x)*d x|≤ c*(y-x)^2
variable {g:Scale} {f d p e:G.R→ G.R}
theorem Trail.add (h:Trail g f d) (k:Trail g p e) :
   Trail g (fun t=>f t+p t) (fun t=>d t+e t) where
 legal:=lF fun _ _ x=>(Scale.legal_add.map (h.legal.map x)).aP (k.legal.map x)
 legal_d:=lF fun _ _ x=>(Scale.legal_add.map (h.legal_d.map x)).aP (k.legal_d.map x)
 left:=by
   obtain ⟨a,m,u⟩:=h.left
   obtain ⟨b,n,v⟩:=k.left
   exact ⟨min a b,m.min n,fun x l=>by rw [u _ (le_min_iff.mp l).1,v _ (le_min_iff.mp l).2,add_zero]⟩
 smooth:=by
   obtain ⟨a,u⟩:=h.smooth
   obtain ⟨b,v⟩:=k.smooth
   refine ⟨a+b,fun x y=>?_⟩
   exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp (u x y)).1,
     (abs_le.mp (u x y)).2,(abs_le.mp (v x y)).1,(abs_le.mp (v x y)).2])
set_option maxHeartbeats 470000 in
theorem Trail.mul (h:Trail g f d) (r) :
   Trail g (fun t=>r*f t) (fun t=>r*d t) where
 legal:=lF fun _ _ x=>(Scale.legal_mul.map (lA r).plot).aP (h.legal.map x)
 legal_d:=lF fun _ _ x=>(Scale.legal_mul.map (lA r).plot).aP (h.legal_d.map x)
 left:=by
   obtain ⟨a,m,u⟩:=h.left
   exact ⟨a,m,fun x l=>by rw [u x l,mul_zero]⟩
 smooth:=by
   obtain ⟨a,u⟩:=h.smooth
   refine ⟨|r| *a,fun x y=>?_⟩
   rw [show r*f y - r*f x - 2*(y-x)*(r*d x)=r*(f y-f x-2*(y-x)*d x) by ring,
     abs_mul,mul_assoc |r| a]
   exact mul_le_mul_of_nonneg_left (u x y) (abs_nonneg _)
theorem Trail.sub (h:Trail g f d) (k:Trail g p e) :
   Trail g (fun t=>f t - p t) (fun t=>d t - e t):=by
 simpa [sub_eq_add_neg] using h.add (k.mul (-1))
set_option maxHeartbeats 470000 in
theorem Trail.ale_zero (h:Trail g f d) (b:G.R) (m:g.Mod b)
   (u:∀ t:G.R,g.Mod t→ t≤ b→(lP g.v ((d t).val) 0)) :
   (lP g.v ((f b).val) 0):=by
 obtain ⟨a,m',l⟩:=h.left
 rcases le_total b a with s|s
 · rw [l b s,Scale.R.val_zero]; exact B35.le le_rfl
 have ld:=h.legal_d
 obtain ⟨t,-,hi⟩:=(Scale.covered_Icc (fun _:fixed Unit=>a) (fun _=>b)
   (lF fun _ _ _=>lA a _) (lF fun _ _ _=>lA b _)
   (fun _=>s)).max (fun _ x=>d x) (lF fun _ _ _=>pF fun _ _ _ x=>ld.map x)
 let r:=d (t (std ()))
 have bounds:a≤ t (std ())∧(t (std ())).val≤ b:=(t (std ())).property
 have er:(lP g.v r.val 0):=u _ (D37.mid m' m bounds.1 bounds.2) bounds.2
 have v:f b - 2*r*b≤ f a - 2*r*a:=by
   have lf:Lg f:=h.legal
   obtain ⟨c,diff⟩:=h.smooth
   apply Scale.mean_value_sq s (fun x=>f x - 2*r*x) (lF fun _ _ x=>
     (Scale.legal_sub.map (lf.map x)).aP ((Scale.legal_mul.map (lA (2*r)).plot).aP x)) c
   intro x y hx hxy hy
   have q:d x≤ r:=hi (std ()) ⟨x,hx,hxy.trans hy⟩
   linarith only [(abs_le.mp (diff x y)).2,mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hxy)]
 have:f b≤2*r*(b-a):=by nlinarith [v,l a le_rfl]
 have y:=AlmostLE.mul_right_nonneg (AlmostLE.mul_left_nonneg er zero_le_two (B35.twoMod g))
   (D37.lo (sub_nonneg.mpr s)) (m.sub m')
 apply B35.move y
 have p:=Scale.R.val_le.mpr this
 simp only [Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_sub] at p
 simpa only [mul_zero,zero_mul,sub_zero,Scale.R.val_sub] using p
theorem Trail.ale (h:Trail g f d) (k:Trail g p e) (b:G.R) (m:g.Mod b)
   (u:∀ t:G.R,g.Mod t→ t≤ b→(lP g.v ((d t).val) ((e t).val))) :
   (lP g.v ((f b).val) ((p b).val)):=by
 apply B35.move ((h.sub k).ale_zero b m (fun t a l=>B35.move (u t a l)
   (by rw [Scale.R.val_sub,sub_zero])))
 rw [Scale.R.val_sub,sub_zero]
theorem Trail.aeq (h:Trail g f d) (k:Trail g p e) (b:G.R) (m:g.Mod b)
   (u:∀ t:G.R,g.Mod t→ t≤ b→(eP g.v ((d t).val) ((e t).val))) :
   (eP g.v ((f b).val) ((p b).val)):=by
 exact AlmostLE.antisymm (h.ale k b m fun t a l=>AlmostEq.le (u t a l))
   (k.ale h b m fun t a l=>AlmostEq.le (AlmostEq.symm (u t a l)))
def Trails (g:Scale) (x:G.R) (d:G.R→ G.R) :=
 ∃ f,Trail g f d∧f 0=x
variable {x y:G.R}
theorem Trails.add:Trails g x d→ Trails g y e→ Trails g (x+y) (fun t=>d t+e t):=by
 rintro ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
 exact ⟨_,h.add k,rfl⟩
theorem Trails.mul:Trails g x d→∀ r,Trails g (r*x) (fun t=>r*d t):=by
 rintro ⟨_,h,rfl⟩ r
 exact ⟨_,h.mul r,rfl⟩
theorem Trails.ale:Trails g x d→ Trails g y e→
   (∀ t:G.R,g.Mod t→ t≤0→(lP g.v ((d t).val) ((e t).val)))→(lP g.v x.val y.val):=by
 rintro ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
 exact h.ale k 0 g.mod_zero
theorem Trails.aeq:Trails g x d→ Trails g y e→
   (∀ t:G.R,g.Mod t→ t≤0→(eP g.v ((d t).val) ((e t).val)))→(eP g.v x.val y.val):=by
 rintro ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
 exact h.aeq k 0 g.mod_zero
theorem tail {A:Arena G} {V:A.Obj} {X Y:V.Pt} {a b}
   (hx:X.box a) (hy:Y.box b) (ma:g.Mod a) (mb:g.Mod b) :
   Trail g (fun t=>X.tail Y t^2) (X.owe Y) where
 legal:=lF fun _ _ x=>(Scale.legal_pow 2).map
   ((((Arena.Pt.legal_tail.aP (lA V)).aP (lA X)).aP (lA Y)).map x)
 legal_d:=((Arena.Pt.legal_owe.aP (lA V)).aP (lA X)).aP (lA Y)
 left:=⟨-a-b,ma.neg.sub mb,fun t l=>by rw [hx.tail_zero hy (by linarith)]; ring⟩
 smooth:=⟨V.mass,fun x y=>abs_le.mpr (by
   have u:=X.tail_sq_lower Y x y
   have v:=X.tail_sq_upper Y x y
   constructor <;> linarith only [u,v])⟩
theorem d_sq {A:Arena G} {V:A.Obj} {X Y:V.Pt} {a b}
   (hx:X.box a) (hy:Y.box b) (ma:g.Mod a) (mb:g.Mod b) :
   Trails g (X.d Y^2) (fun t=>X.owe Y t+Y.owe X t) :=
 ⟨_,(tail hx hy ma mb).add (tail hy hx mb ma),by simpa using X.tail_sum Y 0⟩
variable {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag}
theorem raw_box (hx:X.Fits g):∃ a:G.R,X.finePt.box a∧g.Mod a:=by
 rcases le_total g G with m|m
 · obtain ⟨b,l,f⟩:=hx
   exact ⟨G.res b,f.finePt (l.mono m),B35.resMod m l⟩
 · obtain ⟨a,-,h⟩:=X.finePt.exists_box
   exact ⟨a,h,a.mod.mono m⟩
theorem unit_box (hx:X.Fits g):∃ a:G.R,X.unitPt.box a∧g.Mod a:=by
 rcases le_total g G with m|m
 · obtain ⟨b,l,f⟩:=hx
   exact ⟨G.res b,f.unitPt (l.mono m),B35.resMod m l⟩
 · obtain ⟨a,-,h⟩:=X.unitPt.exists_box
   exact ⟨a,h,a.mod.mono m⟩
theorem trail_tail (hx:X.Fits g) (hy:Y.Fits g) :
   Trail g (fun t=>X.tail Y t^2) (X.owe Y):=by
 obtain ⟨_,h,m⟩:=raw_box hx; obtain ⟨_,k,n⟩:=raw_box hy
 exact tail h k m n
theorem trails_d (hx:X.Fits g) (hy:Y.Fits g) :
   Trails g (X.d Y^2) (fun t=>X.owe Y t+Y.owe X t):=by
 obtain ⟨_,h,m⟩:=raw_box hx; obtain ⟨_,k,n⟩:=raw_box hy
 exact d_sq h k m n
theorem trail_ntail (hx:X.Fits g) (hy:Y.Fits g) :
   Trail g (fun t=>X.ntail Y t^2) (X.nowe Y):=by
 obtain ⟨_,h,m⟩:=unit_box hx; obtain ⟨_,k,n⟩:=unit_box hy
 exact tail h k m n
theorem trails_nd (hx:X.Fits g) (hy:Y.Fits g) :
   Trails g (X.nd Y^2) (fun t=>X.nowe Y t+Y.nowe X t):=by
 obtain ⟨_,h,m⟩:=unit_box hx; obtain ⟨_,k,n⟩:=unit_box hy
 exact d_sq h k m n
end Trailing
end Square
end
end
-- Weave.Widen
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
open Classical in
def widen (s t:Slot):(HX.Hom (z.X t) (z.X s)) :=
 if h:z.Live s∧t.RadSub s then
   (z.res s t).epiDesc ((z.rad s).slice t.a t.b)
     (z.res_surj h.1 h.2.le) (z.ker_res h.1 h.2.le h.2.t).le
 else 0
set_option maxHeartbeats 520000 in
theorem legal_widen:Lg z.widen:=by
 classical
 refine lF fun _ _ s=>pF fun I r _ t=>?_
 have i:=s.rP r
 have a:=lZ z.slotCap I
 have b:=Lift.plot_map Stamp.toBand i
 have d:=Lift.plot_map Stamp.toBand t
 have le {x y:I→ Hy ℝ} (p:Plot x) (q:Plot y):Plot (fun i=>x i≤ y i) :=
   legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤ b) p q)
 have h:=(legal_and.map (le (Lift.plot_map Band.b b) a)).app
   ((legal_and.map (le (PV.inv (Lift.plot_map Band.a b)) a)).aP (le (Lift.plot_map Stamp.t i) a))
 have l:=Lift.plot_map Band.a d
 have u:=Lift.plot_map Band.b d
 have e:=((legal_internal_eq.map (lZ (fixed ℝ) I)).aP (Lift.plot_map Stamp.t t)).aP (Lift.plot_map Stamp.t i)
 have g:=(legal_and.map (le (Lift.plot_map Band.a b) l)).app
   ((legal_and.map (le u (Lift.plot_map Band.b b))).aP e)
 have x:=z.legal_X.map i
 have y:=z.legal_X.map t
 have p:=((z.legal_res.map i).aP t)
 have q:=(((RadialView.legal_slice.map x).aP (z.legal_rad.map i)).aP l).aP u
 unfold widen
 refine plot_dite ((legal_and.map h).aP g) (pF fun _ k H _=>?_)
   (pF fun _ k _ _=>(Hom.legal_zero.map (y.rP k)).aP (x.rP k))
 exact ((((((Hom.legal_epiDesc.map (x.rP k)).aP (y.rP k)).aP (x.rP k)).app
   (p.rP k)).aP (q.rP k)).aP (plot_proof _)).aP (plot_proof _)
variable {s t:Slot} (hs:z.Live s) (ht:t.RadSub s)
include hs ht
theorem widen_res :
   (z.widen s t).comp (z.res s t)=(z.rad s).slice t.a t.b:=by
 rw [widen,dite_eq_left (And.intro hs ht)]
 apply Hom.ext; intro x; simp
private theorem widen_ext {V:z.C.Obj} {f g:(HX.Hom (z.X t) V)}
   (e:f.comp (z.res s t)=g.comp (z.res s t)):f=g:=by
 apply Hom.ext; intro y
 obtain ⟨x,rfl⟩:=z.res_surj hs ht.le y
 rw [←Hom.comp_apply,e,Hom.comp_apply]
theorem res_widen:(z.res s t).comp (z.widen s t)=Hom.id _:=by
 apply widen_ext z hs ht
 rw [Hom.comp_assoc,z.widen_res hs ht,z.res_slice hs ht.le,Hom.id_comp]
theorem widen_inj:(z.widen s t).Injective:=by
 intro i x y e
 have l:=congrArg (z.res s t).apply e
 simpa only [←Hom.comp_apply,z.res_widen hs ht,Hom.id_apply] using l
theorem widen_range:(z.widen s t).range=((z.rad s).slice t.a t.b).range:=by
 rw [←z.widen_res hs ht,←Hom.image_top ((z.widen s t).comp _),Hom.image_comp,
     Hom.image_top,(z.res_surj hs ht.le).range,Hom.image_top]
theorem widen_square {f:(HX.Hom (z.X s) (z.X s))} {g:(HX.Hom (z.X t) (z.X t))}
   (rad:∀ x,f.comp (z.rad s x)=(z.rad s x).comp f)
   (comm:(z.res s t).comp f=g.comp (z.res s t)) :
   (z.widen s t).comp g=f.comp (z.widen s t):=by
 apply widen_ext z hs ht
 rw [Hom.comp_assoc,Hom.comp_assoc f,←comm,←Hom.comp_assoc,
     z.widen_res hs ht,RadialView.slice_intertwine rad]
theorem widen_rad (x) :
   (z.widen s t).comp (z.rad t x)=(z.rad s x).comp (z.widen s t) :=
 z.widen_square hs ht ((z.rad_sized hs).comm x) (z.res_rad hs ht.le x)
end Station
end Square
end
end
-- Weave.Closures
section
noncomputable section
namespace Square
open NSA HX Growth
open Obj.Flag
section
namespace RadialView.Pieced
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {P:RadialView V}
variable {g:Scale} {X Y:V.Flag}
theorem soft (x:P.Pieced g X) (t):X.SoftVia g (P t) X:=x t
theorem slice (x:P.Pieced g X) (a b):X.SoftVia g (P.slice a b) X :=
 (x.soft b).sub (x.soft a)
theorem weaken (x:P.Pieced g X) {h:Scale} (e:h≤ g):P.Pieced h X :=
 fun t=>(x.soft t).weaken e
theorem of_cut (x:X.Fits g) (e:∀ t,P.Split g (X.cut t)) :
   P.Pieced g X :=
 fun i=>SoftVia.of_cut x x fun t=>e t i
theorem const (a ma) :
   P.Pieced g (V.const a ma) :=
 fun _=>SoftVia.const a ma
theorem zero :
   P.Pieced g 0 :=
 fun _=>SoftVia.zero
theorem congr (x:P.Pieced g X) (d:g.Tiny (X.d₁ Y).val) :
   P.Pieced g Y :=
 fun i=>(x.soft i).congr d d
theorem sup (x:P.Pieced g X) (y:P.Pieced g Y) :
   P.Pieced g (X⊔Y) :=
 fun i=>(x.soft i).sup (y.soft i)
theorem inf (x:P.Pieced g X) (y:P.Pieced g Y) :
   P.Pieced g (X⊓Y) :=
 fun i=>(x.soft i).inf (y.soft i)
theorem add (x:P.Pieced g X) (y:P.Pieced g Y) :
   P.Pieced g (X+Y) :=
 fun i=>(x.soft i).plus (y.soft i)
theorem clip (x:P.Pieced g X) (a ma) :
   P.Pieced g (X.clip a ma) :=
 fun i=>(x.soft i).clip a ma
theorem shift (x:P.Pieced g X) (a ma) :
   P.Pieced g (X.shift a ma) :=
 fun i=>(x.soft i).shift a ma
theorem scale (x:P.Pieced g X) {a ma} (m:g.Mod a) :
   P.Pieced g (X.scale a ma) :=
 fun i=>(x.soft i).scale m
theorem seg (x:P.Pieced g X) (y:P.Pieced g Y) (t) :
   P.Pieced g (X.seg Y t) :=
 fun i=>(x.soft i).seg (y.soft i) t
end RadialView.Pieced
end
variable {z:Station} {V:z.C.Obj} {P:RadialView V}
variable {v:z.mat→(HX.Hom V V)} {g:Scale} {X Y:V.Flag}
namespace ScalarSettledFor
theorem soft (x:ScalarSettledFor z v g X) (i:z.k.K)
   (m:g.Mod (z.price (z.scalar i))):X.SoftVia g (v (z.scalar i)) X:=x i m
theorem weaken (x:ScalarSettledFor z v g X) {h:Scale} (e:h≤ g) :
   ScalarSettledFor z v h X :=
 fun i m=>(x.soft i (m.mono e)).weaken e
theorem of_cut (x:X.Fits g) (e:∀ t,ScalarStableFor z v g (X.cut t)) :
   ScalarSettledFor z v g X :=
 fun i m=>SoftVia.of_cut x x fun t=>e t i m
theorem const (a ma) :
   ScalarSettledFor z v g (V.const a ma) :=
 fun _ _=>SoftVia.const a ma
theorem zero :
   ScalarSettledFor z v g 0 :=
 fun _ _=>SoftVia.zero
theorem congr (x:ScalarSettledFor z v g X) (d:g.Tiny (X.d₁ Y).val) :
   ScalarSettledFor z v g Y :=
 fun i h=>(x.soft i h).congr d d
theorem sup (x:ScalarSettledFor z v g X) (y:ScalarSettledFor z v g Y) :
   ScalarSettledFor z v g (X⊔Y) :=
 fun i h=>(x.soft i h).sup (y.soft i h)
theorem inf (x:ScalarSettledFor z v g X) (y:ScalarSettledFor z v g Y) :
   ScalarSettledFor z v g (X⊓Y) :=
 fun i h=>(x.soft i h).inf (y.soft i h)
theorem add (x:ScalarSettledFor z v g X) (y:ScalarSettledFor z v g Y) :
   ScalarSettledFor z v g (X+Y) :=
 fun i h=>(x.soft i h).plus (y.soft i h)
theorem clip (x:ScalarSettledFor z v g X) (a ma) :
   ScalarSettledFor z v g (X.clip a ma) :=
 fun i h=>(x.soft i h).clip a ma
theorem shift (x:ScalarSettledFor z v g X) (a ma) :
   ScalarSettledFor z v g (X.shift a ma) :=
 fun i h=>(x.soft i h).shift a ma
theorem scale (x:ScalarSettledFor z v g X) {a ma} (m:g.Mod a) :
   ScalarSettledFor z v g (X.scale a ma) :=
 fun i h=>(x.soft i h).scale m
theorem seg (x:ScalarSettledFor z v g X) (y:ScalarSettledFor z v g Y) (t) :
   ScalarSettledFor z v g (X.seg Y t) :=
 fun i h=>(x.soft i h).seg (y.soft i h) t
end ScalarSettledFor
namespace SettledFor
theorem weaken (x:SettledFor z P v g X) {h:Scale} (e:h≤ g) :
   SettledFor z P v h X :=
 ⟨x.pieced.weaken e,x.scalar.weaken e⟩
theorem of_cut (x:X.Fits g) (e:∀ t,StableFor z P v g (X.cut t)) :
   SettledFor z P v g X :=
 ⟨.of_cut x (fun t=>(e t).split),.of_cut x (fun t=>(e t).scalar)⟩
theorem const (a ma) :
   SettledFor z P v g (V.const a ma) :=
 ⟨.const _ _,.const _ _⟩
theorem zero :
   SettledFor z P v g 0 :=
 ⟨.zero,.zero⟩
theorem congr (x:SettledFor z P v g X) (d:g.Tiny (X.d₁ Y).val) :
   SettledFor z P v g Y :=
 ⟨x.pieced.congr d,x.scalar.congr d⟩
theorem sup (x:SettledFor z P v g X) (y:SettledFor z P v g Y) :
   SettledFor z P v g (X⊔Y) :=
 ⟨x.pieced.sup y.pieced,x.scalar.sup y.scalar⟩
theorem inf (x:SettledFor z P v g X) (y:SettledFor z P v g Y) :
   SettledFor z P v g (X⊓Y) :=
 ⟨x.pieced.inf y.pieced,x.scalar.inf y.scalar⟩
theorem add (x:SettledFor z P v g X) (y:SettledFor z P v g Y) :
   SettledFor z P v g (X+Y) :=
 ⟨x.pieced.add y.pieced,x.scalar.add y.scalar⟩
theorem clip (x:SettledFor z P v g X) (a ma) :
   SettledFor z P v g (X.clip a ma) :=
 ⟨x.pieced.clip a ma,x.scalar.clip a ma⟩
theorem shift (x:SettledFor z P v g X) (a ma) :
   SettledFor z P v g (X.shift a ma) :=
 ⟨x.pieced.shift a ma,x.scalar.shift a ma⟩
theorem scale (x:SettledFor z P v g X) {a ma} (m:g.Mod a) :
   SettledFor z P v g (X.scale a ma) :=
 ⟨x.pieced.scale m,x.scalar.scale m⟩
theorem seg (x:SettledFor z P v g X) (y:SettledFor z P v g Y) (t) :
   SettledFor z P v g (X.seg Y t) :=
 ⟨x.pieced.seg y.pieced t,x.scalar.seg y.scalar t⟩
end SettledFor
end Square
end
end
-- Weave.Sisters
section
noncomputable section
namespace Square
open NSA Growth
namespace Slot
variable {s m l r:Slot}
theorem RadSub.then_sub (h:l.RadSub m) (k:m.RadSub s):l.RadSub s :=
 ⟨k.1.trans h.1,h.2.1.trans k.2.1,h.t.trans k.t⟩
theorem RadSub.trim_eq_self (h:l.RadSub s):s.trim l.a l.b=l :=
 (s.trim _ _).ext (HB.ext (h.cell.trim l.lt).1 (h.cell.trim l.lt).2)
   ((s.trim_t ..).trans h.t.symm)
def Sisters (m l r:Slot) :=
 l.a=m.a∧l.b=r.a∧r.b=m.b∧l.t=m.t∧r.t=m.t
theorem Sisters.left (p:m.Sisters l r):l.RadSub m :=
 ⟨p.1.ge,by rw [p.2.1,←p.2.2.1]; exact r.lt.le,p.2.2.2.1⟩
theorem Sisters.right (p:m.Sisters l r):r.RadSub m :=
 ⟨by rw [←p.1,←p.2.1]; exact l.lt.le,p.2.2.1.le,p.2.2.2.2⟩
theorem Sisters.mu (p:m.Sisters l r):l.mu+r.mu=m.mu:=by
 rw [←p.left.muOn,←p.right.muOn,p.2.1,p.1,p.2.2.1,muOn_add,muOn_full]
theorem Sisters.nu (p:m.Sisters l r):l.nu+r.nu=m.nu:=by
 rw [←p.left.nuOn,←p.right.nuOn,p.2.1,p.1,p.2.2.1,nuOn_add,nuOn_full]
variable {G:Scale}
structure RadMass (s:Slot) (g:Scale) (F:Slot→ G.R):Prop where
 legal:Lg F
 sisters {m l r:Slot}:m.RadSub s→ m.Sisters l r→
   eP (g.v) ((F l).val+(F r).val) ((F m).val)
def radCDF (s:Slot) (F:Slot→ G.R) (x:(fixed ℝ)) :=
 if s.a<x then F (s.trim s.a x) else 0
open NSA.Pin35
private def cut37 (s:Stamp) (v:ℝ×ℝ):Stamp:=
 if h:s.a≤ v.1∧v.1<v.2∧v.2≤ s.b then
   ⟨⟨v.1,v.2,s.pos.trans_le h.1,h.2.1⟩,s.t,s.t_pos,
    h.2.2.trans (s.b_le.trans (mul_le_mul_of_nonneg_left h.1 zero_le_two))⟩
 else s
private theorem trim37 (s:Slot) (l r:Hy ℝ):
   s.trim l r=Lift.map₂ cut37 s (Lift.map₂ Prod.mk l r):=by
 apply Slot.ext
 · apply HB.ext <;> unfold Slot.trim <;> split <;> rename_i h <;>
     (try simp only [Slot.I_mk,HB.a_mk,HB.b_mk]) <;> revert h <;>
     refine (ask (ad (ad (ad start s) l) r) _).use ?_ <;>
     rintro ⟨⟨⟨_,s⟩,l⟩,r⟩ h <;> dsimp only [ask,im] at h ⊢ <;> simp [cut37,h]
 rw [Slot.trim_t]
 refine (ask (ad (ad (ad start s) l) r) _).use ?_
 rintro ⟨⟨⟨_,s⟩,l⟩,r⟩
 change s.t=(cut37 s (l,r)).t
 unfold cut37; split <;> rfl
set_option maxHeartbeats 370000 in
theorem legal_radCDF:Lg (@radCDF G):=by
 refine lF fun _ _ s=>pF fun _ r _ f=>pF fun I t _ x=>?_
 have i:=(s.rP r).rP t
 have a:=Lift.plot_map Band.a (Lift.plot_map Stamp.toBand i)
 simp only [radCDF,trim37]
 exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a<b) a x))
   ((f.rP t).aP (Lift.plot_map₂ cut37 i (Lift.plot_map₂ Prod.mk a x))) (lZ (0:G.R) I)
theorem radCDF_a (s:Slot) (F:Slot→ G.R):s.radCDF F s.a=0:=by simp [radCDF]
theorem radCDF_b (s:Slot) (F:Slot→ G.R):s.radCDF F s.b=F s:=by
 rw [radCDF,ite_eq_left s.lt,(RadSub.refl s).trim_eq_self]
namespace RadMass
variable {g:Scale} {F E:Slot→ G.R}
theorem congr (h:s.RadMass g F) (q:∀ t,t.RadSub s→ eP (g.v) ((F t).val) ((E t).val))
   (le:Lg E:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]):s.RadMass g E where
 legal:=le
 sisters hm p:=by
   exact AlmostEq.trans (AlmostEq.symm (AlmostEq.add (q _ (p.left.then_sub hm)) (q _ (p.right.then_sub hm))))
     (AlmostEq.trans (h.sisters hm p) (q _ hm))
theorem add (h:s.RadMass g F) (k:s.RadMass g E) :
   s.RadMass g (fun t=>F t+E t) where
 legal:=lF fun _ _ t=>(Scale.legal_add.map (h.legal.map t)).aP (k.legal.map t)
 sisters m p:=by
   simp only [Scale.R.val_add]
   have v:=AlmostEq.add (h.sisters m p) (k.sisters m p)
   convert v using 1
   abel
theorem sub (h:s.RadMass g F) (k:s.RadMass g E) :
   s.RadMass g (fun t=>F t - E t) where
 legal:=lF fun _ _ t=>(Scale.legal_sub.map (h.legal.map t)).aP (k.legal.map t)
 sisters m p:=by
   simp only [Scale.R.val_sub]
   have v:=AlmostEq.sub (h.sisters m p) (k.sisters m p)
   convert v using 1
   abel
theorem mul (h:s.RadMass g F) {c:G.R} (mc:g.Mod c) :
   s.RadMass g (fun t=>c*F t) where
 legal:=lF fun _ _ t=>(Scale.legal_mul.map (lA c).plot).aP (h.legal.map t)
 sisters m p:=by
   simp only [Scale.R.val_mul,← mul_add]
   exact AlmostEq.mul_left (h.sisters m p) mc
theorem increment (h:s.RadMass g F) (t:m.RadSub s) :
   eP (g.v) ((s.radCDF F m.b).val - (s.radCDF F m.a).val) ((F m).val):=by
 have b:=t.1.trans_lt m.lt
 rw [radCDF,ite_eq_left b]
 rcases t.1.eq_or_lt with a|a
 · rw [←a,radCDF_a,a,t.trim_eq_self,Scale.R.val_zero,sub_zero]; exact AlmostEq.refl _
 rw [radCDF,ite_eq_left a]
 obtain ⟨x,y⟩:=Cell.trim (s:=s) ⟨le_rfl,a.le,m.lt.le.trans t.2.1⟩ a
 obtain ⟨u,v⟩:=Cell.trim (s:=s) ⟨le_rfl,b.le,t.2.1⟩ b
 have p:(s.trim s.a m.b).Sisters (s.trim s.a m.a) m :=
   ⟨x.trans u.symm,y,v.symm,by rw [trim_t,trim_t],by rw [trim_t,t.t]⟩
 have k:=AlmostEq.symm (h.sisters (RadSub.trim ..) p)
 unfold eP at k ⊢
 rwa [sub_sub]
variable {I:NSA.Obj} [Testable I]
set_option maxHeartbeats 505000 in
theorem sumOn_le (h:s.RadMass g F) (n:∀ t,t.RadSub s→ lP (g.v) ((0:(fixed ℝ))) ((F t).val))
   (A:HFinset I) [G.Light A] (v:I→ Slot)
   (small:g.Mod (HFinset.card A))
   (sub:∀ i∈ A,(v i).RadSub s)
   (disj:∀ i∈ A,∀ j∈ A,i≠j→(v i).Apart (v j))
   (lv:Lg v:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
   lP (g.v) ((Scale.sumOn A (fun i=>F (v i))).val) ((F s).val):=by
 have lf:Lg F:=h.legal
 have mono x y (a:s.a≤ x) (b:x≤ y) (c:y≤ s.b) :
     lP (g.v) ((s.radCDF F x).val) ((s.radCDF F y).val):=by
   rcases b.eq_or_lt with rfl|d
   · exact B35.le le_rfl
   obtain ⟨i,j⟩:=Cell.trim (s:=s) ⟨a,b,c⟩ d
   have e:=h.increment (RadSub.trim s x y)
   rw [i,j] at e
   apply B35.move (B35.seq (n _ (RadSub.trim s x y)) (AlmostEq.le (AlmostEq.symm e)))
   exact le_of_eq (by abel)
 have q:=IntervalBudget.residue A (fun i=>(v i).a) (fun i=>(v i).b)
   (fun i=>F (v i)) (s.radCDF F) s.lt.le small mono
   (fun i m=>⟨(sub i m).1,(v i).lt,(sub i m).2.1⟩)
   (fun i m=>AlmostEq.le (AlmostEq.symm (h.increment (sub i m)))) disj
   (lF fun _ _ x=>Lift.plot_map Band.a (Lift.plot_map Stamp.toBand (lv.map x)))
   (lF fun _ _ x=>Lift.plot_map Band.b (Lift.plot_map Stamp.toBand (lv.map x)))
   (lF fun _ _ x=>lf.map (lv.map x)) ((legal_radCDF.aP (lA s)).aP lf)
 simpa [radCDF_a,radCDF_b] using q
theorem sum_le (h:s.RadMass g F) (n:∀ t,t.RadSub s→ lP (g.v) ((0:(fixed ℝ))) ((F t).val))
   [G.Small I] (v:I→ Slot)
   (small:g.Mod (hcard I))
   (sub:∀ i,(v i).RadSub s)
   (disj:∀ i j,i≠j→(v i).Apart (v j))
   (lv:Lg v:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
   lP (g.v) ((Scale.sum (fun i=>F (v i))).val) ((F s).val) :=
 let _:=G.small_hFinite I
 h.sumOn_le n (HFinset.univ I) v (by simpa using small)
   (fun i _=>sub i) (fun i _ j _=>disj i j) lv
end RadMass
end Slot
end Square
end
end
-- Weave.ArcPair
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
variable {s t u:Slot}
theorem arcFlags_self (hs:z.Live s) (X):z.arcFlags s s X=X:=by
 apply Obj.Flag.ext; intro t
 rw [z.cut_arcFlags hs le_rfl,z.res_self hs]
 apply Obj.Sub.ext; intro x; simp [Hom.mem_image]
theorem arcFlags_arcFlags (hs:z.Live s) (ht:t≤ s) (hu:u≤ t) (X) :
   z.arcFlags t u (z.arcFlags s t X)=z.arcFlags s u X:=by
 apply Obj.Flag.ext; intro t
 rw [z.cut_arcFlags (hs.mono ht) hu,z.cut_arcFlags hs ht,
     z.cut_arcFlags hs (hu.trans ht),←Hom.image_comp,z.res_comp hs ht hu]
variable (hs:z.Live s) (ht:t≤ s)
include hs ht
theorem over_arcFlags_le (X Y) :
   (z.arcFlags s t X).over (z.arcFlags s t Y)≤ X.over Y:=by
 rw [Obj.Flag.over_layer,Obj.Flag.over_layer]
 apply Piece.integral_le; intro r
 rw [Obj.Flag.overDensity_val,Obj.Flag.overDensity_val]
 rw [z.cut_arcFlags hs ht,z.cut_arcFlags hs ht]
 exact Hom.leak_image_le ..
theorem d₁_arcFlags_le (X Y) :
   (z.arcFlags s t X).d₁ (z.arcFlags s t Y)≤ X.d₁ Y:=add_le_add (z.over_arcFlags_le hs ht X Y) (z.over_arcFlags_le hs ht Y X)
theorem over_arcFlags_eq (X Y) :
   (z.arcFlags s t X).over Y=X.leak (z.res s t) Y:=by
 rw [Obj.Flag.over_layer,Obj.Flag.leak_layer]
 apply congrArg Piece.integral; apply Piece.ext; intro r
 rw [Obj.Flag.overDensity_val,Obj.Flag.leakDensity_val]
 rw [z.cut_arcFlags hs ht]
theorem leak_arcFlags_eq {V:z.C.Obj} (f:(HX.Hom (z.X t) V)) (X Y) :
   (z.arcFlags s t X).leak f Y=X.leak (f.comp (z.res s t)) Y:=by
 rw [Obj.Flag.leak_layer,Obj.Flag.leak_layer]
 apply congrArg Piece.integral; apply Piece.ext; intro r
 rw [Obj.Flag.leakDensity_val,Obj.Flag.leakDensity_val]
 rw [z.cut_arcFlags hs ht,Hom.image_comp]
theorem leak_arcFlags_le {f:(HX.Hom (z.X s) (z.X s))} {g:(HX.Hom (z.X t) (z.X t))}
   (e:(z.res s t).comp f=g.comp (z.res s t)) (X Y) :
   (z.arcFlags s t X).leak g (z.arcFlags s t Y)≤ X.leak f Y:=by
 rw [z.leak_arcFlags_eq hs ht,←e]
 rw [Obj.Flag.leak_layer,Obj.Flag.leak_layer]
 apply Piece.integral_le; intro r
 rw [Obj.Flag.leakDensity_val,Obj.Flag.leakDensity_val]
 rw [z.cut_arcFlags hs ht,Hom.image_comp]
 exact Hom.leak_image_le ..
variable {g:Scale} {X:(z.X s).Flag}
open Obj.Flag
theorem pieced_arcFlags (x:(z.rad s).Pieced g X) :
   (z.rad t).Pieced g (z.arcFlags s t X):=by
 exact fun i=>D37.td (x i) (leak_nonneg ..) (z.leak_arcFlags_le hs ht (z.res_rad hs ht i) X X)
theorem scalarSettled_arcFlags (gd:g≤ z.d) (x:z.ScalarSettled s g X) :
   z.ScalarSettled t g (z.arcFlags s t X):=by
 intro i m
 have hi:z.Cheap (z.scalar i):=m.mono gd
 exact D37.td (x i m) (leak_nonneg ..) (z.leak_arcFlags_le hs ht (z.res_ver hs ht hi) X X)
theorem settled_arcFlags (gd:g≤ z.d) (x:z.Settled s g X) :
   z.Settled t g (z.arcFlags s t X) :=
 ⟨z.pieced_arcFlags hs ht x.pieced,z.scalarSettled_arcFlags hs ht gd x.scalar⟩
omit hs ht
structure ArcPair (s t:Slot) (g:Scale) (X:(z.X s).Flag) (Y:(z.X t).Flag):Prop where
 res:X.SoftVia g (z.res s t) Y
 widen:Y.SoftVia g (z.widen s t) X
theorem arcPair (hs:z.Live s) (ht:t.RadSub s) (x:(z.rad s).Pieced g X) :
   z.ArcPair s t g X (z.arcFlags s t X) where
 res:=by
   apply SoftVia.of_via
   intro i; rw [z.cut_arcFlags hs ht.le]
 widen:=by
   rw [SoftVia,z.leak_arcFlags_eq hs ht.le,z.widen_res hs ht]
   exact x.slice _ _
namespace ArcPair
variable {z} {X X':(z.X s).Flag} {Y Y':(z.X t).Flag}
theorem d₁ (p:z.ArcPair s t g X Y) (hs:z.Live s) (ht:t.RadSub s) :
   g.Tiny ((z.arcFlags s t X).d₁ Y).val:=by
 apply SoftVia.tiny_d₁
 · rw [SoftVia.id_iff,z.over_arcFlags_eq hs ht.le]; exact p.res
 · rw [←z.res_widen hs ht]
   apply p.widen.comp
   apply SoftVia.of_via
   intro i; rw [z.cut_arcFlags hs ht.le]
theorem congr (p:z.ArcPair s t g X Y)
   (sx:g.Tiny (X.d₁ X').val) (sy:g.Tiny (Y.d₁ Y').val) :
   z.ArcPair s t g X' Y' :=
 ⟨p.res.congr sx sy,p.widen.congr sy sx⟩
theorem weaken (p:z.ArcPair s t g X Y) {k:Scale} (e:k≤ g) :
   z.ArcPair s t k X Y :=
 ⟨p.res.weaken e,p.widen.weaken e⟩
theorem zero:z.ArcPair s t g 0 0 :=
 ⟨.zero,.zero⟩
theorem const (a ma) :
   z.ArcPair s t g ((z.X s).const a ma) ((z.X t).const a ma) :=
 ⟨.const _ _,.const _ _⟩
variable (p:z.ArcPair s t g X Y) (q:z.ArcPair s t g X' Y')
include p
theorem shift (a ma):z.ArcPair s t g (X.shift a ma) (Y.shift a ma) :=
 ⟨p.res.shift a ma,p.widen.shift a ma⟩
theorem clip (a ma):z.ArcPair s t g (X.clip a ma) (Y.clip a ma) :=
 ⟨p.res.clip a ma,p.widen.clip a ma⟩
theorem scale {a ma} (m:g.Mod a):z.ArcPair s t g (X.scale a ma) (Y.scale a ma) :=
 ⟨p.res.scale m,p.widen.scale m⟩
include q
theorem seg (a):z.ArcPair s t g (X.seg X' a) (Y.seg Y' a) :=
 ⟨p.res.seg q.res a,p.widen.seg q.widen a⟩
theorem inf:z.ArcPair s t g (X⊓X') (Y⊓Y') :=
 ⟨p.res.inf q.res,p.widen.inf q.widen⟩
theorem sup:z.ArcPair s t g (X⊔X') (Y⊔Y') :=
 ⟨p.res.sup q.res,p.widen.sup q.widen⟩
theorem add:z.ArcPair s t g (X+X') (Y+Y') :=
 ⟨p.res.plus q.res,p.widen.plus q.widen⟩
end ArcPair
end Station
end Square
end
end
-- Weave.TrailMass
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Slot.RadMass
open Trailing
variable {s:Slot} {g G:Scale} {D:Slot→ G.R→ G.R}
theorem of_trails {F:Slot→ G.R}
   (h:∀ v,v.RadSub s→ Trails g (F v) (D v))
   (m:∀ t:G.R,g.Mod t→ s.RadMass g (fun v=>D v t))
   (lf:Lg F:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]):s.RadMass g F where
 legal:=lf
 sisters sub p :=
   ((h _ (p.left.then_sub sub)).add (h _ (p.right.then_sub sub))).aeq
     (h _ sub) (fun t n _=>(m t n).sisters sub p)
theorem of_trail {F:Slot→ G.R→ G.R}
   (h:∀ v,v.RadSub s→ Trail g (F v) (D v))
   (m:∀ t:G.R,g.Mod t→ s.RadMass g (fun v=>D v t))
   {b:G.R} (mb:g.Mod b)
   (lf:Lg (fun v=>F v b):=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]):s.RadMass g (fun v=>F v b) where
 legal:=lf
 sisters sub p :=
   ((h _ (p.left.then_sub sub)).add (h _ (p.right.then_sub sub))).aeq
     (h _ sub) _ mb (fun t n _=>(m t n).sisters sub p)
end Slot.RadMass
end Square
end
end
-- Weave.ArcMass
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
variable {s l r:Slot} {g:Scale}
theorem arcFlags_sup (hs:z.Live s) (hl:l≤ s) (X Y) :
   z.arcFlags s l (X⊔Y)=z.arcFlags s l X⊔z.arcFlags s l Y:=by
 apply Obj.Flag.ext; intro t; simp [z.cut_arcFlags hs hl,Hom.image_sup]
theorem arcFlags_shift (hs:z.Live s) (hl:l≤ s) (X a ma) :
   z.arcFlags s l (X.shift a ma)=(z.arcFlags s l X).shift a ma:=by
 rw [z.arcFlags_eq hs hl,CutMap.map_shift]
theorem fits_arcFlags (hs:z.Live s) (hl:l≤ s) {X:(z.X s).Flag} (hx:X.Fits g) :
   (z.arcFlags s l X).Fits g:=by
 rw [z.arcFlags_eq hs hl]; exact hx.map _
theorem sisters_slice (hs:z.Live s) (p:s.Sisters l r) :
   (z.rad s).slice l.a l.b=z.rad s l.b∧
     (z.rad s).slice r.a r.b=Hom.id _ - z.rad s l.b:=by
 rw [p.1,(z.rad_sized hs).slice_left,RadialView.slice,p.2.2.1,(z.rad_sized hs).right,p.2.1]
 exact ⟨rfl,rfl⟩
theorem dim_image_res (hs:z.Live s) (sub:l.RadSub s) (U) :
   ((z.res s l).image U).dim=(((z.rad s).slice l.a l.b).image U).dim:=by
 rw [←z.widen_res hs sub,Hom.image_comp,(z.widen_inj hs sub).dim_image]
theorem sisters_dim (hs:z.Live s) (p:s.Sisters l r) (U) :
   ((z.res s l).image U).dim+((z.res s r).image U).dim =
     U.dim+((z.rad s l.b).image U).leak U:=by
 rw [z.dim_image_res hs p.left,z.dim_image_res hs p.right,
     (z.sisters_slice hs p).1,(z.sisters_slice hs p).2,
     ((z.rad_sized hs).proj _).leak]
 ring
set_option maxHeartbeats 445000 in
theorem sisters_tr (hs:z.Live s) (p:s.Sisters l r) (X) :
   (z.arcFlags s l X).tr+(z.arcFlags s r X).tr=X.tr+X.leak (z.rad s l.b) X:=by
 simp only [Obj.Flag.tr_layer,Obj.Flag.leak_layer,← Piece.integral_add]
 apply congrArg Piece.integral; apply Piece.ext; intro t
 simp only [Piece.add_val,Obj.Flag.density_val,Obj.Flag.leakDensity_val]
 rw [z.cut_arcFlags hs p.left.le,z.cut_arcFlags hs p.right.le]
 have whole:=z.sisters_dim hs p ⊤
 simp [ (z.res_surj hs p.left.le).range,(z.res_surj hs p.right.le).range] at whole
 have cell:=z.sisters_dim hs p (X.cut t)
 simp only [Obj.Flag.cut_zero]
 split <;> simp <;> linarith
variable {X Y:(z.X s).Flag} (hs:z.Live s)
include hs
set_option maxHeartbeats 445000 in
theorem radMass_tr (x:(z.rad s).Pieced g X) :
   s.RadMass g (fun v=>(z.arcFlags s v X).tr) where
 legal:=lF fun _ _ v=>(Obj.Flag.legal_tr.map (z.legal_X.map v)).app
   (((z.legal_arcFlags.map (lA s).plot).aP v).aP (lA X).plot)
 sisters {m l r} sub p:=by
   have e:=z.sisters_tr (hs.mono sub.le) p (z.arcFlags s m X)
   rw [z.arcFlags_arcFlags hs sub.le p.left.le,
       z.arcFlags_arcFlags hs sub.le p.right.le] at e
   rw [← Scale.R.val_add,e,Scale.R.val_add]
   unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq
   rw [add_sub_cancel_left]
   exact z.pieced_arcFlags hs sub.le x l.b
set_option maxHeartbeats 445000 in
theorem radMass_over (x:(z.rad s).Pieced g X) (y:(z.rad s).Pieced g Y) :
   s.RadMass g (fun v=>(z.arcFlags s v X).over (z.arcFlags s v Y)):=by
 refine ((z.radMass_tr hs (x.sup y)).sub (z.radMass_tr hs y)).congr ?_ (lF fun I _ v=>by
   have h:=(z.legal_arcFlags.map (lZ s I)).aP v
   have d:=((Obj.Flag.legal_over.map (z.legal_X.map v)).aP (h.aP (lZ X I))).aP (h.aP (lZ Y I))
   exact d)
 intro v sub
 rw [Obj.Flag.over_eq,z.arcFlags_sup hs sub.le]
 exact AlmostEq.refl _
theorem radMass_d₁ (x:(z.rad s).Pieced g X) (y:(z.rad s).Pieced g Y) :
   s.RadMass g (fun v=>(z.arcFlags s v X).d₁ (z.arcFlags s v Y)) :=
 (z.radMass_over hs x y).add (z.radMass_over hs y x)
set_option maxHeartbeats 445000 in
theorem radMass_owe (x:(z.rad s).Pieced g X) (y:(z.rad s).Pieced g Y) (t:z.G.R) :
   s.RadMass g (fun v=>(z.arcFlags s v X).owe (z.arcFlags s v Y) t):=by
 refine (z.radMass_over hs (x.shift t t.mod) y).congr ?_ (lF fun I _ v=>by
   have h:=(z.legal_arcFlags.map (lZ s I)).aP v
   have d:=((Obj.Flag.legal_owe.map (z.legal_X.map v)).aP (h.aP (lZ X I))).aP (h.aP (lZ Y I))
   exact d.aP (lZ t I))
 intro v sub
 rw [Obj.Flag.owe_eq_val,z.arcFlags_shift hs sub.le]
 exact AlmostEq.refl _
set_option maxHeartbeats 445000 in
theorem radMass_tail_sq (x:(z.rad s).Pieced g X) (y:(z.rad s).Pieced g Y)
   (hx:X.Fits g) (hy:Y.Fits g) {t:z.G.R} (mt:g.Mod t) :
   s.RadMass g (fun v=>((z.arcFlags s v X).tail (z.arcFlags s v Y) t)^2) :=
 Slot.RadMass.of_trail
   (fun _ sub=>Trailing.trail_tail (z.fits_arcFlags hs sub.le hx)
                                      (z.fits_arcFlags hs sub.le hy))
   (fun _ _=>z.radMass_owe hs x y _) mt (lF fun I _ v=>by
   have h:=(z.legal_arcFlags.map (lZ s I)).aP v
   have d:=((Obj.Flag.legal_tail.map (z.legal_X.map v)).aP (h.aP (lZ X I))).aP (h.aP (lZ Y I))
   exact (Scale.legal_pow 2).map (d.aP (lZ t I)))
set_option maxHeartbeats 445000 in
theorem radMass_d_sq (x:(z.rad s).Pieced g X) (y:(z.rad s).Pieced g Y)
   (hx:X.Fits g) (hy:Y.Fits g) :
   s.RadMass g (fun v=>((z.arcFlags s v X).d (z.arcFlags s v Y))^2) :=
 Slot.RadMass.of_trails
   (fun _ sub=>Trailing.trails_d (z.fits_arcFlags hs sub.le hx)
                                    (z.fits_arcFlags hs sub.le hy))
   (fun t _=>(z.radMass_owe hs x y t).add (z.radMass_owe hs y x t)) (lF fun I _ v=>by
   have h:=(z.legal_arcFlags.map (lZ s I)).aP v
   have d:=((Obj.Flag.legal_d.map (z.legal_X.map v)).aP (h.aP (lZ X I))).aP (h.aP (lZ Y I))
   exact (Scale.legal_pow 2).map d)
theorem d₁_arcFlags_sum {I:NSA.Obj} [Testable I] [z.G.Small I]
   (x:(z.rad s).Pieced g X) (y:(z.rad s).Pieced g Y)
   (v:I→ Slot)
   (small:g.Mod (hcard I))
   (sub:∀ i,(v i).RadSub s)
   (disj:∀ i j,i≠j→(v i).Apart (v j))
   (lv:Lg v:=by solve_by_elim [lA,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
   lP (g.v) ((Scale.sum (fun i=>(z.arcFlags s (v i) X).d₁ (z.arcFlags s (v i) Y))).val) ((X.d₁ Y).val):=by
 simpa only [z.arcFlags_self hs] using (z.radMass_d₁ hs x y).sum_le
   (fun t _=>B35.le (D37.lo ((z.arcFlags s t X).d₁_nonneg (z.arcFlags s t Y))))
   v small sub disj lv
end Station
end Square
end
end
end OAI.NumberTheory.RankCircuits
