import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P084
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
lemma note_mask (f:IPred (z.k.fin p)) (s) :
  z.Note s (z.prune (z.placeFlag f)) (z.mask f):=by
 exact z.toParams.harborNote f s
variable {s t:Slot} {a b:Mode}
lemma carry_mask (hp:z.Has p) (hs:z.Live s) (ha:z.Valid a)
  (f:IPred (z.k.fin p)) (U):(z.carry s p a a (z.mask f)).image U<=U:=by
 have h:=z.cruise_note hp hs ha ha (z.note_mask f s) (z.prune_sends ..)
 exact h.paints.prunes h.source U
variable (hp:z.Has p) (hs:z.Live s)
include hp hs
lemma vol_stern (a) :
  (AlmostEq z.G.v (z.vol (z.stern (p:=p) s a) (z.bowtop s a)) (z.bar*s.mu)):=by
 rw [stern,bowtop, <- stroke_four_two,Wind.swap,Wind.vol]
 exact z.vol_gust hp hs (z.gaps.2.2.2.1.mono z.rG.le) (z.beats_bar p) a
omit hp hs in
lemma payload {w} (h:z.G.Mod w):z.B*z.G.res w=z.G.res (z.bar*w) :=
 (Scale.res_mul (z.gaps.2.2.2.1.mono z.rG.le) h).symm
lemma free_hull₂ :
  (z.hull₂ s p).obj.Free (2*z.B) (z.unit*z.G.res s.mu) :=
 (z.model_hull₂ hp hs).free_eight rfl (by
  have e:=(z.model_hull₂ hp hs).size.trans
   (z.vol_gust hp hs ((B35.twoMod z.G).mul (z.gaps.2.2.2.1.mono z.rG.le)) (z.beats_full p) _)
  rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
  rw [show 2*z.B=z.G.res (2*z.bar) by rw [Scale.res_mul (B35.twoMod z.G) (z.gaps.2.2.2.1.mono z.rG.le),Scale.res_ofNat],←Scale.res_mul ((B35.twoMod z.G).mul (z.gaps.2.2.2.1.mono z.rG.le)) (hs.mu.2.mono z.dLeG)]
  exact (Scale.res_eq e.symm).symm)
lemma free_hull (a) :
  (z.hull s p a).obj.Free z.B (z.unit*z.G.res s.mu) :=
 (z.model_hull_any hp hs a).free_four (z.stroke_four_two _) (by
  rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
  rw [z.payload (hs.mu.2.mono z.dLeG)]
  exact (Scale.res_eq ((z.model_hull_any hp hs a).size.trans (z.vol_stern hp hs _)).symm).symm)
variable (ha:z.Valid a) (hb:z.Valid b)
include ha hb
lemma stern_top:z.stern (p:=p) s a<=z.bowtop s b :=
 z.stroke_inward hp hs (Scale.Mod.mono ha z.gaps_buoy.1.le) (Scale.Mod.mono hb z.gaps_buoy.1.le) (by norm_num)
lemma carry_one_range (h:z.Visa (p:=p) s a b 1) :
  Marks (z.hull s p b) (z.carry s p a b 1).range (z.bowtop (p:=p) s a):=by
 have:=(z.cruise_one hp hs ha hb h).range
  (z.model_hull hp hs ha) (z.model_hull hp hs hb)
 rwa [Rod.one_send,sup_of_le_right (z.stern_top hp hs hb ha)] at this
lemma carry_dim (h:z.Visa (p:=p) s a b 1) :
  (z.carry s p a b 1).range.dim/z.unit =
   z.B*z.G.res s.mu - (z.wharf s p b - z.wharf s p a):=by
 have lo:=z.stern_top hp hs hb ha
 have hi:z.bowtop (p:=p) s a<=z.bowtop s b:=Wind.mono _ h.le
 have m:=z.model_hull hp hs hb
 have d:=z.vol_stern hp hs b
 have l:z.vol (z.bowtop (p:=p) s a) (z.bowtop s b)=z.drag s p b - z.drag s p a:=by
  rw [← z.debt_eq hi,drag_sub,bowtop,bowtop,debt_wind]
 rw [← z.vol_add m.link lo hi,l] at d
 rw [z.payload (hs.mu.2.mono z.dLeG)]
 have e:=(d.trans (Scale.res_approx ((z.gaps.2.2.2.1.mono z.rG.le).mul (hs.mu.2.mono z.dLeG)))).sub
  ((z.wharf_follows hp hs hb).sub (z.wharf_follows hp hs ha))
 rw [add_sub_cancel_right] at e
 exact Scale.R.eq_iff.mpr ((m.dim (z.carry_one_range hp hs ha hb h) lo hi).trans e)
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed ℝ)}
variable {y w:(fixed ℝ)} {j:(fixed ℕ)}
variable {s t:Slot} {a b:Mode}
variable (hp:z.Has p) (hs:z.Live s)
lemma fits_sea (hp:z.Has p) (hx:z.Strip x) :
  Fits (z.stage₂ p x) (z.sea (p:=p)) z.earth:=by
 rw [← z.wall_sea];exact z.master_fits₂ hp hx
def launch₂ (s:Slot) (p:HPrime) (x:(fixed ℝ)) :
  (HX.Hom ((z.stage₂ p x).obj) ((z.hull₂ s p).obj)) :=
 render (z.Live s/\z.Strip x) _ _ _ _ _ _ 1
  (λh hp=>⟨z.fits_sea hp h.2,z.model_hull₂ hp h.1⟩)
def launch (s:Slot) (p:HPrime) (x:(fixed ℝ)) :
  (HX.Hom ((z.stageY p x).obj) ((z.hull s p .canon).obj)) :=
 render (z.Live s/\z.Strip x) _ _ _ _ _ _ 1
  (λh hp=>⟨z.master_fitsY hp h.2,z.model_hull hp h.1 z.valid_canon⟩)
lemma legal_launch:Legal z.launch:=by
 unfold launch
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 x gx => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have hx:=gx
 have f:=(legal_and.map (z.harborLive hs)).app (z.harborStrip hx)
 have g:=((legal_render (z:=z)).map hp).app f
 have c:=legal_auto Mode.canon N
 have u:=(g.app ((z.legal_stageY.map hp).app hx)).app (((z.legal_hull.map hs).app hp).app c)
 have B:=z.harborBerth hp hs c
 have e:=z.harborEarth hp
 have v:=(u.app (z.harborRaise hp (z.harborStroke hp 4 e))).app (z.harborRaise hp e)
 have w:=(v.app (z.harborStroke hp 6 B)).app (z.harborStroke hp 2 B)
 exact (w.app (z.harborOne hp)).app (plot_proof _)
lemma legal_launch₂:Legal z.launch₂:=by
 unfold launch₂
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 x gx => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have hx:=gx
 have f:=(legal_and.map (z.harborLive hs)).app (z.harborStrip hx)
 have g:=((legal_render (z:=z)).map hp).app f
 have c:=legal_auto Mode.canon N
 have u:=(g.app ((z.legal_stage₂.map hp).app hx)).app ((z.legal_hull₂.map hs).app hp)
 have B:=z.harborBerth hp hs c
 have e:=z.harborEarth hp
 have v:=(u.app (z.harborSea hp)).app e
 have w:=(v.app (z.harborStroke hp 8 B)).app B
 exact (w.app (z.harborOne hp)).app (plot_proof _)
section
lemma earth_plain (s):z.earth<=z.plain (p:=p) s:=by rw [plain_eq];exact le_sup_left
lemma stroke_two_four (K:z.soil p):(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) K)))=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) K):=by
 rw [Wind.swap,stroke_four_two]
end
include hp hs
lemma plot_launch₂ (hx:z.Strip x) :
  Plot (z.stage₂ p x) (z.hull₂ s p) (z.launch₂ s p x)
   z.sea z.earth (z.baseboard (p:=p) s) (z.plain s) 1 :=
 plot_render ⟨hs,hx⟩ hp (Rod.sends_one.mpr (z.sea_plain hp hs))
  (Rod.sends_one.mpr (z.earth_plain s))
lemma plot_launch (hx:z.Strip x) :
  Plot (z.stageY p x) (z.hull s p .canon) (z.launch s p x)
   z.tailstock z.stock (z.stern (p:=p) s .canon) (z.bowtop s .canon) 1:=by
 have m:=z.model_hull hp hs z.valid_canon
 refine plot_render ⟨hs,hx⟩ hp (Rod.sends_one.mpr ?_) (Rod.sends_one.mpr ?_)
 · exact sup_le m.low (by rw [stroke_two_four];exact Wind.mono _ (z.earth_plain s))
 · exact sup_le m.high (Wind.mono _ (z.earth_plain s))
lemma clip_launch₂ (hx:z.Strip x) (l:t <= s) :
  (z.clipHull₂ s t p).comp (z.launch₂ s p x)=z.launch₂ t p x :=
 ((z.plot_clipHull₂ hp hs l).comp (z.plot_launch₂ hp hs hx)).eq
  (z.plot_launch₂ hp (hs.mono l) hx) (one_mul _)
lemma clip_launch (hx:z.Strip x) (l:t <= s) :
  (z.clipHull s t p .canon).comp (z.launch s p x)=z.launch t p x :=
 ((z.plot_clipHull hp hs z.valid_canon l).comp (z.plot_launch hp hs hx)).eq
  (z.plot_launch hp (hs.mono l) hx) (one_mul _)
omit hs
variable {M:z.mat} (g:z.Pass x y M)
include g
lemma plot_iy₂ :
  Plot (z.stage₂ p x) (z.stage₂ p y) (z.vy₂ p x y M)
   (z.sea (p:=p)) z.earth z.sea z.earth (z.nib M) :=
 ⟨z.sign_iy₂ hp g,z.fits_sea hp g.left.strip,z.fits_sea hp g.right.strip,
  z.nib_sea g.ok,z.nib_earth g.ok⟩
lemma plot_iy :
  Plot (z.stageY p x) (z.stageY p y) (z.vy p x y M)
   (z.tailstock (p:=p)) z.stock z.tailstock z.stock (z.nib M) :=
 ⟨z.sign_iy hp g,z.master_fitsY hp g.left.strip,z.master_fitsY hp g.right.strip,
  z.raise_send (z.nib_sea g.ok) ((Wind.sends ..).mpr (z.nib_earth g.ok)),
  z.raise_send (z.nib_sea g.ok) (z.nib_earth g.ok)⟩
include hs
lemma launch_iy₂ :
  (z.launch₂ s p y).comp (z.vy₂ p x y M)=(z.upright₂ s p M).comp (z.launch₂ s p x) :=
 ((z.plot_launch₂ hp hs g.right.strip).comp (z.plot_iy₂ hp g)).eq
  ((z.cruise_upright₂ hp hs g.ok).comp (z.plot_launch₂ hp hs g.left.strip)) (by simp)
lemma launch_iy :
  (z.launch s p y).comp (z.vy p x y M) =
   (z.upright s p .canon .canon M).comp (z.launch s p x) :=
 ((z.plot_launch hp hs g.right.strip).comp (z.plot_iy hp g)).eq
  ((z.cruise_upright hp hs z.valid_canon g.ok).comp (z.plot_launch hp hs g.left.strip))
  (by simp)
end Boat
section
open HX.Obj
variable {G:Scale} {σ:Sig G} {C:HX G σ} {X Y Z:C.Obj}
lemma tide_cost {f:(HX.Hom X Z)} {g:(HX.Hom Y Z)} {a:(HX.Hom X X)} {b:(HX.Hom Y Y)}
  {i:(HX.Hom X Y)} {r:(HX.Hom Y X)}
  (split:r.comp i=Hom.id _) (arc:r.comp b=a.comp r)
  (extends':g.comp i=f) (full:(g.comp b).Surjective) :
  Z.dim - (f.comp a).rank<=Y.dim - X.dim:=by
 have si {o} (x:X.El o):r (i x)=x:=by simpa using Hom.congr split x
 have decomp:(g.image r.ker)⊔(f.comp a).range = ⊤ := by
  refine top_unique (λ _ z _=>Sub.mem_sup.mpr ?_)
  obtain ⟨y,rfl⟩:=full z
  have k:((r.ker).contains (b y - i (a (r y)))):=by
   simpa [Hom.mem_ker,si,sub_eq_zero] using Hom.congr arc y
  exact ⟨_,Hom.mem_image.mpr ⟨_,k,rfl⟩,_,(f.comp a).apply_mem_range (r y),
   by rw [← extends'];simp⟩
 have m:=Sub.dim_inf_add_sup (g.image r.ker) (f.comp a).range
 have rk:r.Surjective:=by intro _ x;exact ⟨_,si x⟩
 have d:=r.dim_ker_add_range
 rw [decomp,Sub.dim_top] at m
 rw [rk.range,Sub.dim_top] at d
 unfold Hom.rank
 linarith [(g.image r.ker⊓(f.comp a).range).dim_nonneg,g.dim_image_le r.ker]
end
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed ℝ)}
variable {y w:(fixed ℝ)} {j:(fixed ℕ)}
private lemma tideSmall {G:Scale} {x y:G.R} (hx:0<x) (hy:0<y) :
  ∃ d,0<d/\d<=1/\x*d<y:=by
 have hp:=mul_pos (show (0:G.R)<2 by norm_num) hx
 refine ⟨min 1 (y/(2*x)),lt_min zero_lt_one (div_pos hy hp),min_le_left .., ?_⟩
 have h:=(le_div_iff₀ hp).mp (min_le_right (1:G.R) (y/(2*x)))
 linarith only [h,hy]
set_option maxHeartbeats 460000 in
private lemma tideGrowth (hp:z.Has p) (hx:z.Width x) :
  (z.Vy x p).dim=z.B*(z.unit*z.G.res x) :=
 (z.free_Vy' hp x).dim.trans (congrArg (λv=>z.B*v) (z.dim_strip hx.strip))
set_option maxHeartbeats 460000 in
private lemma tideAdvance (hp:z.Has p) (hx:z.Width x)
  (d:z.G.R) (pos:0<d) (sm:d<=1) :
  ∃ y,z.Width y/\z.G.res x<z.G.res y/\AlmostLE z.G.v x y ∧
   (z.Vy y p).dim - (z.Vy x p).dim=(z.B*z.unit)*d:=by
 let y:=x+d.val
 have d0:(0:Hy ℝ)<=d.val:=by simpa only [Scale.R.val_zero] using (Scale.R.val_le.mpr pos.le)
 have d1:d.val<=(1:Hy ℝ):=by simpa only [Scale.R.val_one] using (Scale.R.val_le.mpr sm)
 have md:=B35.unit z.d d0 d1
 have hy:z.Width y:=⟨add_nonneg hx.1 d0,hx.2.add md⟩
 have eq:z.G.res y=z.G.res x+d:=by unfold y;rw [Scale.res_add (hx.2.mono z.dLeG) (md.mono z.dLeG),Scale.res_val]
 have lt:z.G.res x<z.G.res y:=by rw [eq];exact lt_add_of_pos_right _ pos
 refine ⟨y,hy,lt,AlmostLE.of_le (le_add_of_nonneg_right d0),?_⟩
 rw [z.tideGrowth hp hy,z.tideGrowth hp hx,eq,mul_add,mul_add,add_sub_cancel_left,mul_assoc]
set_option maxHeartbeats 460000 in
private lemma tideBound {Y:z.H.Obj} {f:(HX.Hom (z.Vy x p) Y)} {a b:(fixed ℝ)}
  (hp:z.Has p) (hx:z.Width x) (hy:z.Width y) (l:AlmostLE z.G.v x y)
  (h:∃ g:(HX.Hom (z.Vy y p) Y),g.comp (z.vy p x y 1)=f/\(g.comp (z.lunar p y a b)).Surjective) :
  Y.dim - (f.comp (z.lunar p x a b)).rank<=(z.Vy y p).dim - (z.Vy x p).dim:=by
 obtain ⟨g,comm,surj⟩:=h
 exact tide_cost (z.snip_iy hp hx hy l) (z.snip_lunar hp hx.strip hy.strip l a b) comm surj
set_option maxHeartbeats 480000 in
lemma tide {Y:z.H.Obj} {f:(HX.Hom (z.Vy x p) Y)} {a b:(fixed ℝ)}
  (hp:z.Has p) (hx:z.Width x)
  (h:∀ y,z.Width y->z.G.res x<z.G.res y →
   ∃ g:(HX.Hom (z.Vy y p) Y),g.comp (z.vy p x y 1)=f/\(g.comp (z.lunar p y a b)).Surjective) :
  (f.comp (z.lunar p x a b)).Surjective:=by
 rw [Hom.surjective_iff_dim_le_rank]
 by_contra! e
 let r:=(f.comp (z.lunar p x a b)).rank
 change r<Y.dim at e
 obtain ⟨d,pos,sm,gap⟩:∃ d,0<d/\d<=1/\(z.B*z.unit)*d<Y.dim - r:=by
  exact tideSmall (mul_pos z.B_pos z.unit_pos) (sub_pos.mpr e)
 obtain ⟨y,hy,lt,l,m⟩:=z.tideAdvance hp hx d pos sm
 exact (not_lt_of_ge ((z.tideBound hp hx hy l (h y hy lt)).trans m.le)) gap
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable {J:NSA.Obj.{0}}
variable (f:(Arr J ((Arr z.k.Gal z.k.K)))) (l:(Arr z.L J)) (k:(Arr z.L (fixed ℤ)))
variable (hp:z.Has p) (hs:z.Live s)
section
include hp hs
lemma plot_trim :
  z.Cruise (z.sail s s p .sep .sep (z.trim s p f l k)) (z.trim s p f l k) :=
 z.plot_sail hp hs hs z.valid_sep z.valid_sep (z.trim_preserves ..)
lemma bij_trim:(z.sail s s p .sep .sep (z.trim s p f l k)).Bijective:=by
 have g:=z.plot_trim f l k hp hs
 have h:=z.plot_trim f l (z.antiskew k) hp hs
 have m:=(z.model_hull hp hs z.valid_sep).idPlot
 have c:=(g.comp h).eq m (z.trim_cancel ..)
 have e:=z.trim_cancel f l (z.antiskew k) s p
 rw [show z.antiskew (z.antiskew k)=k by (refine (askMass (adLand (adLand start z.toParams.L) k) _).use ?_;rintro ⟨⟨_,cap0⟩,k⟩);simp] at e
 apply Hom.bijective_of_inverse (z.sail s s p .sep .sep (z.trim s p f l (z.antiskew k)))
 · intro;rw [← Hom.comp_apply,(h.comp g).eq m e,Hom.id_apply]
 · intro;rw [← Hom.comp_apply,c,Hom.id_apply]
end
open Classical in
def trueGlass (s:Slot) (p:HPrime) {J:NSA.Obj.{0}}
  (f:(Arr J ((Arr z.k.Gal z.k.K)))) (l:(Arr z.L J)) (k:(Arr z.L (fixed ℤ))) :
  (z.hull s p .sep).obj.Aut :=
 if h:z.Live s/\z.Has p then ⟨_,z.bij_trim f l k h.2 h.1⟩ else .refl _
include hp hs
lemma plot_trueGlass :
  z.Cruise (z.trueGlass s p f l k).hom (z.trim s p f l k):=by
 rw [trueGlass,dite_eq_left (And.intro hs hp)]
 exact z.plot_trim f l k hp hs
lemma fix_true {U L} (m:Marks (z.hull s p .sep) U L) (d:z.stern s .sep<=L)
  (h:(z.trim s p f l k).Sends L L) :
  (z.trueGlass s p f l k).hom.image U=U :=
 HX.Obj.Sub.eq_of_le_of_dim_ge ((z.plot_trueGlass f l k hp hs).paints.maps m m d h)
  ((z.trueGlass s p f l k).dim_image U).ge
lemma true_canon :
  (z.trueGlass s p f l k).hom.image (z.carry s p .canon .sep 1).range =
   (z.carry s p .canon .sep 1).range:=by
 refine z.fix_true f l k hp hs (z.carry_one_range hp hs z.valid_canon z.valid_sep ?_)
  (z.stern_top hp hs z.valid_sep z.valid_canon)
  ((Wind.sends ..).mpr (z.trim_preserves ..))
 exact z.visa_one (by (refine (askMass start _).use ?_;rintro ⟨⟩);decide) (z.berth_shape (by (refine (askMass start _).use ?_;rintro ⟨⟩);decide) (by (refine (askMass start _).use ?_;rintro ⟨⟩);decide) _)
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
lemma CanDraw.plot {z:Boat} [Fair z] {X Y:z.Stage} {K L P Q:z.soil p} {r}
  (h:CanDraw X Y K L P Q r):Plot X Y h.draw K L P Q r :=
 ⟨h.paints,h.source,h.target.fits,h.low,h.high⟩
abbrev keelLens (s t:Slot):z.soil p:=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) (z.joint s t))
def deckPair (s t:Slot) (p:HPrime) :=
 z.theater (z.keelLens (p:=p) s t) (z.rimLens s t)
variable {z} {s t:Slot} {k:(fixed ℕ)}
namespace Hinge
variable (h:z.Hinge s t p k)
include h
lemma model_deckPair :
   Model (z.deckPair s t p) (z.keelLens (p:=p) s t) (z.rimLens s t) :=
 z.theater_model h.has (h.joint_sea (by norm_num))
   (z.stroke_anti (by norm_num) _)
   ((z.gust_le ..).trans (h.split.joint_roof _))
lemma canPort :
  CanDraw (z.deckPair s t p) (z.hull s p .canon)
   (z.keelLens (p:=p) s t) (z.rimLens s t) (z.stern s .canon) (z.bowtop s .canon) 1 :=
 ⟨h.model_deckPair.fits,h.air.portSide,
  Rod.sends_one.mpr (Wind.mono _ (z.joint_plain ..)),
  Rod.sends_one.mpr (Wind.mono _ (z.joint_plain ..))⟩
lemma canStar :
  CanDraw (z.deckPair s t p) (z.hull t p .canon)
   (z.keelLens (p:=p) s t) (z.rimLens s t) (z.stern t .canon) (z.bowtop t .canon) 1 :=
 let a:=(z.joint_le (p:=p) s t).trans inf_le_right
 ⟨h.model_deckPair.fits,h.air.starSide,
  Rod.sends_one.mpr (Wind.mono _ a),Rod.sends_one.mpr (Wind.mono _ a)⟩
lemma fullPort:h.canPort.draw.Surjective:=by
 refine h.canPort.plot.surj h.model_deckPair h.air.portSide ?_
 rw [Rod.one_send,rimLens,bowtop,← plain,z.plain_eq,Wind.sup,z.ghost_wind]
 exact sup_le ((Wind.mono _ (z.earth_joint ..)).trans le_sup_right)
  ((z.ghost_stern ..).trans le_sup_left)
lemma fiberComm :
  (z.sightLo s t p).comp h.canPort.draw=(z.sightHi s t p).comp h.canStar.draw:=by
 rw [sightHi,
  show (- (z.sightAux s t p)).comp _ = -( (z.sightAux s t p).comp h.canStar.draw) from
   Hom.ext (λ _=>by simp [Hom.neg_apply,Hom.comp_apply]),
  eq_neg_iff_add_eq_zero]
 have g:=(h.plot_Lo.comp h.canPort.plot).add (h.plot_aux.comp h.canStar.plot)
 refine g.paints.eq_of (g.target.paints_zero _) g.source g.target ?_
 rw [mul_one,mul_one]
 intro c x hx
 rw [Rod.sub_hit,Rod.zero_hit,sub_zero]
 exact ((Wind.sends ..).mpr h.split.sends_sum) hx
lemma fiberFill :
  (z.sightHi s t p).ker<=h.canStar.draw.image h.canPort.draw.ker:=by
 have a:=h.model_deckPair.marks_top.inf h.canPort.plot.ker
 rw [top_inf_eq,Rod.one_pull] at a
 have b:=h.canStar.paints.image h.model_deckPair h.air.starSide a
  (le_inf h.model_deckPair.le (Rod.sends_one.mp h.canPort.low)) inf_le_left
  h.canStar.low (h.canStar.high.on inf_le_left)
 refine h.marks_Hi.le b ((Wind.mono _ h.split.swap.slit_fill).trans ?_)
 rw [Rod.one_send,Wind.sup,Wind.inf,z.ghost_wind,z.ghost_wind,z.joint_swap]
 exact sup_le_sup (z.ghost_stern ..) (inf_le_inf le_rfl (z.ghost_stern ..))
end Hinge
end Boat
lemma square_neg_hom {G:Scale} {σ:Sig G} {C:HX G σ} {X Y Z U:C.Obj}
  {f:(HX.Hom X Y)} {g:(HX.Hom Z U)} {a:(HX.Hom X Z)} {b:(HX.Hom Y U)}
  (h:b.comp f=g.comp a):b.comp (-f)=(-g).comp a:=by
 apply HX.Hom.ext;intro x
 rw [Hom.comp_apply,Hom.neg_apply,Hom.comp_apply,Hom.neg_apply,
  Hom.apply_neg,← Hom.comp_apply,h,Hom.comp_apply]
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
def shrinkGlass (s t r u p):=z.refract s t r u p 1
lemma legal_shrinkGlass:Legal z.shrinkGlass:=by
 unfold shrinkGlass
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λ _ r2 r gr =>
  plot_fun λ _ r3 u gu =>
  plot_fun λN r4 p gp => ?_
 have hs:=((((gs.reindex r1).reindex r2).reindex r3).reindex r4)
 have ht:=(((gt.reindex r2).reindex r3).reindex r4)
 have hr:=((gr.reindex r3).reindex r4)
 have hu:=(gu.reindex r4)
 have hp:=gp
 exact (((((z.legal_refract.map hs).app ht).app hr).app hu).app hp).app (z.harborOne hp)
variable {z} {s t:Slot} {k:(fixed ℕ)}
namespace Hinge
variable (h:z.Hinge s t p k)
include h
lemma shrink_sights {r u} (l:r <= s) (m:u<=t) (g:z.Hinge r u p k) :
   (z.shrinkGlass s t r u p).comp (z.sightLo s t p) =
    (z.sightLo r u p).comp (z.clipHull s r p .canon) ∧
   (z.shrinkGlass s t r u p).comp (z.sightHi s t p) =
    (z.sightHi r u p).comp (z.clipHull t u p .canon):=by
 have a:=h.refract g (Rod.sends_one.mpr (h.split.joint_mono l m g.split))
   (Rod.sends_one.mpr (inf_le_inf (z.berth_mono l _) (z.berth_mono m _)))
 constructor
 · refine (a.comp h.plot_Lo).eq_of
    (g.plot_Lo.comp (z.plot_clipHull h.has h.low z.valid_canon l)) ?_
   rw [one_mul,mul_one]
   exact (Wind.sends ..).mpr (h.split.polaris_mono l m g.split _)
 · refine square_neg_hom ((a.comp h.plot_aux).eq_of
    (g.plot_aux.comp (z.plot_clipHull h.has h.high z.valid_canon m)) ?_)
   rw [one_mul,mul_one,rim_swap]
   exact (Wind.sends ..).mpr (h.split.swap.polaris_mono m l g.split.swap _)
end Hinge
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable {r:z.Pen p}
def Prepaid (s:Slot) (r:z.Pen p) :=
 ((z.stroke 1).pen*r).Sends (z.plain s) (z.plain s)
def draft (s:Slot):z.soil p :=
 (z.stroke 1).pen.pull (z.baseboard s)
lemma draft_eq (s):z.draft (p:=p) s=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 7) (z.plain s)):=by
 rw [draft,Wind.pull,baseboard,show (8:(fixed ℕ))=1+7 by norm_num,stroke_add,Wind.mul,Wind.inv]
lemma base_draft (s):z.baseboard (p:=p) s<=z.draft s:=by
 rw [draft_eq];exact z.stroke_anti (by norm_num) _
lemma Prepaid.base {z:Boat} {r:z.Pen p} (h:z.Prepaid s r) :
  r.Sends (z.baseboard s) (z.draft s):=by
 rw [draft,←Rod.pull_iff,←Rod.mul_pull,Rod.pull_iff]
 exact (Wind.sends ..).mpr h
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha hb
lemma prepaid (k:r.Sends (z.berth s a) (z.berth s b)):z.Prepaid s r:=by
 replace k:=(Wind.sends (z.ballast (-a.shift)) ..).mpr k
 rw [← berth_twist, <- berth_twist] at k
 refine Rod.Sends.mul ?_ (k.on (z.berth_shape (by (refine (askMass (adLand start a) _).use ?_;rintro ⟨_,a⟩);exact Fin.zero_le _) (by simp) s))
 rw [← Rod.send_iff]
 refine z.one_inward hp hs ?_ (Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le)
 unfold Light;rw [Mode.shift_twist,load_add,show z.load (-a.shift) = -z.load a.shift by (refine (askMass (adLand (adLand start a) z.toParams.n) _).use ?_;rintro ⟨⟨_,a⟩,cap1⟩);simp [neg_div]];rw [← sub_eq_add_neg];exact (Scale.Mod.sub hb ha).mono z.gaps_buoy.1.le
end Boat
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open Classical
variable {s t:Slot} {a b:Mode}
def rewind (p:HPrime) (q:(fixed ℕ)) (a:Mode) :=
 if p=z.q then a.twist q else a
lemma light_rewind {q} (hq:z.Seat q) (ha:z.Light a):z.Light (z.rewind p q a):=by
 unfold rewind;split
 · unfold Light;rw [Mode.shift_twist,load_add];exact Scale.Mod.add ha (Scale.Mod.mono hq z.gaps_buoy.1.le)
 · exact ha
lemma valid_unwind' {q} (hq:z.Seat q) (ha:z.Valid a):z.Valid (z.unwind p q a):=by
 unfold unwind;split
 · exact ha.twist (by unfold load;rw [show ((-(q:(fixed ℤ)):(fixed ℤ)):(fixed ℝ)) =
     - ((q:(fixed ℤ)):(fixed ℝ)) by (refine (askMass (adLand start q) _).use ?_;rintro ⟨_,q⟩);simp];rw [neg_div];exact Scale.Mod.neg hq)
 · exact ha
lemma rewind_unwind (p q a):z.rewind p q (z.unwind p q a)=a:=by
 unfold rewind unwind;split
 · rw [← Mode.twist_add,neg_add_cancel,Mode.twist_zero]
 · rfl
def winch (q:(fixed ℕ)):z.Wind p:=z.jib z.q q
lemma winch_berth (s a q) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.berth s a))=z.berth s (z.rewind p q a):=by
 unfold winch rewind;split
 · subst p;rw [jib_p,berth_twist]
 · exact z.jib_off_berth (Ne.symm ‹_›) s a _
lemma winch_bowtop (s a q) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a))=z.bowtop s (z.rewind p q a):=by
 rw [bowtop,Wind.swap,winch_berth]
lemma winch_stern (s a q) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.stern s a))=z.stern s (z.rewind p q a):=by
 rw [stern,Wind.swap,winch_berth]
structure Hoist (s:Slot) (p:HPrime) (q:(fixed ℕ)) (a:Mode):Prop where
 deep:z.baseboard s<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.stern s a))
 roll:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) (z.plain s))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a))
 safe:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a))<=z.plain s
lemma Hoist.base {z:Boat} {q} (h:z.Hoist s p q a) :
  z.baseboard s<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a)) :=
 h.deep.trans (Wind.mono _ (z.stroke_anti (by norm_num) _))
variable (hp:z.Has p) (hs:z.Live s)
variable {q:(fixed ℕ)} (hq:z.Seat q)
include hp hs hq
lemma stirs (ha:z.Light a):z.Hoist s p q a:=by
 have h:z.Light (z.rewind p q a):=z.light_rewind hq ha
 constructor
 · rw [winch_stern]
   exact z.stroke_inward hp hs (Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le) h (by norm_num)
 · rw [winch_bowtop]
   exact z.stroke_inward hp hs (Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le) h (by norm_num)
 · rw [winch_bowtop]
   exact z.stroke_le hp hs h (Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le) (by norm_num)
lemma drag_rewind (ha:z.Valid a) :
   (AlmostEq z.G.v (z.drag s p (z.rewind p q a)) ((z.wharf s p a - (if p=z.q then z.G.res (z.fare z.q q*s.nu) else 0)).val)):=by
 rw [rewind];split
 · subst p
   rw [← z.wharf_twist hp hs ha hq]
   exact z.wharf_follows hp hs (ha.twist hq)
 · rw [sub_zero];exact z.wharf_follows hp hs ha
lemma hoist_size (ha:z.Valid a) :
  (AlmostEq z.G.v (z.vol (z.baseboard s) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a)))) ((3*z.B/2*z.G.res s.mu+z.wharf s p a -
   (if p=z.q then z.G.res (z.fare z.q q*s.nu) else 0)).val)):=by
 let d:=z.rewind p q a
 have h:=z.stirs hp hs hq (Scale.Mod.mono ha z.gaps_buoy.1.le)
 rw [← z.debt_eq h.base,z.winch_bowtop,bowtop,baseboard,plain,
  <- z.debt_add (z.link_gust ..) ((z.link_room s d).trans (z.link_gust ..).symm),
  <- z.debt_add (z.link_room s d) (z.link_gust ..).symm,
  <- z.debt_neg ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow _ (z.berth s d))),z.debt_eq (z.gust_le ..),z.debt_eq (z.gust_le ..),
  <- plain,← drag]
 have full:=z.vol_gust hp hs ((B35.twoMod z.G).mul (z.gaps.2.2.2.1.mono z.rG.le)) (z.beats_full p) Mode.canon
 have mid:=z.vol_gust hp hs (B35.down (z.gaps.2.2.2.1.mono z.rG.le) (div_nonneg z.gaps.2.2.1.le zero_le_two) (div_le_self z.gaps.2.2.1.le one_le_two)) (z.beats_film p) d
 rw [mul_assoc] at full
 rw [div_mul_eq_mul_div] at mid
 rw [div_mul_eq_mul_div,mul_assoc,z.payload (hs.mu.2.mono z.dLeG)]
 rw [← sub_eq_add_neg]
 have drag:=z.drag_rewind hp hs hq ha
 rw [add_sub_assoc (3*_/2)]
 unfold d at *
 rw [plain]
 have md:=(z.gaps.2.2.2.1.mono z.rG.le).mul (hs.mu.2.mono z.dLeG)
 have m32:=B35.down (B35.twoMod z.G) (by norm_num:(0:Hy ℝ)<=3/2) (by norm_num)
 have k:=(Scale.res_approx md).mul_left m32
 refine (full.add (drag.sub mid)).trans ?_
 rw [Scale.R.val_add,Scale.R.val_div,Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_ofNat]
 apply AlmostEq.balance k
 ring
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed ℝ)}
variable {y w:(fixed ℝ)} {j:(fixed ℕ)}
lemma floodArc {s:Slot} {L:z.soil p} {Y:z.Stage} {f:(HX.Hom (z.Vy x p) Y.obj)}
   (hx:z.Width x)
   (model:Model Y ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) L)) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) L)))
   (sign:Paints (z.stageY p x) Y f ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) L)) 1)
   (earth:z.earth<=L)
   (gen:L<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) L)⊔z.earth)
   (off:∀ c:z.Cell p, ¬ c.Lit s -> ∀ u:z.yarn c,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) L)) u))
   (extra:∀ y j,z.Width y->z.Digits p j y->z.G.res x<z.G.res y →
    ∃ h,0<h /\ ∃ d,z.Plays d h/\(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast j) L)<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) L)) :
   (f.comp (z.lunar p x s.a s.b)).Surjective:=by
 have hp:=model.hp
 have top:z.stock<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) L):=sup_le model.high (Wind.mono _ earth)
 have cov:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) L)⊔z.stock=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) L):=by
   refine le_antisymm (sup_le model.le top) ((Wind.mono _ gen).trans ?_)
   rw [Wind.sup,stroke_two_four]
   exact sup_le_sup le_rfl le_sup_right
 have den:z.tailstock<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) L):=by
   refine sup_le model.low ?_
   rw [stroke_two_four];exact Wind.mono _ earth
 apply z.tide hp hx
 intro y hy lt
 have mk:CanDraw _ _ _ _ _ _ 1 :=
   ⟨z.master_fitsY hp hy.strip,model,Rod.sends_one.mpr den,Rod.sends_one.mpr top⟩
 refine ⟨mk.draw,?_,?_⟩
 · have l:(AlmostLE z.G.v x y):=(Scale.res_le_iff (hx.2.mono z.dLeG) (hy.2.mono z.dLeG)).mp lt.le
   exact (mk.paints.comp (z.sign_iy hp (hx.pass hy (z.sharp_eq.symm ▸ l))) mk.low).eq_same sign model.fits
    (by rw [one_mul,nib_one])
 let j:=z.step p y
 have m:z.Digits p j y:=z.step_digits hp hy.strip
 obtain ⟨h,pos,d,u,k⟩:=extra y j hy m lt
 have low:z.rim j<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 6) L)⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) L))):=by
   refine sup_le (model.low.trans le_sup_left) ?_
   rw [wall,Wind.sup,stroke_two_four,Wind.swap (z.gust d)]
   exact sup_le ((Wind.mono _ ((Wind.mono _ earth).trans k)).trans le_sup_right)
    ((Wind.mono _ earth).trans le_sup_left)
 refine flood (z.model_stageY m) model pos u low cov ?_
 have act:=(mk.paints.mono le_sup_left).comp (z.sign_lunar m s.a s.b) (Rod.sends_one.mpr low)
 rw [one_mul] at act
 refine act.congr mk.source ?_
 intro c v _
 by_cases hc:c∈z.fog s.a s.b
 · rw [Rod.sub_hit,Rod.one_hit,bow,z.prune_on hc,sub_self];simp
 · exact (off c (Cell.fog_lit.not.mp hc) _).mono le_sup_left
end Boat
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
lemma bow_part (l:t <= s) (x) (K:z.soil p) :
   (z.bow s.a x - z.bow t.a x).Sends K (z.ghost t):=by
 intro c y _
 by_cases h:c.Lit t
 · rw [Rod.sub_hit,bow,bow]
   by_cases k:c∈z.fog s.a x
   · rw [z.prune_on k,z.prune_on ((h.fog l x).mp k),sub_self];simp
   · rw [z.prune_off k,z.prune_off ((h.fog l x).not.mp k),sub_self];simp
 · exact z.ghost_all h _
def rotor (s p a) (x:(fixed ℝ)):RadialView (z.hull s p a).obj :=
 λy=>z.sail s s p a a (z.bow x y)
def radar (s p a):=z.rotor s p a s.a
lemma legal_rotor:Legal z.rotor:=by
 unfold rotor
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λ _ r2 a ga =>
  plot_fun λ _ r3 x gx =>
  plot_fun λN r4 y gy => ?_
 have hs:=((((gs.reindex r1).reindex r2).reindex r3).reindex r4)
 have hp:=(((gp.reindex r2).reindex r3).reindex r4)
 have ha:=((ga.reindex r3).reindex r4)
 have hx:=(gx.reindex r4)
 have hy:=gy
 exact (((((z.legal_sail.map hs).app hs).app hp).app ha).app ha).app (z.harborBow hp hx hy)
lemma legal_radar:Legal z.radar:=by
 unfold radar
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 a ga => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have ha:=ga
 exact (((z.legal_rotor.map hs).app hp).app ha).app (Lift.plot_map Band.a (Lift.plot_map Stamp.toBand hs))
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha
lemma cruise_rotor (x y):z.Cruise (z.rotor s p a x y) (z.bow x y) :=
 z.plot_sail hp hs hs ha ha (z.bow_sends ..)
lemma cruise_radar (x):z.Cruise (z.radar s p a x) (z.bow s.a x):=z.cruise_rotor hp hs ha ..
lemma rotor_rainbow :
    z.Rainbow (z.hull s p a) (z.stern (p:=p) s a) (z.bowtop s a)
      (z.rotor s p a) (z.bar*s.t) s.a s.b where
  model:=z.model_hull hp hs ha
  legal:=by exact λI=>(((z.legal_rotor.map (legal_auto s I)).app (legal_auto p I)).app (legal_auto a I)).app (legal_auto s.a I)
  sign x y:=(z.cruise_rotor hp hs ha x y).paints
  pos:=s.a_pos
  le:=s.lt.le
  cap:=s.b_le.trans (by rw [mul_comm];gcongr <;> (first | exact le_of_lt (HB.a_pos s.I) | exact HPrime.num_two_le p))
  md:=(z.gaps.2.2.2.1.mono z.rG.le).mul ((z.t29 hs).mono z.dLeG)
  density c hc:=by
    rw [stern,bowtop,←stroke_four_two,Wind.swap,density_wind]
    exact z.density_gust hs (z.gaps.2.2.2.1.mono z.rG.le) (z.beats_bar p) a c (Cell.fog_lit.mp hc)
  total:=by
    rw [mul_assoc, <-s.full.muOn,s.muOn_full]
    exact (z.model_hull hp hs ha).size.trans (z.vol_stern hp hs a)
lemma radar_on:(z.radar s p a).On s.a s.b:=(z.rotor_rainbow hp hs ha).on
lemma radar_rank {x y} (c:s.Cell x y) :
  ((z.radar s p a).slice x y).range.dim=z.B*(z.unit*z.G.res (s.muOn x y)):=by
 have k:=z.rotor_rainbow hp hs ha
 rw [radar,k.slice c.1 c.2.1 c.2.2]
 have d:=k.dim c.1 c.2.1 c.2.2
 rw [mul_assoc,←c.muOn] at d
 rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
 rw [z.payload (B35.down (hs.mu.2.mono z.dLeG) (s.muOn_nonneg c.2.1) ((le_abs_self _).trans (s.abs_muOn _ _)))];exact (Scale.res_eq d.symm).symm
lemma clipHull_radar (l:t <= s) (x) :
  (z.clipHull s t p a).comp (z.radar s p a x) =
   (z.radar t p a x).comp (z.clipHull s t p a):=by
 have h:=z.plot_clipHull hp hs ha l
 refine (h.comp (z.cruise_radar hp hs ha x)).eq_of
  ((z.cruise_radar hp (hs.mono l) ha x).comp h) ?_
 rw [one_mul,mul_one]
 exact (z.bow_part l x _).to (z.ghost_stern ..)
include hb
lemma radar_carry {A:z.localMat p} (h:z.Visa s a b A) (x) :
  (z.radar s p b x).comp (z.carry s p a b A) =
   (z.carry s p a b A).comp (z.radar s p a x) :=
 let k:=z.cruise_poem hp hs ha hb h
 ((z.cruise_radar hp hs hb x).comp k).eq (k.comp (z.cruise_radar hp hs ha x)) (z.bow_comm ..)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
lemma rollIm_nonpos' {G:Scale} {σ:Sig G} {C:HX G σ} [C.Rolls] (X:C.Obj) {h:G.R} (l:h<=0) :
 X.rollIm h = ⊤ := HX.Obj.Sub.roll_nonpos _ l
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
abbrev wake (s:Slot) (a:Mode) (w:z.Wind p) :=
 (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) (z.berth s a))⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow w (z.berth s a)))))
lemma wake_eq (s a) (w:z.Wind p) :
  z.wake s a w=z.stern s a⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow w (z.bowtop s a)):=by
 rw [wake,Wind.sup,stroke_two_four,Wind.swap _ w]
lemma wake_le {w u:z.Wind p} (h:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow w (z.berth s a))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow u (z.berth s a))) :
  z.wake s a w<=z.wake s a u :=
 Wind.mono _ (sup_le_sup le_rfl h)
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha
lemma marks_power (e) :
  Marks (z.hull s p a) (z.rowPower s p a e).range (z.wake s a (z.ballast (p:=p) e)):=by
 rw [wake_eq]
 have m:=z.model_hull hp hs ha
 exact (z.cruise_power hp hs ha e).range m m
lemma marks_hull_roll {d:z.Pulse p} {h} (u:z.Plays d h) :
  Marks (z.hull s p a) ((z.hull s p a).obj.rollIm h) (z.wake s a (z.gust d)):=by
 rw [wake_eq];exact (z.model_hull hp hs ha).wind u
lemma power_range_le {e:(fixed ℕ)} {h} (mh:z.G.Mod h)
    (l:(AlmostLE z.G.v (h*s.b) (z.fare p e - s.t*p.log*a.flag))) :
    (z.rowPower s p a e).range<=(z.hull s p a).obj.rollIm (z.G.res h):=by
  rcases le_or_gt (z.G.res h) 0 with neg | pos
  · rw [rollIm_nonpos' (z.hull s p a).obj neg];exact le_top
  obtain ⟨d,u,k⟩:=z.ballast_le_roll hp hs mh pos l
  exact (z.marks_power hp hs ha e).le (z.marks_hull_roll hp hs ha u) (z.wake_le k)
lemma le_power_range {e:(fixed ℕ)} {h} (mh:z.G.Mod h)
  (l:(AlmostLE z.G.v (z.fare p e+s.t*p.log*a.flag) (h*s.a))) :
  (z.hull s p a).obj.rollIm (z.G.res h)<=(z.rowPower s p a e).range:=by
 obtain ⟨d,u,k⟩:=z.roll_le_ballast hp hs mh l
 exact (z.marks_hull_roll hp hs ha u).le (z.marks_power hp hs ha e) (z.wake_le k)
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable {J:NSA.Obj.{0}}
variable (f:(Arr J ((Arr z.k.Gal z.k.K)))) (l:(Arr z.L J)) (k:(Arr z.L (fixed ℤ)))
variable (hp:z.Has p) (hs:z.Live s)
def fishtail (s:Slot) (p:HPrime) (q:(fixed ℕ)) :=
 (z.clipHull s (z.notch s q) p .sep).ker
include hp hs
lemma marks_fishtail (q) :
  Marks (z.hull s p .sep) (z.fishtail s p q)
   (z.stern (p:=p) s .sep⊔z.ghost (z.notch s q)):=by
 have m:=(z.plot_clipHull hp hs z.valid_sep (z.notch_le s q)).ker
 rwa [Rod.one_pull,stern,← z.berth_pad (z.notch_le s q),Wind.sup,z.ghost_wind] at m
lemma raise_tail {r:z.Pen p} {g:(z.hull s p .sep).obj.End} (c:z.Cruise g r)
  {a b} (d:r.Sends (z.ghost (z.notch s a)) (z.ghost (z.notch s b))) :
  g.image (z.fishtail s p a)<=z.fishtail s p b :=
 c.paints.maps (z.marks_fishtail hp hs _) (z.marks_fishtail hp hs _) le_sup_left
  ((c.low.to le_sup_left).sup (d.to le_sup_right))
variable {f} (u:∀ j,z.k.TensorUnit p (f j))
include u
lemma true_torque {A B h} (uh:z.HasOrder A B l k h) (q) :
  ((z.upright s p .sep .sep (z.fromInt A)).comp
   ((z.trueGlass s p f l k).hom.comp
   ((z.carry s p .sep .sep (z.atPrime p (z.spin f l k))).comp
   (z.upright s p .sep .sep (z.fromInt B))))).image (z.fishtail s p q)
    <= z.fishtail s p (q+h):=by
 have n:=z.note_poem s (z.atPrime p (z.spin f l k))
 have c:=z.cruise_note hp hs z.valid_sep z.valid_sep n
  (n.stable _ (z.whirl_ok l k u) (Or.inl le_rfl))
 exact z.raise_tail hp hs
  ((z.cruise_upright hp hs z.valid_sep (z.ok_fromInt A)).comp
   ((z.plot_trueGlass f l k hp hs).comp
    (c.comp (z.cruise_upright hp hs z.valid_sep (z.ok_fromInt B)))))
  (z.boost_ghost l k u uh s n q)
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX
lemma paired_range {G:Scale} {σ:Sig G} {C:HX G σ} {X Y Z U:C.Obj}
   {f:(HX.Hom X Y)} {g:(HX.Hom X Z)} {a:(HX.Hom Y U)} {b:(HX.Hom Z U)}
   (h:a.comp f=b.comp g) (onto:f.Surjective) (fill:b.ker<=g.image f.ker) :
   (f.pair g).range=(a.copair (-b)).ker:=by
 apply HX.Obj.Sub.ext;intro v
 rw [Hom.mem_range,Hom.mem_ker,Hom.copair_apply,Hom.neg_apply,← sub_eq_add_neg,sub_eq_zero]
 constructor
 · rintro ⟨x,rfl⟩
   rw [Hom.pair_apply,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,
     <- Hom.comp_apply,h,Hom.comp_apply]
 · intro l
   obtain ⟨x,e⟩:=onto v.fst
   have k:((b.ker).contains (v.snd - g x)):=by
     rw [Hom.mem_ker,Hom.apply_sub,sub_eq_zero,← l,← e,← Hom.comp_apply,h,Hom.comp_apply]
   obtain ⟨y,p,q⟩:=Hom.mem_image.mp (fill k)
   exact ⟨y+x,by rw [Hom.pair_apply,Hom.apply_add,Hom.apply_add,q,sub_add_cancel,
     Hom.mem_ker.mp p,e,zero_add];simp⟩
namespace Boat
open Params
variable [PrismAPI] {z:Boat} [Fair z] {p:HPrime}
variable {s t:Slot} {k:(fixed ℕ)} {x:(fixed ℝ)}
namespace Hinge
variable (h:z.Hinge s t p k) (hx:z.Width x)
include h hx
lemma canPair :
  CanDraw (z.stageY p x) (z.deckPair s t p) (z.tailstock (p:=p)) z.stock
   (z.keelLens s t) (z.rimLens s t) 1:=by
 have m:=h.model_deckPair
 refine ⟨z.master_fitsY h.has hx.strip,m,Rod.sends_one.mpr ?_,Rod.sends_one.mpr ?_⟩
 · exact sup_le m.low (by rw [stroke_two_four];exact Wind.mono _ (z.earth_joint ..))
 · exact sup_le m.high (Wind.mono _ (z.earth_joint ..))
lemma toPort:h.canPort.draw.comp (h.canPair hx).draw=z.launch s p x :=
 (h.canPort.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.low hx.strip) (one_mul _)
lemma toStar:h.canStar.draw.comp (h.canPair hx).draw=z.launch t p x :=
 (h.canStar.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.high hx.strip) (one_mul _)
lemma sights_launch :
  (z.sightLo s t p).comp (z.launch s p x)=(z.sightHi s t p).comp (z.launch t p x):=by
 rw [← h.toPort hx,← h.toStar hx,← Hom.comp_assoc,h.fiberComm,Hom.comp_assoc]
lemma fullJoint (l:(AlmostLE z.G.v ((s.t+t.t)*p.log) x)) :
  ((h.canPair hx).draw.comp (z.lunar p x s.a s.b)).Surjective:=by
 have hs:=h.low;have ht:=h.high;have hp:=h.has
 exact z.floodArc hx h.model_deckPair (h.canPair hx).paints (z.earth_joint ..)
  (h.split.joint_roof _) (λc off=>h.off_joint ((h.fit.lit c).not.mp off) _)
  (λ _ _ hy m g=>h.joint_extra hy m (lt_of_le_of_lt
   ((Scale.res_le_iff ((((z.t29 hs).add (z.t29 ht)).mul (z.log29 hp)).mono z.dLeG)
    (hx.2.mono z.dLeG)).mpr l) g))
lemma sights_fill (l:(AlmostLE z.G.v ((s.t+t.t)*p.log) x)) :
  ((z.launch s p x).pair (z.launch t p x)).image (z.lunar p x s.a s.b).range =
   ((z.sightLo s t p).copair (-(z.sightHi s t p))).ker:=by
 have e:(z.launch s p x).pair (z.launch t p x) =
   (h.canPort.draw.pair h.canStar.draw).comp (h.canPair hx).draw:=by
  rw [← h.toPort hx,← h.toStar hx];apply HX.Hom.ext;intro x;simp [Hom.pair_apply,Hom.comp_apply]
 have b:=Hom.range_eq_top_iff.mpr (h.fullJoint hx l)
 unfold Hom.range at b ⊢
 erw [e,Hom.image_comp,← Hom.image_comp (h.canPair hx).draw,b]
 exact paired_range h.fiberComm h.fullPort h.fiberFill
end Hinge
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {I:Type} [Fintype I]
def Duet (s t:Stamp) (M N:Msg k₀ p I) (r:A.Rod I I) :=
 A.Note s r M/\A.Note t r N/\A.earth I<=r.pull (A.earth I)
def duet (s t:Stamp) (M N:Msg k₀ p I) :=
 letI:Nonempty (A.Rod I I):=⟨Atlas.Rod.zero⟩
 Classical.epsilon (A.Duet s t M N)
end Atlas
end
open HX
namespace Params
open Classical
variable [PrismAPI] (z:Params) {p:HPrime}
abbrev HarborPair:=(_:RailStep)×Stamp
abbrev HarborM:=(t:HarborPair)×MsgAt t.1.1.1 t.1.1.2
abbrev HarborN:=(t:HarborM)×MsgAt t.1.1.1.1 t.1.1.1.2
abbrev HarborBasis:=(_:HarborN)×ℕ
private lemma msgDeckM (p:HPrime) (s t:Slot) :
  Val (adLand (adLand (z.landAxis p z.L) s) t) (z.localMat p)
   (a:=λ _=>Type) (λt:HarborPair=>MsgAt t.1.1.1 t.1.1.2):=by
 let D:Context HarborPair:=adLand (adLand (z.landAxis p z.L) s) t
 exact z.msgAxisVal (D:=D) (p:=p) (g:=λt=>t.1.1.1) (i:=λt=>t.1.1.2)
  ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.2⟩
abbrev playM (s t:Slot) (M:z.localMat p):Context HarborM :=
 Pin21.extend (adLand (adLand (z.landAxis p z.L) s) t) M (z.msgDeckM p s t)
private lemma msgDeckN (s t:Slot) (M:z.localMat p) :
  Val (z.playM s t M) (z.localMat p) (a:=λ _=>Type) (λt=>MsgAt t.1.1.1.1 t.1.1.1.2):=by
 let D:=z.playM s t M
 exact z.msgAxisVal (D:=D) (p:=p) (g:=λt=>t.1.1.1.1) (i:=λt=>t.1.1.1.2)
  ⟨λw=>w.1.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.1.1.1.1.2⟩ ⟨λw=>w.1.1.1.2⟩
abbrev playN (s t:Slot) (M N:z.localMat p):Context HarborN :=
 Pin21.extend (z.playM s t M) N (z.msgDeckN s t M)
def harborDuetRead (x:Rod.InkHub) (I:Type) (s t:Stamp) (M N:MsgAt x I) :
  (Rod.InkChart x).Rod I I :=
 if h:Finite I then
  letI := @Fintype.ofFinite _ h
  Atlas.duet (Rod.InkChart x) s t M N
 else Atlas.Rod.zero
def playDuet (s t:Slot) (M N:z.localMat p):z.Pen p :=
 (by refine (imLand (z.playN s t M N) _).pick ?_
     exact λq=>harborDuetRead q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {s t:Slot} {S T:Γ->Stamp} {k:fixed ℕ} {K:Γ->ℕ}
 {M N:z.localMat p} {U V:∀ t,MsgAt (g t) (i t)}
lemma harborFit (hg:Pin21.Model D (z.landSpace p).e g)
  (hs:Val D s (a:=λ _=>Stamp) S) (ht:Val D t (a:=λ _=>Stamp) T)
  (hk:Val D k (a:=λ _=>ℕ) K) :
  Pin21.Rel D (z.LensMatch s t p k)
   (λq=>(Rod.InkChart (g q)).LensMatch (S q) (T q) (K q)):=by
 apply Rod.inkPropD
 · exact pushV (pushV (pushV hg hs) ht) hk
 all_goals rfl
lemma harborDuetVal (hg:Pin21.Model D (z.landSpace p).e g)
  (hi:Val D z.L (a:=λ _=>Type) i)
  (hf:Held D (IsHFinite z.L) (λt=>Finite (i t)))
  (hs:Val D s (a:=λ _=>Stamp) S) (ht:Val D t (a:=λ _=>Stamp) T)
  (hm:Val D M (a:=λt=>MsgAt (g t) (i t)) U)
  (hn:Val D N (a:=λt=>MsgAt (g t) (i t)) V) :
  Val D (z.playDuet s t M N) (a:=λq=>(Rod.InkChart (g q)).Rod (i q) (i q))
   (λq=>letI := @Fintype.ofFinite _ (hf.get q)
    Atlas.duet (Rod.InkChart (g q)) (S q) (T q) (U q) (V q)):=by
 have h:Val D (z.playDuet s t M N) (a:=λq=>(Rod.InkChart (g q)).Rod (i q) (i q))
   (λq=>harborDuetRead (g q) (i q) (S q) (T q) (U q) (V q)):=by
  apply dataD
  · exact pushV (pushV (pushV (pushV (pushV hg hi) hs) ht) hm) hn
  all_goals rfl
 have e:(λq=>harborDuetRead (g q) (i q) (S q) (T q) (U q) (V q)) =
   (λq=>letI := @Fintype.ofFinite _ (hf.get q)
    Atlas.duet (Rod.InkChart (g q)) (S q) (T q) (U q) (V q)):=by
  funext q
  unfold harborDuetRead
  rw [dif_pos (hf.get q)]
 exact e ▸ h
lemma harborHigh {v:z.k.fin p} {σ:z.k.Gal}
  {W:∀ q,FinEmb (FieldAt (g q)).K (PrimeAt (g q))}
  {A:∀ q,Gal((FieldAt (g q)).K/ℚ)}
  (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (hw: Val D v (a:=λq=> FinEmb (FieldAt (g q)).K (PrimeAt (g q))) W)
  (hj: Val D k (a:=λ _=>ℕ) K)
  (ha: Val D σ (a:=λq=>Gal((FieldAt (g q)).K/ℚ)) A) :
  Val D (z.k.asHigh v k σ) (a:=λq=>Gal((FieldAt (g q)).K/ℚ))
   (λq=> (frobeniusAt (W q))^K q*A q):=by
 apply dataD
 · exact pushV (pushV (pushV (pushV (pushV emptyV hk) hp) hw) hj) ha
 all_goals rfl
lemma harborAt {v:z.k.fin p} {σ:z.k.Gal}
  {W:∀ q,FinEmb (FieldAt (g q)).K (PrimeAt (g q))}
  {A:∀ q,Gal((FieldAt (g q)).K/ℚ)}
  (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (hi:Val D z.L (a:=λ _=>Type) i)
  (hm: Val D M (a:=λt=>MsgAt (g t) (i t)) U)
  (hw: Val D v (a:=λq=> FinEmb (FieldAt (g q)).K (PrimeAt (g q))) W)
  (ha: Val D σ (a:=λq=>Gal((FieldAt (g q)).K/ℚ)) A) :
  Val D (M v σ) (a:=λq=>MatrixAt (g q) (i q))
   (λq=>U q (W q) (A q)):=by
 constructor
 intro j s w
 have e:=rep_ieval ((z.finEmbVal (g:=g) hk hp).get w) ((z.branchVal (g:=g) hk hi).get w) (hm.get w) (hw.get w)
 exact rep_ieval ((z.galVal (g:=g) hk).get w) ((z.matVal (g:=g) hk hi).get w) e (ha.get w)
lemma harborCorrespond (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hp: Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (g t)))
  (hi:Val D z.L (a:=λ _=>Type) i)
  (hj: Val D k (a:=λ _=>ℕ) K)
  (hm: Val D M (a:=λt=>MsgAt (g t) (i t)) U)
  (hn: Val D N (a:=λt=>MsgAt (g t) (i t)) V) :
  Pin21.Rel D (∀ v σ,M v σ=N v (z.k.asHigh v k σ))
   (λq=>∀ v σ,U q v σ=V q v ((frobeniusAt v)^K q*σ)):=by
 refine everyV (z.finEmbVal (g:=g) hk hp)
  (p:=λv=>∀ σ,M v σ=N v (z.k.asHigh v k σ))
  (q:=λt=>∀ σ,U t.1 t.2 σ=V t.1 t.2 ((frobeniusAt t.2)^K t.1*σ)) ?_
 intro v
 refine everyV (prev (x:=v) (h:=z.finEmbVal (g:=g) hk hp) (z.galVal (g:=g) hk))
  (p:=λσ=>M v σ=N v (z.k.asHigh v k σ))
  (q:=λt=>U t.1.1 t.1.2 t.2=V t.1.1 t.1.2 ((frobeniusAt t.1.2)^K t.1.1*t.2)) ?_
 intro σ
 let G:=λq:(a:(q:Γ)×FinEmb (FieldAt (g q)).K (PrimeAt (g q)))×Gal((FieldAt (g a.1)).K/ℚ)=>g q.1.1
 exact eqV (z.harborAt (g:=G) (prev (prev hk)) (prev (prev hp)) (prev (prev hi))
  (prev (prev hm)) (prev here) here)
  (z.harborAt (g:=G) (prev (prev hk)) (prev (prev hp)) (prev (prev hi)) (prev (prev hn)) (prev here)
   (z.harborHigh (g:=G) (prev (prev hk)) (prev (prev hp)) (prev here) (prev (prev hj)) here))
end
set_option maxHeartbeats 530000 in
lemma harborPlay {s t:Slot} {k:fixed ℕ} {M N:z.localMat p} (f:z.LensMatch s t p k)
  (i:z.OkLocal M) (j:z.OkLocal N)
  (a:z.Coherent M) (b:z.Coherent N)
  (e:∀ v σ,M v σ=N v (z.k.asHigh v k σ)) :
  z.Note s (z.playDuet s t M N) M/\z.Note t (z.playDuet s t M N) N ∧
   z.earth<=(z.playDuet s t M N).pull z.earth:=by
 let B:Context HarborPair:=adLand (adLand (z.landAxis p z.L) s) t
 let D:Context HarborBasis:=adLand (z.playN s t M N) k
 have hL: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 let E:=hold D z.finite.out ⟨_,finiteAt hL⟩
 let G:=λt:{t:HarborBasis // Finite t.1.1.1.1.1.2}=>t.1.1.1.1.1.1.1
 have hg:Pin21.Model E (z.landSpace p).e G:=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hk:Val E z.k (a:=λ _=>StationField) (λt=>FieldAt (G t)):=⟨λw=>w.1.1.1.1.1.1.1.1.1.1.2⟩
 have hp:Val E p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (G t)):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hi:Val E z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>hL.get w⟩
 have hs:Val E s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have ht:Val E t (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hm:Val E M (a:=λt=>MsgAt (G t) t.1.1.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.2⟩
 have hn:Val E N (a:=λt=>MsgAt (G t) t.1.1.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.2⟩
 have hj:Val E k (a:=λ _=>ℕ) (λt=>t.1.2):=⟨λw=>w.2⟩
 have hf:Held E (IsHFinite z.L) (λt=>Finite t.1.1.1.1.1.1.2):=⟨λt=>t.2⟩
 have hU:=z.harborDuetVal hg hi hf hs ht hm hn
 have hX:=z.earthVal hg hi
 have hT:=andV (z.noteVal hg hi hf hs hU hm)
  (andV (z.noteVal hg hi hf ht hU hn) (Rod.inkLE hg hi hX (Rod.inkValPull hg hi hi hU hX)))
 revert f i j a b e
 refine Claim.use (C:=E) ⟨_,impV (z.harborFit hg hs ht hj)
  (impV (z.okLocalVal (g:=G) hk hp hi hm) (impV (z.okLocalVal (g:=G) hk hp hi hn)
  (impV (z.coherentVal (g:=G) hk hp hi hm) (impV (z.coherentVal (g:=G) hk hp hi hn)
   (impV (z.harborCorrespond (g:=G) hk hp hi hj hm hn) hT)))))⟩ ?_
 intro q f i j a b e
 letI:=q.2
 letI:=Fintype.ofFinite q.1.1.1.1.1.1.2
 let a₀:=Rod.InkChart (G q)
 let s:=q.1.1.1.1.1.2
 let t:=q.1.1.1.1.2
 let M:=q.1.1.1.2
 let N:=q.1.1.2
 let k:=q.1.2
 change a₀.Duet s t M N (a₀.duet s t M N)
 letI:Nonempty (a₀.Rod q.1.1.1.1.1.1.2 q.1.1.1.1.1.1.2):=⟨Atlas.Rod.zero⟩
 unfold Atlas.duet;apply Classical.epsilon_spec
 classical
 have l (c:a₀.Chip):=Cabin.common (X:=c.room s) (Y:=c.room t) (k:=k)
  (if y:c.Lit t then Or.inr ⟨(f.lt y).ne,f.step y⟩ else Or.inl (f.off y))
  (i c.v) (j c.v) (a c.v) (b c.v) (e c.v)
 choose r x y g using l
 exact ⟨r,x,y,g⟩
section
variable {Q:Probe} {P:Q->HPrime} {s t:Q->Slot} {M N:∀ q,z.localMat (P q)}
set_option maxHeartbeats 460000 in
lemma harborPlayAxes (hp:Plot P) (hs:Plot s) (ht:Plot t) :
  Plot (λq=>((adLand (adLand (z.landAxis (P q) z.L) (s q)) (t q)).e:Transfer.Prog.Env HarborPair)):=by
 let E:Q -> Context RailStep:=λq=>adLand (z.landAxis (P q) z.L) (s q)
 exact harborAd E (z.harborStamp hp hs) (λ _=>Stamp) (λ _=>fixed Stamp) t ht (λ _=>constV)
set_option maxHeartbeats 460000 in
lemma harborPlayM (hp:Plot P) (hs:Plot s) (ht:Plot t) (hm:Plot M) :
  Plot (λq=>((z.playM (s q) (t q) (M q)).e:Transfer.Prog.Env HarborM)):=by
 let E:Q -> Context HarborPair:=λq=>adLand (adLand (z.landAxis (P q) z.L) (s q)) (t q)
 have u:=harborAd E (z.harborPlayAxes hp hs ht) (λt=>MsgAt t.1.1.1 t.1.1.2)
  (λq=>z.localMat (P q)) M hm (λq=>z.msgDeckM (P q) (s q) (t q))
 exact u
set_option maxHeartbeats 460000 in
lemma harborPlayPlot (hp:Plot P) (hs:Plot s) (ht:Plot t) (hm:Plot M) (hn:Plot N) :
  Plot (λq=>z.playDuet (s q) (t q) (M q) (N q)):=by
 let E:Q -> Context HarborM:=λq=>z.playM (s q) (t q) (M q)
 let D:Q -> Context HarborN:=λq=>z.playN (s q) (t q) (M q) (N q)
 have u:=harborAd E (z.harborPlayM hp hs ht hm) (λt=>MsgAt t.1.1.1.1 t.1.1.1.2)
  (λq=>z.localMat (P q)) N hn (λq=>z.msgDeckN (s q) (t q) (M q))
 have v:=harborPick D u (λq=>(Rod.InkChart q.1.1.1.1.1).Rod q.1.1.1.1.2 q.1.1.1.1.2)
  (λq=>harborDuetRead q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
  (λq=>z.rods (P q) z.L z.L) (λq=>(imLand (D q) (z.rods (P q) z.L z.L)).val)
 exact v
end
end Params
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
def duet (s t:Slot) (M N:z.localMat p):z.Pen p :=
 z.playDuet s t M N
variable {s t:Slot} {k:(fixed ℕ)} {M N:z.localMat p}
lemma Hinge.duet {z:Boat} {M N:z.localMat p} (h:z.Hinge s t p k)
  (i:z.OkLocal M) (j:z.OkLocal N)
  (a:z.Coherent M) (b:z.Coherent N)
  (e:∀ v σ,M v σ=N v (z.k.asHigh v k σ)) :
  z.Note s (z.duet s t M N) M/\z.Note t (z.duet s t M N) N ∧
   (z.duet s t M N).Sends z.earth z.earth:=by
 rw [← Rod.pull_iff]
 exact z.harborPlay h.fit i j a b e
def shine (s t:Slot) (p:HPrime) (M N:z.localMat p) :=
 z.refract s t s t p (z.duet s t M N)
lemma legal_shine:Legal z.shine:=by
 unfold shine
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λ _ r2 p gp =>
  plot_fun λ _ r3 A gA =>
  plot_fun λN r4 B gB => ?_
 have hs:=((((gs.reindex r1).reindex r2).reindex r3).reindex r4)
 have ht:=(((gt.reindex r2).reindex r3).reindex r4)
 have hp:=((gp.reindex r3).reindex r4)
 have hA:=(gA.reindex r4)
 have hB:=gB
 exact (((((z.legal_refract.map hs).app ht).app hs).app ht).app hp).app (z.harborPlayPlot hp hs ht hA hB)
namespace Hinge
variable {z}
lemma shine_comm (h:z.Hinge s t p k)
   (i:z.OkLocal M) (j:z.OkLocal N)
   (a:z.Coherent M) (b:z.Coherent N)
   (e:∀ v σ,M v σ=N v (z.k.asHigh v k σ)) :
   (z.shine s t p M N).comp (z.sightLo s t p) =
    (z.sightLo s t p).comp (z.carry s p .canon .canon M) ∧
   (z.shine s t p M N).comp (z.sightHi s t p) =
    (z.sightHi s t p).comp (z.carry t p .canon .canon N):=by
 obtain ⟨x,y,m⟩:=h.duet i j a b e
 have s₁:=x.stable .canon i (Or.inr a)
 have s₂:=y.stable .canon j (Or.inr b)
 have g:=h.refract h (h.split.sends_joint m)
   ((s₁.on inf_le_left).inf (s₂.on inf_le_right))
 constructor
 · exact (g.comp h.plot_Lo).eq (h.plot_Lo.comp
    (z.cruise_note h.has h.low z.valid_canon z.valid_canon x s₁))
    (z.polaris_comm ..).symm
 · exact square_neg_hom ((g.comp h.plot_aux).eq (h.plot_aux.comp
    (z.cruise_note h.has h.high z.valid_canon z.valid_canon y s₂))
    (z.polaris_comm ..).symm)
end Hinge
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Params
variable [PrismAPI] (z:Params) {N:Probe} {p:N->HPrime}
set_option maxHeartbeats 450000 in
lemma harborJib (q:HPrime) {j:N->fixed ℕ} (hp:Plot p) (hj:Plot j) :
  Plot (λi=>(z.jib q (j i):z.Wind (p i))):=by
 let C:N -> Context Rod.InkHub:=λi=>z.landSpace (p i)
 let E:N -> Context ((_:Rod.InkHub)×Nat.Primes):=λi=>adLand (C i) q
 let D:N -> Context ((_:(_:Rod.InkHub)×Nat.Primes)×ℤ):=λi=>adLand (E i) (j i:fixed ℤ)
 have u:=harborAd C (z.plotHarbor hp) (λ _=>Nat.Primes) (λ _=>fixed Nat.Primes)
  (λ _=>q) (legal_auto q N) (λ _=>constV)
 have v:=harborAd E u (λ _=>ℤ) (λ _=>fixed ℤ) (λi=>(j i:fixed ℤ))
  (Lift.plot_map (λn:ℕ=>(n:ℤ)) hj) (λ _=>constV)
 have g:=harborPick D v (λt=>Wind.WindLift t.1.1) (λt=>Atlas.jib (Rod.InkChart t.1.1) t.1.2 t.2)
  (λi=>z.winds (p i)) (λi=>(imLand (D i) (z.winds (p i))).val)
 exact g
set_option maxHeartbeats 450000 in
lemma harborInverse {a:∀ i,z.Wind (p i)} (hp:Plot p) (ha:Plot a) :
  Plot (λi=>(a i)⁻¹):=by
 let E:N -> Context Rod.InkHub:=λi=>z.landSpace (p i)
 let D:N -> Context ((t:Rod.InkHub)×Wind.WindLift t):=λi=>adLand (E i) (a i)
 have v:=harborAd E (z.plotHarbor hp) Wind.WindLift (λi=>z.winds (p i)) a ha
  (λi=>(imLand (E i) (z.winds (p i))).val)
 have g:=harborPick D v (λt=>Wind.WindLift t.1) (λt=>t.2⁻¹)
  (λi=>z.winds (p i)) (λi=>(imLand (D i) (z.winds (p i))).val)
 exact g
end Params
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
def basket (s p q a) :=
 tile (z.hull₂ s p) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a))))
abbrev basketStage (s p q a):=(z.hull₂ s p).sub (z.basket s p q a)
lemma legal_basket:Legal z.basket:=by
 unfold basket
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λ _ r2 q gq =>
  plot_fun λN r3 a ga => ?_
 have hs:=(((gs.reindex r1).reindex r2).reindex r3)
 have hp:=((gp.reindex r2).reindex r3)
 have hq:=(gq.reindex r3)
 have ha:=ga
 have b:=z.harborBerth hp hs (z.harborStow ha)
 have w:=z.harborJib z.q hp hq
 have u:=z.harborSend hp (z.harborPen hp w) (z.harborStroke hp 2 b)
 exact (((legal_tile (z:=z)).map hp).app ((z.legal_hull₂.map hs).app hp)).app u
lemma legal_basketStage:Legal z.basketStage:=by
 unfold basketStage
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λ _ r2 q gq =>
  plot_fun λN r3 a ga => ?_
 have hs:=(((gs.reindex r1).reindex r2).reindex r3)
 have hp:=((gp.reindex r2).reindex r3)
 have hq:=(gq.reindex r3)
 have ha:=ga
 have a:=((z.legal_hull₂.map hs).app hp)
 exact (Stage.legal_sub.map a).app ((((z.legal_basket.map hs).app hp).app hq).app ha)
variable {q:(fixed ℕ)}
variable (hp:z.Has p) (hs:z.Live s)
include hp hs
lemma marks_basket_aux (l:z.baseboard s<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))) :
  Marks (z.hull₂ s p) (z.basket s p q a) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))) :=
 (z.model_hull₂ hp hs).marks l
lemma model_basket_aux
  (l:z.baseboard s<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a))))
  (u:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))<=z.plain s) :
  Model (z.basketStage s p q a) (z.baseboard s)
   ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))) :=
 (z.model_hull₂ hp hs).sub (z.marks_basket_aux hp hs l) l u
variable (hq:z.Seat q)
include hq
lemma model_basket_any (a) :
  Model (z.basketStage s p q a) (z.baseboard s)
   ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))) :=
 let h:=z.stirs hp hs hq (z.light_stow a)
 z.model_basket_aux hp hs h.base h.safe
lemma roll_basket (a):(z.hull₂ s p).obj.rollIm z.B<=z.basket s p q a :=
 let h:=z.stirs hp hs hq (z.light_stow a)
 ((z.model_hull₂ hp hs).wind (z.plays_bar p)).le
  (z.marks_basket_aux hp hs h.base) (sup_le h.base h.roll)
lemma marks_basket (ha:z.Valid a) :
  Marks (z.hull₂ s p) (z.basket s p q a) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a))):=by
 have:=z.marks_basket_aux hp hs (z.stirs hp hs hq (z.light_stow a)).base
 rwa [z.stow_valid ha] at this
open Classical in
lemma basket_dim (ha:z.Valid a) :
  (z.basket s p q a).dim/z.unit=3*z.B/2*z.G.res s.mu+z.wharf s p a -
   (if p=z.q then z.G.res (z.fare z.q q*s.nu) else 0):=by
 have:=(z.model_basket_any hp hs hq a).size
 rw [z.stow_valid ha] at this
 exact Scale.R.eq_iff.mpr (this.trans (z.hoist_size hp hs hq ha))
lemma basket_unwind :
  z.basket s p q (z.unwind p q .canon)=(z.hull₂ s p).obj.rollIm (z.B/2):=by
 have d:=z.marks_basket hp hs hq (z.valid_unwind' (p:=p) hq z.valid_canon)
 rw [winch_bowtop,rewind_unwind] at d
 have r:=(z.model_hull₂ hp hs).wind (z.plays_film p)
 rw [sup_of_le_right (z.stroke_anti (by norm_num) _)] at r
 exact d.eq r
omit hp hs hq
def drain (s p q a):(HX.Hom ((z.basket s p q a).obj) ((z.hull s p a).obj)) :=
 render
  (z.Live s/\z.baseboard s<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a))) ∧
   (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))<=z.plain s)
  (z.basketStage s p q a) _ _ _ _ _ (z.winch q)⁻¹.pen
  (λh hp=>⟨(z.model_basket_aux hp h.1 h.2.1 h.2.2).fits,z.model_hull_any hp h.1 a⟩)
lemma legal_drain:Legal z.drain:=by
 unfold drain
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λ _ r2 q gq =>
  plot_fun λN r3 a ga => ?_
 have hs:=(((gs.reindex r1).reindex r2).reindex r3)
 have hp:=((gp.reindex r2).reindex r3)
 have hq:=(gq.reindex r3)
 have ha:=ga
 have b:=z.harborBerth hp hs (z.harborStow ha)
 have c:=z.harborBerth hp hs (legal_auto Mode.canon N)
 have u:=z.harborStroke hp 8 c
 have w:=z.harborJib z.q hp hq
 have v:=z.harborSend hp (z.harborPen hp w) (z.harborStroke hp 2 b)
 have i:=legal_auto z.L N
 have f:=(legal_and.map (z.harborLive hs)).app
  ((legal_and.map (z.plotLandLe hp i u v)).app (z.plotLandLe hp i v c))
 have g:=((legal_render (z:=z)).map hp).app f
 have t:=(g.app ((((z.legal_basketStage.map hs).app hp).app hq).app ha)).app
  (((z.legal_hull.map hs).app hp).app ha)
 have a₁:=(t.app u).app v
 have a₂:=(a₁.app (z.harborStroke hp 6 b)).app (z.harborStroke hp 2 b)
 exact (a₂.app (z.harborPen hp (z.harborInverse hp w))).app (plot_proof _)
include hp hs hq
lemma plot_drain_any (a) :
  Plot (z.basketStage s p q a) (z.hull s p a) (z.drain s p q a)
   (z.baseboard s) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch q) (z.bowtop s (z.stow a))))
   (z.stern s (z.stow a)) (z.bowtop s (z.stow a)) (z.winch (p:=p) q)⁻¹.pen:=by
 have h:=z.stirs hp hs hq (z.light_stow a)
 exact plot_render ⟨hs,h.base,h.safe⟩ hp
  ((Rod.send_iff _).mp ((Wind.le_right ..).mp h.deep))
  ((Rod.send_iff _).mp (Wind.inv ..).le)
lemma plot_drain (ha:z.Valid a) :
  Plot (z.basketStage s p q a) (z.hull s p a) (z.drain s p q a)
   (z.baseboard s) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch q) (z.bowtop s a)))
   (z.stern s a) (z.bowtop s a) (z.winch (p:=p) q)⁻¹.pen:=by
 have:=z.plot_drain_any hp hs hq a
 rwa [z.stow_valid ha] at this
lemma drain_surj (a):(z.drain s p q a).Surjective:=by
 refine (z.plot_drain_any hp hs hq a).surj (z.model_basket_any hp hs hq a)
  (z.model_hull_any hp hs a) ?_
 rw [Wind.send,Wind.inv];exact le_sup_right
lemma drain_ker (a):(z.drain s p q a).ker=(z.basket s p q a).obj.rollIm z.B:=by
 have k:=(z.plot_drain_any hp hs hq a).ker
 rw [Wind.pull,inv_inv] at k
 have r:=(z.model_basket_any hp hs hq a).wind (z.plays_bar p)
 rw [Wind.swap,bowtop,stroke_four_two,sup_of_le_right (z.stirs hp hs hq (z.light_stow a)).deep] at r
 exact k.eq r
end Boat
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed ℝ)}
variable {y w:(fixed ℝ)} {j:(fixed ℕ)}
variable {s:Slot} {d:z.Pulse p} {t:z.G.R}
abbrev levelSlot (s:Slot) (p x) (j:(fixed ℕ)) (t:z.G.R):(z.stageY p x).Sub :=
 (z.launch s p x).preimage ((z.rowPower s p .canon j).range ⊔
  (z.hull s p .canon).obj.rollIm t)
abbrev levelArc (s:Slot) (p x) (y:(fixed ℝ)) (t:z.G.R):(z.stageY p x).Sub :=
 ((z.lunar p y s.a s.b).comp (z.snip p x y)).preimage ((z.stageY p y).obj.rollIm t)
lemma marks_levelArc (s:Slot) (hx:z.Strip x) (hy:z.Digits p j y)
  (u:z.Plays d t) :
  Marks (z.stageY p x) (z.levelArc s p x y t)
   ((z.bow s.a s.b).pull (z.raise (z.grid j d z.earth))):=by
 have f:=(z.sign_lunar hy s.a s.b).bow_comp (z.sign_snip hx hy)
 rw [mul_one] at f
 rw [←rim_grid]
 exact f.preimage ((z.model_stageY hy).wind u) le_sup_left
variable (hs:z.Live s) (hx:z.Strip x)
include hs hx
lemma marks_levelSlot (hp:z.Has p) (j) (u:z.Plays d t) :
  Marks (z.stageY p x) (z.levelSlot s p x j t)
   ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.grid j d (z.plain s)))):=by
 have r:=z.marks_hull_roll hp hs z.valid_canon u
 have l:=z.marks_power hp hs z.valid_canon j
 rw [wake_eq] at r l
 have m:=z.model_hull hp hs z.valid_canon
 have k:=(z.plot_launch hp hs hx).paints.preimage
  (m.sup l le_sup_left (sup_le m.le (z.ballast_le_nat ..)) r le_sup_left
   (sup_le m.le (z.gust_le ..))) (le_sup_left.trans le_sup_left)
 rw [Rod.one_pull,←wake_eq,←wake_eq,wake,wake,←Wind.sup] at k
 rwa [←sup_assoc,sup_eq_left.mpr le_sup_left,sup_assoc] at k
lemma level_le (hy:z.Digits p j y) (u:z.Plays d t) :
  z.levelArc s p x y t<=z.levelSlot s p x j t :=
 (z.marks_levelArc s hx hy u).le (z.marks_levelSlot hs hx hy.hp j u)
  (z.pull_grid (z.sea_plain hy.hp hs) j d)
variable {h:(fixed ℝ)}
lemma level_eq (hy:z.Digits p j y) (mh:z.G.Mod h)
  (l:(AlmostLE z.G.v (y+h*s.b) (s.t*p.log))) :
  z.levelSlot s p x j (z.G.res h)=z.levelArc s p x y (z.G.res h):=by
 rcases le_or_gt (z.G.res h) 0 with n|pos
 · simp [levelSlot,levelArc,rollIm_nonpos' _ n] <;> erw [HX.Hom.preimage_top] <;> rfl
 obtain ⟨d,u,k⟩:=z.pulse_low (p:=p) hs mh pos (x:=z.ask p s - z.fare p j)
  (by
   have r:=(z.ask_approx hy.hp s).sub hy.approx
   refine AlmostLE.trans ?_ r.symm.le
   apply AlmostLE.balance l
   linarith only [])
 refine le_antisymm ?_ (z.level_le hs hx hy u)
 rw [← inf_top_eq (z.levelSlot ..)]
 exact ((z.marks_levelSlot hs hx hy.hp j u).inf (z.master_fitsY hy.hp hx).marks_top).le
  (z.marks_levelArc s hx hy u) (z.stock_grid (z.sea_plain hy.hp hs) j d (λc g=>le_sub_iff_add_le'.mp (k c g)))
lemma level_slot (hp:z.Has p) (hy:z.Strip y) (mh:z.G.Mod h)
  (l:(AlmostLE z.G.v (s.t*p.log+h*s.b) y)) :
  z.levelArc s p x y (z.G.res h) ≤
   (z.launch s p x).preimage ((z.hull s p .canon).obj.rollIm (z.G.res h)):=by
 rcases le_or_gt (z.G.res h) 0 with n|pos
 · simp [rollIm_nonpos' _ n]
 have u:=z.plays_of_beats (z.beats_pulse (show 0<=h by
   by_contra! a
   have u:=(Scale.res_le_iff mh z.G.mod_zero).mpr (AlmostLE.of_le a.le)
   rw [Scale.res_zero] at u
   exact pos.not_ge u) p) mh
 have hy:=z.step_digits hp hy
 have k:=z.level_le hs hx hy u
 have g:=z.power_range_le hp hs z.valid_canon (e:=z.step p y) mh
  (by rw [flag_canon,mul_one];(apply AlmostLE.balance l;linarith only [(fare_step_trigger z.toParams p y).2.1]))
 rwa [levelSlot,sup_of_le_right g] at k
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable (hp:z.Has p) (hs:z.Live s)
include hp hs
lemma extra_plain {x j} (hx:z.Width x) (m:z.Digits p j x)
  (l:z.G.res (s.t*p.log)<z.G.res x) :
  ∃ h,0<h /\ ∃ d:z.Pulse p,z.Plays d h ∧
   (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast j) (z.plain s))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.plain s)):=by
 let a:=(x - s.t*p.log)/s.b
 have mx:=hx.2.mono z.dLeG
 have my:=((z.t29 hs).mul (z.log29 hp)).mono z.dLeG
 have mb:z.G.Mod s.b:=(B35.down ((B35.twoMod z.d).mul hs.mod.1) s.b_pos.le s.b_le).mono z.dLeG
 have mi:=B35.down (hs.mod.2.1.mono z.dLeG) (inv_nonneg.mpr s.b_pos.le) (inv_anti₀ s.a_pos s.lt.le)
 have ma:z.G.Mod a:=by unfold a;rw [div_eq_mul_inv];exact (mx.sub my).mul mi
 have pos:0<z.G.res a:=by
  have pi:0<z.G.res s.b⁻¹:=by
   refine lt_of_le_of_ne (B35.nonneg mi (inv_nonneg.mpr s.b_pos.le)) ?_
   intro h0
   have e:=Scale.res_mul mb mi
   rw [mul_inv_cancel₀ s.b_pos.ne',Scale.res_one,← h0,mul_zero] at e
   exact one_ne_zero e
  unfold a
  rw [div_eq_mul_inv,Scale.res_mul (mx.sub my) mi,Scale.res_sub mx my]
  exact mul_pos (sub_pos.mpr l) pi
 refine ⟨_,pos,z.ballast_le_roll hp hs ma pos ?_⟩
 unfold a;rw [div_mul_cancel₀ _ s.b_pos.ne',flag_canon,mul_one]
 (apply AlmostLE.balance (AlmostEq.le (AlmostEq.symm m.approx));linarith only [])
variable {x:(fixed ℝ)}
lemma launch_arc (hx:z.Width x) (l:(AlmostLE z.G.v (s.t*p.log) x)) :
  ((z.launch s p x).comp (z.lunar p x s.a s.b)).Surjective :=
 z.floodArc hx (z.model_hull hp hs z.valid_canon)
  (z.plot_launch hp hs hx.strip).paints (z.earth_plain s) (z.plain_roof (z.ghost_for ..))
  (λ _ hc _=>(z.ghost_all hc _).mono (z.ghost_for ..))
  (λ _ _ hy m g=>z.extra_plain hp hs hy m (lt_of_le_of_lt
   ((Scale.res_le_iff (((z.t29 hs).mul (z.log29 hp)).mono z.dLeG)
    (hx.2.mono z.dLeG)).mpr l) g))
lemma launch_full (hx:z.Width x) (l:(AlmostLE z.G.v (s.t*p.log) x)) :
  (z.launch s p x).Surjective:=by
 intro _ u;obtain ⟨v,rfl⟩:=z.launch_arc hp hs hx l u;erw [Hom.comp_apply];exact ⟨_,rfl⟩
lemma launch₂_full (hx:z.Wide x):(z.launch₂ s p x).Surjective:=by
 have m:=z.step_digits hp hx.width.strip
 obtain ⟨h,pos,d,u,k⟩:=z.extra_plain hp hs hx.width m (by
  let U:=z.u.mid (z.u.mid z.basic)
  have mt:U.Mod s.t:=B35.down (B35.selfMod U) s.t_pos.le hs.2.2
  have u:z.u<U:=z.gaps_slotCap.2.1
  have far:=(B35.far ((mt.mul ((z.log_mod p hp).mono u.le)).add U.mod_one)
   z.gaps_slotCap.2.2 (zero_lt_one.trans z.gaps_floorWide.1)).trans_le hx.2
  by_contra! hle
  have bound:=(Scale.res_le_iff (hx.width.2.mono z.dLeG)
   (((z.t29 hs).mul (z.log29 hp)).mono z.dLeG)).mp hle
  have e:=Much.abs_lt bound
  rw [abs_one,abs_of_nonneg (le_max_right ..)] at e
  linarith only [far,(lt_of_le_of_lt (le_max_left _ _) e)])
 have a:=z.earth_plain (p:=p) s
 have b:=z.model_hull₂ hp hs
 exact flood (z.model_stage₂ m) b pos u
  (sup_le (((Wind.mono _ a).trans k).trans le_sup_right)
   ((Wind.mono _ a).trans le_sup_left))
  (le_antisymm (sup_le b.le a) (z.plain_roof (z.ghost_for ..)))
  ((z.plot_launch₂ hp hs hx.width.strip).paints.mono le_sup_left)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
end
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Build
open Computable Polynomial
variable {K:Type} [Field K] [NumberField K] {a:K} {l:A}
 {w:Data} {u:Large} {m:ℕ} {T:Ops}
lemma base_realize {g x:A} (h:baseCheck T l g x=true) :
  ∃ F:Type, ∃ (_:Field F) (_:NumberField F) (b:F),
   valid b g/\val (val b x) l=0:=by
 have hl:=(T.legal_iff g).mp ((Bool.and_eq_true _ _).mp
  ((Bool.and_eq_true _ _).mp h).1).1
 obtain ⟨F,hF,nF,b,hb⟩:=RankPlane.realization g hl
 exact ⟨F,hF,nF,b,hb,(base_sound hb h).2⟩
lemma tower (ha:valid a l) (hs:baseCheck T l w.g w.a=true)
   (hl:baseCheck T w.g u.h u.x=true) :
   ∃ M H:IntermediateField K (L K), ∃ (_:NumberField M) (_:NumberField H) (μ:M) (β:H),
    M<=H/\valid μ w.g/\val μ w.a=algebraMap K M a/\valid β u.h ∧
    val β (subA u.x w.a)=algebraMap K H a ∧
    ∀ y,readH μ y=readH β (subA u.x y):=by
 obtain ⟨F,hF,nF,b,hb,hx⟩:=base_realize hs
 obtain ⟨J,hJ,nJ,c,hc,hy⟩:=base_realize hl
 let pb:=RankPlane.genBasis b hb
 have he:aeval (val c u.x) (minpoly ℚ pb.gen)=0:=by
   rw [show pb.gen=b by rfl,hb.1];exact hy
 let ψ:=pb.lift _ he
 have hψ:ψ b=val c u.x:=pb.lift_gen _ he
 have hmap (z:A):ψ (val b z)=val c (subA u.x z):=by
   rw [val_subA,← hψ];exact val_compat ψ.toRingHom b z
 have hx':val (val c (subA u.x w.a)) l=0:=by
   rw [← hmap]
   exact (val_compat ψ.toRingHom _ l).symm.trans ((congrArg ψ hx).trans (map_zero ψ))
 obtain ⟨φ,hφ⟩:=chooseImage ha hx'
 obtain ⟨H,hH,β,hβ,haβ,heβ,hH'⟩:=image ha hc φ _ hφ
 obtain ⟨M,hM,μ,hμ,haμ,heμ,hM'⟩:=image ha hb (φ.comp ψ) w.a
   (by rw [AlgHom.comp_apply,hmap,hφ])
 refine ⟨M,H,hM,hH,μ,β,?_,hμ,haμ,hβ,haβ,?_⟩
 · intro y hy
   obtain ⟨z,rfl⟩:=(hM' _).mp hy
   exact (hH' _).mpr ⟨ψ z,rfl⟩
 intro y;rw [heμ,heβ,AlgHom.comp_apply,hmap]
def recode (x:A) (p:PtCode):=p.map λt=>(subA x t.1,subA x t.2)
def output (t:Data×Large):Cert :=
 (t.2.h,subA t.2.x t.1.a,t.2.conj,t.1.ps.map (recode t.2.x))
lemma recodeC:Computable₂ recode:=by
 have h:Computable (λp:(A×PtCode)×(A×A) =>
   (subA p.1.1 p.2.1,subA p.1.1 p.2.2)) :=
  (subAC.comp (fst.comp fst) (fst.comp snd)).pair (subAC.comp (fst.comp fst) (snd.comp snd))
 exact (option_map snd h.to₂).to₂
lemma outputC:Computable output:=by
 have h:Computable (λt:Data×Large=>t.2.h):=fst.comp (fst.comp snd)
 have x:Computable (λt:Data×Large=>t.2.x):=snd.comp (fst.comp snd)
 have v:=h.pair ((subAC.comp x (snd.comp (fst.comp fst))).pair
  ((fst.comp (snd.comp snd)).pair (mapC (fst.comp (snd.comp (snd.comp (snd.comp fst))))
   (recodeC.comp (x.comp fst) snd).to₂)))
 refine v.of_eq ?_
 intro t;simp only [output,Large.h,Large.x,Large.conj,Data.a,Data.ps]
lemma sound {b c d e f:A} [(elliptic a b c d e f).IsElliptic] (ha:valid a l) (hm:2 <= m)
  (hs:small T (l,b,c,d,e,f) m w=true) (hl:large T m w u=true) :
  Verified a (elliptic a b c d e f) m (output (w,u)):=by
 obtain ⟨M,H,hM,hH,μ,β,hMH,hμ,haμ,hβ,haβ,he⟩ :=
  tower ha (small_base hs) (large_base hl)
 obtain ⟨hn,hn',hi,hc,hroot⟩:=large_sound hβ hm hl
 obtain ⟨hd,ts,hts,htm,ht⟩:=small_sound hm hs hμ haμ hMH hroot
 refine ⟨M,H,hM,hH,β,hd,hn,hn',hi,hβ,haβ,hc,ts,hts,htm,?_⟩
 change (w.ps.map (recode u.x)).map (decodePt (readH β))=_
 rw [← ht,List.map_map]
 apply List.map_congr_left
 intro p _
 cases p <;> simp [recode,decodePt,he]
end Build
end
end PRank
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth
variable {G H:Scale}
structure FitsZ (G:Scale) (n:(fixed ℤ)):Prop where
 nn:0<=n
 mod:G.Mod n
namespace FitsZ
variable {m n:(fixed ℤ)}
lemma add (a:FitsZ G m) (b:FitsZ G n):FitsZ G (m+n) :=
 ⟨add_nonneg a.nn b.nn,by rw [hintCast_add];exact a.mod.add b.mod⟩
lemma subsize (a:FitsZ G m) (h:0<=n) (k:n <= m):FitsZ G n:=by
 have hn:0<=(n:(fixed ℝ)):=by simpa only [hintCast_zero] using (hintCast_le (α:=ℝ)).mpr h
 have hk:(n:(fixed ℝ)) <= m:=hintCast_le.mpr k
 exact ⟨h,(Grow.of_nonneg_le hn hk).trans a.mod⟩
lemma mono (a:FitsZ G m) (gh:G<=H):FitsZ H m:=⟨a.nn,a.mod.mono gh⟩
lemma seg (a:FitsZ G m):G.Small (ZSeg 0 m) :=
 ZSeg.small _ _ (by rw [hintCast_zero];exact G.mod_zero) a.mod
lemma ne (a:FitsZ G m):Nonempty (ZSeg 0 m):=⟨ZSeg.mk 0 le_rfl a.nn⟩
end FitsZ
lemma descendNat (gh:G<=H) {n:(fixed ℕ)} (mn:G.Mod n)
  (f:(fixed ℕ)->H.R) (h:∀ i<n,(AlmostLE (H.res G.v) (f (i+1)) (f i)))
  (lf:Legal f:=by exact byPlot _) :
  (AlmostLE (H.res G.v) (f n) (f 0)):=by
 have s:=Scale.small_hFin mn
 have:=s.mono gh
 have m:H.Mod G.v:=gh
 have w:Grow G.v (H.res G.v).val 1 :=
  ((Scale.res_approx m).shrink m).grow (Grow.selfBound _)
 have v:Grow (H.res G.v).val G.v 1 :=
  ((Scale.res_approx m).shrink (H.res G.v).mod).symm.grow (Grow.selfBound _)
 have e:=Scale.sum_nonpos_thru gh
  (λi:HFin n=>f (hval i+1) - f (hval i))
  (legal_fun λP _ hi=>((Scale.legal_sub P).app
   (lf.map (Lift.plot_map₂ (λx y:ℕ=>x+y) (legal_hval.map hi) (legal_auto 1 P)))).app
    (lf.map (legal_hval.map hi))) (by
   intro i
   have hi:hval i<n:=by
    refine (ask (ad (ad start n) i) _).use ?_
    rintro ⟨⟨_,n⟩,i⟩;exact i.isLt
   have h₀:AlmostLE (H.res G.v) (f (hval i+1) - f (hval i)) 0 :=
    (h _ hi).balance (by simp)
   exact (show AlmostLE (H.res G.v).val (f (hval i+1) - f (hval i)).val 0 from h₀).shrink v)
 rw [lf.sum_step] at e
 exact (show AlmostLE (H.res G.v) (f n - f 0) 0 from e.shrink w).balance (by simp)
lemma descendZ (gh:G<=H) {n:(fixed ℤ)} (mn:FitsZ G n)
   (f:(fixed ℤ)->H.R) (h:∀ i,0 <= i->i<n->(AlmostLE (H.res G.v) (f (i+1)) (f i)))
   (lf:Legal f:=by exact byPlot _) :
   (AlmostLE (H.res G.v) (f n) (f 0)):=by
 have p:=mn.nn
 obtain ⟨j,rfl⟩:∃ j:(fixed ℕ),n=j:=by
   revert p
   refine (ask (ad start n) _).use ?_
   rintro ⟨_,n⟩ p
   exact ⟨n.toNat,(Int.toNat_of_nonneg p).symm⟩
 have e:=descendNat gh (show G.Mod j by simpa using mn.mod)
   (λi=>f i) (by
    intro i hi
    rw [hnatCast_add,hnatCast_one]
    exact h _ (by simpa only [hnatCast_zero] using (hnatCast_le (α:=ℤ)).mpr (show 0 <= i by refine (ask (ad start i) _).use ?_;rintro ⟨_,i⟩;exact Nat.zero_le _)) (hnatCast_lt.mpr hi))
   (legal_fun λ _ _ hi=>lf.map (Lift.plot_map (λn:ℕ=>(n:ℤ)) hi))
 simpa using e
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace BraidAux
abbrev Bit:=fixed Bool
def off:Bit:=std false
def on:Bit:=std true
variable {I:NSA.Obj.{0}}
def gath (x:((ProdObj I Bit))->V.Sub) (i:I) :=
 Sector.pair (x (ipair i off)) (x (ipair i on))
def pick (x:V.Sector) (b:Bit):=if b=off then x.lo else x.hi
lemma legal_gath:Legal (@gath G κ C):=by unfold gath;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Sector.legal_pair J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Bit J_3)) ‹Plot x_3›) (legal_auto off J_3))))) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto Bit J_3)) ‹Plot x_3›) (legal_auto on J_3))))
lemma legal_pick:Legal (@pick G κ C):=by unfold pick;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto Bit J_2)) ‹Plot x_2›) (legal_auto off J_2)) (Plot.app (Plot.app (Sector.legal_lo J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Plot.app (Sector.legal_hi J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
@[simp] theorem pick_off (x:V.Sector):pick x off=x.lo:=ite_eq_left rfl
@[simp] theorem pick_on (x:V.Sector):pick x on=x.hi :=
 ite_eq_right (by intro h;exact Bool.false_ne_true (std_inj.mp h.symm))
end BraidAux
open BraidAux
variable {I P:NSA.Obj.{0}}
structure Braid (f:P->(I->V.Sector)->V.Sector):Prop where
 lo:Schematic (λp x=>(f p (gath x)).lo)
 hi:Schematic (λp x=>(f p (gath x)).hi)
namespace Braid
lemma read {r:P->I} (l:Legal r) :
  Braid (V:=V) (λp x=>x (r p)):=by
 have h (b:Bit):Schematic (V:=V) (λp x=>x (ipair (r p) b)) :=
  .read (legal_fun λQ _ hp=>(legal_ipair.map (l.map hp)).app (legal_auto b Q))
 exact ⟨(h off).inf (h on),h on⟩
lemma const {c:P->V.Sector} (l:Legal c) :
   Braid (I:=I) (λp _=>c p) :=
 ⟨.const (legal_fun λQ _ hp=>((Sector.legal_lo Q).app (legal_auto V Q)).app (l.map hp)),
  .const (legal_fun λQ _ hp=>((Sector.legal_hi Q).app (legal_auto V Q)).app (l.map hp))⟩
variable {f g:P->(I->V.Sector)->V.Sector}
lemma reindex {Q:NSA.Obj.{0}} (h:Braid f) {r:Q->P} (l:Legal r) :
  Braid (λq=>f (r q)) :=
 ⟨h.lo.reindex l,h.hi.reindex l⟩
lemma inf (h:Braid f) (k:Braid g):Braid (λp x=>f p x⊓g p x) :=
 ⟨h.lo.inf k.lo,h.hi.inf k.hi⟩
lemma sup (h:Braid f) (k:Braid g):Braid (λp x=>f p x⊔g p x) :=
 ⟨h.lo.sup k.lo,h.hi.sup k.hi⟩
lemma ite (h:Braid f) (k:Braid g) {c:P->Prop} [DecidablePred c] (l:Legal c) :
  Braid (λp x=>if c p then f p x else g p x):=by
 constructor
 · simpa only [apply_ite] using h.lo.ite k.lo l
 · simpa only [apply_ite] using h.hi.ite k.hi l
lemma join {J:NSA.Obj.{0}} [G.Small J] {F:P->(I->V.Sector)->J->V.Sector}
  (h:Braid (λp x=>F (ifst p) x (isnd p))) :
  Braid (λp x=>Sector.join (F p x)) :=
 let a:=Schematic.join (f:=λp j x=>(F p (gath x) j).lo) h.lo
 let b:=Schematic.join (f:=λp j x=>(F p (gath x) j).hi) h.hi
 ⟨a.inf b,b⟩
end Braid
lemma IDC.braid {d:(fixed ℕ)} (h:V.IDC d) [Testable I]
  {x:I->V.Sector} (lx:Legal x)
  (f:(fixed ℕ)->I->(I->V.Sector)->V.Sector)
  (b:Braid (λp=>f (ifst p) (isnd p))) :
  ∃ y:(fixed ℕ)->I->V.Sector,Legal y/\y 0=x ∧
   ∀ t<d, ∀ i,y (t+1) i=f t i (y t):=by
 let z (p:(ProdObj I Bit)):=pick (x (ifst p)) (isnd p)
 let step (t:(fixed ℕ)) (p:(ProdObj I Bit)) w:=pick (f t (ifst p) (gath w)) (isnd p)
 have b':Braid (λp:(ProdObj (fixed ℕ) ((ProdObj I Bit)))=>f (ifst p) (ifst (isnd p))):=by
  simpa using b.reindex (r:=λp:(ProdObj (fixed ℕ) ((ProdObj I Bit)))=>ipair (ifst p) (ifst (isnd p)))
   (legal_fun λQ _ hp=>(legal_ipair.map (legal_ifst.map hp)).app (legal_ifst.map (legal_isnd.map hp)))
 have lz:Legal z:=legal_fun λQ _ hp=>(((legal_pick Q).app (legal_auto V Q)).app
  (lx.map (legal_ifst.map hp))).app (legal_isnd.map hp)
 obtain ⟨w,lw,w0,s⟩:=h (x:=z) lz (f:=step)
  (b'.lo.ite b'.hi (c:=λp=>isnd (isnd p)=off)
   (legal_fun λQ _ hp=>(((legal_internal_eq Q).app (legal_auto Bit Q)).app
    (legal_isnd.map (legal_isnd.map hp))).app (legal_auto off Q)))
 refine ⟨λt=>gath (w t),legal_fun λQ _ ht =>
  (((legal_gath Q).app (legal_auto V Q)).app (legal_auto I Q)).app (lw.map ht), ?_,λt k i => ?_⟩
 · funext;simp [w0,z,gath]
 · simp [gath,s t k,step]
end OAI.NumberTheory.RankCircuits.HX.Obj
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Boat
open HX Flow
variable [PrismAPI] (z:Boat) [Fair z]
lemma harborY:Legal (λs p a=>(z.hull s p a).obj):=by
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 a ga => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have ha:=ga
 exact Stage.legal_obj.map (((z.legal_hull.map hs).app hp).app ha)
lemma harborY₂:Legal (λs p=>(z.hull₂ s p).obj):=by
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λN r1 p gp => ?_
 have hs:=(gs.reindex r1)
 have hp:=gp
 exact Stage.legal_obj.map ((z.legal_hull₂.map hs).app hp)
lemma harborLens:Legal (λs t p=>(z.glass s t p).obj):=by
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λN r2 p gp => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have ht:=(gt.reindex r2)
 have hp:=gp
 exact Stage.legal_obj.map (((z.legal_glass.map hs).app ht).app hp)
lemma harborCost:Legal (λs p a=>z.unit*z.wharf s p a):=by
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 a ga => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have ha:=ga
 exact (Scale.legal_mul.map (legal_auto z.unit N)).app (((z.legal_wharf.map hs).app hp).app ha)
lemma harborClip:Legal z.clipHull:=by
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λ _ r2 p gp =>
  plot_fun λN r3 a ga => ?_
 have hs:=(((gs.reindex r1).reindex r2).reindex r3)
 have ht:=((gt.reindex r2).reindex r3)
 have hp:=(gp.reindex r3)
 have ha:=ga
 exact (((((z.legal_sail.map hs).app ht).app hp).app ha).app ha).app (z.harborOne hp)
lemma harborClip₂:Legal z.clipHull₂:=by
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 t gt =>
  plot_fun λN r2 p gp => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have ht:=(gt.reindex r2)
 have hp:=gp
 exact (((z.legal_sail₂.map hs).app ht).app hp).app (z.harborOne hp)
abbrev stencil:Printing z.toSheets :=
 { z.printing with
  Y s p a:=(z.hull s p a).obj
  ey:=z.launch
  resY:=z.clipHull
  radY:=z.radar
  permit:=z.permits
  fly:=z.carry
  cost s p m:=z.unit*z.wharf s p m
  Y₂ s p:=(z.hull₂ s p).obj
  ey₂:=z.launch₂
  ver₂:=z.upright₂
  res₂:=z.clipHull₂
  tray:=z.basket
  pour:=z.drain
  Lens s t p:=(z.glass s t p).obj
  lo:=z.sightLo
  hi:=z.sightHi
  focus:=z.shrinkGlass
  beam:=z.shine
  cut:=z.snip
  arc:=z.lunar
  legal_Y:=z.harborY
  legal_ey:=z.legal_launch
  legal_resY:=z.harborClip
  legal_radY:=z.legal_radar
  legal_fly:=z.legal_carry
  legal_cost:=z.harborCost
  legal_Y₂:=z.harborY₂
  legal_ey₂:=z.legal_launch₂
  legal_ver₂:=z.legal_upright₂
  legal_res₂:=z.harborClip₂
  legal_tray:=z.legal_basket
  legal_pour:=z.legal_drain
  legal_Lens:=z.harborLens
  legal_lo:=z.legal_sightLo
  legal_hi:=z.legal_sightHi
  legal_focus:=z.legal_shrinkGlass
  legal_beam:=z.legal_shine
  legal_cut:=z.legal_snip
  legal_arc:=z.legal_lunar
 }
abbrev press:=z.hoist z.stencil
lemma mild {x y:(fixed ℝ)} (h:(AlmostLE z.sharp.v x y)):(AlmostLE z.G.v x y):=z.sharp_eq ▸ h
lemma mildEq {x y:(fixed ℝ)} (h:(AlmostEq z.sharp.v x y)):(AlmostEq z.G.v x y):=z.sharp_eq ▸ h
variable {z} {s:Slot} {p:HPrime} {a b:Mode} {A:z.localMat p}
lemma flies_iff:z.press.Flies s p a b A↔z.Visa s a b A:=z.permits_spec ..
end Boat
open NumberField WPrism
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha
lemma tiny_power {e:(fixed ℕ)} (l:(AlmostEq z.G.v (z.fare p e) 0)) :
  (z.rowPower s p a e).range = ⊤ := by
 have ml:(AlmostEq z.G.v (z.load e) 0):=by
  have u:=l
  rw [z.fare_eq] at u
  have v:=u.mul_right (z.logRatioMod z.G.mod_one p)
  rwa [one_div,mul_inv_cancel_right₀ p.log_pos.ne',zero_mul] at v
 have mg:=ml.symm.grow z.G.mod_zero
 have mb:z.buoy.Mod (z.load e):=by
  have md:z.d.Tiny (z.load e - 0):=Scale.Tiny.mono ml z.dLeG
  rw [sub_zero] at md
  exact md.mod.mono z.gaps_buoy.1.le
 have g:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) (z.berth (p:=p) s a))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast e) (z.berth s a)) :=
  (z.stroke_anti (show (1:(fixed ℕ))<=4 by norm_num) _).trans
    (z.stroke_one_ballast hp hs a mb)
 have m:=z.model_hull hp hs ha
 have d:=m.leak m.marks_top m.le le_rfl (z.marks_power hp hs ha e)
  (by rw [wake_eq];exact le_sup_left)
 rw [wake,sup_of_le_right g,bowtop,Wind.vol,← z.debt_eq (z.ballast_le_nat ..)] at d
 have:=d.trans (z.debt_ballast hp hs mg a)
 exact top_unique (HX.Obj.Sub.leak_eq_zero.mp (by
    rw [← div_left_inj' z.unit_pos.ne',zero_div]
    exact Scale.R.eq_iff.mpr (this.trans ((l.mul_right ((z.nu29 hs).mono z.dLeG)).trans
     (AlmostEq.fromEq (zero_mul _))))))
lemma rowPower_add (e f):z.rowPower s p a (e+f) =
  (z.rowPower s p a e).comp (z.rowPower s p a f):=by
 refine (z.cruise_power hp hs ha _).eq
  ((z.cruise_power hp hs ha _).comp (z.cruise_power hp hs ha _)) ?_
 rw [← Wind.pen_mul,← ballast_add,
  show ((e+f:(fixed ℕ)):(fixed ℤ))=e+f by (refine (askMass (adLand (adLand start e) f) _).use ?_;rintro ⟨⟨_,e⟩,f⟩);simp]
lemma rowPower_anti {e f:(fixed ℕ)} (l:(AlmostLE z.G.v (z.fare p e) (z.fare p f))) :
   (z.rowPower s p a f).range<=(z.rowPower s p a e).range:=by
 rcases le_total e f with g|g
 · exact (z.marks_power hp hs ha _).le (z.marks_power hp hs ha _)
    (z.wake_le (z.ballast_anti (by (revert g;refine (askMass (adLand (adLand start e) f) _).use ?_;rintro ⟨⟨_,e⟩,f⟩ g);exact_mod_cast g) _))
 obtain ⟨d,rfl⟩:∃ d,e=f+d:=by (revert g;refine (askMass (adLand (adLand start f) e) _).use ?_;rintro ⟨⟨_,f⟩,e⟩ g);exact Nat.exists_eq_add_of_le g
 rw [z.fare_add_nat] at l
 have k:=z.tiny_power hp hs ha (e:=d) (AlmostLE.antisymm (l.balance (by linarith only [])) (AlmostLE.of_le (z.fare_nonneg p d)))
 rw [z.rowPower_add hp hs ha]
 unfold Hom.range at *
 rw [Hom.image_comp,k]
end Boat
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {z} {s t:Slot} {k:(fixed ℕ)}
namespace Hinge
variable (h:z.Hinge s t p k)
include h
lemma fourth_slits :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) (z.plain (p:=p) s))<=z.slit s t ∧
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) (z.plain (p:=p) t))<=z.slit t s:=by
 have l:(1:(fixed ℕ))<=4:=by norm_num
 exact ⟨(z.stroke_anti l _).trans h.stroke_slits.1,(z.stroke_anti l _).trans h.stroke_slits.2⟩
lemma ker_Hi_above {e:(fixed ℕ)} (l:(AlmostLE z.G.v ((s.t+t.t/p.num^k)*p.log) (z.fare p e))) :
  (z.rowPower t p .canon e).range<=(z.sightHi s t p).ker:=by
 obtain ⟨g,c,a⟩:=h.slit_high_above
 exact (z.rowPower_anti h.has h.high z.valid_canon
  (e:=g) (by (apply AlmostLE.absorb l (AlmostEq.le c);linarith only []))).trans
    ((z.marks_power h.has h.high z.valid_canon g).le h.marks_Hi
     (Wind.mono _ (sup_le h.fourth_slits.2 a)))
lemma ker_Hi_below {e:(fixed ℕ)} (l:(AlmostLE z.G.v (z.fare p e) ((s.t - t.t/p.num^k)*p.log))) :
  (z.sightHi s t p).ker<=(z.rowPower t p .canon e).range:=by
 obtain ⟨g,c,a⟩:=h.slit_high_below
 exact (h.marks_Hi.le (z.marks_power h.has h.high z.valid_canon g)
  (Wind.mono _ (a.trans le_sup_right))).trans
   (z.rowPower_anti h.has h.high z.valid_canon (by (apply AlmostLE.absorb c l;linarith only [])))
lemma ker_Lo_above :
   (z.hull s p .canon).obj.rollIm (z.G.res ((t.t+s.t)*p.log/t.a)) ≤
    (z.sightLo s t p).ker:=by
 have hs:=h.low;have ht:=h.high;have hp:=h.has
 obtain ⟨d,u,r⟩:=z.pulse_high (p:=p) ht (by rw [div_eq_mul_inv];exact (((z.t29 ht).add (z.t29 hs)).mul (z.log29 hp)).mono z.dLeG |>.mul (ht.mod.2.1.mono z.dLeG)) (AlmostLE.of_le (div_nonneg (mul_nonneg (add_nonneg t.t_pos.le s.t_pos.le) p.log_pos.le) t.a_pos.le))
   (show (AlmostLE z.G.v (z.ask p s+z.ask p t) (((t.t+s.t)*p.log/t.a)*t.a)) by
    rw [div_mul_cancel₀ _ t.a_pos.ne',add_mul]
    (apply AlmostLE.absorb (AlmostEq.le (ask_approx z.toParams hp s)) (AlmostEq.le (ask_approx z.toParams hp t));linarith only []))
 exact (z.marks_hull_roll hp hs z.valid_canon u).le h.marks_Lo
   (Wind.mono _ (sup_le h.fourth_slits.1 (h.slits_u r).1))
lemma ker_Lo_below :
   (z.sightLo s t p).ker ≤
    (z.hull s p .canon).obj.rollIm (z.G.res ((t.t-s.t)*p.log/t.b)):=by
 have hs:=h.low;have ht:=h.high;have hp:=h.has
 rcases le_or_gt (z.G.res ((t.t-s.t)*p.log/t.b)) 0 with neg|pos
 · rw [rollIm_nonpos' _ neg];exact le_top
 obtain ⟨d,u,r⟩:=z.pulse_low (p:=p) ht (by rw [div_eq_mul_inv];exact (((z.t29 ht).sub (z.t29 hs)).mul (z.log29 hp)).mono z.dLeG |>.mul (B35.down (ht.mod.2.1.mono z.dLeG) (inv_nonneg.mpr t.b_pos.le) (inv_anti₀ t.a_pos t.lt.le))) pos
   (x:=z.ask p t - z.ask p s) (by
    rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul]
    (apply AlmostLE.absorb (AlmostEq.le (ask_approx z.toParams hp s)) (AlmostEq.le (AlmostEq.symm (ask_approx z.toParams hp t)));linarith only []))
 exact h.marks_Lo.le (z.marks_hull_roll hp hs z.valid_canon u)
   (Wind.mono _ ((h.slit_u r).trans le_sup_right))
lemma ker_Lo_layer {w:Slot} (l:w <= s) (e:w.I=s.I) :
   (z.sightLo s t p).ker⊓(z.clipHull s w p .canon).ker ≤
    (z.hull s p .canon).obj.rollIm (z.G.res ((t.t - (s.t-w.t))*p.log/t.b)):=by
 have hs:=h.low;have ht:=h.high;have hp:=h.has;have hw:=hs.mono l
 rcases le_or_gt (z.G.res ((t.t - (s.t-w.t))*p.log/t.b)) 0 with neg|pos
 · rw [rollIm_nonpos' _ neg];exact le_top
 obtain ⟨d,u,r⟩:=z.pulse_low (p:=p) ht (by rw [div_eq_mul_inv];exact (((z.t29 ht).sub ((z.t29 hs).sub (z.t29 hw))).mul (z.log29 hp)).mono z.dLeG |>.mul (B35.down (ht.mod.2.1.mono z.dLeG) (inv_nonneg.mpr t.b_pos.le) (inv_anti₀ t.a_pos t.lt.le))) pos
   (x:=z.ask p t+z.ask p w - z.ask p s) (by
    rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul,sub_mul]
    have a:=((z.ask_approx hp t).add (z.ask_approx hp w)).sub (z.ask_approx hp s)
    exact a.symm.le.balance (by linarith only []))
 refine (h.marks_Lo.inf (z.plot_clipHull hp hs z.valid_canon l).ker).le
   (z.marks_hull_roll hp hs z.valid_canon u) ?_
 rw [Rod.one_pull,stern,← z.stroke_two_four,wake,← Wind.inf,Wind.le_iff,
   <- z.berth_pad l .canon,Wind.sup,z.ghost_wind,
   inf_comm,sup_inf_assoc_of_le _ h.fourth_slits.1,inf_comm]
 exact sup_le_sup le_rfl (h.slit_layer l e r)
end Hinge
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable (hp:z.Has p) (hs:z.Live s)
variable {q:(fixed ℕ)} (hq:z.Seat q)
variable (ha:z.Valid a) (hb:z.Valid b)
variable {X Y:z.Stage} {U:X.Sub} {r c d:z.Pen p}
include hp hs hq ha
lemma drain_square
  {f:(HX.Hom X.obj ((z.hull₂ s p).obj))} {π:(HX.Hom U.obj Y.obj)} {g:(HX.Hom Y.obj ((z.hull s p a).obj))}
  {K L M:z.soil p}
  (m:Marks X U K)
  (up:Paints X (z.hull₂ s p) f (z.baseboard s) r)
  (down:Paints (X.sub U) Y π L c)
  (bot:Plot Y (z.hull s p a) g L M (z.stern s a) (z.bowtop s a) d)
  (send:r.Sends K ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.winch q) (z.bowtop s a))))
  (eq:(z.winch q)⁻¹.pen*r=d*c) :
  Mounts f g π (z.drain s p q a):=by
 have plot:=z.plot_drain hp hs hq ha
 have i:=up.maps m (z.marks_basket hp hs hq ha) plot.source.le send
 exact ⟨i,(plot.paints.comp (up.subMap i) plot.low).eq_same
  (bot.paints.comp down bot.low) plot.target eq⟩
include hb
lemma drain_mount (ht:z.Live t)
  {f:(HX.Hom ((z.hull₂ s p).obj) ((z.hull₂ t p).obj))}
  {g:(HX.Hom ((z.hull s p a).obj) ((z.hull t p b).obj))}
  (up:z.Cruise₂ f r) (bot:z.Cruise g r) :
  Mounts f g (z.drain s p q a) (z.drain t p q b) :=
 z.drain_square hp ht hq hb (z.marks_basket hp hs hq ha)
  up.paints (z.plot_drain hp hs hq ha).paints bot
  ((Wind.sends ..).mpr bot.high) (Wind.comm ..)
lemma drain_change (h:z.Visa (p:=p) s a b 1) :
  Mounts (Hom.id _) (z.carry s p a b 1) (z.drain s p q a) (z.drain s p q b) :=
 z.drain_mount hp hs hq ha hb hs (z.model_hull₂ hp hs).idPlot
  (z.cruise_one hp hs ha hb h)
lemma drain_ver {A} (ok:z.OK A) (h:z.Visa s a b (z.vertical p A)) :
  Mounts (z.upright₂ s p A) (z.upright s p a b A) (z.drain s p q a) (z.drain s p q b) :=
 z.drain_mount hp hs hq ha hb hs (z.cruise_upright₂ hp hs ok)
  (z.cruise_visa hp hs ha hb h (z.note_nib ..))
omit hb
lemma drain_res (l:t <= s) :
  Mounts (z.clipHull₂ s t p) (z.clipHull s t p a)
   (z.drain s p q a) (z.drain t p q a) :=
 z.drain_mount hp hs hq ha ha (hs.mono l) (z.plot_clipHull₂ hp hs l)
  (z.plot_clipHull hp hs ha l)
lemma drain_more {q'} (hq':z.Seat q') (l:q<=q') :
  Mounts (z.upright₂ s p (z.powMat z.q ((q':(fixed ℤ))-(q:(fixed ℤ))))) (Hom.id _)
   (z.drain s p q a) (z.drain s p q' a):=by
 obtain ⟨e,k⟩:∃ e:(fixed ℕ),(q':(fixed ℤ))-(q:(fixed ℤ))=e:=by
  (revert l;refine (askMass (adLand (adLand start q) q') _).use ?_;rintro ⟨⟨_,q⟩,q'⟩ l);exact ⟨q'-q,(Int.ofNat_sub l).symm⟩
 rw [k]
 have u:=z.cruise_upright₂ hp hs (z.ok_powMat z.q e)
 have w:z.winch (p:=p) q'=z.jib z.q e*z.winch q:=by
  rw [winch,winch,← jib_add,←k,sub_add_cancel]
 rw [nib_pow] at u
 refine z.drain_square hp hs hq' ha (z.marks_basket hp hs hq ha)
  u.paints (z.plot_drain hp hs hq ha).paints (z.model_hull hp hs ha).idPlot ?_ ?_
 · rw [w,Wind.mul];exact Rod.into ..
 · rw [one_mul,←Wind.pen_mul,w,mul_inv_rev,inv_mul_cancel_right]
omit hp hs hq ha in
lemma paint_proj {U:X.Sub} {K L:z.soil p} (h:Fits (X.quo U) K L) :
  Paints X (X.quo U) U.proj K 1:=by
 intro _ x y hx hy e
 exact h.paints_id (hx:=hx) (hy:=hy) (by
  rw [Hom.id_apply];exact (U.proj_view x hx).symm.trans e)
omit ha
lemma drain_launch {x} (hx:z.Strip x) :
  Mounts ((z.upright₂ s p (z.powMat z.q q)).comp (z.launch₂ s p x))
   (z.launch s p x) (z.slice x p) (z.drain s p q .canon):=by
 have m:=z.master_marks_film hp hx
 rw [←raise_earth] at m
 have t:=(z.cruise_upright₂ hp hs (z.ok_powMat z.q q)).comp (z.plot_launch₂ hp hs hx)
 rw [mul_one,nib_pow,←winch] at t
 have b:=z.plot_launch hp hs hx
 refine z.drain_square hp hs hq z.valid_canon m t.paints
  (z.paint_proj b.source) b ?_ ?_
 · exact (Rod.into ..).on (Rod.sends_one.mp b.high)
 · rw [one_mul,←Wind.pen_mul,inv_mul_cancel,Wind.pen_one]
end Boat
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX Params Obj
namespace Boat
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s:Slot} {x y h:(fixed ℝ)}
lemma launch₂_kernel (hp:z.Has p) (hs:z.Live s) (hx:z.Width x) :
  z.red₂ p (z.ev s x).ker.zone<=(z.launch₂ s p x).ker.zone:=by
 have f:=z.plot_launch₂ hp hs hx.strip
 rw [f.source.mark_zone f.ker f.low.pull]
 refine le_inf (z.Q.red_mono p (z.ev s x).ker.hi)
  ((z.monochrome hp (.inl hs) hx).trans (z.hot_mono hp le_sup_right ?_))
 rw [Rod.pull_iff,Rod.sends_one]
 exact sup_le (z.ghost_for ..) f.target.low
variable (hs:z.Extra s)
include hs
omit [Fair z] in
private lemma extraBm:z.d.Mod s.b:=by
 have g:z.u.mid (z.u.mid z.basic)<z.u.mid z.basic:=z.gaps_slotCap.2.2
 have h:z.u.mid z.basic<z.d:=z.gaps_floorWide.2.2
 exact B35.down (Scale.le_def.mp (g.trans h).le) s.b_pos.le hs.2.2
private lemma extraTm:z.d.Mod s.t:=by
 have v:z.d.Mod z.loft:=by
  unfold d loft;rw [z.space];simp only [Bool.cond_true]
  have h:z.basic.mid z.bigger<z.bigger:=(Scale.mid_gap z.gaps_bigger.1).2
  exact Scale.le_def.mp h.le
 exact B35.down v s.t_pos.le hs.1
omit [Fair z] in
private lemma pitch {c:z.Cell p} (t:c.Lit s):c.pitch s<s.b:=by
 have l:s.b<=z.bar:=(B35.far (z.extraBm hs) z.gaps_d.2 z.gaps.2.2.1).le
 revert t l
 refine (askMass (adLand (adLand (z.landSpace p) c) s) _).use ?_
 intro ρ t l
 exact (Atlas.Chip.freq_lit t l).2
variable (hp:z.Has p)
include hp
private lemma shadow:z.sea<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) (z.plain (p:=p) s)):=by
 have e:z.earth<=z.plain (p:=p) s:=by rw [plain_eq];exact le_sup_left
 rw [sea_formula]
 refine sup_le ((Wind.mono _ e).trans (z.ballast_vs_gust (λc k => ?_))) (Wind.mono _ e)
 have l:z.wideMaster<=z.fare p (z.countMaster p):=(z.fare_step ..).1
 rw [flag_canon,mul_one]
 have:=z.pitch hs k
 have pitch:=B35.down (z.extraBm hs) (Params.Cell.pitch_pos c s).le this.le
 have d:z.d.Tiny (c.height (z.rhythm 8 c) - 2*z.bar) :=
  Scale.Tiny.mono (z.beats_full p c) z.dLeG
 have ma:z.d.Mod (z.ask p s) :=
  AlmostEq.grow (Scale.Tiny.mono (z.ask_approx hp s).symm z.dLeG)
   ((z.extraTm hs).mul (z.log29 hp))
 have r:=(B35.far (ma.add (d.mod.mul pitch)) z.gaps_d.2 z.gaps.2.2.1).le
 have v:=(B35.far (((B35.twoMod z.d).mul pitch).add z.d.mod_one) z.gaps_d.2 z.gaps.2.2.1).le
 unfold wideMaster at l
 linarith only [l,r,mul_le_mul_of_nonneg_left v z.gaps.2.2.1.le]
lemma aux (e:x=s.t*p.log) (ny:0<=y) (nh:0<=h)
    (mh:h<=z.bar) (l:z.G.res (y+h*s.b)<z.G.res x) (ly:y<=x) :
    z.onMiddle p (z.ev s x).ker<=z.levelArc s p x y (z.G.res h):=by
  have hx:z.Width x:=by
    rw [e]
    exact ⟨(mul_pos s.t_pos p.log_pos).le,(z.extraTm hs).mul (z.log29 hp)⟩
  have hy:z.Width y:=⟨ny,B35.down hx.2 ny ly⟩
  have gh:=z.stripModG (x:=h) ⟨nh,mh⟩
  have gb:=(z.extraBm hs).mono z.dLeG
  let j:=z.step p y
  let d:=z.pulse p h
  have beat:z.Beats d h:=z.beats_pulse nh p
  have plays:=z.plays_of_beats beat gh
  have k:=z.stock_grid (z.shadow hs hp) j d λc t=>by
    have le:c.height (d c)*c.pitch s<=c.height (d c)*s.b :=
      mul_le_mul_of_nonneg_left (z.pitch hs t).le (by (exact Cell.height_nonneg c (ieval d c)))
    have cost:(AlmostEq z.G.v (z.fare p j) y):=z.step_approx hp ny
    have fee:=(beat c).mul_right (show z.G.Mod s.b from gb)
    have ax:(AlmostEq z.G.v (z.ask p s) x):=by rw [e];exact z.ask_approx hp s
    have my:z.G.Mod (y+h*s.b):=(hy.2.mono z.dLeG).add (gh.mul gb)
    have mx:z.G.Mod x:=hx.2.mono z.dLeG
    by_contra! bad
    apply l.not_ge
    refine (Scale.res_le_iff mx my).mpr (ax.symm.le.trans (AlmostLE.trans ?_ (cost.add fee).le))
    exact AlmostLE.of_le (bad.le.trans (add_le_add le_rfl le))
  have ghost:z.ghost s⊔z.sea<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) (z.grid j d (z.plain s))) :=
    sup_le (by rw [grid_plain,Wind.sup,ghost_wind];exact le_sup_left)
      (z.sea_grid (z.shadow hs hp) j d)
  intro o u prev
  obtain ⟨v,m,rfl⟩:=Hom.mem_image.mp prev
  induction v using El.ind with | view w n =>
  erw [Hom.mem_preimage,Sub.inc_view,Sub.view_mem] at m
  have low:(z.onDouble p (z.ev s x).ker).zone<=z.red₂ p (z.ev s x).ker.zone :=
    sup_le inf_le_left (show (⊥ : z.H.Zone z.w)<=_ from bot_le)
  have wh:=z.monochrome hp (.inr hs) hx (low m)
  have a:=(z.dyeHot_member hp le_sup_right wh).mono ghost
  erw [Sheets.slice,Sub.proj_view]
  exact (z.marks_levelArc s hx.strip (z.step_digits hp hy.strip) plays n).mpr
    ((hue_inf.mpr ⟨a,(z.master_fitsY hp hx.strip).hue n⟩).mono k)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX Params
namespace Boat
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {A B:z.localMat p} {r:z.Pen p}
def carry₂ (s p) (A:z.localMat p) :=
 z.sail₂ s s p (z.poem s A)
lemma legal_carry₂:Legal z.carry₂:=by
 unfold carry₂
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 A gA => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have hA:=gA
 exact (((z.legal_sail₂.map hs).app hs).app hp).app (z.harborPoem hp hs hA)
variable (hp:z.Has p) (hs:z.Live s)
include hp hs
lemma twin_note (n:z.Note s r A) (h:r.Sends (z.plain s) (z.plain s)) :
  z.Cruise₂ (z.carry₂ s p A) r:=by
 have e:=(z.note_poem s A).agree n
 refine (z.plot_sail₂ hp hs hs ?_).congr ((e _).to (z.ghost_for ..))
 intro c x m
 have:=(((e _).to (z.ghost_le ..)) m).add (h m)
 rwa [Rod.sub_hit,sub_add_cancel] at this
lemma twin_visa (h:z.Visa s .canon .canon A) (n:z.Note s r A) :
  z.Cruise₂ (z.carry₂ s p A) r :=
 z.twin_note hp hs n (h.sends n)
lemma twin_poem (h:z.Visa s .canon .canon A) :
  z.Cruise₂ (z.carry₂ s p A) (z.poem s A) :=
 z.twin_visa hp hs h (z.note_poem s A)
lemma carry₂_one:z.carry₂ s p 1=Hom.id _ :=
 (z.twin_note hp hs (z.note_one s) (Rod.sends_one.mpr le_rfl)).eq
  (z.model_hull₂ hp hs).idPlot rfl
lemma carry₂_add (h:z.Visa s .canon .canon A) (k:z.Visa s .canon .canon B) :
  z.carry₂ s p (A+B)=z.carry₂ s p A+z.carry₂ s p B :=
 (z.twin_visa hp hs (h.add k) ((z.note_poem s A).add (z.note_poem s B))).eq
  ((z.twin_poem hp hs h).add (z.twin_poem hp hs k)) rfl
lemma carry₂_mul (h:z.Visa s .canon .canon A) (k:z.Visa s .canon .canon B) :
  z.carry₂ s p (A*B)=(z.carry₂ s p A).comp (z.carry₂ s p B) :=
 (z.twin_visa hp hs (h.mul k) ((z.note_poem s A).mul (z.note_poem s B))).eq
  ((z.twin_poem hp hs h).comp (z.twin_poem hp hs k)) rfl
lemma clipHull_carry₂ (l:t <= s) (h:z.Visa s .canon .canon A) :
  (z.clipHull₂ s t p).comp (z.carry₂ s p A) =
   (z.carry₂ t p A).comp (z.clipHull₂ s t p) :=
 ((z.plot_clipHull₂ hp hs l).comp (z.twin_poem hp hs h)).eq
  ((z.twin_visa hp (hs.mono l) (h.mono l) ((z.note_poem s A).mono l)).comp
   (z.plot_clipHull₂ hp hs l)) (by simp)
lemma carry₂_mask (U) (f:IPred (z.k.fin p)) :
  (z.carry₂ s p (z.mask f)).image U<=U:=by
 have h:=z.twin_note hp hs (z.note_mask f s) (z.prune_sends ..)
 exact h.paints.prunes h.source U
lemma carry₂_ver {M} (ok:z.OK M) :
  z.carry₂ s p (z.vertical p M)=z.upright₂ s p M :=
 (z.twin_note hp hs (z.note_nib ..) (z.nib_berth ok ..)).eq
  (z.cruise_upright₂ hp hs ok) rfl
lemma carry_drain {q a b} (hq:z.Seat q) (ha:z.Valid a) (hb:z.Valid b)
  (h:z.Visa s .canon .canon A) (k:z.Visa s a b A) :
  Mounts (z.carry₂ s p A) (z.carry s p a b A) (z.drain s p q a) (z.drain s p q b) :=
 z.drain_mount hp hs hq ha hb hs (z.twin_poem hp hs h) (z.cruise_poem hp hs ha hb k)
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
lemma mul_paint {o} (r s:z.Pen p) (v:z.Dye p o) :
 (r*s).paint v=r.paint (s.paint v):=Rod.comp_paint ..
lemma one_paint {o} (v:z.Dye p o) :
 (1:z.Pen p).paint v=v:=Rod.id_paint ..
variable {s t:Slot} {a b:Mode}
variable (hp:z.Has p) (hs:z.Live s)
variable {q:(fixed ℕ)} (hq:z.Seat q)
variable (ha:z.Valid a) (hb:z.Valid b)
variable {o:Obs z.G}
include hp hs hq
lemma draft_into (hb:z.Valid b) :
  (z.winch (p:=p) q)⁻¹.pen.Sends (z.draft s) (z.stern s b):=by
 rw [← Rod.pull_iff,Wind.pull,inv_inv,winch_stern,draft_eq]
 exact z.stroke_inward hp hs (Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le) (z.light_rewind hq (Scale.Mod.mono hb z.gaps_buoy.1.le)) (by norm_num)
include ha hb
lemma drain_carries {f:(HX.Hom ((z.hull s p a).obj) ((z.hull s p b).obj))} {r}
  (g:z.Cruise f r)
  {i j:z.Bit o} (h:Tint (z.draft s) (r.paint (z.dyeHot p i)) (z.dyeHot p j))
  (hi:(((z.basket s p q a).obj.num).contains i))
  (hj:(((z.basket s p q b).obj.num).contains j)) :
  f (z.drain s p q a ((z.basket s p q a).obj.view i hi)) =
   z.drain s p q b ((z.basket s p q b).obj.view j hj):=by
 have x:=g.comp (z.plot_drain hp hs hq ha)
 have y:=z.plot_drain hp hs hq hb
 obtain ⟨k,hk,e⟩:=(z.hull s p b).rep (z.drain s p q b
  ((z.basket s p q b).obj.view j hj))
 rw [e, <- Hom.comp_apply]
 refine (x.paints.iff x.target hi hk).mpr ?_
 rw [← Wind.comm,mul_paint]
 exact ((z.draft_into hp hs hq hb).tint h).trans (y.paints e)
variable {x y:(fixed ℝ)} {A:z.branch}
variable (hx:z.Width x) (hy:z.Width y)
variable (cheap:z.CheapB A)
variable (visa:z.Visa s a b (z.atPrime p A))
include hx hy cheap visa
lemma spill_elem {v w:z.Bit o} (pair:((z.red₂ p (z.MM s x y A)).contains (v.pair w))) {hv hw}
  {i:(z.basket s p q a).obj.El o} {j:(z.basket s p q b).obj.El o}
  (e:z.launch₂ s p x ((z.stage₂ p x).view v hv)=(z.basket s p q a).inc i)
  (f:z.launch₂ s p y ((z.stage₂ p y).view w hw)=(z.basket s p q b).inc j) :
  z.carry s p a b (z.atPrime p A) (z.drain s p q a i)=z.drain s p q b j:=by
 induction i using El.ind
 induction j using El.ind
 rw [Sub.inc_view] at e f
 have l:=z.plot_launch₂ hp hs hx.strip
 have m:=z.plot_launch₂ hp hs hy.strip
 have s₁:=l.paints e;have s₂:=m.paints f
 rw [one_paint] at s₁ s₂
 have n:=z.note_poem s (z.atPrime p A)
 have paid:=z.prepaid hp hs ha hb (visa.sends n)
 have h:Tint (z.draft s) ((z.poem s (z.atPrime p A)).paint (z.dyeHot p v)) (z.dyeHot p w) :=
  z.duplex hp hs hx hy cheap pair n paid
 exact z.drain_carries hp hs hq ha hb (z.cruise_visa hp hs ha hb visa n)
  ((paid.base.tint s₁.symm).trans (h.trans (s₂.mono (z.base_draft s)))) _ _
lemma spill_graph :
  ((z.drain s p q a).prod (z.drain s p q b)).image
   (((z.basket s p q a).inc.prod (z.basket s p q b).inc).preimage
    (((z.launch₂ s p x).prod (z.launch₂ s p y)).image
     (((HX.Obj.prod ((z.stage₂ p x).obj) ((z.stage₂ p y).obj))).hull (z.red₂ p (z.MM s x y A))))) ≤
   (z.carry s p a b (z.atPrime p A)).graph:=by
 rw [Sub.le_iff]
 intro point m
 rw [Hom.mem_image,El.exists_pair] at m
 obtain ⟨i,j,h,rfl⟩:=m
 rw [Hom.prod_apply,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
 rw [Hom.mem_preimage,Hom.prod_apply,El.fst_pair,El.snd_pair,Hom.mem_image] at h
 obtain ⟨_,m,e⟩:=h
 rw [mem_hull,Pin.exists_pair] at m
 obtain ⟨v,w,pair,num,rfl⟩:=m
 have both:(((z.stage₂ p x).obj.num).contains v)/\(((z.stage₂ p y).obj.num).contains w):=by
  simpa [HX.Obj.prod] using num
 rw [Hom.prod_apply,El.pair_inj,← El.pair_view _ _ both.1 both.2,El.fst_pair,El.snd_pair] at e
 exact z.spill_elem hp hs hq ha hb hx hy cheap visa pair e.1 e.2
omit hq ha hb visa
lemma spill_graph₂ (cert:z.Visa s .canon .canon (z.atPrime p A)) :
  ((z.launch₂ s p x).prod (z.launch₂ s p y)).image
   (((HX.Obj.prod ((z.stage₂ p x).obj) ((z.stage₂ p y).obj))).hull (z.red₂ p (z.MM s x y A))) ≤
    (z.carry₂ s p (z.atPrime p A)).graph:=by
 intro o _ m
 obtain ⟨_,m',rfl⟩:=Hom.mem_image.mp m
 rw [mem_hull,Pin.exists_pair] at m'
 obtain ⟨v,w,pair,num,rfl⟩:=m'
 have both:(((z.stage₂ p x).obj.num).contains v)/\(((z.stage₂ p y).obj.num).contains w):=by
  simpa [HX.Obj.prod] using num
 rw [Hom.prod_apply,← El.pair_view _ _ both.1 both.2,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
 have l:=(z.twin_poem hp hs cert).comp (z.plot_launch₂ hp hs hx.strip)
 rw [mul_one] at l
 obtain ⟨k,hk,e⟩:=(z.hull₂ s p).rep (z.launch₂ s p y ((z.stage₂ p y).view w both.2))
 have b:=(z.plot_launch₂ hp hs hy.strip).paints e
 rw [one_paint] at b
 rw [e, <- Hom.comp_apply]
 have n:=z.note_poem s (z.atPrime p A)
 refine (l.paints.iff l.target both.1 hk).mpr (Tint.trans ?_ b)
 have d:z.stroke (p:=p) 0=1:=by
  apply mul_left_cancel (a:=z.stroke 1)
  rw [← stroke_add,add_zero,mul_one]
 have a:=z.duplex hp hs hx hy cheap pair n (e:=0)
 rw [d,Wind.pen_one,one_mul,Rod.one_pull] at a
 exact a (cert.sends n)
end Boat
end Square
namespace Square
open NSA Growth
namespace Boat
open HX Flow
variable [PrismAPI] (z:Boat) [Fair z]
lemma digits:DigitPage z.press where
 cut_vy p x y l:=z.snip_iy p x y (z.mild l)
 cut_comp p x y w l _:=z.snip_comp p x.strip y.strip w.strip (z.mild l)
 arc_on p x a:=(z.lunar_rainbow (z.step_digits p x.strip) a).on
 arc_step p x a:=(z.lunar_rainbow (z.step_digits p x.strip) a).slice
 arc_shift {p x a} _ _ _:=z.lunar_shift p x a
 arc_free_mass p x:=z.lunar_free p x.strip
 cut_arc {_ _ _ a} p x y l _:=z.snip_lunar p x.strip y.strip (z.mild l) a
 arc_vy {_ _ _ a} p g _:=z.lunar_iy p g a
 arc_shift_vy {_ _ _ _ a} p x y g _:=z.lunar_shift_iy p x y (z.mildEq g) a
 cut_shift_zero p x y g b l:=z.snip_shift_zero p x y (z.mild g) b (z.mild l)
 ey_arc_surj s p x l:=z.launch_arc p s x (.of_le l.le)
 ey_prefix_eq s p x b _ g h l :=
  z.level_eq s x.strip ⟨p,b.strip,z.mildEq g.symm⟩ h (z.mild l)
 prefix_le_ey s p x b _ h l :=
  z.level_slot s x.strip p b.strip h (z.mild l)
lemma flights:FlightPage z.press where
 flies_zero s p m n:=flies_iff.mpr (z.visa_zero s p m n)
 flies_add h k:=flies_iff.mpr ((flies_iff.mp h).add (flies_iff.mp k))
 flies_neg h:=flies_iff.mpr (flies_iff.mp h).neg
 flies_mul h k:=flies_iff.mpr ((flies_iff.mp h).mul (flies_iff.mp k))
 flies_res _ l h:=flies_iff.mpr ((flies_iff.mp h).mono l)
 flies_ok h:=(flies_iff.mp h).1
 flies_sep h e i l s:=flies_iff.mpr (z.visa_ok h (Or.inl i) e l s)
 flies_coherent h i e l s:=flies_iff.mpr (z.visa_ok h (Or.inr i) e l s)
 flies_twist s p m e:=flies_iff.mpr (z.visa_twist s p m e)
 sub_shape e l s p:=flies_iff.mpr (z.visa_shape e l s p)
 sub_sep s p:=flies_iff.mpr (z.visa_sep s p)
 sub_ratio s p:=flies_iff.mpr (z.visa_ratio s p)
lemma heat:HotPage z.press where
 free_Y_mass {_ _ m} s p _:=z.free_hull p s m
 resY_self s p:=z.clipHull_self p s
 resY_comp s l p a:=z.clipHull_comp p s a l
 resY_surj_canon s l p:=z.clipHull_surj p s z.valid_canon l
 resY_surj_thick s l p a _:=z.clipHull_surj p s a l
 resY_ey s l p x:=z.clip_launch p s x.strip l
 radY_on s p:=z.radar_on p s
 resY_radY s l p a:=z.clipHull_radar p s a l
 radY_rank_mass s p a:=z.radar_rank p s a
 ey_surj s p x l:=z.launch_full p s x (z.mild l)
 ey_vy s p:=z.launch_iy p s
 fly_one s p:=z.carry_one p s
 fly_add s p a b h k :=
  z.carry_add p s a b (flies_iff.mp h) (flies_iff.mp k)
 fly_mul s p a b c h k :=
  z.carry_mul p s a b c (flies_iff.mp h) (flies_iff.mp k)
 resY_fly s l p a b h:=z.clipHull_carry p s a b l (flies_iff.mp h)
 radY_fly s p a b h:=z.radar_carry p s a b (flies_iff.mp h)
 fly_mask_le s p a U f:=z.carry_mask p s a f U
 Y_off s p a:=congrArg Stage.obj (z.hull_off s p a)
 powY_range_le s p a h l:=z.power_range_le p s a h (z.mild l)
 le_powY_range s p a h l:=z.le_power_range p s a h (z.mild l)
 cost_canon s p:=by
  change z.unit*z.wharf _ _ _=_
  rw [z.wharf_canon p s,mul_zero]
 cost_twist_mass s p a h:=by
  change z.unit*z.wharf _ _ _=_
  rw [z.wharf_twist p s a h,mul_sub]
 dim_changeY_mass {i q m n} s p a b h:=by
  apply ((div_eq_iff z.unit_pos.ne').mp (z.carry_dim p s a b (flies_iff.mp h))).trans
  change _=z.B*(z.unit*z.G.res i.mu) - (z.unit*z.wharf i q n - z.unit*z.wharf i q m)
  ring
open Hinge
lemma lenses:LensPage z.press where
 lo_surj:=full_Lo (z:=z)
 hi_surj:=full_Hi (z:=z)
 dim_Lens_mass:=glass_dim (z:=z)
 lo_ey:=sights_launch (z:=z)
 ey_joint h x g:=sights_fill (z:=z) h x (.of_le g.le)
 le_lo_ker h:=ker_Lo_above (z:=z) h
 lo_ker_le h:=ker_Lo_below (z:=z) h
 le_hi_ker h g:=ker_Hi_above (z:=z) h (z.mild g)
 hi_ker_le h g:=ker_Hi_below (z:=z) h (z.mild g)
 lo_ker_layer h:=ker_Lo_layer (z:=z) h
 focus_comm h:=shrink_sights (z:=z) h
 beam_comm h:=shine_comm (z:=z) h
lemma gauges:Gauges z.press where
 correct f l k hs hp u :=
  ⟨z.trueGlass _ _ f l k,z.true_canon f l k hp hs,z.true_torque l k hp hs u⟩
 sep_surj hs hp l:=z.clipHull_surj hp hs z.valid_sep l
end Boat
namespace Boat
open HX Flow
variable [PrismAPI] (z:Boat) [Fair z]
open HX.Obj
omit [PrismAPI] in
lemma kernel_zone {G:Scale} {kx:Sig G} {C:HX G kx} {X Y:C.Obj} {f:(HX.Hom X Y)}
  (h:f.Surjective) (d:X.den = ⊥) :
  f.ker.zone.dim=X.dim - Y.dim:=by
 have a:=f.dim_ker_add_range
 rw [h.range,Sub.dim_top,Sub.dim,d,Zone.dim_bot,sub_zero] at a
 exact eq_sub_of_add_eq a
set_option maxHeartbeats 490000 in
lemma kern {s p x} (hs:z.Live s) (hp:z.Has p) (hx:z.Wide x) :
   (z.launch₂ s p x).ker.zone=z.red₂ p (z.ev s x).ker.zone:=by
 apply Eq.symm
 apply Zone.eq_of_le_of_dim_ge
 · exact z.launch₂_kernel hp hs hx.width
 · have r:=(z.free_red₂ hp (z.ev s x).ker.zone).dim
   rw [Zone.dim_obj] at r
   erw [r,kernel_zone (z.ev_surj_large hs hx.width (AlmostLE.of_le (hs.lt.le.trans hx.2))) rfl,
    kernel_zone (z.launch₂_full hp hs hx) rfl,(z.free_hull₂ hp hs).dim,
    z.dim_V_mass hx.width,z.dim_X_mass hs]
   change (z.V₂ x p).dim - _<=_
   erw [(z.free_V₂_mass hp hx.width).dim]
   exact (mul_sub _ _ _).symm.le
open Classical
lemma trays:TrayPage z.press where
 free_Y₂_mass s p:=z.free_hull₂ p s
 ey₂_wide s p x:=⟨z.launch₂_full p s x,kern z s p x⟩
 roll_le_tray s p q:=z.roll_basket p s q
 pour_surj s p q:=z.drain_surj p s q
 pour_ker s p q:=z.drain_ker p s q
 tray_unwind s p q:=z.basket_unwind p s q
 tray_dim_mass {i v k m} s p q a:=by
  apply ((div_eq_iff z.unit_pos.ne').mp (z.basket_dim p s q a)).trans
  change _=3*z.B/2*(z.unit*z.G.res i.mu)+z.unit*z.wharf i v m -
   if v=z.q then z.unit*z.G.res (z.fare z.q k*i.nu) else 0
  split <;> ring
 pour_sub s p q a b h:=z.drain_change p s q a b (flies_iff.mp h)
 ey₂_vy₂ s p:=z.launch_iy₂ p s
 res₂_ey₂ s l p x:=z.clip_launch₂ p s x.strip l
 pour_res s l p q a:=z.drain_res p s q a l
 pour_ver s p q a b ok h:=z.drain_ver p s q a b ok (flies_iff.mp h)
 pour_ey s p q x:=z.drain_launch p s q x.strip
 pour_more s p q r a:=z.drain_more p s q a r
end Boat
namespace Boat
open HX Flow
variable [PrismAPI] (z:Boat) [Fair z]
lemma masks:MaskPage z.press where
 emit_MM s p q x y a b c h :=
  z.spill_graph p s q a b x y c (flies_iff.mp h)
abbrev air:Air z.press where
 fly₂:=z.carry₂
 legal_fly₂:=z.legal_carry₂
lemma wind:AirPage z.air where
 aux_spec s p e n t m l g:=by
  rw [Hom.image_le]
  exact z.aux s p e n t m l g
 fly₂_one s p:=z.carry₂_one p s
 fly₂_add s p h k:=z.carry₂_add p s (flies_iff.mp h) (flies_iff.mp k)
 fly₂_mul s p h k:=z.carry₂_mul p s (flies_iff.mp h) (flies_iff.mp k)
 fly₂_res s p l h:=z.clipHull_carry₂ p s l (flies_iff.mp h)
 fly₂_mask s p:=z.carry₂_mask p s
 pour_fly s p q a b h k:=z.carry_drain p s q a b (flies_iff.mp h) (flies_iff.mp k)
 fly₂_ver s p:=z.carry₂_ver p s
 emit₂_MM s p x y c h:=z.spill_graph₂ p s x.width y.width c (flies_iff.mp h)
lemma edges:EdgePage z.press where
 fly_edge_cleared s l p a b h k:=by
  have q:z.Seat 0:=by
   rw [Params.Seat,show ((0:(fixed ℕ)):(fixed ℤ))=0 by (refine (askMass start _).use ?_;intro _);rfl,Params.load_zero]
   exact Scale.mod_zero _
  apply (z.wind.pour_fly s p q a b k h).drip_le
  rw [Hom.image_le]
  intro _ x u
  rw [Hom.mem_preimage,Hom.mem_ker,← Hom.comp_apply,z.wind.fly₂_res s p l k,
   Hom.comp_apply,Hom.mem_ker.mp u,Hom.apply_zero]
lemma fitted:Pages z.press where
 toSectionPage:=z.hoist_sections _
 toColdPage:=z.hoist_cold _
 toFlightPage:=z.flights
 toHotPage:=z.heat
 toTrayPage:=z.trays
 toEdgePage:=z.edges
 toMaskPage:=z.masks
 toDigitPage:=z.digits
 toLensPage:=z.lenses
end Boat
open NumberField WPrism
def Regatta [PrismAPI]:Prop :=
 ∀ z:Boat,Fair z →
  ∃ h:Printing z.toSheets,Pages (z.hoist h)/\Gauges (z.hoist h) ∧
   ∃ a:Air (z.hoist h),AirPage a
lemma regatta [PrismAPI]:Regatta:=by
 intro z fair
 exact ⟨z.stencil,z.fitted,z.gauges,z.air,z.wind⟩
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
def toll (x:V.Sector):=max (v.slack x) 0
lemma legal_toll:Legal v.toll :=
 legal_fun λP _ hx=>((Scale.legal_max P).app (v.legal_slack.map hx)).app (legal_auto 0 P)
lemma valResAle {x y:H.R} (m:G<=H) :
  AlmostLE (H.res G.v) x y↔AlmostLE G.v x.val y.val:=by
 have hm:H.Mod G.v:=m
 have h₁:Grow G.v (H.res G.v).val 1 :=
  ((Scale.res_approx hm).shrink hm).grow (Grow.selfBound _)
 have h₂:Grow (H.res G.v).val G.v 1 :=
  ((Scale.res_approx hm).shrink (H.res G.v).mod).symm.grow (Grow.selfBound _)
 change AlmostLE (H.res G.v).val x.val y.val↔_
 exact ⟨λh=>h.shrink h₂,λh=>h.shrink h₁⟩
lemma valResTiny {x:H.R} (m:G<=H) (h:0<=x) :
  AlmostLE (H.res G.v) x 0↔G.Tiny x.val:=by
 rw [valResAle m]
 have l:0<=x.val:=h
 simp only [AlmostLE,Scale.R.val_zero,sub_zero,max_eq_left l,Scale.Tiny]
lemma tollSlack (x:V.Sector):AlmostLE (H.res G.v) (v.toll x) (v.slack x):=by
 rcases le_total 0 (v.slack x) with h|h
 · exact AlmostLE.of_le (max_le le_rfl h)
 have n:=v.sl_nn x
 rw [min_eq_left h] at n
 rw [toll,max_eq_right h,valResAle v.fine]
 exact (show AlmostEq G.v (v.slack x).val 0 from by
  simpa only [AlmostEq,sub_zero,Scale.Tiny] using n).symm.le
lemma toll_nonneg (x):0<=v.toll x:=le_max_right ..
lemma toll_comp (x y) :
  (AlmostLE (H.res G.v) (v.toll (x⊓y)+v.toll (x⊔y)) (v.toll x+v.toll y)):=by
 exact ((v.tollSlack _).add (v.tollSlack _)).trans
  (.of_le ((v.sl_inf_sup x y).trans (add_le_add (le_max_left ..) (le_max_left ..))))
variable {x y:V.Sector}
lemma tight_iff :
   v.Tight x↔v.south<=x/\x<=v.north/\((AlmostLE (H.res G.v) (v.toll x) 0)):=by
 unfold Band.Tight
 apply and_congr_right;intro;apply and_congr_right;intro
 rw [valResTiny v.fine (v.toll_nonneg _)]
 rcases le_total 0 (v.slack x) with h|h
 · rw [toll,max_eq_left h]
 · have n:=v.sl_nn x
   rw [min_eq_left h] at n
   rw [toll,max_eq_right h]
   exact iff_of_true n (Much.zero_one _)
lemma tight_south:v.Tight v.south:=⟨le_rfl,v.ord,v.sl_south⟩
lemma tight_north:v.Tight v.north:=⟨v.ord,le_rfl,v.sl_north⟩
lemma toll_tight (h:v.Tight x):(AlmostLE (H.res G.v) (v.toll x) 0) :=
 (v.tight_iff.mp h).2.2
lemma tight_inf (h:v.Tight x) (k:v.Tight y):v.Tight (x⊓y) :=
 v.tight_iff.mpr ⟨le_inf h.1 k.1,inf_le_left.trans h.2.1,by
  have p:=(v.toll_comp x y).trans ((v.toll_tight h).add (v.toll_tight k))
  exact p.balance (by linarith only [v.toll_nonneg (x⊔y)])⟩
lemma tight_sup (h:v.Tight x) (k:v.Tight y):v.Tight (x⊔y) :=
 v.tight_iff.mpr ⟨h.1.trans le_sup_left,sup_le h.2.1 k.2.1,by
  have p:=(v.toll_comp x y).trans ((v.toll_tight h).add (v.toll_tight k))
  exact p.balance (by linarith only [v.toll_nonneg (x⊓y)])⟩
lemma pass_mono (h:v.Tight x) (k:v.Tight y) (l:x<=y) :
  v.pass x<=v.pass y :=
 inf_eq_left.mp (by rw [←v.pass_inf h k,inf_eq_left.mpr l])
lemma lift_one (a:O.Sub):∃ x,v.Tight x/\v.pass x=a:=by
 obtain ⟨x,_,t,e⟩:=v.onto (y:=λ _:fixed Unit=>a) (by exact byPlot _)
 let i:fixed Unit:=std ()
 exact ⟨_,t i,e i⟩
@[simp] theorem pass_south:v.pass v.south = ⊥ := by
 obtain ⟨x,t,e⟩:=v.lift_one ⊥
 exact bot_unique ((v.pass_mono v.tight_south t t.1).trans_eq e)
@[simp] theorem pass_north:v.pass v.north = ⊤ := by
 obtain ⟨x,t,e⟩:=v.lift_one ⊤
 exact top_unique (e.symm.trans_le (v.pass_mono t v.tight_north t.2.1))
def send (x) (_:v.Tight x):=v.pass x
lemma legal_send:Legal v.send:=by
 suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I->Sector V),Plot x -> ∀ (x_1:∀ (i:NSA.Obj.El ↑I),Band.Tight v.toBand (x i)),Plot x_1->Plot λi=>send v (x i) (x_1 i) from λI=>plot_fun λJ r x a=>plot_fun
  λJ_1 r x_1 a=>h J_1 (λj=>x (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
 refine λI x hx k hk=>(?_:Plot λi=>send v (x i) (k i))
 have hi:HFinite I:=Testable.finite
 have:Testable (HFin (hcard I)):=by
  rw [testable_iff_card,hcard_hFin]
  exact testable_card _
 obtain ⟨f,g,h⟩:∃ (f:(Arr (HFin (hcard I)) I)) (g:(Arr I (HFin (hcard I)))),
   ∀ i,f (g i)=i:=by
  obtain ⟨j,a,hA⟩:=exists_rep_hy (I:NSA.Obj)
  obtain ⟨r,_,hr⟩:=reindex_of_eventually ((rep_finite hA).mp hi.out)
  letI:∀ i,Finite (a (r i)):=hr
  letI:∀ i,Fintype (a (r i)):=λi=>Fintype.ofFinite _
  let e:∀ i,a (r i) ≃ Fin (Nat.card (a (r i))) :=
   λi=>Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  have u:=hA.reidx r
  have z:=rep_hfin (rep_hcard u)
  obtain ⟨f,hf⟩:=(rep_arr z u).exists_represented (λi=>(e i).symm)
  obtain ⟨g,hg⟩:=(rep_arr u z).exists_represented (λi=>e i)
  refine ⟨f,g,λx => ?_⟩
  obtain ⟨t,y,hy⟩:=u.exists_rep x
  apply ((rep_ieval (z.reidx t) (u.reidx t) (hf.reidx t)
   (rep_ieval (u.reidx t) (z.reidx t) (hg.reidx t) hy)).eq_iff hy).mpr
  exact Filter.Eventually.of_forall λi=>(e (t i)).left_inv (y i)
 have lx:=hx.asLegal
 let y j:=v.pass (x (f j))
 have ly:Legal y:=v.pass_legal (x:=λj=>x (f j)) (by exact λI_1=>plot_fun λJ r x_1 a=>Plot.app (lx J) (Plot.app (legal_ieval_const f J) ‹Plot x_1›)) (λ _=>k _)
 apply plot_iff_legal.mpr
 simpa only [send,y,h] using (show Legal (λi=>y (g i)) from
  legal_fun λ _ _ hi=>ly.map ((legal_ieval_const g).map hi))
open IPred
variable {I:NSA.Obj.{0}} [G.Small I] [H.Small I]
variable {z:I->V.Sector}
open Classical
def partials (z:I->V.Sector) (p:IPred I) :=
 v.south⊔Sector.join (λi=>if i∈p then z i else ⊥)
lemma legal_partials:Legal (@partials G H D κ C κ₂ E V O v):=by
 refine legal_fun λ _ _ hI=>plot_fun λ _ u _ hs =>
  plot_fun λ _ r _ hz=>plot_fun λW j _ hp => ?_
 refine (((Sector.legal_sup W).app (legal_auto V W)).app (legal_auto v.south W)).app ?_
 refine ((((Sector.legal_join W).app (legal_auto V W)).app
  (((hI.reindex u).reindex r).reindex j)).app ((hs.reindex r).reindex j)).app ?_
 refine plot_fun λL y _ hi=>plot_ite ?_ (((hz.reindex j).reindex y).app hi) (legal_auto _ L)
 exact (legal_truth L).app (((((legal_ieval L).app ((((hI.reindex u).reindex r).reindex j).reindex y)).app
  (legal_auto (fixed Prop) L)).app (hp.reindex y)).app hi)
variable (lz:Legal z)
include lz
private lemma partials_le {p:IPred I} :
  v.partials z p<=x↔v.south<=x /\ ∀ i∈p,z i<=x:=by
 have ly:Legal (λi=>if i∈p then z i else (⊥ : V.Sector)) :=
  legal_fun λQ _ hi=>plot_ite (legal_truth.map ((legal_ieval_const p).map hi)) (lz.map hi)
   (legal_auto _ Q)
 rw [partials,sup_le_iff,Sector.join_le_iff ly]
 apply and_congr_right
 intro
 exact forall_congr' (λi=>by by_cases h:i∈p <;> simp [h])
private lemma partials_plus (i) (p:IPred I) :
  v.partials z (plus i p)=v.partials z p⊔z i:=by
 apply eq_of_forall_ge_iff
 simp [v.partials_le lz,or_imp,forall_and]
 tauto
private lemma partials_empty :
  v.partials z emptyP=v.south:=by
 apply eq_of_forall_ge_iff;simp [v.partials_le lz]
variable (tz:∀ i,v.Tight (z i))
include tz
private lemma partials_full [Nonempty I]:v.partials z fullP=Sector.join z:=by
 apply eq_of_forall_ge_iff;intro w
 simp [v.partials_le lz,Sector.join_le_iff lz]
 exact λh=>(tz _).1.trans (h (Classical.arbitrary _))
variable [Nonempty I]
lemma tight_join:v.Tight (Sector.join z):=by
 have k (x:V.Sector) (i):(AlmostLE G.v ((v.toll (x⊔z i)).val) ((v.toll x).val)):=by
  have h:=(v.toll_comp x (z i)).trans
    ((AlmostLE.refl (v.toll x)).add (v.toll_tight (tz i)))
  exact (valResAle v.fine (x:=v.toll (x⊔z i)) (y:=v.toll x)).mp
    (h.balance (by linarith only [v.toll_nonneg (x⊓z i)]))
 have e:=ipred_telescope_thru v.fine (λp=>v.toll (v.partials z p))
  (λp i _=>by rw [v.partials_plus lz];exact k _ _) (legal_fun λW _ hp =>
    v.legal_toll.map (((((v.legal_partials W).app (legal_auto I W)).app (plot_proof _)).app
     (lz W)).app hp))
 rw [v.partials_empty lz,v.partials_full lz tz] at e
 let i:=Classical.arbitrary I
 exact v.tight_iff.mpr ⟨(tz i).1.trans (Sector.le_join _ _),
  Sector.join_le (λj=>(tz j).2.1) lz,
  ((valResAle v.fine).mpr e).trans (v.toll_tight v.tight_south)⟩
lemma pass_join_le {w:O.Sub} (h:∀ i,v.pass (z i)<=w) :
  v.pass (Sector.join z)<=w:=by
 have t (p):v.Tight (v.partials z p):=by
  classical
  let y i:=if i∈p then z i else v.south
  have ly:Legal y:=by unfold y;exact λI_1=>plot_fun λJ r x a=>plot_ite (Plot.app (legal_truth J) (Plot.app (legal_ieval_const p J) ‹Plot x›)) (Plot.app (lz J) ‹Plot x›) (legal_auto v.south J)
  have ty i:v.Tight (y i):=by unfold y;split;exact tz i;exact v.tight_south
  have:v.partials z p=v.south⊔Sector.join y:=by
   apply eq_of_forall_ge_iff;intro x
   rw [v.partials_le lz,sup_le_iff,Sector.join_le_iff]
   exact and_congr_right λl=>forall_congr' λi=>by
    by_cases a:i∈p <;> simp [y,a,l]
  rw [this]
  exact v.tight_sup v.tight_south (v.tight_join ly ty)
 have leg:Legal (λp=>(v.pass (v.partials z p)).leak w):=by
  change Legal (λp=>(v.send _ (t p)).leak w)
  refine legal_fun λQ p hp=>(((Sub.legal_leak Q).app (legal_auto O Q)).app ?_).app (legal_auto w Q)
  exact ((v.legal_send Q).app (((((v.legal_partials Q).app (legal_auto I Q)).app
   (plot_proof _)).app (lz Q)).app hp)).app (plot_proof (λi=>t (p i)))
 have e:=ipred_telescope (λp=>(v.pass (v.partials z p)).leak w)
  (λp i _=>by
   rw [v.partials_plus lz,v.pass_sup (t p) (tz i),Sub.sup_leak,
    Sub.leak_eq_zero.mpr (h i),sup_eq_right.mpr (h i),add_zero]) leg
 rw [v.partials_full lz tz,v.partials_empty lz,v.pass_south,Sub.bot_leak] at e
 exact Sub.leak_eq_zero.mp (le_antisymm e (Sub.leak_nonneg ..))
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
lemma width_mod {a b:V.Sector} (ha:v.south<=a) (hb:b<=v.north) :
  D.Mod ((b.lo.leak a.hi)/v.unit).val:=by
 have le:=(Sub.leak_mono_left hb.1 a.hi).trans (Sub.leak_anti_right _ ha.2)
 have l:=div_le_div_of_nonneg_right le v.unit_pos.le
 have p:=div_nonneg (Sub.leak_nonneg b.lo a.hi) v.unit_pos.le
 (exact Grow.boundedBy v.bound p l)
variable {W:C.Obj} (P:Recipient E)
lemma focus (s:O.Sector) (e:(HX.Obj.Iso s.obj W))
   (hp:∀ w:v.Window,P w.obj w.Live) :
   ∃ v':Vertical D V W, ∀ w:v'.Window,P w.obj w.Live:=by
 obtain ⟨l,tl,el⟩:=v.lift_one s.lo
 obtain ⟨u,tu,eu,ord⟩:∃ u,v.Tight u/\v.pass u=s.hi/\l<=u:=by
   obtain ⟨u,tu,eu⟩:=v.lift_one s.hi
   exact ⟨_,v.tight_sup tl tu,by rw [v.pass_sup tl tu,el,eu,sup_eq_right.mpr s.le],le_sup_left⟩
 let b:Band G V:={ v.toBand with
   south:=l,north:=u,ord:=ord,sl_south:=tl.2.2,sl_north:=tu.2.2 }
 have out {x} (h:b.Tight x):v.Tight x :=
   ⟨tl.1.trans h.1,h.2.1.trans tu.2.1,h.2.2⟩
 have up {x} (h:b.Tight x):s.up (s.down (v.pass x))=v.pass x :=
   s.up_down_of_between (el.symm.trans_le (v.pass_mono tl (out h) h.1))
     ((v.pass_mono (out h) tu h.2.1).trans_eq eu)
 let pass x:=e.image (s.down (v.pass x))
 have de {x y} (h:b.Tight x) (k:b.Tight y) :
     (pass y).dim - (pass x).dim=(v.pass y).dim - (v.pass x).dim:=by
   conv_rhs=>rw [←up h, <-up k]
   simp [pass,s.dim_up]
 let v':Vertical D V W:={
   toBand:=b
   coarse:=v.coarse
   fine:=v.fine
   pass:=pass
   unit:=v.unit
   unit_pos:=v.unit_pos
   bound:=v.width_mod tl.1 tu.2.1
   width:=by
     intro x y h k g
     rw [de h k]
     exact v.width (out h) (out k) g
   pass_legal:=by
     intro I inst x lx h
     change Legal (λi=>e.image (s.down (v.send _ (out (h i)))))
     exact legal_fun λQ a ha =>
      ((((Hom.legal_image Q).app (legal_auto s.obj Q)).app (legal_auto W Q)).app (legal_auto _ Q)).app
       ((((Sector.legal_down Q).app (legal_auto O Q)).app (legal_auto s Q)).app
        (((v.legal_send Q).app (lx.map ha)).app (plot_proof (λi=>out (h (a i))))))
   pass_inf:=by
     intro x y h k
     unfold pass
     rw [v.pass_inf (out h) (out k),← e.image_inf]
     congr 1
     conv_lhs=>rw [← up h,← up k,← s.up_inf,s.down_up]
   pass_sup:=by
     intro x y h k
     unfold pass
     rw [v.pass_sup (out h) (out k),← Hom.image_sup]
     congr 1
     conv_lhs=>rw [← up h,← up k,← s.up_sup,s.down_up]
   onto:=by
     intro I inst y ly
     obtain ⟨x,lx,t,p⟩:=v.onto (y:=λi=>s.up (e.symm.image (y i))) (legal_fun λQ _ ha =>
      (((Sector.legal_up Q).app (legal_auto O Q)).app (legal_auto s Q)).app
       (((((Hom.legal_image Q).app (legal_auto W Q)).app (legal_auto s.obj Q)).app
        (legal_auto _ Q)).app (ly.map ha)))
     refine ⟨λi=>x i⊓u⊔l,legal_fun λQ _ ha =>
      (((Sector.legal_sup Q).app (legal_auto V Q)).app
       ((((Sector.legal_inf Q).app (legal_auto V Q)).app (lx.map ha)).app (legal_auto u Q))).app
        (legal_auto l Q),λi =>
      ⟨le_sup_right,sup_le inf_le_right ord,
       (v.tight_sup (v.tight_inf (t i) tu) tl).2.2⟩,λi => ?_⟩
     unfold pass
     rw [v.pass_sup (v.tight_inf (t i) tu) tl,v.pass_inf (t i) tu,
      el,eu,p,inf_eq_left.mpr (s.le_hi _),sup_eq_left.mpr (s.lo_le _),
      s.down_up,e.image_symm_image] }
 refine ⟨v',λw => ?_⟩
 let z:v.Window :=
   ⟨w.L,w.H,out w.tight_L,out w.tight_H,w.ord,by
     rw [←de w.tight_L w.tight_H]
     exact w.large⟩
 have eq:w.Live=z.Live:=by
   funext x
   apply propext
   constructor
   · rintro ⟨a,t,k⟩
     exact ⟨a,out t,k⟩
   · rintro ⟨a,t,g,h,k⟩
     exact ⟨a,⟨w.tight_L.1.trans g,h.trans w.tight_H.2.1,t.2.2⟩,g,h,k⟩
 rw [eq]
 exact hp z
end Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
lemma Equipped.focus {P:Recipient E} (h:Equipped O P)
  {W:C.Obj} (hw:Stack O W) :
  ∃ (V:E.Obj) (v:Vertical ledgerD V W),
   V.IDC iterCap /\ ∀ w:v.Window,P w.obj w.Live:=by
 obtain ⟨I,_,_,s,⟨e⟩⟩:=hw
 obtain ⟨V,v,idc,hp⟩:=h.issues I
 obtain ⟨u,k⟩:=v.focus P s e hp
 exact ⟨V,u,idc,k⟩
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
open Tally
lemma delta {I:NSA.Obj} [H.Small I] (i:I) (x:H.R)
  [DecidableEq I]:Scale.sum (λj=>if j=i then x else 0)=x:=by
 have w:=Scale.sum_spike i x
 convert w using 1
 apply congrArg Scale.sum
 funext j
 by_cases h:i=j <;> simp [h,eq_comm]
variable {N:(fixed ℤ)} (cap:FitsZ G N)
end Vertical
end XTR
end RankCircuits
end NumberTheory
end OAI
end
