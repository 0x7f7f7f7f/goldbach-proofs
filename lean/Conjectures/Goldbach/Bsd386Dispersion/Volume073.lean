import Conjectures.Goldbach.Bsd386Dispersion.Volume059
import Conjectures.Goldbach.Bsd386Dispersion.Volume072
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Analysis.Real.Sqrt
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
open MeasureTheory
variable {A B:Arith} {U:Glass A} {V:Glass B}
variable {x y z:Cut U} {a b:Cut V}
def polygon (x y:Cut U) (r:ℝ):ℝ:=
 ∫ s in Set.Ioi 0,min r ((sigma (layer x y)).real (Set.Ici s))
private lemma cake (X:A.C) {t:ℝ} (ht:0<t):
  ∫ s,(s/t)⁺ ∂sigma X = ∫ s in Set.Ioi 0,(sigma X).real (Set.Ici (t*s)):=by
 have h:Integrable (fun s => (s/t)⁺) (sigma X):=
  ((integrable_sigma X).div_const t).pos_part
 rw [h.integral_eq_integral_meas_le (Eventually.of_forall fun _ => posPart_nonneg _)]
 refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
 congr 1
 ext u
 rw [Set.mem_ofPred_eq,Set.mem_Ici,posPart_def,le_sup_iff,or_iff_left hs.not_ge,
  le_div_iff₀ ht,mul_comm]
private lemma tail_int (X:A.C) {t:ℝ} (ht:0<t):
  IntegrableOn (fun s => (sigma X).real (Set.Ici (t*s))) (Set.Ioi 0):=by
 by_contra h
 have h0:=(cake X ht).trans (integral_undef h)
 rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => posPart_nonneg _)
  (((integrable_sigma X).div_const t).pos_part)] at h0
 apply h
 refine (integrable_zero _ _ _).congr ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
 change 0=_
 symm
 rw [measureReal_eq_zero_iff]
 have i : ∀ᵐ u ∂sigma X,u<t*s:=by
  filter_upwards [h0] with u (hu:(u/t)⁺ = 0)
  rw [posPart_eq_zero,div_le_iff₀ ht,zero_mul] at hu
  exact hu.trans_lt (mul_pos ht hs)
 simp only [ae_iff,not_lt] at i
 exact i
private lemma tail_int' (X:A.C):
  Integrable (fun s => (sigma X).real (Set.Ici s)) (volume.restrict (Set.Ioi 0)):=by
 simpa only [one_mul,IntegrableOn] using tail_int X zero_lt_one
private lemma prefix_int (X:A.C) {r:ℝ} (hr:0≤r):
  Integrable (fun s => min r ((sigma X).real (Set.Ici s))) (volume.restrict (Set.Ioi 0)):=
 (tail_int' X).mono_nonneg
  (aestronglyMeasurable_const.inf (tail_int' X).1)
  (Eventually.of_forall fun _ => le_min hr measureReal_nonneg)
  (Eventually.of_forall fun _ => min_le_right ..)
lemma polygon_small (x y:Cut U):Tendsto (polygon x y) (𝓝[≥] 0) (𝓝 0):=by
 let f:=fun s => (sigma (layer x y)).real (Set.Ici s)
 have hm (s):min 0 (f s)=0:=min_eq_left measureReal_nonneg
 have : ∫ s in Set.Ioi 0,min 0 (f s)=0:=by simp [hm]
 conv => rhs; rw [← this]
 unfold polygon
 refine tendsto_integral_filter_of_dominated_convergence f
  (Eventually.mono self_mem_nhdsWithin fun r hr => (prefix_int _ hr).1)
  ?_ (tail_int' _) (Eventually.of_forall fun _ =>
   tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.min tendsto_const_nhds))
 filter_upwards [self_mem_nhdsWithin] with r hr
 filter_upwards with s
 rw [Real.norm_eq_abs,abs_of_nonneg (le_min hr measureReal_nonneg)]
 exact min_le_right ..
lemma polygon_bound (h:Band x z) (g:Band y z) (ix:x≤y)
  {t:ℝ} (ht:0<t)
  (e:sigma (layer x z)=(sigma (layer a b)).map (t * ·)):
  (cost z-cost y)/t≤polygon a b (dirDist z y):=by
 have:=g.bundle
 rw [← g.degree,deg_eq_integral, ← integral_div]
 have i:=(integrable_sigma (layer y z)).div_const t
 apply (integral_mono i i.pos_part (fun s => le_posPart _)).trans
 apply (cake _ ht).le.trans
 refine integral_mono (tail_int _ ht) (prefix_int _ (dirDist_nonneg ..)) ?_
 intro s
 apply le_min
 · rw [← g.mass_eq, ← sigma_univ]
   exact measureReal_mono (Set.subset_univ _)
 · apply (h.tail_le g ix _).trans
   rw [e,Measure.real,Measure.map_apply (by fun_prop) measurableSet_Ici]
   have:(t * ·) ⁻¹' Set.Ici (t*s)=Set.Ici s:=Set.ext fun _ => mul_le_mul_iff_right₀ ht
   rw [this]
   exact le_rfl
namespace Link.Integral
variable {V:Glass A} {L:Link U V B}
lemma bound (h:L.Integral)
  {x R:Cut U} (hx:Ratl x) (hR:Free R) (kill:L.Sends R ⊥)
  {y b:Cut V} (hy:Ratl y) (send:L.Sends x y)
  {t:ℝ} (ht:0<t)
  (law:sigma (layer ⊥ y)=(sigma (layer ⊥ b)).map (t * ·)):
  (cost (R⊓x)-cost x+cost y)/t≤polygon ⊥ b (L.defc x y):=by
 obtain ⟨P,d,hd⟩:=h.onto
 have ker:pre d ⊥=L.ker:=by rw [← P.full,hd]; rfl
 obtain ⟨z,ez⟩:=pre_full d (x:=L.lift x) (by rw [ker]; exact le_sup_right)
 have fk:Free L.ker:=ker ▸ free_bot.pre _
 have rz:Ratl z:=(rat_pre d _).mp
  (ez ▸ (show Ratl (L.lift x) from (h.pure.rat hx).sup fk.rat))
 have e:cost (R⊓x)≤cost (L.src x⊓L.ker):=by
  rw [← h.pure.pay (hR.rat.inf hx),L.src.inf]
  have a:=(h.pure.free hR).inf_cost ((h.pure.rat hx).inf fk.rat)
  rw [← inf_assoc,inf_of_le_left (show _≤L.ker from inf_le_left.trans kill.le)] at a
  exact a
 have c:cost (R⊓x)≤cost x-cost z:=by
  have a:=cost_submod (h.pure.rat hx) fk.rat
  rw [← Link.lift,ez,cost_pre d rz,h.pure.pay hx,fk.cost_zero,add_zero] at a
  exact e.trans (le_sub_iff_add_le'.mpr a)
 have band:=(P.pure.rat hy).band_bot
 have law':sigma (layer ⊥ (P.view y))=(sigma (layer ⊥ b)).map (t * ·):=
  (band.sigma_eq hy.band_bot (by rw [← P.full]; exact P.pure.grade hy.band_bot)).trans law
 have le:z≤P.view y:=by
  rw [← pre_le_pre d,← ez,hd]
  exact send.upper
 rw [defc,ez,← hd,dirDist_pre]
 refine le_trans ?_ (polygon_bound band ⟨rz,band.hi,le⟩ bot_le ht law')
 rw [P.pure.pay hy]
 exact div_le_div_of_nonneg_right (by linarith only [c]) ht.le
end Link.Integral
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open Filter Filter Topology Set CategoryTheory MonoidalCategory CAT
namespace Raw
variable {G:Rig} {A B C:G}
structure View (X:Raw G) [X.Geo] where
 sky:Raw G
 [geo:sky.Geo]
 [cone:sky.Conical]
 obeys {L:Law}:X.Obeys L → sky.Obeys L
 look {A:G}:sky.pt A → Direction (X.pt A)
 dist_look {A:G} (x y:sky.pt A):dist (look x) (look y)=dist x y
 look_zero (A:G):look (0:sky.pt A)=0
 look_shift {A:G} (t s:ℝ) (x:sky.pt A):
  (look (shift s x)).flow 0 t=shift (max t 0*s) ((look x).flow 0 t)
 look_act {A B:G} (t:ℝ) (e:A ≅ B) (x:sky.pt A):
  (look ((Device.act _ e x))).flow 0 t=(Device.act _ e ((look x).flow 0 t))
 look_ten {A B:G} (t:ℝ) (x:sky.pt A) (y:sky.pt B):
  (look ((Device.ten _ x y))).flow 0 t=(Device.ten _ ((look x).flow 0 t) ((look y).flow 0 t))
 look_blk {A B C:G} (t:ℝ) (s:SumFrame A B C) (x:sky.pt A) (y:sky.pt B):
  (look (Raw.blk _ s x y)).flow 0 t=(Raw.blk _ s ((look x).flow 0 t) ((look y).flow 0 t))
 tracks_sup {A:G} (x y:sky.pt A):
  Tracks (look (x⊔y)) fun t => (look x).flow 0 t⊔(look y).flow 0 t
 tracks_inf {A:G} (x y:sky.pt A):
  Tracks (look (x⊓y)) fun t => (look x).flow 0 t⊓(look y).flow 0 t
 tracks_proj {A B C:G} (s:SumFrame A B C) (z:sky.pt C):
  Tracks (look ((Raw.proj _) s z)) fun t => (Raw.proj _) s ((look z).flow 0 t)
 tracks_restr {A B C:G} (s:SumFrame A B C) (z:sky.pt C):
  Tracks (look ((Raw.restr _) s z)) fun t => (Raw.restr _) s ((look z).flow 0 t)
noncomputable instance projection2471L47p1:BsdAux.TypeOf (@View.geo) := @View.geo
noncomputable instance projection2471L47p2:BsdAux.TypeOf (@View.cone) := @View.cone
namespace View
variable {X:Raw G} [X.Geo] (V:X.View) {t:ℝ}
structure Perfect:Prop where
 tight:V.sky.AllTight
 surj {A:G} (D:Direction (X.pt A)):
  Near 0 (D.flow 0 1) → ∃ x,V.look x=D
lemma speed (x:V.sky.pt A):(V.look x).speed=dist 0 x:=by
 simpa [V.look_zero] using V.dist_look 0 x
def one (x:V.sky.pt A):X.pt A:=(V.look x).flow 0 1
@[simp] theorem one_zero:V.one (0:V.sky.pt A)=0:=by simp [one,V.look_zero]
lemma shift_one (s:ℝ) (x:V.sky.pt A):V.one (shift s x)=shift s (V.one x):=by
 simp [one,V.look_shift]
lemma norm_one (x:V.sky.pt A):dist (V.one 0) (V.one x)=dist 0 x:=by
 rw [one_zero,one,Direction.dist_flow_one,speed]
lemma mono (t:ℝ) (A:G):
  Monotone (fun x:V.sky.pt A => (V.look x).flow 0 t):=by
 intro x y h
 rcases le_total t 0 with ht|ht
 · simp [Direction.start _ _ ht]
 have tr:=V.tracks_sup x y
 rw [sup_eq_right.mpr h] at tr
 have ha:=tr.approx 0
 have he:V.look y=ha.dir:=tr.unique ha.tracks
 dsimp only
 rw [he]
 apply ge_of_tendsto (ha.project 0 ht)
 filter_upwards [eventually_ge_atTop t] with s hs
 exact ((Direction.flow_radial_div _ _ ht hs).eq_mix (in_div ht hs)).le.trans
  (mix_mono _ le_rfl le_sup_left)
lemma near_iff (x:V.sky.pt A):Near 0 (V.one x) ↔ Near 0 x:=by
 rw [← V.one_zero (A:=A)]
 have m:Monotone (V.one (A:=A)):=V.mono 1 A
 refine ⟨fun h => ?_,near_of_radial _ m V.shift_one 0 V.norm_one⟩
 have harea (x y:V.sky.pt A):area (V.one x) (V.one y)≤area x y:=by
  apply area_le_area
  intro t _
  rw [← V.shift_one]
  exact gap_map_le _ m (vol_of_radial _ V.shift_one 0 V.norm_one) ..
 apply near_iff_area_sum.mpr
 apply (area_sum_le ..).antisymm
 rw [← V.norm_one, ← h.area_sum]
 exact add_le_add (harea ..) (harea ..)
lemma vol_one (x:V.sky.pt A):vol (V.one x)=vol x:=by
 simpa using vol_of_radial _ V.shift_one 0 V.norm_one x 0
lemma mix_look (r:ℝ) (x y:V.sky.pt A):
  V.look (mix r x y)=mix r (V.look x) (V.look y):=
 map_mix_of_dist _ 1 (fun _ _ => by rw [V.dist_look,one_mul]) ..
lemma scale_look (r:ℝ) (x:V.sky.pt A):V.look (scale r x)=scale r (V.look x):=
 map_scale_of_mix _ (V.look_zero A) V.mix_look ..
lemma vol_look (ht:0≤t) (x:V.sky.pt A):vol ((V.look x).flow 0 t)=t*vol x:=by
 simpa [one,V.scale_look,Direction.scale_flow _ ht,vol_scale ht] using V.vol_one (scale t x)
end View
lemma exists_direction_of_radial {P:Type*} [MetricSpace P] [Busemann P]
  [CompleteSpace P] (o:P) (f:ℝ → P)
  (h : ∀ (s t:ℝ),0<t → max s 0≤t → f s=mix (max s 0/t) o (f t)):
  ∃ D:Direction P,D.flow o=f:=by
 have ha:ApproxRay o f:=by
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs t ht
  rw [h s t (hs.trans_le ht) (by rwa [max_eq_left hs.le]),max_eq_left hs.le,
   dist_self,zero_div]
  exact hε
 refine ⟨ha.dir,funext fun s => ?_⟩
 rw [← Direction.flow_max]
 apply tendsto_nhds_unique (ha.project o (le_max_right s 0))
 apply tendsto_const_nhds.congr'
 filter_upwards [eventually_gt_atTop (max s 0)] with t ht
 exact h _ _ (lt_of_le_of_lt (le_max_right ..) ht) ht.le
lemma flow_max_mix {P:Type*} [MetricSpace P] [Busemann P] (D:Direction P)
  (o:P) {s t:ℝ} (h:max s 0≤t):
  D.flow o s=mix (max s 0/t) o (D.flow o t):=by
 simpa using (D.flow_radial_div o (le_max_right ..) h).eq_mix (in_div (le_max_right ..) h)
end CurveBSD.BSD.H2.Raw
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open Filter Filter Topology CAT CategoryTheory MonoidalCategory
namespace Raw
variable {G:Rig}
structure FilterMap (X Y:Raw G) [X.Geo] [Y.Geo] where
 map {A:G}:X.pt A → Y.pt A
 bound : ∃ c:ℝ, ∀ {A:G} (x y:X.pt A),dist (map x) (map y)≤c*dist x y
 map_zero (A:G):map (0:X.pt A)=0
 map_shift {A:G} (t:ℝ) (x:X.pt A):map (shift t x)=shift t (map x)
 map_act {A B:G} (e:A ≅ B) (x:X.pt A):map ((Device.act _ e x))=(Device.act _ e (map x))
 map_blk {A B C:G} (s:SumFrame A B C) (x:X.pt A) (y:X.pt B):
  map (Raw.blk _ s x y)=(Raw.blk _ s (map x) (map y))
 map_ten {A B:G} (x:X.pt A) (y:X.pt B):map ((Device.ten _ x y))=(Device.ten _ (map x) (map y))
 map_mix {A:G} (t:ℝ) (x y:X.pt A):map (mix t x y)=mix t (map x) (map y)
 map_sup {A:G} (x y:X.pt A):map (x⊔y)=map x⊔map y
 map_inf {A:G} (x y:X.pt A):map (x⊓y)=map x⊓map y
namespace FilterMap
@[simp] theorem rewrite2461L39p1:BsdAux.TypeOf (@map_zero) := @map_zero
@[simp] theorem rewrite2461L39p2:BsdAux.TypeOf (@map_shift) := @map_shift
@[simp] theorem rewrite2461L39p3:BsdAux.TypeOf (@map_act) := @map_act
@[simp] theorem rewrite2461L39p4:BsdAux.TypeOf (@map_blk) := @map_blk
@[simp] theorem rewrite2461L39p5:BsdAux.TypeOf (@map_ten) := @map_ten
@[simp] theorem rewrite2461L39p6:BsdAux.TypeOf (@map_mix) := @map_mix
@[simp] theorem rewrite2461L39p7:BsdAux.TypeOf (@map_sup) := @map_sup
@[simp] theorem rewrite2461L39p8:BsdAux.TypeOf (@map_inf) := @map_inf
variable {X Y:Raw G} [X.Geo] [Y.Geo] {A B C:G} (f:FilterMap X Y)
lemma bound_pos : ∃ c:ℝ,0≤c ∧
  ∀ {A:G} (x y:X.pt A),dist (f.map x) (f.map y)≤c*dist x y:=by
 obtain ⟨c,h⟩:=f.bound
 exact ⟨|c|, abs_nonneg _,fun x y => (h x y).trans
  (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)⟩
lemma continuous (A:G):Continuous (f.map (A:=A)):=
 let ⟨_,hc,h⟩:=f.bound_pos
 (LipschitzWith.of_dist_le_mul (K:=⟨_,hc⟩) h).continuous
lemma monotone (A:G):Monotone (f.map (A:=A)):=
 fun _ _ h => sup_eq_right.mp (by rw [← map_sup,sup_eq_right.mpr h])
@[simp] theorem map_prj (s:SumFrame A B C) (z:X.pt C):
  f.map ((Raw.proj _) s z)=(Raw.proj _) s (f.map z):=
 (grade_map _ _ _ _ _ f.map_sup f.map_inf (f.map_blk s) z).1.symm
@[simp] theorem map_rst (s:SumFrame A B C) (z:X.pt C):
  f.map ((Raw.restr _) s z)=(Raw.restr _) s (f.map z):=
 (grade_map _ _ _ _ _ f.map_sup f.map_inf (f.map_blk s) z).2.symm
@[simp] theorem map_scale [X.Conical] [Y.Conical] (t:ℝ) (x:X.pt A):
  f.map (scale t x)=scale t (f.map x):=
 map_scale_of_mix _ (f.map_zero _) f.map_mix t x
end FilterMap
end Raw
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open Filter Filter Topology CategoryTheory MonoidalCategory CAT H2
variable {Ω:Type} {R:Rig} {A B C:R}
namespace Ash
variable (m:Ash Ω)
def rms (f:Ω → ℝ) := √(m (fun w => f w^2))
lemma rms_nonneg (f) : 0 ≤ m.rms f := Real.sqrt_nonneg _
lemma rms_sq (f):m.rms f^2=m (fun w => f w^2):=
 Real.sq_sqrt (m.nonneg (fun _ => sq_nonneg _))
lemma rms_mono {f g} (hf : 0 ≤ f) (h : f ≤ g) : m.rms f ≤ m.rms g :=
 Real.sqrt_le_sqrt (m.mono fun w => pow_le_pow_left₀ (hf w) (h w) _)
@[simp] lemma rms_zero:m.rms (fun _ => 0)=0:=by simp [rms]
lemma rms_add (f g) : m.rms (fun w => f w + g w) ≤ m.rms f + m.rms g := by
 have h : m (fun w => f w * g w) ≤ m.rms f * m.rms g := by
  apply le_of_sq_le_sq _ (mul_nonneg (m.rms_nonneg _) (m.rms_nonneg _))
  have d:discrim (m.rms f^2) (2*m (fun w => f w*g w)) (m.rms g^2)≤0:=by
   refine discrim_le_zero fun x => ?_
   rw [mul_comm,mul_comm (2*_) x, ← cmul m 2,rms_sq,rms_sq, ← cmul, ← cmul, ← add, ← add]
   refine m.nonneg fun w => ?_
   rw [Pi.zero_apply]
   linarith only [sq_nonneg (x*f w+g w)]
  rw [discrim] at d
  linarith only [d]
 apply le_of_sq_le_sq _ (add_nonneg (m.rms_nonneg _) (m.rms_nonneg _))
 rw [rms_sq,add_sq (m.rms _),rms_sq,rms_sq]
 simp_rw [add_sq,mul_assoc,add,cmul]
 linarith only [h]
variable (X:Ω → Raw R)
structure Bin (A:R) where
 val : ∀ w:m.support,(X w).pt A
variable {m X}
namespace Bin
instance:CoeFun (m.Bin X A) (fun _ => ∀ w:m.support,(X w).pt A):=⟨val⟩
lemma ext {x y:m.Bin X A} (h : ∀ w,x w=y w):x=y:=by
 cases x; cases y; congr; funext; apply h
instance:Zero (m.Bin X A):=⟨⟨fun _ => 0⟩⟩
instance:Lattice (m.Bin X A):=
 Equiv.lattice ⟨val,mk,fun _ => rfl,fun _ => rfl⟩
instance:Dist (m.Bin X A):=⟨fun x y => m.focus.rms fun w => dist (x w) (y w)⟩
lemma dist_sq (x y:m.Bin X A):dist x y^2=m.focus (fun w => dist (x w) (y w)^2):=
 m.focus.rms_sq _
lemma coord (w:m.support) (x y:m.Bin X A):
  dist (x w) (y w)≤(√(m.focus.coeff w))⁻¹*dist x y:=by
 rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr (show 0<m.focus.coeff w from m.focus_full w))]
 apply le_of_sq_le_sq _ (m.focus.rms_nonneg _)
 rw [mul_pow,Real.sq_sqrt (m.focus.coeff_nonneg _),rms_sq]
 exact m.focus.bite (f:=fun w => dist (x w) (y w)^2) (fun _ => sq_nonneg _) w
lemma dist_eq (x y:m.Bin X A):
  dist x y=m.focus.rms (fun w => dist (x w) (y w)):=rfl
instance:MetricSpace (m.Bin X A) where
 dist_self x:=by simp [dist_eq]
 dist_comm x y:=by simp only [dist_eq,dist_comm]
 dist_triangle x y z:=
  (m.focus.rms_mono (fun _ => dist_nonneg) (fun w => dist_triangle (x w) (y w) (z w))).trans
   (m.focus.rms_add ..)
 eq_of_dist_eq_zero {x y} h:=
  ext fun w => dist_le_zero.mp (by simpa [h] using coord w x y)
instance:Shifted (m.Bin X A) where
 mass:=1
 vol x:=m.focus fun w => vol (x w)
 shift t x:=⟨fun w => shift t (x w)⟩
 mass_nonneg:=zero_le_one
 vol_mono _ _ h:=m.focus.mono fun w => vol_mono (h w)
 vol_modular x y:=by
  rw [← add, ← add]
  exact congrArg _ (funext fun w => vol_modular (x w) (y w))
 shift_zero x:=ext fun w => shift_zero (x w)
 shift_shift _ _ x:=ext fun w => shift_shift _ _ (x w)
 vol_shift t x:=by simp [add]
 shift_mono h k w:=shift_mono h (k w)
instance:Based (m.Bin X A) where
 vol_zero:=by
  change m.focus (fun _ => vol 0)=_
  simp
lemma shift_apply (x:m.Bin X A) (t w):shift t x w=shift t (x w):=rfl
instance:Loose (m.Bin X A) where
 dist_sq_sort x y z u:=by
  rw [dist_sq,dist_sq,dist_sq,dist_sq, ← add, ← add]
  exact m.focus.mono fun w => dist_sq_sort (x w) (y w) (z w) (u w)
 dist_sq_shift t x y:=by
  simp only [dist_sq,shift_apply,dist_sq_shift,Raw.mass_eq,add,cmul,sub,const]
  rfl
lemma isometry (x y:m.Bin X A) (z u:m.Bin X B)
  (h : ∀ w,dist (x w) (y w)=dist (z w) (u w)):
  dist x y=dist z u:=congrArg m.focus.rms (funext h)
variable [∀ w,(X w).Geo]
instance:CompleteSpace (m.Bin X A):=by
 refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
 have h (w):CauchySeq (fun n => f n w):=
  (LipschitzWith.of_dist_le_mul (K:=⟨_,by positivity⟩) (coord w)).uniformContinuous.comp_cauchySeq hf
 choose x hx using fun w => cauchySeq_tendsto_of_complete (h w)
 refine ⟨⟨x⟩,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
 have : ∀ᶠ n in atTop, ∀ w,dist (f n w) (x w)<ε/2:=
  eventually_all.mpr fun w => Metric.tendsto_nhds.mp (hx w) _ (half_pos hε)
 filter_upwards [this] with n hn
 apply lt_of_le_of_lt _ (half_lt_self hε)
 apply le_of_sq_le_sq _ (half_pos hε).le
 rw [dist_sq]
 exact m.focus.le fun w => pow_le_pow_left₀ dist_nonneg (hn w).le _
instance:CAT0 (m.Bin X A) where
 exists_strong {t} ht x y:=by
  refine ⟨⟨fun w => mix t (x w) (y w)⟩,fun a => ?_⟩
  rw [dist_sq,dist_sq,dist_sq,dist_sq, ← cmul, ← cmul, ← cmul, ← add, ← sub]
  exact m.focus.mono fun _ => dist_mix_sq_le ht ..
lemma mix_formula (t) (x y:m.Bin X A):
  mix t x y=⟨fun w => mix t (x w) (y w)⟩:=by
 refine (isMix_mix_clip ..).unique (clip_mem t) ⟨?_, ?_⟩
 · apply le_of_sq_le_sq _ (mul_nonneg (clip_mem t).1 dist_nonneg)
   rw [mul_pow,dist_sq,dist_sq, ← cmul]
   exact m.focus.mono fun w => by
    change dist _ (mix ..)^2≤_
    rw [(isMix_mix_clip ..).left,mul_pow]
 · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr (clip_mem t).2) dist_nonneg)
   rw [mul_pow,dist_sq,dist_sq, ← cmul]
   exact m.focus.mono fun w => by
    change dist (mix ..) _^2≤_
    rw [(isMix_mix_clip ..).right,mul_pow]
end Bin
variable (m X)
def product:Raw R where
 pt:=m.Bin X
 act e x:=⟨fun w => (BSD.H2.Device.act _ e (x w))⟩
 ten x y:=⟨fun w => (BSD.H2.Device.ten _ (x w) (y w))⟩
 blk s x y:=⟨fun w => (BSD.H2.Raw.blk _ s (x w) (y w))⟩
 proj s z:=⟨fun w => (BSD.H2.Raw.proj _) s (z w)⟩
 restr s z:=⟨fun w => (BSD.H2.Raw.restr _) s (z w)⟩
 act_refl x:=Bin.ext fun w => Device.act_refl ..
 act_trans _ _ _:=Bin.ext fun _ => Device.act_trans ..
 dist_act _ _ _:=Bin.isometry _ _ _ _ fun _ => Device.dist_act ..
 dist_ten_left _ _ _:=Bin.isometry _ _ _ _ fun _ => Device.dist_ten_left ..
 dist_ten_right _ _ _:=Bin.isometry _ _ _ _ fun _ => Device.dist_ten_right ..
 act_tensor _ _ _ _:=Bin.ext fun _ => Device.act_tensor ..
 act_assoc _ _ _:=Bin.ext fun _ => Device.act_assoc ..
 act_braid _ _:=Bin.ext fun _ => Device.act_braid ..
 mass_eq _:=rfl
 act_zero _:=Bin.ext fun _ => Raw.act_zero ..
 act_sup _ _ _:=Bin.ext fun _ => Raw.act_sup ..
 act_shift _ _ _:=Bin.ext fun _ => Raw.act_shift ..
 ten_zero_zero _ _:=Bin.ext fun _ => Raw.ten_zero_zero ..
 sup_ten _ _ _:=Bin.ext fun _ => Raw.sup_ten ..
 inf_ten _ _ _:=Bin.ext fun _ => Raw.inf_ten ..
 shift_ten _ _ _:=Bin.ext fun _ => Raw.shift_ten ..
 blk_zero _:=Bin.ext fun _ => Raw.blk_zero ..
 blk_sup _ _ _ _ _:=Bin.ext fun _ => Raw.blk_sup ..
 blk_inf _ _ _ _ _:=Bin.ext fun _ => Raw.blk_inf ..
 blk_shift _ _ _ _:=Bin.ext fun _ => Raw.blk_shift ..
 dist_blk_sq _ _ _ _ _:=by
  rw [Bin.dist_sq,Bin.dist_sq,Bin.dist_sq, ← cmul, ← cmul, ← add]
  exact congrArg _ (funext fun _ => Raw.dist_blk_sq ..)
 blk_swap _ _ _:=Bin.ext fun _ => Raw.blk_swap ..
 blk_assoc _ _ _ _ _ _:=Bin.ext fun _ => Raw.blk_assoc ..
 act_mapIso_blk _ _ _ _ _ _:=Bin.ext fun _ => Raw.act_mapIso_blk ..
 blk_ten _ _ _ _:=Bin.ext fun _ => Raw.blk_ten ..
 shear_id _ _ _ h:=Bin.ext fun w => Raw.shear_id _ _ (h w)
 le_upper _ _ _:=Raw.le_upper ..
 upper_le _ _ _ _:=Raw.upper_le ..
 lower_le _ _ _:=Raw.lower_le ..
 le_lower _ _ _ _:=Raw.le_lower ..
instance [∀ w,(X w).Geo]:(m.product X).Geo where
 complete _:=inferInstanceAs (CompleteSpace (m.Bin X _))
 cat _:=inferInstanceAs (CAT0 (m.Bin X _))
def pile (x : ∀ w,(X w).pt A):(m.product X).pt A:=
 Bin.mk fun w => x w
variable {X}
lemma pile_dist (x y : ∀ w,(X w).pt A):
  dist (m.pile X x) (m.pile X y)^2=m (fun w => dist (x w) (y w)^2):=
 (Bin.dist_sq ..).trans (m.focus_apply (fun w => dist (x w) (y w)^2))
lemma pile_vol (x : ∀ w,(X w).pt A):
  vol (m.pile X x)=m (fun w => vol (x w)):=
 m.focus_apply (fun w => vol (x w))
lemma pile_mix [∀ w,(X w).Geo] (t) (x y : ∀ w,(X w).pt A):
  m.pile X (fun w => mix t (x w) (y w))=mix t (m.pile X x) (m.pile X y):=
 (Bin.mix_formula t (m.pile X x) (m.pile X y)).symm
lemma pile_surj (a:(m.product X).pt A) : ∃ x,m.pile X x=a:=by
 classical
 refine ⟨fun w => if h:w∈m.support then Bin.val a ⟨w,h⟩ else 0, ?_⟩
 exact Bin.ext fun w => dite_eq_left w.2
lemma pile_cross (x x' : ∀ w,(X w).pt A) (y y' : ∀ w,(X w).pt B):
  cross (m.pile X x) (m.pile X x') (m.pile X y) (m.pile X y') =
   m (fun w => cross (x w) (x' w) (y w) (y' w)):=by
 unfold cross
 rw [pile_dist,pile_dist]
 rw [show dist ((BSD.H2.Device.ten _ (m.pile X x) (m.pile X y))) ((BSD.H2.Device.ten _ (m.pile X x') (m.pile X y')))^2=_
  from m.pile_dist (fun w => (BSD.H2.Device.ten _ (x w) (y w))) (fun w => (BSD.H2.Device.ten _ (x' w) (y' w)))]
 simp_rw [div_eq_inv_mul,cmul,sub]
lemma product_obeys {L:Law} (h : ∀ w,(X w).Obeys L):(m.product X).Obeys L:=by
 let T:SpanLaws (m.product X) X:={
  F:=fun _ => 𝟭 R
  r:=fun _ => 1
  pos:=fun _ => zero_lt_one
  good:=fun _ => True
  rel:=fun a x => m.pile X x=a
  sup:=by rintro _ _ _ _ _ rfl rfl; rfl
  inf:=by rintro _ _ _ _ _ rfl rfl; rfl
  move:=by rintro _ _ _ _ rfl; simp only [one_mul]; rfl
  act:=by rintro _ _ _ _ _ rfl; rfl
  blk:=by rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
  proj:=by rintro _ _ _ _ _ _ rfl; rfl
  gap:=by
   rintro _ _ _ _ _ _ rfl rfl g
   erw [pile_vol,pile_vol, ← sub]
   exact m.le (fun w => (g w trivial).trans_eq (one_mul _))
 }
 exact T.obeys _ (fun w _ => h w) (fun a => m.pile_surj a)
end Ash
end CurveBSD.BSD.H.Sync
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
namespace BSD.P2.Wild
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
structure Env (A:Arith.{u}) where
 obj:A.C
 [bun:Bundle obj]
 pos : 0 < P2.H.mass obj
noncomputable instance projection1765L52p1:BsdAux.TypeOf (@Env.bun) := @Env.bun
abbrev Env.prod (E F:Env A):Env A:=
 ⟨E.obj ⊗ F.obj,by rw [mass_tensor]; exact mul_pos E.pos F.pos⟩
abbrev Env.unit (A:Arith.{u}):Env A:=⟨𝟙_ A.C,by simp⟩
structure Rewire (E F:Env A) where
 e:E.obj ≅ F.obj
variable {E F G E' F':Env A}
namespace Rewire
lemma ext (f g:Rewire E F) (h:f.e.hom=g.e.hom):f=g:=by
 cases f; cases g; congr; exact Iso.ext h
def refl (E:Env A):Rewire E E:=⟨Iso.refl _⟩
def trans (f:Rewire E F) (g:Rewire F G):Rewire E G:=⟨f.e ≪≫ g.e⟩
def symm (f:Rewire E F):Rewire F E:=⟨f.e.symm⟩
def wr (f:Rewire E E') (F:Env A):Rewire ((Env.prod E F)) ((Env.prod E' F)):=
 ⟨whiskerRightIso f.e F.obj⟩
def wl (E:Env A) (f:Rewire F F'):Rewire ((Env.prod E F)) ((Env.prod E F')):=
 ⟨whiskerLeftIso E.obj f.e⟩
def braid (E F:Env A):Rewire ((Env.prod E F)) ((Env.prod F E)):=⟨β_ E.obj F.obj⟩
def associ (E F G:Env A):Rewire ((Env.prod (((Env.prod E F))) G)) ((Env.prod E (Env.prod F G))):=
 ⟨α_ E.obj F.obj G.obj⟩
def swapR (E F G:Env A):Rewire ((Env.prod (((Env.prod E F))) G)) ((Env.prod (((Env.prod E G))) F)):=
 (associ E F G).trans <| (wl E (braid F G)).trans (associ E G F).symm
def shuf (E F E' F':Env A):
  Rewire ((Env.prod (((Env.prod E F))) (Env.prod E' F'))) ((Env.prod (((Env.prod E E'))) (Env.prod F F'))):=
 (associ _ _ _).symm.trans <| ((swapR E F E').wr F').trans (associ _ _ _)
end Rewire
abbrev Cell (X:A.C) (E:Env A):=Subobject (X ⊗ E.obj)
abbrev Alter (E:Env A):=Subobject E.obj
namespace Cell
open Rewire
def turn (x:Cell X E) (f:Rewire E F):Cell X F:=x.push (X ◁ f.e.hom)
def plug (x:Cell X E) (d:Alter F):Cell X ((Env.prod E F)):=
 ((Subobject.tensor x d)).push (α_ X E.obj F.obj).hom
def box (p:Subobject X) (d:Alter E):Cell X E:=(Subobject.tensor p d)
def cross (d:Alter E) (c:Alter F):Alter ((Env.prod E F)):=(Subobject.tensor d c)
def reroute (d:Alter E) (f:Rewire E F):Alter F:=d.push f.e.hom
def front (d:Alter E):Cell (𝟙_ A.C) E:=box ⊤ d
def base (p:Subobject X) (E:Env A):Cell X E:=box p ⊤
def upL (x:Cell X E) (F:Env A):Cell X ((Env.prod E F)):=plug x ⊤
def upR (E:Env A) (y:Cell X F):Cell X ((Env.prod E F)):=
 turn (upL y E) (braid F E)
lemma box_plug (p:Subobject X) (d:Alter E) (c:Alter F):
  plug (box p d) c=box p (cross d c):=
 Subobject.push_tensor_associator p d c
lemma box_turn (p:Subobject X) (d:Alter E) (f:Rewire E F):
  turn (box p d) f=box p (reroute d f):=
 Subobject.push_tensor_whiskerLeft _ _ _
lemma turn_trans (x:Cell X E) (f:Rewire E F) (g:Rewire F G):
  turn x (f.trans g)=turn (turn x f) g:=by
 simp [turn,Rewire.trans,Subobject.push_comp]
lemma turn_braid (x:Cell X ((Env.prod E F))):
  turn (turn x (braid E F)) (braid F E)=x:=by
 simp [turn,braid, ← Subobject.push_comp, ← whiskerLeft_comp]
lemma turn_symm_turn (x:Cell X E) (f:Rewire E F):
  turn (turn x f) f.symm=x:=by
 simp [turn,Rewire.symm, ← Subobject.push_comp, ← whiskerLeft_comp]
lemma turn_plug_wr (x:Cell X E) (d:Alter F) (f:Rewire E E'):
  turn (plug x d) (f.wr F)=plug (turn x f) d:=by
 unfold plug turn
 rw [← Subobject.push_tensor_whiskerRight, ← Subobject.push_comp,
  ← Subobject.push_comp]
 simp [wr]
lemma turn_plug_wl (x:Cell X E) (d:Alter F) (g:Rewire F F'):
  turn (plug x d) (wl E g)=plug x (reroute d g):=by
 unfold plug turn reroute
 rw [← Subobject.push_tensor_whiskerLeft, ← Subobject.push_comp,
  ← Subobject.push_comp]
 simp [wl]
lemma plug_associ (x:Cell X E) (d:Alter F) (c:Alter G):
  turn (plug (plug x d) c) (associ E F G)=plug x (cross d c):=by
 unfold plug turn cross
 rw [← Subobject.push_tensor_whiskerRight, ← Subobject.push_tensor_associator]
 simp [← Subobject.push_comp,associ]
lemma plug_associ_symm (x:Cell X E) (d:Alter F) (c:Alter G):
  turn (plug x (cross d c)) (associ E F G).symm=plug (plug x d) c:=by
 rw [← plug_associ,turn_symm_turn]
lemma reroute_braid (d:Alter E) (c:Alter F):
  reroute (cross d c) (braid E F)=cross c d:=
 Subobject.push_tensor_braiding d c
lemma reroute_top (f:Rewire E F):reroute ⊤ f=⊤:=by
 rw [reroute, ← Subobject.push_pull_of_epi f.e.hom (⊤:Alter F),
  Subobject.pull_top]
lemma cross_top (E F:Env A):cross (E:=E) (F:=F) ⊤ ⊤=⊤:=
 Subobject.tensor_top_top ..
lemma plug_swap (x:Cell X E) (d:Alter F) (c:Alter G):
  turn (plug (plug x d) c) (swapR E F G)=plug (plug x c) d:=by
 rw [swapR,turn_trans,plug_associ,turn_trans,turn_plug_wl,reroute_braid,
  plug_associ_symm]
lemma upL_swap (x:Cell X E) (F G:Env A):
  turn (upL (upL x F) G) (swapR E F G)=upL (upL x G) F:=plug_swap x _ _
lemma upL_wr (x:Cell X E) (F:Env A) (f:Rewire E E'):
  turn (upL x F) (f.wr F)=upL (turn x f) F:=turn_plug_wr x _ _
lemma upR_wr (y:Cell X F) (f:Rewire E E'):
  turn (upR E y) (f.wr F)=upR E' y:=by
 have h:(wl F f).trans (braid F E')=(braid F E).trans (f.wr F):=by
  exact Rewire.ext _ _ (BraidedCategory.braiding_naturality_right _ _)
 rw [upR,upL, ← turn_trans, ← h,turn_trans,turn_plug_wl,reroute_top]
 rfl
lemma upR_swap (y:Cell X F) (E G:Env A):
  turn (upL (upR E y) G) (swapR E F G)=upR ((Env.prod E G)) y:=by
 have h:((braid F E).wr G).trans (swapR E F G) =
   (associ F E G).trans (braid F ((Env.prod E G))):=by
  apply Rewire.ext
  simp [swapR,Rewire.trans,associ,braid,wr,wl,Rewire.symm]
 rw [upR, ← upL_wr, ← turn_trans,h,turn_trans,upL,upL,plug_associ,cross_top]
 rfl
lemma plug_shuf (x:Cell X E) (d:Alter F) (a:Alter E') (b:Alter F'):
  turn (plug (plug x d) (cross a b)) (shuf E F E' F') =
   plug (plug x a) (cross d b):=by
 rw [shuf,turn_trans,plug_associ_symm,turn_trans,turn_plug_wr,plug_swap,
  plug_associ]
lemma upL_shuf (x:Cell X E) (d:Alter F) (E' F':Env A):
  turn (upL (plug x d) ((Env.prod E' F'))) (shuf E F E' F') =
   plug (upL x E') (cross d ⊤):=by
 rw [upL, ← cross_top,plug_shuf]; rfl
private lemma braid_shuf (E F E' F':Env A):
  (braid _ _).trans (shuf E F E' F')=(shuf E' F' E F).trans
   (((braid E' E).wr _).trans (wl _ (braid F' F))):=by
 apply Rewire.ext
 refine Token.Generates.ext (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
 rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
 simp [shuf,braid,swapR,Rewire.trans,Rewire.symm,associ,wl,wr]
lemma upR_shuf (E F:Env A) (y:Cell X E') (d:Alter F'):
  turn (upR ((Env.prod E F)) (plug y d)) (shuf E F E' F') =
   plug (upR E y) (cross ⊤ d):=by
 rw [upR, ← turn_trans,braid_shuf,turn_trans,upL_shuf,turn_trans,turn_plug_wr,
  turn_plug_wl,reroute_braid]
 rfl
lemma turn_upR (E:Env A) (y:Cell X F):
  turn (upR E y) (braid E F)=upL y E:=turn_braid _
lemma turn_base (p:Subobject X) (f:Rewire E F):turn (base p E) f=base p F:=by
 rw [base,box_turn,reroute_top]; rfl
lemma upL_base (p:Subobject X) (E F:Env A):
  upL (base p E) F=base p ((Env.prod E F)):=by
 rw [base,upL,box_plug,cross_top]; rfl
lemma upR_base (p:Subobject X) (E F:Env A):
  upR E (base p F)=base p ((Env.prod E F)):=by rw [upR,upL_base,turn_base]
lemma upL_box (p:Subobject X) (d:Alter E) (F:Env A):
  upL (box p d) F=box p (cross d ⊤):=box_plug p d _
lemma upR_box (p:Subobject X) (E:Env A) (d:Alter F):
  upR E (box p d)=box p (cross ⊤ d):=by
 rw [upR,upL_box,box_turn,reroute_braid]
lemma upL_front (d:Alter E) (F:Env A):
  upL (front d) F=front (cross d ⊤):=upL_box ⊤ d F
lemma upR_front (E:Env A) (d:Alter F):
  upR E (front d)=front (cross ⊤ d):=upR_box ⊤ E d
lemma plug_front (d:Alter E) (c:Alter F):
  plug (front d) c=front (cross d c):=box_plug ⊤ d c
lemma turn_front (d:Alter E) (f:Rewire E F):
  turn (front d) f=front (reroute d f):=box_turn ⊤ d f
lemma plug_base (p:Subobject X) (E:Env A) (d:Alter F):
  plug (base p E) d=upR E (box p d):=by rw [base,box_plug,upR_box]
def back (x:Cell (𝟙_ A.C) E):Alter E:=x.push (λ_ E.obj).hom
lemma back_front (d:Alter E):back (front d)=d:=
 Subobject.push_top_tensor_leftUnitor d
lemma front_back (x:Cell (𝟙_ A.C) E):front (back x)=x:=by
 apply Subobject.push_injective (λ_ E.obj).hom
 exact back_front _
end Cell
end Realm
end BSD.P2.Wild
namespace BSD.P2.Wild
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
abbrev vol (p:Subobject X):=P2.H.mass (p:A.C)
lemma vol_mono:Monotone (vol (X:=X)):=A.massLen.size_mono
lemma vol_le (p : Subobject X) : vol p ≤ P2.H.mass X := A.massLen.size_le_len _
lemma vol_modular (p q:Subobject X):
  vol (p⊔q)+vol (p⊓q)=vol p+vol q:=by
 rw [add_comm]
 simp only [vol, ← size_liftCut,liftCut_inf,liftCut_sup]
 exact size_inf_add_size_sup ..
lemma vol_push (f:X ⟶ Y) [Mono f] (p:Subobject X):
  vol (p.push f)=vol p:=by
 rw [Subobject.push,imageSubobject_mono]; exact mass_mk _
lemma vol_tensor (p:Subobject X) (q:Subobject Y):vol ((Subobject.tensor p q))=vol p*vol q:=by
 simp only [vol, ← size_liftCut,liftCut_tensor,size_tensorCut]
lemma vol_top (X:A.C):vol (⊤:Subobject X)=P2.H.mass X:=mass_top X
lemma inf_tensor_top [Bundle Y] (p q:Subobject X):
  (Subobject.tensor (p⊓q) (⊤:Subobject Y))=(Subobject.tensor p ⊤)⊓(Subobject.tensor q ⊤):=by
 simp only [Subobject.tensor_top]
 exact Subobject.fmap_inf ..
lemma inf_tensor [Bundle X] [Bundle Y] (p q:Subobject X) (r:Subobject Y):
  (Subobject.tensor (p⊓q) r)=(Subobject.tensor p r)⊓(Subobject.tensor q r):=by
 simp only [Subobject.tensor_via_right,Subobject.fmap_inf]
 exact Subobject.push_inf ..
lemma tensor_inf [Bundle X] [Bundle Y] (p:Subobject X) (q r:Subobject Y):
  (Subobject.tensor p (q⊓r))=(Subobject.tensor p q)⊓(Subobject.tensor p r):=by
 simp only [Subobject.tensor_via_left,Subobject.fmap_inf]
 exact Subobject.push_inf ..
lemma vol_sup_iff (p q:Subobject X):
  vol (p⊔q)=vol q ↔ liftCut p≤liftCut q:=by
 simp only [vol, ← size_liftCut,liftCut_sup, ← sup_eq_right]
 constructor
 · exact fun h => (eq_of_le_of_size_le le_sup_right h.le).symm
 · exact congrArg _
namespace Cell
variable {E F:Env A}
lemma base_sup (p q:Subobject X) (E:Env A):
  base (p⊔q) E=base p E⊔base q E:=Subobject.sup_tensor ..
lemma base_inf (p q:Subobject X) (E:Env A):
  base (p⊓q) E=base p E⊓base q E:=inf_tensor_top ..
lemma base_top (X:A.C) (E:Env A):base (⊤:Subobject X) E=⊤:=
 Subobject.tensor_top_top ..
lemma base_bot (X:A.C) (E:Env A):base (⊥:Subobject X) E=⊥:=
 Subobject.bot_tensor ..
lemma sup_plug (x y:Cell X E) (d:Alter F):
  plug (x⊔y) d=plug x d⊔plug y d:=by
 rw [plug,Subobject.sup_tensor,Subobject.push_sup]
 rfl
lemma plug_sup (x:Cell X E) (d c:Alter F):
  plug x (d⊔c)=plug x d⊔plug x c:=by
 rw [plug,Subobject.tensor_sup,Subobject.push_sup]
 rfl
lemma turn_sup (x y:Cell X E) (f:Rewire E F):
  turn (x⊔y) f=turn x f⊔turn y f:=Subobject.push_sup ..
lemma upL_sup (x y:Cell X E) (F:Env A):
  upL (x⊔y) F=upL x F⊔upL y F:=sup_plug x y _
lemma upR_sup (E:Env A) (x y:Cell X F):
  upR E (x⊔y)=upR E x⊔upR E y:=by
 rw [upR,upL_sup,turn_sup]; rfl
lemma front_sup (d c:Alter E):front (d⊔c)=front d⊔front c:=
 Subobject.tensor_sup ..
lemma inf_plug [Bundle X] (x y:Cell X E) (d:Alter F):
  plug (x⊓y) d=plug x d⊓plug y d:=by
 rw [plug,inf_tensor,Subobject.push_inf]
 rfl
lemma plug_inf [Bundle X] (x:Cell X E) (d c:Alter F):
  plug x (d⊓c)=plug x d⊓plug x c:=by
 rw [plug,tensor_inf,Subobject.push_inf]
 rfl
lemma turn_inf (x y:Cell X E) (f:Rewire E F):
  turn (x⊓y) f=turn x f⊓turn y f:=Subobject.push_inf ..
lemma upL_inf (x y:Cell X E) (F:Env A):
  upL (x⊓y) F=upL x F⊓upL y F:=by
 rw [upL,plug,inf_tensor_top,Subobject.push_inf]
 rfl
lemma upR_inf (E:Env A) (x y:Cell X F):
  upR E (x⊓y)=upR E x⊓upR E y:=by
 rw [upR,upL_inf,turn_inf]; rfl
lemma front_inf (d c:Alter E):front (d⊓c)=front d⊓front c:=
 tensor_inf ..
def μ (x:Cell X E):=vol x/P2.H.mass E.obj
def δ (x:Cell X E):=(subdeg x-μ x*deg E.obj)/P2.H.mass E.obj
lemma μ_mono:Monotone (μ (X:=X) (E:=E)):=
 fun _ _ h => div_le_div_of_nonneg_right (vol_mono h) E.pos.le
lemma μ_sup_iff (x y:Cell X E):
  μ (x⊔y)=μ y ↔ liftCut x≤liftCut y:=by
 rw [μ,μ,div_left_inj' E.pos.ne',vol_sup_iff]
lemma μ_modular (x y:Cell X E):μ (x⊔y)+μ (x⊓y)=μ x+μ y:=by
 simp only [μ, ← add_div,vol_modular]
lemma δ_modular (x y:Cell X E):δ (x⊔y)+δ (x⊓y)=δ x+δ y:=by
 unfold δ
 rw [← add_div, ← add_div,sub_add_sub_comm,subdeg_modular, ← add_mul,
  μ_modular,add_mul, ← sub_add_sub_comm]
lemma μ_turn (x:Cell X E) (f:Rewire E F):μ (turn x f)=μ x:=by
 rw [μ,μ,turn,vol_push,mass_iso f.e]
lemma δ_turn (x:Cell X E) (f:Rewire E F):δ (turn x f)=δ x:=by
 rw [δ,δ,μ_turn,turn,subdeg_push_mono,mass_iso f.e,deg_iso f.e]
lemma μ_base (p:Subobject X) (E:Env A):μ (base p E)=vol p:=by
 rw [μ,base,box,vol_tensor,vol_top,mul_div_cancel_right₀ _ E.pos.ne']
lemma δ_base (p:Subobject X) (E:Env A):δ (base p E)=subdeg p:=by
 rw [δ,μ_base,base,box,subdeg_tensor_top,add_sub_cancel_left,
  mul_div_cancel_right₀ _ E.pos.ne']
lemma vol_front (d:Alter E):vol (front d)=vol d:=by
 rw [front,box,vol_tensor,vol_top,mass_unit,one_mul]
lemma subdeg_front (d:Alter E):subdeg (front d)=subdeg d:=by
 conv_rhs => rw [← back_front d,back,subdeg_push_mono]
lemma μ_front_one (d:Alter E):μ (front d)=1 ↔ vol d=P2.H.mass E.obj:=by
 rw [μ,vol_front,div_eq_one_iff_eq E.pos.ne']
lemma δ_front (d:Alter E) (h:μ (front d)=1):
  δ (front d)=(subdeg d-deg E.obj)/P2.H.mass E.obj:=by
 rw [δ,h,one_mul,subdeg_front]
lemma env_prod (E F:Env A):((Env.prod E F)).obj=E.obj ⊗ F.obj:=rfl
lemma μ_upL (x:Cell X E) (F:Env A):μ (upL x F)=μ x:=by
 rw [μ,upL,plug,vol_push,vol_tensor,vol_top,env_prod,mass_tensor,
  mul_div_mul_right _ _ F.pos.ne']
 rfl
lemma δ_upL (x:Cell X E) (F:Env A):δ (upL x F)=δ x:=by
 rw [δ,μ_upL,upL,plug,subdeg_push_mono,subdeg_tensor_top,env_prod,
  mass_tensor,deg_tensor,δ]
 have:=E.pos.ne'
 have:=F.pos.ne'
 unfold μ vol
 field_simp
 ring
lemma μ_upR (E:Env A) (x:Cell X F):μ (upR E x)=μ x:=by
 rw [upR,μ_turn,μ_upL]
lemma δ_upR (E:Env A) (x:Cell X F):δ (upR E x)=δ x:=by
 rw [upR,δ_turn,δ_upL]
lemma μ_plug (x:Cell X E) (d:Alter F) (h:μ (front d)=1):
  μ (plug x d)=μ x:=by
 rw [μ,plug,vol_push,vol_tensor,(μ_front_one d).mp h,env_prod,mass_tensor,
  mul_div_mul_right _ _ F.pos.ne']
 rfl
lemma δ_plug [Bundle X] (x:Cell X E) (d:Alter F) (h:μ (front d)=1):
  δ (plug x d)=δ x+μ x*δ (front d):=by
 rw [δ_front d h,δ,μ_plug _ _ h,plug,subdeg_push_mono,subdeg_tensor,
  show P2.H.mass (d:A.C)=P2.H.mass F.obj from (μ_front_one d).mp h,env_prod,
  mass_tensor,deg_tensor,δ]
 have:=E.pos.ne'
 have:=F.pos.ne'
 unfold μ vol
 field_simp
 ring
end Cell
end Realm
end BSD.P2.Wild
namespace BSD.P2.Wild
open CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology
universe u
namespace Realm
variable {A:Arith.{u}} {X Y:A.C}
variable {E F G E' F':Env A}
open Cell
def ILE (x y:Cell X E) (r:ℝ):=GapLE x y (r*P2.H.mass E.obj)
def XLE (x:Cell X E) (y:Cell X F) (r:ℝ):=ILE (upL x F) (upR E y) r
variable {r s:ℝ}
section Internal
variable {x y z x' y':Cell X E}
lemma ile_iff:ILE x y r ↔ μ (x⊔y)=μ y∧δ (x⊔y)-δ y≤r:=by
 rw [ILE,gapLE_def, ← μ_sup_iff,and_congr_right_iff]
 intro he
 rw [δ,δ,he, ← sub_div,sub_sub_sub_cancel_right,div_le_iff₀ E.pos]
 rfl
lemma ile_turn (f:Rewire E F):ILE (turn x f) (turn y f) r ↔ ILE x y r:=by
 rw [ILE,ILE,turn,turn,gapLE_push_mono_iff,mass_iso f.e]
lemma ile_upL (F:Env A):ILE (upL x F) (upL y F) r ↔ ILE x y r:=by
 simp only [ile_iff, ← upL_sup,μ_upL,δ_upL]
lemma ile_base (p q:Subobject X) (E:Env A):ILE (base p E) (base q E) r ↔ GapLE p q r:=by
 simp only [ile_iff, ← base_sup,μ_base,δ_base,vol_sup_iff,gapLE_def,dgap]
lemma ile_front {d c:Alter E}:
  ILE (front d) (front c) r ↔ GapLE d c (r*P2.H.mass E.obj):=by
 conv_rhs => rw [← back_front d, ← back_front c,back,back,gapLE_push_mono_iff]
 rfl
namespace ILE
lemma gapLE (h:ILE x y r):GapLE x y (r*P2.H.mass E.obj):=h
lemma of_le (h:x≤y):ILE x y 0:=by rw [ILE,zero_mul,gapLE_zero_iff]; exact h
lemma weaken (h : ILE x y r) (h' : r ≤ s) : ILE x y s :=
 h.gapLE.weaken (by gcongr; exact E.pos.le)
lemma nonneg (h:ILE x y r):0≤r:=
 nonneg_of_mul_nonneg_left h.gapLE.nonneg E.pos
lemma trans (h:ILE x y r) (k:ILE y z s):ILE x z (r+s):=by
 rw [ILE,add_mul]; exact h.gapLE.trans k.gapLE
lemma sup (h:ILE x y r) (k:ILE x' y' s):ILE (x⊔x') (y⊔y') (r+s):=by
 rw [ILE,add_mul]; exact h.gapLE.sup k.gapLE
lemma inf (h:ILE x y r) (k:ILE x' y' s):ILE (x⊓x') (y⊓y') (r+s):=by
 rw [ILE,add_mul]; exact h.gapLE.inf k.gapLE
lemma μ_le (h:ILE x y r):μ x≤μ y:=
 (μ_mono le_sup_left).trans_eq (ile_iff.mp h).1
lemma δ_le (h:ILE x y r) (hm:μ x=μ y):δ x-δ y≤r:=by
 have t:liftCut y≤liftCut x:=
  (μ_sup_iff ..).mp (by rw [sup_comm,(ile_iff.mp h).1,hm])
 rw [δ,δ,hm, ← sub_div,sub_sub_sub_cancel_right,div_le_iff₀ E.pos]
 exact (subdeg_sub_le t).trans h.gapLE.le
lemma plug_bound [Bundle X] (h:ILE x y r) {d c:Alter F} (k:ILE (front d) (front c) s):
  ILE (plug x d) (plug y c) (r+P2.H.mass X*s):=by
 rw [ILE,plug,plug,gapLE_push_mono_iff,env_prod,mass_tensor]
 refine ((h.gapLE.tensor_right d).trans ((ile_front.mp k).tensor_left y)).weaken ?_
 calc
  _≤(r*P2.H.mass E.obj)*P2.H.mass F.obj+(P2.H.mass X*P2.H.mass E.obj)*(s*P2.H.mass F.obj):=by
   apply add_le_add
   · exact mul_le_mul_of_nonneg_left (vol_le d) h.gapLE.nonneg
   · exact mul_le_mul_of_nonneg_right ((vol_le y).trans_eq (mass_tensor ..)) k.gapLE.nonneg
  _=_:=by ring
end ILE
end Internal
section External
variable {x x':Cell X E} {y y':Cell X F} {z:Cell X G}
open Rewire
lemma xle_rev:XLE x y r ↔ ILE (upR F x) (upL y E) r:=by
 rw [XLE, ← ile_turn (braid E F),turn_upR]
 rfl
lemma xle_turn_left (f:Rewire E E'):XLE (turn x f) y r ↔ XLE x y r:=by
 conv_rhs => rw [XLE, ← ile_turn (f.wr F),upL_wr,upR_wr]
 rfl
lemma xle_turn_right (g:Rewire F F'):XLE x (turn y g) r ↔ XLE x y r:=by
 conv_rhs => rw [xle_rev, ← ile_turn (g.wr E),upL_wr,upR_wr]
 exact xle_rev
lemma xle_upL_left (G:Env A):XLE (upL x G) y r ↔ XLE x y r:=by
 conv_rhs => rw [XLE, ← ile_upL G, ← ile_turn (swapR E F G),upL_swap,upR_swap]
 rfl
lemma xle_upL_right (G:Env A):XLE x (upL y G) r ↔ XLE x y r:=by
 conv_rhs => rw [xle_rev, ← ile_upL G, ← ile_turn (swapR F E G),upL_swap,upR_swap]
 exact xle_rev
lemma xle_upR_left (G:Env A):XLE (upR G x) y r ↔ XLE x y r:=by
 rw [upR,xle_turn_left,xle_upL_left]
lemma xle_upR_right (G:Env A):XLE x (upR G y) r ↔ XLE x y r:=by
 rw [upR,xle_turn_right,xle_upL_right]
lemma xle_base (p q:Subobject X) (E F:Env A):
  XLE (base p E) (base q F) r ↔ GapLE p q r:=by
 rw [XLE,upL_base,upR_base,ile_base]
lemma xle_front {d:Alter E} {c:Alter F}:
  XLE (front d) (front c) r ↔ GapLE ((Subobject.tensor d ⊤)) ((Subobject.tensor ⊤ c)) (r*(P2.H.mass E.obj*P2.H.mass F.obj)):=by
 rw [XLE,upL_front,upR_front,ile_front, ← mass_tensor]
 rfl
namespace XLE
lemma ie (h:XLE x y r):ILE (upL x F) (upR E y) r:=h
lemma weaken (h : XLE x y r) (h' : r ≤ s) : XLE x y s := h.ie.weaken h'
lemma nonneg (h:XLE x y r):0≤r:=h.ie.nonneg
lemma μ_le (h:XLE x y r):μ x≤μ y:=by
 simpa only [μ_upL,μ_upR] using h.ie.μ_le
lemma δ_le (h:XLE x y r) (hm:μ x=μ y):δ x-δ y≤r:=by
 simpa only [δ_upL,δ_upR] using h.ie.δ_le (by rwa [μ_upL,μ_upR])
lemma sup (h:XLE x y r) (k:XLE x' y' s):XLE (x⊔x') (y⊔y') (r+s):=by
 rw [XLE,upL_sup,upR_sup]
 exact h.ie.sup k.ie
lemma inf (h:XLE x y r) (k:XLE x' y' s):XLE (x⊓x') (y⊓y') (r+s):=by
 rw [XLE,upL_inf,upR_inf]
 exact h.ie.inf k.ie
lemma of_ile (h:ILE x x' r) (k:XLE x' y s):XLE x y (r+s):=
 ((ile_upL F).mpr h).trans k.ie
lemma internal (h:XLE x x' r) (k:XLE x' x' s):ILE x x' (r+s):=
 (ile_upL E).mp <| h.ie.trans (xle_rev.mp k)
lemma trans (h:XLE x y r) (k:XLE y z s):XLE x z (r+s):=
 (xle_upL_left F).mp <| of_ile h.ie ((xle_upR_left E).mpr k)
lemma plug_bound [Bundle X] (h:XLE x y r) {d:Alter E'} {c:Alter F'}
  (k:XLE (front d) (front c) s):
  XLE (plug x d) (plug y c) (r+P2.H.mass X*s):=by
 rw [XLE, ← ile_turn (shuf ..),upL_shuf,upR_shuf]
 rw [XLE,upL_front,upR_front] at k
 exact h.ie.plug_bound k
end XLE
end External
section Sequence
abbrev Series (X:A.C) (E:ℕ → Env A) := ∀ i,Cell X (E i)
variable {E F G E' F':ℕ → Env A}
def Almost (x:Series X E) (y:Series X F) := ∀ ε>0, ∀ᶠ i in atTop,XLE (x i) (y i) ε
def Stable (x:Series X E) := ∀ ⦃a b:ℕ → ℕ⦄,Tendsto a atTop atTop → Tendsto b atTop atTop →
 Almost (fun i => x (a i)) (fun i => x (b i))
variable {x x':Series X E} {y y':Series X F} {z:Series X G}
lemma stable_iff:Stable x ↔ ∀ ε>0, ∃ n, ∀ i≥n, ∀ j≥n,XLE (x i) (x j) ε:=by
 constructor
 · intro h ε hε
   by_contra! H
   choose i hi j hj hbad using H
   obtain ⟨n,hn⟩:=(h (tendsto_atTop_mono hi tendsto_id)
    (tendsto_atTop_mono hj tendsto_id) ε hε).exists
   exact hbad n hn
 · intro h a b ha hb ε hε
   obtain ⟨n,hn⟩:=h ε hε
   filter_upwards [ha.eventually (eventually_ge_atTop n),hb.eventually (eventually_ge_atTop n)]
    with i hi hj using hn _ hi _ hj
lemma Stable.self (h:Stable x):Almost x x:=h tendsto_id tendsto_id
lemma Almost.trans (h:Almost x y) (k:Almost y z):Almost x z:=by
 intro ε hε
 filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with i hi ki
 exact (hi.trans ki).weaken (add_halves _).le
lemma Almost.sup (h:Almost x y) (k:Almost x' y'):
  Almost (fun i => x i⊔x' i) (fun i => y i⊔y' i):=by
 intro ε hε
 filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with i hi ki
 exact (hi.sup ki).weaken (add_halves _).le
lemma Almost.inf (h:Almost x y) (k:Almost x' y'):
  Almost (fun i => x i⊓x' i) (fun i => y i⊓y' i):=by
 intro ε hε
 filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with i hi ki
 exact (hi.inf ki).weaken (add_halves _).le
lemma Almost.subseq (h:Almost x y) {a:ℕ → ℕ} (ha:Tendsto a atTop atTop):
  Almost (fun i => x (a i)) (fun i => y (a i)):=fun _ he => ha.eventually (h _ he)
lemma Stable.transfer (h:Stable x) (k:Almost x y) (l:Almost y x):Stable y:=
 fun _ _ ha hb => (l.subseq ha).trans ((h ha hb).trans (k.subseq hb))
lemma almost_internal (h:Almost x' x'):
  Almost x x' ↔ ∀ ε>0, ∀ᶠ i in atTop,ILE (x i) (x' i) ε:=by
 constructor
 · intro k ε hε
   filter_upwards [k _ (half_pos hε),h _ (half_pos hε)] with i ki hi
   exact (ki.internal hi).weaken (add_halves _).le
 · intro k ε hε
   filter_upwards [k _ (half_pos hε),h _ (half_pos hε)] with i ki hi
   exact (hi.of_ile ki).weaken (add_halves _).le
lemma almost_base (p q:Subobject X) (E F:ℕ → Env A):
  Almost (fun i => base p (E i)) (fun i => base q (F i)) ↔ p≤q:=by
 simp only [Almost,xle_base,eventually_const]
 exact ⟨le_of_gapLE_eps,fun h _ hε => (GapLE.of_le h).weaken hε.le⟩
variable {d : ∀ i,Alter (E' i)} {c : ∀ i,Alter (F' i)}
lemma Almost.plug [Bundle X] (h:Almost x y)
  (k:Almost (fun i => front (d i)) (fun i => front (c i))):
  Almost (fun i => plug (x i) (d i)) (fun i => plug (y i) (c i)):=by
 intro ε hε
 have hp:0<1+P2.H.mass X:=add_pos_of_pos_of_nonneg one_pos (mass_nonneg X)
 filter_upwards [h _ (div_pos hε hp),k _ (div_pos hε hp)] with i hi ki
 exact (hi.plug_bound ki).weaken (by rw [← one_add_mul,mul_div_cancel₀ _ hp.ne'])
lemma Stable.plug [Bundle X] (h:Stable x) (k:Stable (fun i => front (d i))):
  Stable (fun i => plug (x i) (d i)):=fun _ _ ha hb => (h ha hb).plug (k ha hb)
end Sequence
end Realm
end BSD.P2.Wild
end CurveBSD
end
namespace CurveBSD
section
open Set
namespace BSD.P2
namespace Profile
def pair (p q:Profile):Profile where
 toFun z:=p z*q z
 level':=by
  obtain ⟨F,hp,hq⟩:=p.common_level q
  exact ⟨F,fun _ _ e => congrArg₂ (· * ·) (hp e) (hq e)⟩
 meas g:=(p.meas g).mul (q.meas g)
 tail:=by
  obtain ⟨C,hC⟩:=p.bounded
  apply (q.tail.smul C).mono
  intro z
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC z).trans (le_abs_self _)) (abs_nonneg _)
@[simp] lemma pair_apply (p q:Profile) (z):p.pair q z=p z*q z:=rfl
lemma AtLevel.pair {p q:Profile} {F} (hp:p.AtLevel F) (hq:q.AtLevel F):
  (p.pair q).AtLevel F:=fun _ _ e => congrArg₂ (· * ·) (hp e) (hq e)
lemma Rises.pair {p q f g} (hp:Rises p f) (hq:Rises q g):
  Rises (p.pair q) (fun n => (f n).pair (g n)) where
 nn n z:=mul_nonneg (hp.nn n z) (hq.nn n z)
 le n z:=mul_le_mul (hp.le n z) (hq.le n z) (hq.nn n z) ((hp.nn n z).trans (hp.le n z))
 lim z:=(hp.lim z).mul (hq.lim z)
lemma pair_double {ι:Type} [Fintype ι] (p q:ι → Profile):
  (∑ i,p i).pair (∑ j,q j) = ∑ i, ∑ j,(p i).pair (q j):=by
 apply Profile.ext; intro z
 simp only [sum_apply,pair_apply]
 rw [Finset.sum_mul]
 simp only [Finset.mul_sum]
end Profile
namespace Tape.Pack
open Amplification
variable {ι:Type} {F:Level}
def overlap (z:TimeAxis) (j:ℕ+) (p q:Profile):ℝ:=
 (p.pair (q.right (z^(j:ℤ))⁻¹)).nu
lemma sheet_injective {L x s:ℝ} (pos:0<L)
  {k k':ℤ}
  (h:s-k*L∈Ico x (x+L)) (h':s-k'*L∈Ico x (x+L)):
  k=k':=by
 rw [← zsmul_eq_mul] at h h'
 exact (existsUnique_sub_zsmul_mem_Ico pos s x).unique h h'
private lemma matchSheets {p q:Profile} {x:ℝ} (k k':ℤ) (z:TimeAxis) (pos:0<z.t)
  (hp:On p (Ico x (x+z.t))) (hq:On q (Ico x (x+z.t))):
  HasSum (fun j => overlap z j (p.right (z^k)) (q.right (z^k')))
   (if k<k' then (z^k).R*(p.pair q).nu else 0):=by
 have van (j:ℕ+) (ne:k+j≠k'):
   overlap z j (p.right (z^k)) (q.right (z^k'))=0:=by
  rw [overlap,Profile.right_right]
  refine Eq.trans (congrArg Profile.nu ?_) Profile.nu_zero
  apply Profile.ext; intro s
  rw [Profile.zero_apply,Profile.pair_apply,Profile.right_apply,Profile.right_apply]
  by_contra nzero
  obtain ⟨h,h'⟩:=mul_ne_zero_iff.mp nzero
  apply ne
  rw [← eq_sub_iff_add_eq]
  exact sheet_injective pos (s:=s.t) (x:=x)
   (by simpa [sub_eq_add_neg] using hp _ h)
   (by simpa [sub_eq_add_neg,add_mul] using hq _ h')
 split
 · rename_i lt
   obtain ⟨j,hj⟩ : ∃ j:ℕ+, k+j=k':=by
    refine ⟨⟨(k'-k).toNat,by omega⟩, ?_⟩
    change k+((k'-k).toNat:ℤ)=k'
    omega
   have val:overlap z j (p.right (z^k)) (q.right (z^k')) =
     (z^k).R*(p.pair q).nu:=by
    rw [overlap,Profile.right_right, ← hj,zpow_add,mul_inv_cancel_right]
    exact Profile.nu_right (p.pair q) _
   rw [← val]
   refine hasSum_single j fun i ne => van _ (fun e => ne ?_)
   have:=add_left_cancel (e.trans hj.symm)
   exact_mod_cast this
 · rename_i ge
   exact hasSum_zero.congr_fun fun j => van j (fun e => ge (e ▸ lt_add_of_pos_right _ (by positivity)))
structure Sheets (F:Level) (z:TimeAxis) (p:ι → Profile) where
 x:ℝ
 s:Finset ℤ
 le (k:s):(k:ℤ)≤0
 f:ι×(s:Type) → Profile
 phase (j):(f j).Phase F
 window (j):On (f j) (Ico x (x+z.t))
 eq (i):p i = ∑ k:s,(f (i,k)).right (z^(k:ℤ))
namespace Sheets
variable {p:ι → Profile} {z:TimeAxis} (S:Sheets F z p)
abbrev Index:=ι×(S.s:Type)
def k (j:S.Index):ℤ:=j.2
lemma mu (i):(p i).mu = ∑ k:S.s,(S.f (i,k)).mu:=by
 rw [S.eq]
 simp
lemma le_right (i) (k:S.s):(S.f (i,k)).right (z^(k:ℤ))≤p i:=
 (S.eq i).symm ▸ Finset.single_le_sum (f:=fun k:S.s =>
  (S.f (i,k)).right (z^(k:ℤ))) (fun _ _ => ((S.phase _).right _).nonneg)
  (Finset.mem_univ k)
variable [Fintype ι]
lemma score (pos:0<z.t):
  HasSum (fun j => overlap z j (∑ i,p i) (∑ i,p i)) (∑ a, ∑ b,
   if S.k a<S.k b then (z^S.k a).R*((S.f a).pair (S.f b)).nu else 0):=by
 have h : ∑ i,p i = ∑ a,(S.f a).right (z^S.k a):=by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ => S.eq i)
 rw [h]
 simp only [overlap,Profile.right_sum,Profile.pair_double,Profile.nu_sum]
 exact hasSum_sum fun a _ => hasSum_sum fun b _ =>
  matchSheets (S.k a) (S.k b) z pos (S.window a) (S.window b)
end Sheets
private lemma clip {p:Profile} (hp:p.Phase F) {x y:ℝ} (xy:x<y):
  ∃ q:Profile,q.Phase F ∧ ∀ u,q u=if u.t∈Ico x y then p u else 0:=by
 let c (g:F.G):TimeCell:=⟨F,g,x,y,xy⟩
 let B := ∑ g,(c g).profile
 have hg (g):(c g).profile.Phase F:=
  ⟨(c g).profile_nonneg,(c g).compact_profile,(c g).atLevel_profile,(c g).bv_profile⟩
 have hB:B.Phase F := .sum fun g _ => hg g
 obtain ⟨C,hC⟩:=p.bounded
 have hc:=(abs_nonneg _).trans (hC 1)
 refine ⟨p⊓C•B,hp.inf (hB.smul hc), ?_⟩
 intro u
 rw [Profile.inf_apply,Profile.smul_apply]
 simp only [B,Profile.sum_apply]
 rw [Finset.sum_eq_single_of_mem (F.res u.g) (Finset.mem_univ _)]
 · split
   · rename_i h
     rw [TimeCell.profile_apply_of_mem _ ⟨h,rfl⟩,mul_one]
     exact inf_eq_left.mpr ((le_abs_self _).trans (hC u))
   · rename_i h
     rw [TimeCell.profile_apply_of_notMem _ (fun hm => h hm.1),mul_zero]
     exact inf_eq_right.mpr (hp.nonneg _)
 · exact fun g _ n => TimeCell.profile_apply_of_notMem _ (fun hm => n hm.2.symm)
variable [Fintype ι]
lemma sheets (z:TimeAxis) (pos:0<z.t)
  {p:ι → Profile} (hp : ∀ i,(p i).Phase F):Nonempty (Sheets F z p):=by
 choose c hc using fun i => (hp i).compact
 obtain ⟨x,hx⟩:=Finite.exists_le c
 obtain ⟨n,hn⟩:=exists_int_lt ((-x-(x+z.t))/z.t)
 let s:=Finset.Icc n 0
 choose f hf he using fun j:ι×(s:Type) =>
  clip ((hp j.1).right (z^(j.2:ℤ))⁻¹) (lt_add_of_pos_right x pos)
 refine ⟨x,s,fun k => (Finset.mem_Icc.mp k.2).2,f,hf, ?_, ?_⟩
 · intro j u hu
   by_contra no
   exact hu (by rw [he,ite_eq_right no])
 · intro i
   apply Profile.ext; intro u
   have val (k:s):(f (i,k)).right (z^(k:ℤ)) u =
     if u.t-(k:ℤ)*z.t∈Ico x (x+z.t) then p i u else 0:=by
    rw [Profile.right_apply,he,Profile.right_apply]
    simp [sub_eq_add_neg]
   rw [Profile.sum_apply]
   simp_rw [val]
   by_cases hu:p i u=0
   · simp [hu]
   obtain ⟨k,hk⟩:=(existsUnique_sub_zsmul_mem_Ico pos u.t x).exists
   rw [zsmul_eq_mul] at hk
   have kt:k∈s:=by
    obtain ⟨ux,xu⟩:=abs_le.mp ((hc i u hu).trans (hx i))
    have lo:(n:ℝ)≤k:=
     hn.le.trans ((div_le_iff₀ pos).mpr (by linarith only [hk.2,ux]))
    have hi:(k:ℝ)≤0:=
     le_of_mul_le_mul_right (by linarith only [hk.1,xu]:(k:ℝ)*z.t≤0*z.t) pos
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
   rw [Finset.sum_eq_single_of_mem (⟨k,kt⟩:(s:Type)) (Finset.mem_univ _),ite_eq_left hk]
   exact fun m _ ne => ite_eq_right (fun hm => ne (Subtype.ext (sheet_injective pos hm hk)))
end Tape.Pack
end BSD.P2
end
namespace BSD.P7
section
open Arch NumberField
variable {p:Plan} {n:ℕ}
namespace Plan
variable (p n)
abbrev V:=Fin p.r → (p.W (p.M n))
abbrev Xraw:=Fin p.u → (p.W (p.b n))
abbrev Xlo := ∀ i,p.W (p.tail n i)
abbrev Xhi := ∀ i,p.W (p.e n i)
abbrev Xs:=p.Xlo n×p.Xhi n
def split:p.Xraw n ≃ p.Xs n:=
 (Equiv.piCongrRight (fun i => (p.rowGen n i).split (p.tail_add n i))).trans
  ⟨fun f => (fun i => (f i).1,fun i => (f i).2),fun x i => (x.1 i,x.2 i),
   fun _ => rfl,fun _ => rfl⟩
abbrev Active:=(p.V n)×p.Xs n×p.Xraw n
def T:=p.r*p.M n+2*p.u*p.b n
def hiSum := ∑ i,p.e n i
abbrev Strings:=p.Active n×p.W (p.s n)
lemma card_x:Nat.card (p.Xraw n)=p.q^(p.u*p.b n):=by
 rw [Nat.card_fun,Nat.card_fin,p.card,pow_mul']
lemma card_active:Nat.card (p.Active n)=p.q^p.T n:=by
 rw [Nat.card_prod,Nat.card_prod, ← Nat.card_congr (p.split n),card_x,
  Nat.card_fun,Nat.card_fin,p.card, ← pow_mul', ← pow_add, ← pow_add,
  ← two_mul, ← mul_assoc]
 rfl
lemma card_strings:Nat.card (p.Strings n)=p.q^(p.T n+p.s n):=by
 rw [Nat.card_prod,card_active,p.card,pow_add]
lemma b_le_T:p.b n≤p.T n:=by
 exact (Nat.le_mul_of_pos_left (p.b n) (mul_pos (by decide) p.u_pos)).trans (Nat.le_add_left ..)
lemma hi_tail:p.hiSum n + ∑ i,p.tail n i=p.u*p.b n:=by
 rw [add_comm,hiSum, ← Finset.sum_add_distrib]
 simp [tail_add]
lemma free_aux:p.free n+(p.hiSum n+p.u*p.b n +
  p.r*(p.M n-p.low n))=p.T n:=by
 rw [T, ← Nat.sub_add_cancel (p.low_le_M n),Nat.add_sub_cancel,Nat.mul_add,free]
 linear_combination p.hi_tail n
end Plan
variable {Y Z:Type}
namespace Source
variable (S:Source p n Y) (y:Fin p.N×Y)
  (w:p.W (p.b n) → Equiv.Perm (p.Xs n))
  (a:p.Xraw n)
def m (v:(p.V n)):(p.W (p.b n)):=
 p.red (p.b_le_M n) (S.pick y ⬝ᵥ v)
def o (v:(p.V n)):(p.V n):=
 v-p.wd (p.M n) ((p.main n).rep (S.m y v))•S.col y
lemma m_o (v:(p.V n)):S.m y (S.o y v)=0:=by
 unfold o m
 rw [dotProduct_sub,dotProduct_smul,S.pick_dot,smul_eq_mul,mul_one,map_sub,
  Radix.red_wd,Radix.Gen.wd_rep,sub_self]
lemma m_add_col (x:(p.V n)) (hx:S.m y x=0) (i:(p.W (p.b n))):
  S.m y (x+p.wd (p.M n) ((p.main n).rep i)•S.col y)=i:=by
 unfold m at *
 rw [dotProduct_add,dotProduct_smul,S.pick_dot,smul_eq_mul,mul_one,map_add,
  hx,zero_add,Radix.red_wd,Radix.Gen.wd_rep]
def report (d:p.Active n):p.Active n:=
 (S.o y d.1,w (S.m y d.1) d.2.1,d.2.2-S.m y d.1•a)
def decode (d:p.Active n) (i:(p.W (p.b n))):p.Active n:=
 (d.1+p.wd (p.M n) ((p.main n).rep i)•S.col y,(w i).symm d.2.1,d.2.2+i•a)
lemma decode_report (d:p.Active n):
  S.decode y w a (S.report y w a d) (S.m y d.1)=d:=by
 simp only [decode,report,o,Equiv.symm_apply_apply,sub_add_cancel]
lemma report_decode (d:p.Active n) (ho:S.m y d.1=0) (i:(p.W (p.b n))):
  S.report y w a (S.decode y w a d i)=d:=by
 simp only [report,decode,o,m_add_col _ _ _ ho,Equiv.apply_symm_apply,add_sub_cancel_right]
def reportFiber (d:p.Active n):
  {d' // S.report y w a d=S.report y w a d'} ≃ (p.W (p.b n)) where
 toFun d':=S.m y d'.val.1
 invFun i:=
  ⟨S.decode y w a (S.report y w a d) i,
   (report_decode S y w a (S.report y w a d) (m_o S y d.1) i).symm⟩
 left_inv d':=Subtype.ext (by obtain ⟨d',eq⟩:=d'; dsimp; rw [eq,decode_report])
 right_inv i:=m_add_col _ _ _ (m_o _ _ _) i
def observe:Obs (p.Active n):=
 Obs.ofFun (S.report y w a) (p.q^p.b n) (fun d => by
  rw [Nat.card_congr (S.reportFiber y w a d),p.card])
lemma observe_rel (d d':p.Active n):
  S.observe y w a d d' ↔ S.report y w a d=S.report y w a d':=Iff.rfl
lemma observe_digits:(S.observe y w a).Digits p.q (p.T n-p.b n):=by
 apply Obs.digits_ofFun
 rw [← pow_add,Nat.add_sub_of_le (p.b_le_T n),p.card_active]
def raw (m:(p.W (p.b n))) (i:Fin p.u):𝓞 p.E:=cut (S.wt y i*embed ((p.main n).rep m))
def refShift (m:(p.W (p.b n))):Equiv.Perm (p.Xs n):=
 (p.split n).symm.trans ((Equiv.subRight (p.wd _∘S.raw y m)).trans (p.split n))
def reference:=S.observe y (S.refShift y) 0
variable (t:Fin p.u → Arch p.E)
def boost (m:(p.W (p.b n))) (i):=cut (t i*embed ((p.main n).rep m))
def delta (m:(p.W (p.b n))):p.Xs n:=
 (fun i => p.wd _ (S.raw y m i),fun i => p.wd _ (boost t m i))
def slide (m:(p.W (p.b n))):Equiv.Perm (p.Xs n):=
 Equiv.subRight (S.delta y t m)
def stage:=S.observe y (S.slide y t) 0
lemma stage_rel (d d':p.Active n):
  S.stage y t d d' ↔
   S.o y d.1=S.o y d'.1 ∧
   d.2.1-S.delta y t (S.m y d.1)=d'.2.1-S.delta y t (S.m y d'.1) ∧
   d.2.2=d'.2.2:=by
 simp only [stage,observe_rel,report,smul_zero,sub_zero,Prod.mk.injEq]
 rfl
def target (i:Fin p.u):Arch p.E:=
 S.wt y i/(p.rowGen n i).arch
def initial:=S.stage y 0
def finish:=S.stage y (S.target y)
lemma initial_digits:(S.initial y).Digits p.q (p.T n-p.b n):=S.observe_digits _ _ _
lemma initial_aux {d d':p.Active n} (h:S.initial y d d'):
  d.2.1.2=d'.2.1.2∧d.2.2=d'.2.2:=by
 obtain ⟨_,h,k⟩:=(S.stage_rel ..).mp h
 exact ⟨by simpa [delta,boost] using congrArg Prod.snd h,k⟩
end Source
def Plan.hide (p:Plan) (n):=
 (p.standard (p.short n)).split (p.short_add n)
namespace Near
variable [Fintype Y] [Fintype Z] {S:Source p n Y}
  {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
  (G:Near S g) (y:Fin p.N×Y)
def spare:=S.observe y (S.refShift y) (G.spread.aug y)
def file (d:p.Active n):=
 (S.report y (S.refShift y) (G.spread.aug y) d,(p.hide n (S.m y d.1)).2)
def fileFiber (d:p.Active n):
  {d' // G.file y d=G.file y d'} ≃ p.W (p.short n):=
 Equiv.ofBijective (fun d' => (p.hide n (S.m y d'.val.1)).1) (by
  let e:=(S.reportFiber y (S.refShift y) (G.spread.aug y) d).trans (p.hide n)
  constructor
  · rintro ⟨x,hx⟩ ⟨z,hz⟩ he
    have r:=e.injective (a₁:=⟨x,congrArg Prod.fst hx⟩) (a₂:=⟨z,congrArg Prod.fst hz⟩)
     (Prod.ext he (by have k:=congrArg Prod.snd (hx.symm.trans hz); exact k))
    exact Subtype.ext (Subtype.mk.inj r)
  · intro i
    obtain ⟨⟨x,hx⟩,h⟩:=e.surjective (i,(G.file y d).2)
    exact ⟨⟨x,Prod.ext hx (by have k:=congrArg Prod.snd h.symm; exact k)⟩,congrArg Prod.fst h⟩)
def ideal:Obs (p.Active n):=
 Obs.ofFun (G.file y) (p.q^p.short n) (fun d => by
  rw [Nat.card_congr (G.fileFiber y d),p.card])
lemma ideal_rel (d d':p.Active n):
  G.ideal y d d' ↔ G.file y d=G.file y d':=Iff.rfl
end Near
end
namespace Transport
section
open NumberField Arch
def Close (p:Plan) (n:ℕ) {α:Type} (o o':Obs α):Prop:=
 o.ListBound o' (p.cap n)∧o'.ListBound o (p.cap n)
lemma Close.symm {p:Plan} {n:ℕ} {α:Type} {o o':Obs α}
  (h:Close p n o o'):Close p n o' o:=⟨h.2,h.1⟩
lemma Close.fst {p:Plan} {n:ℕ} {α β:Type} {o o':Obs α}
  (h:Close p n o o'):Close p n (o.fst (β:=β)) o'.fst:=⟨h.1.fst,h.2.fst⟩
variable {p:Plan} {n:ℕ}
lemma close_pair {α β ι:Type} [AddCommGroup β] [Fintype ι] {o o':Obs α}
  (f g:α → β)
  (hf : ∀ a b,o a b ↔ f a=f b) (hg : ∀ a b,o' a b ↔ g a=g b)
  (err:ι → β) (card:Fintype.card ι≤p.cap n)
  (he : ∀ a, ∃ i,f a-g a=err i):
  Close p n o o':=by
 classical
 constructor
 · apply Obs.listBound_of_cover _ _ _ f (fun a b => (hf a b).mpr)
   intro a
   refine ⟨Finset.univ.image (fun i => err i+g a),Finset.card_image_le.trans card, ?_⟩
   intro b hb
   obtain ⟨i,hi⟩:=he b
   exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [(hg _ _).mp hb, ← hi,sub_add_cancel]⟩
 · apply Obs.listBound_of_cover _ _ _ g (fun a b => (hg a b).mpr)
   intro a
   refine ⟨Finset.univ.image (fun i => f a-err i),Finset.card_image_le.trans card, ?_⟩
   intro b hb
   obtain ⟨i,hi⟩:=he b
   exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [(hf _ _).mp hb, ← hi,sub_sub_cancel]⟩
abbrev Carry (p:Plan) (n:ℕ) := ↥(box p.E (p.radius n))
abbrev Box (p:Plan) (n:ℕ):=Fin p.u → Carry p n
lemma card_carry:Fintype.card (Carry p n)≤p.cap n:=by
 rw [Fintype.card_coe]; exact p.box_le_cap n
lemma card_box:Fintype.card (Box p n×Box p n)≤p.cap n:=by
 rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe, ← pow_add,
  ← two_mul]
 exact Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos p.q) _)
lemma card_box_single:Fintype.card (Box p n)≤p.cap n:=
 (Fintype.card_le_of_injective (fun i => (i,i)) (fun _ _ h => congrArg Prod.fst h)).trans card_box
lemma cut_B (good:p.Good n) (a:Arch p.E) : ‖embed (cut a)-a‖ ≤ (p.B n):=
 (cut_le _ a).trans good.apron
lemma rep_B (good:p.Good n) (x:(p.W (p.b n))) : ‖embed ((p.main n).rep x)/(p.main n).arch‖ ≤ (p.B n):=
 ((p.main n).norm_rep x).trans good.apron
lemma fits (good:p.Good n):10*(p.B n)^2≤p.radius n:=by
 calc
  _≤(p.B n)^3:=by rw [pow_succ' _ 2]; gcongr; linarith [good.B]
  _≤_:=pow_le_pow_right₀ (p.one_le_B n) (by have:=p.u_pos; omega)
private lemma split_carry (good:p.Good n) {l s e:ℕ} (hl:s+e=l)
  (D:p.Gen s) (hd : ‖D.arch⁻¹‖ ≤ (p.B n))
  (x:p.W l) (a:Arch p.E):
  ∃ j:Carry p n,
   D.split hl (x-p.wd l (cut a)) -
    (D.split hl x-(p.wd s (cut a),p.wd e (cut (a/D.arch)))) =
     (0,p.wd e j):=by
 obtain ⟨c,h,hh⟩:=D.high_add_small hl.le x (-cut a)
 rw [map_neg, ← sub_eq_add_neg] at h
 refine ⟨⟨c+cut (a/D.arch),mem_box.mpr ?_⟩, ?_⟩
 · have he : ‖(embed (cut a)-a)*D.arch⁻¹‖ ≤ (p.B n)^2:=
    (norm_mul_le ..).trans (by rw [sq]; exact mul_le_mul (cut_B good a) hd (norm_nonneg _) (p.B_pos n).le)
   rw [show embed (c+cut (a/D.arch))=(embed c-embed (-cut a)/D.arch) +
     (embed (cut (a/D.arch))-a/D.arch)-(embed (cut a)-a)*D.arch⁻¹ by
    rw [map_add,map_neg]; simp only [div_eq_mul_inv]; ring]
   apply (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add hh (cut_B good _))) he).trans ?_)
   exact le_trans (by nlinarith only [good.apron,good.B]) (fits good)
 · apply Prod.ext
   · simp [D.split_apply]
   · simp [D.split_apply,h]
variable {Y Z:Type}
private lemma refdelta (good:p.Good n) (S:Source p n Y) (y:Fin p.N×Y)
  (m:(p.W (p.b n))) (x:p.Xs n):
  ∃ j:Box p n,S.refShift y m x-S.slide y (S.target y) m x =
   (0,fun i => p.wd _ (j i)):=by
 obtain ⟨z,rfl⟩:=(p.split n).surjective x
 let a (i):=S.wt y i*embed ((p.main n).rep m)
 have he (i):cut (a i/(p.rowGen n i).arch) =
   Source.boost (S.target y) m i:=by
  unfold Source.boost Source.target a
  simp only [div_eq_mul_inv,mul_right_comm]
 choose j hj using fun i =>
  split_carry good (p.tail_add n i) _ (good.rb i) (z i) (a i)
 simp_rw [he] at hj
 refine ⟨j, ?_⟩
 rw [Source.refShift,Equiv.trans_apply,Equiv.symm_apply_apply]
 apply Prod.ext
 · exact funext fun i => (Prod.ext_iff.mp (hj i)).1
 · exact funext fun i => (Prod.ext_iff.mp (hj i)).2
lemma close_reference (good:p.Good n) (S:Source p n Y) (y:Fin p.N×Y):
  Close p n (S.finish y) (S.reference y):=by
 apply Close.symm
 apply close_pair (S.report y (S.refShift y) 0) (S.report y (S.slide y (S.target y)) 0)
  (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  (fun j:Box p n => (0,(0,fun i => p.wd _ (j i)),0)) card_box_single
 intro d
 obtain ⟨j,h⟩:=refdelta good S y (S.m y d.1) d.2.1
 exact ⟨j,by simp [Source.report,h]⟩
namespace Shear
def val (x:(p.W (p.b n))):=embed ((p.main n).rep x)
def scale (k:Box p n) (i:(Fin p.u)):=(p.main n).arch*embed (k i)
private lemma carry (good:p.Good n) (w:Arch p.E) (hw : ‖w‖ ≤ (p.B n))
  (m x y:(p.W (p.b n))) (hy:y=x-p.wd _ (cut (w*val m))):
  ∃ k:Carry p n, ‖val y-val x+val m*w-(p.main n).arch*embed k‖ ≤ (p.B n):=by
 have dvd:(p.main n).val∣(p.main n).rep y-(p.main n).rep x+cut (w*val m):=by
  apply (p.main n).assoc.dvd.trans (p.wd_eq_zero.mp ?_)
  rw [map_add,map_sub,Radix.Gen.wd_rep,Radix.Gen.wd_rep,hy]
  abel
 obtain ⟨k,hk⟩:=dvd
 have h : ‖val y-val x+val m*w-(p.main n).arch*embed k‖ ≤ (p.B n):=by
  rw [Radix.Gen.arch, ← map_mul, ← hk,map_add,map_sub, ← val, ← val, add_sub_add_left_eq_sub,mul_comm,norm_sub_rev]

  exact cut_B good _
 refine ⟨⟨k,mem_box.mpr ?_⟩,h⟩
 let a:=val y-val x+val m*w-(p.main n).arch*embed k
 have e:embed k=val y/(p.main n).arch-val x/(p.main n).arch +
   val m/(p.main n).arch*w-a*(p.main n).arch⁻¹:=by
  unfold a
  funext j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.div_apply,Pi.inv_apply]
  field_simp [(p.main n).arch_ne j]
  ring
 rw [e]
 have mul {x y:Arch p.E} (hx : ‖x‖ ≤ (p.B n)) (hy : ‖y‖ ≤ (p.B n)) : ‖x*y‖ ≤ (p.B n)*(p.B n):=
  (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (p.B_pos n).le)
 calc
  _≤(p.B n)+(p.B n)+(p.B n)*(p.B n)+(p.B n)*(p.B n):=(norm_sub_le ..).trans (add_le_add
   ((norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans
    (add_le_add (rep_B good y) (rep_B good x))) (mul (rep_B good m) hw)))
   (mul h good.mb))
  _≤10*(p.B n)^2:=by nlinarith only [good.B]
  _≤_:=fits good
private lemma error (good:p.Good n) (A w x y z:(Fin p.u) → Arch p.E) (m:(p.W (p.b n))) (v:(𝓞 p.E))
  (hA : ∀ i, ‖A i‖ ≤ p.sh n) (hv : ‖(A ⬝ᵥ w-embed v)*(p.main n).arch‖ ≤ 1)
  (hx : ∀ i, ‖y i-x i+val m*w i-z i‖ ≤ (p.B n)):
  ‖embed (cut (A ⬝ᵥ y)-cut (A ⬝ᵥ x)+(p.main n).rep m*v-cut (A ⬝ᵥ z))‖ ≤ p.radius n:=by
 have b:=p.B_pos n
 have sh:1≤p.sh n:=one_le_pow₀ (p.one_le_B n)
 have hs:=zero_le_one.trans sh
 have h₁ : ‖A ⬝ᵥ (y-x+val m•w-z)‖ ≤ (p.B n)*(p.sh n*(p.B n)):=by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ =>
   (norm_mul_le ..).trans (mul_le_mul (hA i) (hx i) (norm_nonneg _) hs))).trans
  simpa using mul_le_mul_of_nonneg_right good.u (mul_nonneg hs b.le)
 rw [dotProduct_sub,dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h₁
 have h₂ : ‖val m*(A ⬝ᵥ w-embed v)‖ ≤ (p.B n):=by
  rw [show val m*(A ⬝ᵥ w-embed v)=val m/(p.main n).arch*((A ⬝ᵥ w-embed v)*(p.main n).arch) by
   funext j; simp only [Pi.mul_apply,Pi.div_apply]; field_simp [(p.main n).arch_ne j]]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (rep_B good m))
 rw [map_sub,map_add,map_sub,map_mul, ← val]
 have sub {x y:Arch p.E} {a b} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x-y‖ ≤ a+b:=
  (norm_sub_le ..).trans (add_le_add hx hy)
 have h:=sub (sub h₁ h₂)
  (sub (cut_B good (A ⬝ᵥ z)) (sub (cut_B good (A ⬝ᵥ y)) (cut_B good (A ⬝ᵥ x))))
 rw [mul_sub] at h
 apply le_trans (b:=(p.B n)*(p.sh n*(p.B n))+(p.B n)+((p.B n)+((p.B n)+(p.B n))))
 · exact le_trans (congrArg norm (by abel)).le h
 calc
  _≤p.sh n*(10*(p.B n)^2):=by
   nlinarith only [good.B,mul_le_mul_of_nonneg_right sh (sq_nonneg (p.B n))]
  _≤p.sh n*(p.B n)^3:=by rw [pow_succ' _ 2]; gcongr; linarith [good.B]
  _≤_:=by
   rw [Plan.sh, ← pow_add]
   exact pow_le_pow_right₀ (p.one_le_B n) (by have:=p.u_pos; omega)
end Shear
variable [Fintype Y] [Fintype Z] {S:Source p n Y}
  {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
  (G:Near S g) (z:Z) (y:Fin p.N×Y)
namespace Shear
def raw (x:(Fin p.u) → Arch p.E) (i:(Fin p.u)):(𝓞 p.E):=cut (G.A z i ⬝ᵥ x)
def map (x:p.Xraw n):=
 G.change z (p.wd _∘raw G z (val∘x))
def perm:Equiv.Perm (p.Active n) where
 toFun a:=(a.1,a.2.1,a.2.2-map G z ((p.split n).symm a.2.1))
 invFun a:=(a.1,a.2.1,a.2.2+map G z ((p.split n).symm a.2.1))
 left_inv _:=by simp
 right_inv _:=by simp
def err (e:Box p n×Box p n):=
 G.change z (fun i => p.wd _ (raw G z (scale e.1) i+e.2 i))
private lemma adjustment (good:p.Good n) (hy:0<g.f y (0,z))
  (m:(p.W (p.b n))) (x xb:p.Xraw n) (hx:xb=x-p.wd _∘S.raw y m):
  ∃ e,map G z xb-map G z x+m•G.spread.aug y=err G z e:=by
 obtain ⟨v,hchange,hv⟩:=G.shear _ _ hy
 choose k hk using fun j => carry good _ (S.wt_le y j) m (x j) (xb j) (by rw [hx]; rfl)
 let r i:=raw G z (val∘xb) i-raw G z (val∘x) i +
  (p.main n).rep m*v i-raw G z (scale k) i
 have hr i : ‖embed (r i)‖ ≤ p.radius n:=
  error good _ _ (val∘x) (val∘xb) (scale k) m _ (G.bound z i) (hv i) hk
 refine ⟨(k,fun i => ⟨r i,mem_box.mpr (hr i)⟩), ?_⟩
 rw [← hchange, ← map_smul,map,map, ← map_sub, ← map_add,err]
 apply congrArg (G.change z)
 funext i
 simp [r]
def corrected (a:p.Active n):=
 (perm G z).symm (S.report y (S.refShift y) 0 (perm G z a))
lemma close (good:p.Good n) (hy:0<g.f y (0,z)):
  Close p n ((S.reference y).comap (perm G z)) (G.spare y):=by
 apply close_pair (corrected G z y) (S.report y (S.refShift y) (G.spread.aug y))
  (fun _ _ => (perm G z).symm.apply_eq_iff_eq.symm) (fun _ _ => Iff.rfl)
  (fun e => (0,0,err G z e)) card_box
 intro a
 let m:=S.m y a.1
 let xb:=S.refShift y m a.2.1
 let x:=(p.split n).symm a.2.1
 obtain ⟨e,he⟩:=adjustment G z y good hy m x ((p.split n).symm xb)
  (by simp [xb,x,Source.refShift])
 refine ⟨e, ?_⟩
 change (S.o y a.1,xb,a.2.2-map G z x-m•0+map G z ((p.split n).symm xb)) -
  (_,xb,a.2.2-m•_)=_
 simp [← he]
 abel
end Shear
lemma close_ideal:Close p n (G.spare y) (G.ideal y):=by
 apply Close.symm
 apply close_pair (G.file y)
  (fun d => (S.report y (S.refShift y) (G.spread.aug y) d,0))
  (G.ideal_rel y) (fun _ _ => by simp [Near.spare,Source.observe_rel])
  (fun i => (0,i))
 · rw [← Nat.card_eq_fintype_card,p.card]
   exact (Nat.pow_le_pow_right (NeZero.pos p.q) (min_le_left ..)).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (p.box_pos n) _))
 · simp [Near.file]
end
namespace Move
open Arch NumberField
variable {p:Plan} {n:ℕ} (i:Fin p.u)
def long (d:(p.Strings n)):(p.W ((p.s n)+(p.e n i))):=
 ((p.speed n).split rfl).symm (d.2,d.1.2.1.2 i)
def put (d:(p.Strings n)) (w:(p.W ((p.s n)+(p.e n i)))):(p.Strings n):=
 ((d.1.1,
  (d.1.2.1.1,Function.update d.1.2.1.2 i ((p.speed n).high (p.e n i) w)),
  d.1.2.2),
  p.red (Nat.le_add_right ..) w)
lemma long_put (d:(p.Strings n)) (w:(p.W ((p.s n)+(p.e n i)))):long i (put i d w)=w:=by
 rw [long,put]
 simp only [Function.update_self]
 exact ((p.speed n).split rfl).symm_apply_apply w
lemma put_long (d:(p.Strings n)):put i d (long i d)=d:=by
 have h:=((p.speed n).split rfl).apply_symm_apply (d.2,d.1.2.1.2 i)
 have h₁:(p.speed n).high (p.e n i) (long i d)=d.1.2.1.2 i:=(Prod.ext_iff.mp h).2
 have h₂:p.red (Nat.le_add_right ..) (long i d)=d.2:=(Prod.ext_iff.mp h).1
 simp [put,h₁,h₂]
lemma put_put (d:(p.Strings n)) (w w':(p.W ((p.s n)+(p.e n i)))):put i (put i d w) w'=put i d w':=by
 simp [put]
lemma put_v (d:(p.Strings n)) (w:(p.W ((p.s n)+(p.e n i)))):(put i d w).1.1=d.1.1:=rfl
def translate (f:(p.V n) → (p.W ((p.s n)+(p.e n i)))):Equiv.Perm (p.Strings n) where
 toFun d:=put i d (long i d+f d.1.1)
 invFun d:=put i d (long i d-f d.1.1)
 left_inv d:=by dsimp only; rw [put_put,long_put,put_v,add_sub_cancel_right,put_long]
 right_inv d:=by dsimp only; rw [put_put,long_put,put_v,sub_add_cancel,put_long]
lemma translate_apply (f:(p.V n) → (p.W ((p.s n)+(p.e n i)))) (d:(p.Strings n)):
  translate i f d=put i d (long i d+f d.1.1):=rfl
lemma translate_add (f g:(p.V n) → (p.W ((p.s n)+(p.e n i)))) (d:(p.Strings n)):
  translate i f (translate i g d)=translate i (g+f) d:=by
 simp only [translate_apply,put_put,long_put,put_v,add_assoc,Pi.add_apply]
lemma length_le:(p.s n)+(p.e n i)≤p.M n:=by
 rw [Plan.M,add_comm (p.s n)]
 exact Nat.add_le_add_right (p.e_le n i) _
variable {Y:Type} (S:Source p n Y) (y:Fin p.N×Y)
  (t:Fin p.u → Arch p.E) (L:p.V n) (J:𝓞 p.E)
def row (v:(p.V n)):(p.W ((p.s n)+(p.e n i))):=p.red (length_le i) (L ⬝ᵥ v)
def offset (v:(p.V n)):(p.W ((p.s n)+(p.e n i))):=
 row i L (S.o y v)-p.wd _ (J*(p.main n).rep (S.m y v))
def moved:Obs (p.Strings n):=
 (S.stage y t).fst.comap (translate i (offset i S y L J))
lemma moved_period (R:(p.V n)) (c:(𝓞 p.E)) (h:R ⬝ᵥ S.col y=p.wd _ c):
  moved i S y t (L-R) (J+c) =
   (moved i S y t L J).comap (translate i (-row i R)):=by
 have ho:offset i S y (L-R) (J+c) = -row i R+offset i S y L J:=by
  funext v
  simp only [offset,Pi.add_apply,Pi.neg_apply,row,Source.o,sub_dotProduct,dotProduct_sub,
   dotProduct_smul,smul_eq_mul,h,map_sub,map_mul,Radix.red_wd,map_add]
  ring
 apply Obs.ext; funext d d'; apply propext
 simp only [moved,ho,Obs.comap_rel,translate_add]
private lemma grid_error (τ:Arch p.E) (good:p.Good n)
  (h : ‖embed J/p.unit n-τ*(p.main n).arch‖ ≤ 4*(p.B n))
  (low:p.W (p.s n)) (m:(p.W (p.b n))):
  let v:=(p.main n).rep m
  let k:=cut (τ*embed v)
  let e:=(p.speed n).rep low-J*v+(p.speed n).val*k
  ‖embed e/(p.speed n).arch‖ ≤ (p.B n)+4*(p.B n)*(p.B n)+(p.B n):=by
 intro v k e
 have eq:embed e/(p.speed n).arch=embed ((p.speed n).rep low)/(p.speed n).arch -
   (embed J/p.unit n-τ*(p.main n).arch)*(embed v/(p.main n).arch) +
   (embed k-τ*embed v):=by
  unfold e
  rw [map_add,map_mul, ← Radix.Gen.arch,map_sub,map_mul,
   Plan.unit]
  funext j
  simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  field_simp [(p.main n).arch_ne j,(p.speed n).arch_ne j]
  ring
 rw [eq]
 apply (norm_add_le ..).trans (add_le_add ?_ (cut_B good _))
 exact (norm_sub_le ..).trans (add_le_add (((p.speed n).norm_rep low).trans good.apron)
  ((norm_mul_le ..).trans (mul_le_mul h (rep_B good m) (norm_nonneg _)
   (by have:=p.B_pos n; positivity))))
private lemma high_close (τ:Arch p.E) (good:p.Good n)
  (h : ‖embed J/p.unit n-τ*(p.main n).arch‖ ≤ 4*(p.B n))
  (low:p.W (p.s n)) (x:p.W (p.e n i)) (m:(p.W (p.b n))) (z:(p.W ((p.s n)+(p.e n i)))):
  let v:=(p.main n).rep m
  let k:=cut (τ*embed v)
  let u:=((p.speed n).split rfl).symm (low,x)
  ∃ j:Carry p n,
   (p.speed n).high (p.e n i) (u+(z-p.wd _ (J*v))) =
    (x-p.wd _ k)+(p.speed n).high (p.e n i) z+p.wd _ j:=by
 intro v k u
 let e:=(p.speed n).rep low-J*v+(p.speed n).val*k
 obtain ⟨y,hy⟩:=p.red_surj (Nat.le_add_left _ (p.s n)) x
 have hun:u=p.wd _ ((p.speed n).rep low)+p.wd _ (p.speed n).val*y:=by
  rw [← ((p.speed n).split (b:=(p.e n i)) rfl).injective.eq_iff,(p.speed n).split_join,hy]
  exact Equiv.apply_symm_apply _ _
 have eq:u+(z-p.wd _ (J*v)) =
   z+p.wd _ e+p.wd _ (p.speed n).val*(y-p.wd _ k):=by
  unfold e; rw [hun,map_add,map_sub,map_mul _ (p.speed n).val]; ring
 obtain ⟨j,hj,hj'⟩:=(p.speed n).high_add_small (b:=(p.e n i)) le_rfl z e
 refine ⟨⟨j,mem_box.mpr ?_⟩, ?_⟩
 · apply (norm_le_norm_sub_add ..).trans ((add_le_add hj' (grid_error J τ good h low m)).trans ?_)
   exact le_trans (by nlinarith only [good.apron,good.B]) (fits good)
 · rw [eq,(p.speed n).high_add_mul le_rfl,map_sub,hy,Radix.red_wd,hj]
   rw [add_comm _ (_-_), ← add_assoc]
def relabel (d:p.Active n):p.Active n:=
 (d.1,(d.2.1.1,d.2.1.2-Pi.single i ((p.speed n).high (p.e n i) (row i L d.1))),d.2.2)
lemma relabel_inj:Function.Injective (relabel i L):=by
 rintro ⟨_,⟨_,_⟩,_⟩ ⟨_,⟨_,_⟩,_⟩
 simp [relabel]
 rintro rfl
 simp
 exact fun a b' c => ⟨⟨a,b'⟩,c⟩
def adjusted (d:(p.Strings n)):=relabel i L
 (S.report y (S.slide y t) 0 (translate i (offset i S y L J) d).1)
lemma close (good:p.Good n) (ht:t i=0) (w:(Fin p.u) → Arch p.E)
  (hw : ∀ j,j≠i → t j=w j)
  (h : ‖embed J/p.unit n-w i*(p.main n).arch‖ ≤ 4*(p.B n)):
  Close p n (moved i S y t L J) (S.stage y w).fst:=by
 apply close_pair (adjusted i S y t L J) (fun d => S.report y (S.slide y w) 0 d.1)
  (fun _ _ => (relabel_inj i L).eq_iff.symm) (fun _ _ => Iff.rfl)
  (fun j:Carry p n => (0,(0,Pi.single i (p.wd _ j)),0)) card_carry
 intro d
 obtain ⟨j,hj⟩:=high_close i J (w i) good h d.2 (d.1.2.1.2 i) (S.m y d.1.1)
  (row i L (S.o y d.1.1))
 refine ⟨j, ?_⟩
 simp [adjusted,translate_apply,put,relabel,Source.report,Source.slide,Source.delta]
 apply Prod.ext
 · simp
 funext l
 by_cases hl:l=i
 · subst l
   simp only [Prod.snd_sub,Pi.sub_apply,Pi.single_eq_same,Function.update_self,long,
    offset,hj,Source.boost,ht,zero_mul,cut_zero,map_zero,sub_zero]
   abel
 · simp [hl,Source.boost,hw l hl]
end Move
namespace Shift
open Arch NumberField Cube
variable {p:Plan} {n:ℕ} {Y Z D:Type}
variable [Fintype D] (w:Grid (Arch p.E) D)
def stamp (p:Plan) (n:ℕ) (x:Arch p.E):=cut (x*p.unit n)
def schedule (S:Source p n Y) (i:(Fin p.u)) (t:(Fin p.N×Y) → (Fin p.u) → (Arch p.E)):
  Schedule (Arch p.E) D (Fin p.N×Y) (Obs (p.Strings n)) (p.V n) (𝓞 p.E):=
 ⟨w,stamp p n,fun y => Move.moved i S y (t y)⟩
lemma stamp_phase (x:(Arch p.E)) (c:𝓞 p.E):
  stamp p n (x+embed c/p.unit n)=stamp p n x+c:=by
 have e:embed c/p.unit n*p.unit n=embed c:=by
  funext j; exact div_mul_cancel₀ _ (p.unit_ne n j)
 rw [stamp,add_mul,e,cut_add]
 rfl
lemma stamp_close (good:p.Good n) (x:(Arch p.E)) : ‖embed (stamp p n x)/p.unit n-x‖ ≤ (p.B n):=by
 have e:embed (stamp p n x)/p.unit n-x =
   (embed (stamp p n x)-x*p.unit n)*(p.unit n)⁻¹:=by
  funext j
  simp only [Pi.sub_apply,Pi.div_apply,Pi.mul_apply,Pi.inv_apply]
  field_simp [p.unit_ne n j]
 rw [e]
 exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) good.unit).trans (cut_B good _))
variable [Fintype Y] [Fintype Z]
structure Compatible (p:Plan) (n:ℕ)
  (g:Bip (Fin p.N) (Fin 2) Y Z (p.farErr n))
  (A:Activation (Fin p.N×Y) (Obs (p.Strings n)))
  (L:Z → Activation (Fin p.N×Y) (Obs (p.Strings n))) (d e:ℝ):Prop where
 invariant (z:Z) (o o') (perm:Equiv.Perm (p.Strings n))
  (h : ∀ y,0<g.f y (0,z) → o y=Obs.comap (o' y) perm):
   (L z).C o=(L z).C o'
 distribution (o) (k:(Fin p.N×Y) ↪ ℝ ×ₗ ℕ):
  ∑ y, ∑ z, |marginal k ((L z).C o) y-g.f y (0,z)*marginal k (A.C o) y| ≤ d
 robustness (o o') (h : ∀ y,Close p n (o y) (o' y)):
  |A.C o Finset.univ-A.C o' Finset.univ| ≤ e
variable {S:Source p n Y} {g:Bip (Fin p.N) (Fin 2) Y Z (p.farErr n)}
  (G:Far S g)
  {A:Activation (Fin p.N×Y) (Obs (p.Strings n))}
  {L:Z → Activation (Fin p.N×Y) (Obs (p.Strings n))} {d e:ℝ}
  (i:Fin p.u)
def V (y:(Fin p.N×Y)) := ∑ z,g.f y (0,z)•G.ω i z y
def W (a:G.Phase) (y:(Fin p.N×Y)):=embed (G.per a y)/p.unit n
lemma cube_shift (s:G.Phase → UnitAddCircle) (y:(Fin p.N×Y)):
  ‖theta (W G) s y‖ ≤ 1:=by
 rw [theta,Finset.sum_apply]
 apply (norm_sum_le ..).trans (le_trans _ (G.per_le y))
 refine Finset.sum_le_sum (fun a _ => ?_)
 rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (rep_mem _).1]
 exact mul_le_of_le_one_left (norm_nonneg _) (rep_mem _).2.le
variable (compat:Compatible p n g A L d e)
include G compat
section
variable [MeasurableSpace (p.V n)] [MeasurableSingletonClass (p.V n)]
  (t:Fin p.N×Y → Fin p.u → Arch p.E)
lemma spans (z:Z):
  G.ω i z∈Submodule.span ℝ (W G '' {a | Function.Periodic ((schedule w S i t).smooth (L z)) (W G a)}):=by
 refine Submodule.span_mono (Set.image_mono ?_) (G.span i z)
 rintro a ⟨R,hR⟩
 apply (schedule w S i t).period _ _ (fun _ => -R)
 intro row J
 apply compat.invariant _ _ _ (Move.translate i (-Move.row i R))
 intro y hy
 change Move.moved i S y (t y) (row y + -R)
  (stamp p n (J y+embed (G.per a y)/p.unit n))=_
 rw [stamp_phase, ← sub_eq_add_neg]
 exact Move.moved_period _ _ _ _ _ _ _ _ (hR y hy)
end
variable [Nonempty D]
lemma step (good:p.Good n) (bound : ‖w.e.symm.toContinuousLinearMap‖ ≤ (p.B n))
  (hi:0<p.e n i)
  (t u:(Fin p.N×Y) → (Fin p.u) → (Arch p.E)) (ht : ∀ y,t y i=0)
  (hu : ∀ y,u y i=S.target y i)
  (same : ∀ y j,j≠i → t y j=u y j):
  |A.C (fun y => (S.stage y (t y)).fst) Finset.univ -
   A.C (fun y => (S.stage y (u y)).fst) Finset.univ| ≤
    2*(A.budget*w.deficit+e)+d*(w.lip*p.vel n):=by
 borelize (Arch p.E)
 let:MeasurableSpace (p.V n):=⊤
 let:MeasurableSpace (𝓞 p.E):=⊤
 have:Countable (𝓞 p.E):=(Arch.basis p.E).ints.injective.countable
 let s:=schedule w S i t
 have hs:Measurable s.stamp:=fun _ _ =>
  (cut_measurable _).preimage (show Measurable (fun x => x*p.unit n) from
   (continuous_id.mul continuous_const).measurable)
 have move : |bar (W G) (s.smooth A) (V G i)-bar (W G) (s.smooth A) 0| ≤
   d*(w.lip*p.vel n):=
  (s.smooth_nice A hs).motion (fun z => s.smooth_nice (L z) hs) _
   (s.direction A hs L _ _ _ _ _ (fun _ => rfl) (p.vel_pos n).le (G.ω_le i)
    compat.distribution)
   (spans w G i compat t)
 have endpoint (f:(Fin p.N×Y) → (Fin p.u) → (Arch p.E)) (he : ∀ y j,j≠i → t y j=f y j) (x:(Fin p.N×Y) → (Arch p.E))
   (hx : ∀ y, ‖x y-f y i*(p.main n).arch‖ ≤ (p.B n)):
   |bar (W G) (s.smooth A) x-A.C (fun y => (S.stage y (f y)).fst) Finset.univ| ≤
    A.budget*w.deficit+e:=by
  apply ((s.smooth_nice A hs).regular (W G)).endpoint
  intro q
  apply s.endpoint A hs
  intro r
  apply compat.robustness
  intro y
  let z:=x y+theta (W G) q y
  let c:=w.corner (r.1 y) z
  apply Move.close i S y (t y) (r.2 y) (stamp p n c) good (ht y) (f y) (he y)
  have hc : ‖c-z‖ ≤ (p.B n):=(w.corner_close ..).trans bound
  have hz : ‖z-x y‖ ≤ (p.B n):=by
   rw [show z-x y=theta (W G) q y by simp [z]]
   exact (cube_shift G q y).trans (p.one_le_B n)
  apply (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
  exact (add_le_add (stamp_close good c)
   ((norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add hc
    ((norm_sub_le_norm_sub_add_norm_sub _ (x y) _).trans (add_le_add hz (hx y)))))).trans
   (by linarith)
 have a:=endpoint t (fun _ _ _ => rfl) 0 (by simpa [ht] using fun _ => (p.B_pos n).le)
 have b:=endpoint u same (V G i) (fun y => by
  simpa only [V,hu,Source.target,div_eq_mul_inv,mul_right_comm] using G.kick i hi y)
 rw [abs_le] at a b move ⊢
 constructor <;> linarith only [a,b,move]
omit G compat [Fintype Y] in
lemma skip (hi:p.e n i=0) (t u:(Fin p.N×Y) → (Fin p.u) → (Arch p.E))
  (same : ∀ y j,j≠i → t y j=u y j) (y:(Fin p.N×Y)):
  S.stage y (t y)=S.stage y (u y):=by
 suffices h:S.delta y (t y)=S.delta y (u y) by
  apply Obs.ext; funext u v; apply propext; simp only [Source.stage_rel,h]
 funext m
 refine Prod.ext rfl (funext fun j => ?_)
 by_cases hj:j=i
 · subst j
   have:Subsingleton (p.W (p.e n i)):=by rw [hi]; infer_instance
   exact Subsingleton.elim ..
 · simp [Source.delta,Source.boost,same y j hj]
lemma transport (good:p.Good n) (bound : ‖w.e.symm.toContinuousLinearMap‖ ≤ (p.B n))
  (hd:0≤d) (he:0≤e):
  |A.C (fun y => (S.initial y).fst) Finset.univ -
   A.C (fun y => (S.finish y).fst) Finset.univ| ≤
    p.u*(2*(A.budget*w.deficit+e)+d*(w.lip*p.vel n)):=by
 let t (k:ℕ) (y) (j:(Fin p.u)):=if j.val<k then S.target y j else 0
 let f k:=A.C (fun y => (S.stage y (t k y)).fst) Finset.univ
 have hu:t p.u=S.target:=funext fun _ => funext fun j => ite_eq_left j.isLt
 have hz:t 0=0:=funext fun _ => funext fun j => ite_eq_right (Nat.not_lt_zero _)
 unfold Source.initial Source.finish
 simp_rw [← hu,show ∀ y:(Fin p.N×Y),S.stage y 0=S.stage y (t 0 y) by simp [hz]]
 rw [← Real.dist_eq, ← Finset.card_range p.u, ← nsmul_eq_mul, ← Finset.sum_const,Finset.card_range]
 apply dist_le_range_sum_of_dist_le (f:=f)
 intro k hk
 let i:(Fin p.u):=⟨k,hk⟩
 have same (y) (j:(Fin p.u)) (h:j≠i):t k y j=t (k+1) y j:=by
  unfold t
  split_ifs <;> try rfl
  all_goals have:i.val=k:=rfl; omega
 rcases (p.e n i).eq_zero_or_pos with hi | hi
 · have hf:f k=f (k+1):=by
    unfold f; simp only [skip (S:=S) i hi (t k) (t (k+1)) same]
   rw [hf,dist_self]
   have:=A.budget_nonneg
   have:=w.lip_nonneg
   have:=p.vel_pos n
   unfold Grid.deficit
   positivity
 · exact step w G i compat good bound hi _ _ (by simp [t,i]) (by simp [t,i]) same
end CurveBSD.BSD.P7.Transport.Shift
end
namespace CurveBSD.BSD.P7
open Plan
variable {p:Plan} {n:ℕ}
variable {Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Source p n Y} {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
def Near.InitialCert (_:Near S g):Prop:=
 ∃ (ι:Type) (_:Fintype ι) (_:DecidableEq ι)
   (base:Obs.DigitCode (p.Active n) ι p.q) (time:ι → ℕ)
   (sels:Option (Fin p.r) → Finset ι)
   (aux:Obs (p.Active n)) (rowObs:Fin p.r×Z → Obs (p.Active n)),
  Fintype.card ι=p.T n ∧
  (Pairwise (fun i j => Disjoint (sels i) (sels j))) ∧
  (sels none).card=p.hiSum n+p.u*p.b n ∧
  (∀ i,(sels (some i)).card=p.M n-p.low n) ∧
  Obs.DigitEncoded base time aux (sels none) ∧
  (∀ z,Obs.DigitEncoded base time (rowObs z) (sels (some z.1))) ∧
  (∀ y,aux.ListBound (S.initial y) 1) ∧
  (∀ y z,0<g.f y z → (rowObs z).ListBound (S.initial y) (p.cap n))
def Near.IdealCert (G:Near S g):Prop:=
 ∃ (ι:Type) (_:Fintype ι) (_:DecidableEq ι)
   (base:Obs.DigitCode (p.Active n) ι p.q) (time:ι → ℕ)
   (sels:Fin p.N → Finset ι),
  Fintype.card ι=p.T n ∧
  (Pairwise (fun i j => Disjoint (sels i) (sels j))) ∧
  (∀ i,(sels i).card=p.short n) ∧
  ∀ y,Obs.DigitEncoded base time (G.ideal y) (sels y.1)ᶜ
end CurveBSD.BSD.P7
noncomputable section
namespace CurveBSD.BSD.P7.Cert
section
variable {p:Radix} {d L m₀:ℕ} (G:p.Gen m₀)
lemma dvd_of_digits {x y : p.W L} {m : ℕ} (hm : m ≤ L) (h : ∀ j < m, G.digit x j = G.digit y j) :
  p.t L^m∣x-y:=by
 induction m with
 | zero => simp
 | succ m ih =>
   exact (G.digit_iff hm (ih (by omega) (fun j hj => h j (by omega)))).mp (h m (by omega))
abbrev Front (p:Radix) (d L:ℕ):=Fin d → p.W L
def tick (i:Fin d) (j:ℕ):=j*d+i.val
lemma tick_lt (i:Fin d) {j:ℕ} (hj:j<L):tick i j<L*d:=
 lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (by
  simpa [Nat.succ_mul] using Nat.mul_le_mul_right d (show j+1≤L from hj))
lemma tick_inj {i i':Fin d} {j j':ℕ} (h:tick i j=tick i' j'):
  i=i'∧j=j':=by
 rcases lt_trichotomy j j' with hj | rfl | hj
 · have:=tick_lt i hj; unfold tick at *; omega
 · unfold tick at *; omega
 · have:=tick_lt i' hj; unfold tick at *; omega
def Same (t:ℕ) (v w:Front p d L):Prop:=
 ∀ i j,j<L → tick i j<t → G.digit (v i) j=G.digit (w i) j
def Tri (f:Front p d L → Front p d L):Prop:=
 ∀ v w m,(∀ i,p.t L^m∣v i-w i) →
  ∀ i,p.t L^(m+1)∣(f v i-f w i)-(v i-w i)
lemma Tri.step {f:Front p d L → Front p d L} (hf:Tri f)
  {v w:Front p d L} (i:Fin d) {j t:ℕ} (hj:j<L) (ht:tick i j≤t)
  (h:Same G t v w):
  G.digit (f v i) j=G.digit (f w i) j ↔ G.digit (v i) j=G.digit (w i) j:=by
 have hv (k:Fin d):p.t L^j∣v k-w k:=
  dvd_of_digits G hj.le (fun a ha => h _ _ (ha.trans hj) ((tick_lt k ha).trans_le (by
   unfold tick at ht; omega)))
 have hdiff:=hf v w j hv i
 have hv':=(dvd_sub_left (hv i)).mp ((pow_dvd_pow _ (Nat.le_succ _)).trans hdiff)
 rw [G.digit_iff hj hv',G.digit_iff hj (hv i)]
 exact ⟨fun h => (dvd_sub_right h).mp hdiff,fun h => (dvd_sub_left h).mp hdiff⟩
lemma Tri.same {f:Front p d L → Front p d L} (hf:Tri f) (t:ℕ) (v w:Front p d L):
  Same G t (f v) (f w) ↔ Same G t v w:=by
 induction t with
 | zero => simp [Same]
 | succ t ih =>
   constructor
   · intro h i j hj ht
     have h':Same G t v w:=ih.mp (fun _ _ h₁ h₂ => h _ _ h₁ (by omega))
     exact (hf.step G i hj (by omega) h').mp (h i j hj ht)
   · intro h i j hj ht
     exact (hf.step G i hj ht.le h).mpr (h i j hj ht)
lemma Tri.injective {f:Front p d L → Front p d L} (hf:Tri f):Function.Injective f:=by
 intro v w h
 let G:=p.standard 0
 have hs:=(hf.same G (L*d) v w).mp (by simp [Same,h])
 exact funext fun i => G.eq_of_digit (fun _ hj => hs _ _ hj (tick_lt i hj))
abbrev Slot (d L:ℕ) (τ:Type):=(Fin d×Fin L)⊕τ
variable {τ α:Type}
def time (s:τ → ℕ):Slot d L τ → ℕ:=
 Sum.elim (fun ij => tick ij.1 ij.2.val) (fun k => L*d+s k)
lemma time_front (s:τ → ℕ) (i:Fin d) (j:Fin L) (k:Slot d L τ)
  (h:time s (.inl (i,j))=time s k):k = .inl (i,j):=by
 rcases k with ⟨⟨i',j'⟩⟩ | ⟨k⟩
 · obtain ⟨rfl,hj⟩:=tick_inj (i:=i) (i':=i') (j:=j.val) (j':=j'.val) h
   rw [Fin.ext hj]
 · have:=tick_lt i j.isLt
   change tick i j.val=L*d+s k at h
   omega
structure Frame (p:Radix) (α:Type) (d L:ℕ) (τ:Type) where
 front:α → Front p d L
 tail:α → τ → Fin p.q
 inj : ∀ a b,front a=front b → tail a=tail b → a=b
 card:Nat.card α=p.q^(d*L+Nat.card τ)
namespace Frame
variable (F:Frame p α d L τ)
def string (a:α):Slot d L τ → Fin p.q:=
 Sum.elim (fun ij => G.digit (F.front a ij.1) ij.2.val) (F.tail a)
variable [Fintype τ]
def code:Obs.DigitCode α (Slot d L τ) p.q:=
 Equiv.ofBijective (F.string G) (by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨fun a b h => F.inj a b ?_ ?_, ?_⟩
  · exact funext fun i => G.eq_of_digit (fun j hj => congrFun h (.inl (i,⟨j,hj⟩)))
  · exact funext fun k => congrFun h (.inr k)
  · simp [F.card,Slot,Nat.card_fun])
lemma code_inl (a:α) (i:Fin d) (j:Fin L):
  F.code G a (.inl (i,j))=G.digit (F.front a i) j.val:=rfl
lemma prefix_iff (s:τ → ℕ) (t:ℕ) (a b:α):
  (∀ i,time s i<t → F.code G a i=F.code G b i) ↔
   Same G t (F.front a) (F.front b) ∧ ∀ k,L*d+s k<t → F.tail a k=F.tail b k:=by
 constructor
 · intro h
   exact ⟨fun i j hj => h (.inl (i,⟨j,hj⟩)),fun k => h (.inr k)⟩
 · rintro ⟨hf,ht⟩ (⟨⟨i,j⟩⟩|⟨k⟩)
   · exact hf i j.val j.isLt
   · exact ht k
lemma prefix_tri (F':Frame p α d L τ) {f:Front p d L → Front p d L} (hf:Tri f)
  (he : ∀ a,F'.front a=f (F.front a))
  (s:τ → ℕ) (hs:F'.tail=F.tail∨s=0)
  (t:ℕ) (a b:α):
  (∀ i,time s i<t → F'.code G a i=F'.code G b i) ↔
   ∀ i,time s i<t → F.code G a i=F.code G b i:=by
 rcases hs with hs | rfl
 · rw [prefix_iff,prefix_iff,he,he,hf.same,hs]
 by_cases ht:L*d<t
 · have h (i:Slot d L τ):time 0 i<t:=by
    rcases i with ⟨⟨i,j⟩⟩|⟨k⟩
    · exact (tick_lt i j.isLt).trans ht
    · simpa [time]
   simp [h, ← funext_iff]
 · rw [prefix_iff,prefix_iff]
   simp [he,hf.same,ht]
end Frame
def slots (m:ℕ) (i:Fin d):Finset (Slot d L τ):=
 (Finset.univ.filter (fun j:Fin L => m≤j.val)).map
  ⟨fun j => Sum.inl (i,j),by intro j k h; simpa using h⟩
lemma mem_slots {m:ℕ} {i:Fin d} {k:Slot d L τ}:
  k∈slots m i ↔ ∃ j:Fin L,m≤j.val∧Sum.inl (i,j)=k:=by simp [slots] <;> rfl
lemma card_slots (m:ℕ) (i:Fin d):
  (slots m i:Finset (Slot d L τ)).card=L-m:=by
 rw [slots,Finset.card_map, ← Nat.card_Ico m L]
 refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
 · intro j hj
   exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,j.isLt⟩
 · exact fun _ _ _ _ => Fin.ext
 · intro n hn
   obtain ⟨hle,hlt⟩:=Finset.mem_Ico.mp hn
   exact ⟨⟨n,hlt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩,rfl⟩
lemma disjoint_slots (m:ℕ):
  Pairwise (fun i j:Fin d =>
   Disjoint (slots m i:Finset (Slot d L τ)) (slots m j)):=by
 intro i j hij
 rw [Finset.disjoint_left]
 intro k hi hj
 obtain ⟨_,_,rfl⟩:=mem_slots.mp hi
 obtain ⟨_,_,he⟩:=mem_slots.mp hj
 exact hij (congrArg Prod.fst (Sum.inl.inj he.symm))
lemma time_slots (s:τ → ℕ) {m:ℕ} {i:Fin d} (j k:Slot d L τ)
  (h:time s j=time s k) (hj:j∈slots m i):k∈slots m i:=by
 obtain ⟨_,_,rfl⟩:=mem_slots.mp hj
 rwa [time_front _ _ _ _ h]
lemma Frame.slots_iff [Fintype τ] (F:Frame p α d L τ) (i:Fin d) (a b:α):
  (∀ k∈slots m₀ i,F.code G a k=F.code G b k) ↔
   G.high (L-m₀) (F.front a i)=G.high (L-m₀) (F.front b i):=by
 rw [G.high_eq_iff]
 constructor
 · intro h j hj hj'
   exact h _ (mem_slots.mpr ⟨⟨j,hj'⟩,hj,rfl⟩)
 · intro h k hk
   obtain ⟨j,hj,rfl⟩:=mem_slots.mp hk
   exact h _ hj j.isLt
lemma Frame.compl_slots_iff [Fintype τ] [DecidableEq τ]
  (F:Frame p α d L τ) (i:Fin d) (a b:α):
  (∀ k∈(slots 0 i)ᶜ,F.code G a k=F.code G b k) ↔
   (∀ j,j≠i → F.front a j=F.front b j)∧F.tail a=F.tail b:=by
 constructor
 · intro h
   constructor
   · intro j hj
     refine G.eq_of_digit (fun m hm => h (.inl (j,⟨m,hm⟩)) ?_)
     simp [mem_slots,Ne.symm hj]
   · exact funext fun k => h (.inr k) (by simp [mem_slots])
 · rintro ⟨hf,ht⟩ (⟨⟨j,m⟩⟩|⟨k⟩) hk
   · have hj:j≠i:=by
      rintro rfl
      exact (Finset.mem_compl.mp hk) (mem_slots.mpr ⟨m,Nat.zero_le _,rfl⟩)
     rw [F.code_inl,F.code_inl,hf j hj]
   · exact congrFun ht k
end
section
section
variable {p:Radix} {d L:ℕ} {α τ:Type}
def Lines (pos:α → Front p d L) (o:Obs α) (k:Front p d L):Prop:=
 ∀ a, ∃ (e:{b // o a b} ≃ p.W L) (v:Front p d L),
  ∀ b:{b // o a b},pos b=v+e b•k
lemma Lines.axis (F:Frame p α d L τ) {o:Obs α} {k:Front p d L}
  (h:Lines F.front o k) (i:Fin d)
  (hk : ∀ j,p.t L∣k j-(if j=i then 1 else 0)):
  ∃ g:Equiv.Perm (Front p d L),Tri g∧Lines (g.symm∘F.front) o (Pi.single i 1):=by
 let f (v:Front p d L):=v+v i•(k-Pi.single i 1)
 have hf:Tri f:=by
  intro v w m h j
  simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.single_apply]
  rw [add_sub_add_comm,add_sub_cancel_left, ← sub_mul,pow_succ]
  exact mul_dvd_mul (h i) (hk j)
 have hadd (v:Front p d L) (t:p.W L):
   f (v+t•Pi.single i 1)=f v+t•k:=by
  simp only [f,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one, add_smul,smul_sub]

  abel
 let g:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf.injective)
 refine ⟨g,hf,fun a => ?_⟩
 obtain ⟨e,v,hv⟩:=h a
 refine ⟨e,g.symm v,fun b => g.injective ?_⟩
 change g (g.symm _)=f _
 rw [g.apply_symm_apply,hv,hadd,show f (g.symm v)=v from g.apply_symm_apply _]
lemma Lines.on_axis {v:α → Front p d L} {o:Obs α} {i:Fin d}
  (h:Lines v o (Pi.single i 1)):
  (∀ a, ∃ b,o a b∧v b i=0) ∧
  ∀ a b,o a b → (v a i=v b i → a=b) ∧ ∀ j,j≠i → v a j=v b j:=by
 constructor
 · intro a
   obtain ⟨e,x,hx⟩:=h a
   refine ⟨_,(e.symm (-x i)).property, ?_⟩
   rw [hx]
   simp
 · intro a b hab
   obtain ⟨e,x,hx⟩:=h a
   rw [show v a=_ from hx ⟨a,o.refl _⟩,show v b=_ from hx ⟨b,hab⟩]
   constructor
   · intro he
     simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,
      mul_one,add_right_inj] at he
     exact congrArg Subtype.val (e.injective he)
   · intro j hj
     simp [hj]
lemma Lines.encoded [Fintype τ] [DecidableEq τ]
  (F:Frame p α d L τ) {o:Obs α} {k:Front p d L}
  (h:Lines F.front o k) (i:Fin d)
  (hk : ∀ j,p.t L∣k j-(if j=i then 1 else 0)):
  Obs.DigitEncoded (F.code (p.standard 0)) (time 0) o (slots 0 i)ᶜ:=by
 obtain ⟨g,hg,hl⟩:=h.axis F i hk
 let v:=g.symm∘F.front
 have hl':Lines v o (Pi.single i 1):=hl
 obtain ⟨hz,hu⟩:=hl'.on_axis
 choose r hr hr0 using hz
 have he (a b:α):o a b ↔
   (∀ j,j≠i → v a j=v b j)∧F.tail (r a)=F.tail (r b):=by
  constructor
  · intro hab
    have eq:r a=r b:=
     (hu _ _ (o.trans (o.symm (hr a)) (o.trans hab (hr b)))).1 (by rw [hr0,hr0])
    exact ⟨(hu a b hab).2,congrArg F.tail eq⟩
  · rintro ⟨hv,ht⟩
    have eq:r a=r b:=by
     refine F.inj _ _ (g.symm.injective ?_) ht
     change v _=v _
     funext j
     by_cases hj:j=i
     · rw [hj,hr0,hr0]
     · rw [← (hu _ _ (hr a)).2 j hj, ← (hu _ _ (hr b)).2 j hj,hv j hj]
    exact o.trans (hr a) (by rw [eq]; exact o.symm (hr b))
 let F':Frame p α d L τ:={
  front:=v
  tail:=F.tail∘r
  inj a b hv ht:=
   (hu _ _ ((he a b).mpr ⟨fun _ _ => congrFun hv _,ht⟩)).1 (congrFun hv _)
  card:=F.card
 }
 refine ⟨?_,F'.code (p.standard 0),fun a b => (he a b).trans (F'.compl_slots_iff _ i a b).symm,
  fun t a b => (F'.prefix_tri _ F hg (fun a => (g.apply_symm_apply _).symm)
   0 (.inr rfl) t a b).symm⟩
 intro j k heq
 rw [Finset.mem_compl,Finset.mem_compl]
 exact mt (time_slots _ _ _ heq.symm)
lemma frame_of_translations [Finite α] (pos:α → Front p d L)
  (h : ∀ v, ∃ e:Equiv.Perm α, ∀ a,pos (e a)=pos a+v)
  {m:ℕ} (hc:Nat.card α=p.q^(d*L+m)):
  ∃ F:Frame p α d L (Fin m),F.front=pos:=by
 choose e he using h
 let out:α ≃ Front p d L×{a // pos a=0}:=
  (Equiv.sigmaFiberEquiv pos).symm.trans <|
   (Equiv.sigmaCongrRight (fun v => (e (-v)).subtypeEquiv
    (q:=fun a => pos a=0) (fun a => by
     rw [he, ← sub_eq_add_neg,sub_eq_zero]))).trans (Equiv.sigmaEquivProd _ _)
 have hb:Nat.card {a // pos a=0}=Nat.card (Fin m → Fin p.q):=by
  rw [Nat.card_congr out,Nat.card_prod,pow_add] at hc
  have hd:Nat.card (Front p d L)=p.q^(d*L):=by
   rw [Nat.card_fun,p.card,Nat.card_fin,pow_mul']
  rw [hd] at hc
  simpa [Nat.card_fun] using (Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos p.q) _) hc)
 obtain ⟨z⟩:=Finite.card_eq.mp hb
 exact ⟨{
  front:=pos
  tail a:=z (out a).2
  inj _ _ hv ht:=out.injective (Prod.ext hv (z.injective ht))
  card:=by simpa
 },rfl⟩
end
variable {p:Plan} {n:ℕ}
variable {Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Source p n Y} {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
variable (G:Near S g)
def pos (a:p.Active n):(Front p.toRadix p.N (p.short n)):=
 fun i => (p.standard (p.trim n)).high (p.short n)
  (G.spread.D (p.red (p.b_le_M n)∘a.1,a.2.2) i)
lemma short_le:(p.short n)≤(p.b n):=Nat.sub_le _ _
lemma high (x y:p.W (p.b n)):
  (p.standard (p.trim n)).high (p.short n) (x+p.t (p.b n)^(p.trim n)*y) =
   (p.standard (p.trim n)).high (p.short n) x+p.red short_le y:=by
 have h:(p.trim n)+(p.short n)≤(p.b n):=by rw [add_comm,p.short_add]
 have e:p.t (p.b n)^(p.trim n)=p.wd (p.b n) (p.standard (p.trim n)).val:=(map_pow _ _ _).symm
 rw [e,(p.standard (p.trim n)).high_add_mul h]
lemma raw_translation (w:Fin p.N → p.W (p.b n)):
  ∃ x,G.spread.D x=(p.t (p.b n)^(p.trim n))•w:=by
 choose x hx using G.spread.D_surj
 refine ⟨∑ i,w i•x i, ?_⟩
 rw [map_sum]
 simp_rw [map_smul,hx]
 funext i
 simp [Finset.sum_apply,Pi.single_apply,mul_comm]
lemma translations (v:(Front p.toRadix p.N (p.short n))):
  ∃ e:Equiv.Perm (p.Active n), ∀ a,pos G (e a)=pos G a+v:=by
 choose w hw using fun i => p.red_surj short_le (v i)
 obtain ⟨x,hx⟩:=raw_translation G w
 choose z hz using fun i => p.red_surj (p.b_le_M n) (x.1 i)
 refine ⟨Equiv.addRight (z,0,x.2),fun a => funext fun i => ?_⟩
 have e:(p.red (p.b_le_M n)∘(a.1+z),a.2.2+x.2) =
   (p.red (p.b_le_M n)∘a.1,a.2.2)+x:=
  Prod.ext (funext fun j => by simp [hz]) rfl
 change (p.standard (p.trim n)).high (p.short n) (G.spread.D (p.red (p.b_le_M n)∘(a.1+z),a.2.2+x.2) i)=_
 rw [e,map_add,hx,Pi.add_apply,Pi.smul_apply,smul_eq_mul,high,hw]
 rfl
def dir (y:Fin p.N×Y):(Front p.toRadix p.N (p.short n)):=
 p.red short_le∘G.spread.k y
lemma pos_decode (y:Fin p.N×Y) (a:p.Active n) (m:p.W (p.b n)):
  pos G (S.decode y (S.refShift y) (G.spread.aug y) a m) =
  pos G a+p.red short_le m•dir G y:=by
 let c:=S.decode y (S.refShift y) (G.spread.aug y) a m
 have h:(p.red (p.b_le_M n)∘c.1,c.2.2) =
   (p.red (p.b_le_M n)∘a.1,a.2.2) +
   m•(p.red (p.b_le_M n)∘S.col y,G.spread.aug y):=
  Prod.ext (funext fun j => by simp [c,Source.decode]) rfl
 funext i
 rw [pos,h,map_add,map_smul,G.spread.D_aug,smul_comm,
  Pi.add_apply,Pi.smul_apply,smul_eq_mul,high,Pi.smul_apply,smul_eq_mul,map_mul]
 rfl
lemma pos_lines (y:Fin p.N×Y):Lines (pos G) (G.ideal y) (dir G y):=by
 intro a
 refine ⟨G.fileFiber y a,pos G (G.file y a).1, ?_⟩
 rintro ⟨x,hx⟩
 change G.file y a=G.file y x at hx
 change pos G x=_+p.red short_le (S.m y x.1)•_
 rw [← pos_decode,hx,Near.file,S.decode_report]
lemma ideal:G.IdealCert:=by
 let m:=p.T n-p.N*(p.short n)
 have hm:p.N*(p.short n)+m=p.T n:=by
  apply Nat.add_sub_of_le
  apply (Nat.mul_le_mul_left p.N short_le).trans
  rw [Plan.N,Plan.T,add_mul,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (p.b_le_M n))
   (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
 obtain ⟨F,hF⟩:=frame_of_translations (pos G) (translations G)
  (m:=m) (by rw [hm,p.card_active])
 refine ⟨Slot p.N (p.short n) (Fin m),inferInstance,inferInstance,
  F.code (p.standard 0),time 0,slots 0,
  by simpa [Slot],disjoint_slots _,fun i => by simp [card_slots],fun y => ?_⟩
 refine Lines.encoded F (by rw [hF]; exact pos_lines G y) y.1 ?_
 intro j
 have h:=map_dvd (p.red short_le) (G.spread.parity y j)
 simpa [dir,apply_ite] using h
end
section
open Plan Arch
variable {p:Plan} {n:ℕ}
variable {Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Source p n Y} {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
variable (G:Near S g)
namespace Initial
abbrev Tail (p:Plan) (n:ℕ):=
 (Σ i:Fin p.u,Fin (p.tail n i)) ⊕
  (Σ i:Fin p.u,Fin (p.e n i))⊕(Fin p.u×Fin (p.b n))
abbrev Index (p:Plan) (n:ℕ):=Slot p.r (p.M n) (Tail p n)
lemma cardTail:Fintype.card (Tail p n)=2*p.u*p.b n:=by
 simp only [Tail,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod]
 rw [← hiSum, ← add_assoc,add_comm _ (p.hiSum n),p.hi_tail,mul_assoc,two_mul]
def base (p:Plan) (n:ℕ):Frame p.toRadix (p.Active n) p.r (p.M n) (Tail p n) where
 front a:=a.1
 tail a:=Sum.elim (fun ij => p.digit (a.2.1.1 ij.1) ij.2.val)
  (Sum.elim (fun ij => p.digit (a.2.1.2 ij.1) ij.2.val) (fun ij => p.digit (a.2.2 ij.1) ij.2.val))
 inj _ _ hf ht:=by
  refine Prod.ext hf (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
   refine funext fun i => p.eq_of_digit (fun j hj => ?_)
  · exact congrFun ht (.inl ⟨i,⟨j,hj⟩⟩)
  · exact congrFun ht (.inr (.inl ⟨i,⟨j,hj⟩⟩))
  · exact congrFun ht (.inr (.inr (i,⟨j,hj⟩)))
 card:=by rw [card_active,T,Nat.card_eq_fintype_card,cardTail]
def auxTail (p:Plan) (n:ℕ):Finset (Tail p n):=
 Finset.univ.map Function.Embedding.inr
def stamp (k:Tail p n):=if k∈auxTail p n then 0 else 1
def sels (p:Plan) (n:ℕ):Option (Fin p.r) → Finset (Index p n)
 | none => (auxTail p n).map Function.Embedding.inr
 | some i => slots (p.low n) i
lemma aux_time (k:Index p n):
  k∈sels p n none ↔ time stamp k=p.M n*p.r:=by
 rcases k with ⟨⟨i,j⟩⟩|⟨k⟩
 · simp [sels,time,(tick_lt i j.isLt).ne]
 · simp [sels,time,stamp]
lemma disjoint:Pairwise (fun i j => Disjoint (sels p n i) (sels p n j)):=by
 have h (i:Fin p.r):Disjoint (sels p n none) (sels p n (some i)):=by
  rw [Finset.disjoint_left]
  intro k hk hi
  obtain ⟨j,_,rfl⟩:=mem_slots.mp hi
  simp [sels] at hk
 rintro (_|i) (_|j) hij
 · contradiction
 · exact h _
 · exact (h _).symm
 · exact disjoint_slots _ (fun he => hij (congrArg some he))
def changeFront (z:Fin p.r×Z) (v:Front p.toRadix p.r (p.M n)) (i:Fin p.r):p.W (p.M n):=
 if i=z.1 then G.row z ⬝ᵥ v else v i
lemma tri (z:Fin p.r×Z):Tri (changeFront G z):=by
 intro v w m h i
 unfold changeFront
 split
 · next he =>
    subst i
    rw [← dotProduct_sub]
    rw [show v z.1-w z.1=Pi.single z.1 1 ⬝ᵥ (v-w) by simp, ← sub_dotProduct,pow_succ']
    refine Finset.dvd_sum (fun j _ => mul_dvd_mul ?_ (h j))
    simpa [Pi.single_apply] using G.parity z j
 · simp
def row (z:Fin p.r×Z):Frame p.toRadix (p.Active n) p.r (p.M n) (Tail p n):=
 { base p n with
   front a:=changeFront G z a.1
   inj a b hf ht:=(base p n).inj a b ((tri G z).injective hf) ht }
lemma high_list (good:p.Good n) (y:Fin p.N×Y) (z:Fin p.r×Z)
  (hyz:0<g.f y z) (d:p.Active n):
  ∃ l:Finset (p.W (p.M n-p.low n)),l.card≤p.cap n ∧
   ∀ d':p.Active n,S.initial y d d' → (p.lowGen n).high (p.M n-p.low n) (G.row z ⬝ᵥ d'.1)∈l:=by
 classical
 obtain ⟨c,hc,hrow⟩:=G.near y z hyz
 let x:=G.row z ⬝ᵥ S.o y d.1
 refine ⟨(box p.E (p.radius n)).image (fun i => (p.lowGen n).high (p.M n-p.low n) x+p.wd _ i),
  Finset.card_image_le.trans (p.box_le_cap n),fun d' hd => Finset.mem_image.mpr ?_⟩
 let m:=S.m y d'.1
 let a:=(p.main n).rep m*c
 have hx:G.row z ⬝ᵥ d'.1=x+p.wd _ a:=by
  unfold x a m
  rw [((S.stage_rel ..).mp hd).1,Source.o,dotProduct_sub,dotProduct_smul,
   smul_eq_mul,hrow,map_mul,sub_add_cancel]
 obtain ⟨i,hhigh,hi⟩:=(p.lowGen n).high_add_small
  (show p.low n+(p.M n-p.low n)≤p.M n by have:=p.low_le_M n; omega) x a
 refine ⟨i,mem_box.mpr ?_,by rw [hx,hhigh]⟩
 have ha : ‖embed a/(p.lowGen n).arch‖ ≤ apron p.E:=by
  have eq:embed a/(p.lowGen n).arch =
    embed ((p.main n).rep m)/(p.main n).arch*(embed c*(p.main n).arch/(p.lowGen n).arch):=by
   unfold a; rw [map_mul]
   funext j
   simp only [Pi.mul_apply,Pi.div_apply]
   field_simp [(p.main n).arch_ne j]
  rw [eq]
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hc).trans ?_)
  exact (p.main n).norm_rep m
 apply (norm_le_norm_sub_add ..).trans ((add_le_add hi ha).trans ?_)
 apply le_trans _ (pow_le_pow_right₀ (p.one_le_B n)
  (show 2≤1000*p.u by have:=p.u_pos; omega))
 nlinarith only [good.apron,good.B]
def read {α ι:Type} {q:ℕ} [DecidableEq ι] (e:Obs.DigitCode α ι q) (s:Finset ι):=
 Obs.full.fst.comap (e.trans (Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Fin q)))
lemma read_rel {α ι:Type} {q:ℕ} [DecidableEq ι] (e:Obs.DigitCode α ι q)
  (s:Finset ι) (a b:α):read e s a b ↔ ∀ i∈s,e a i=e b i:=by
 simp [read,funext_iff]
end Initial
open Initial
lemma initial (good:p.Good n):G.InitialCert:=by
 let l:=p.lowGen n
 refine ⟨Index p n,inferInstance,inferInstance,(base p n).code l,time stamp,sels p n,
  read ((base p n).code l) (sels p n none),
  fun z => read ((row G z).code l) (slots (p.low n) z.1),
  ?_,Initial.disjoint, ?_,fun i => card_slots _ i, ?_, ?_, ?_, ?_⟩
 · rw [Fintype.card_sum,cardTail,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,T]
 · simp [sels,auxTail,hiSum,Fintype.card_sigma]
 · exact ⟨fun i j he hi => (aux_time j).mpr (he ▸ (aux_time i).mp hi),_,read_rel _ _,
    fun _ _ _ => Iff.rfl⟩
 · intro z
   exact ⟨time_slots _,_,read_rel _ _,
    Frame.prefix_tri _ _ _ (tri G z) (fun _ => rfl) _ (.inl rfl)⟩
 · intro y
   refine Obs.listBound_of_forall _ _ fun a b hab => ?_
   obtain ⟨hx,hs⟩:=S.initial_aux y hab
   rw [read_rel]
   intro k hk
   obtain ⟨k,hk',rfl⟩:=Finset.mem_map.mp hk
   obtain ⟨(⟨⟨i,j⟩⟩|⟨⟨i,j⟩⟩),_,rfl⟩:=Finset.mem_map.mp hk'
   · change p.digit (a.2.1.2 i) _=p.digit (b.2.1.2 i) _
     rw [hx]
   · change p.digit (a.2.2 i) _=p.digit (b.2.2 i) _
     rw [hs]
 · intro y z hyz
   refine Obs.listBound_of_cover _ _ _ _ ?_ (high_list G good y z hyz)
   intro a b hab
   rw [read_rel,Frame.slots_iff]
   simpa [row,changeFront] using hab
end
end CurveBSD.BSD.P7.Cert
end
namespace CurveBSD.BSD.P7
open Plan
variable {p:Plan} {n:ℕ}
variable {Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Source p n Y} {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
lemma Near.initial_cert (G:Near S g) (h:p.Good n):G.InitialCert:=by
 exact Cert.initial G h
lemma Near.ideal_cert (G:Near S g):G.IdealCert:=by
 exact Cert.ideal G
end CurveBSD.BSD.P7
noncomputable section
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
open scoped NNReal
universe u v w
variable {I:Type w}
namespace Slices
variable {a:SliceWeight I} {C:I → Type u} [∀ i,Category.{v} (C i)]
variable [∀ i,Abelian (C i)] [∀ i,Length (C i)]
variable {X Y:Slices a C}
omit [∀ i,Length (C i)] in
lemma support_of_mono (f:X ⟶ Y) [Mono f]:X.support⊆Y.support:=by
 have:=(mono_iff f).mp inferInstance
 intro i hi
 exact mem_support.mpr fun hy => mem_support.mp hi (hy.of_mono (f.hom i))
omit [∀ i,Length (C i)] in
lemma support_of_epi (f:X ⟶ Y) [Epi f]:Y.support⊆X.support:=by
 have:=(epi_iff f).mp inferInstance
 intro i hi
 exact mem_support.mpr fun hx => mem_support.mp hi (hx.of_epi (f.hom i))
def mass (X:Slices a C):ℝ:=
 ∑ i∈X.support,a.scale i*len (X.pieces i)
lemma mass_eq {s:Finset I} (h:X.support⊆s):
  mass X = ∑ i∈s,a.scale i*len (X.pieces i):=
 Finset.sum_subset h fun _ _ hi => by rw [len_eq_zero.mpr (notMem_support.mp hi),mul_zero]
lemma scale_len_le (X : Slices a C) (i : I) : a.scale i * len (X.pieces i) ≤ mass X := by
 classical
 rw [mass_eq (Finset.subset_insert i _)]
 exact Finset.single_le_sum (f:=fun i => a.scale i*len (X.pieces i))
  (fun i _ => mul_nonneg (a.pos i).le (len_nonneg _)) (Finset.mem_insert_self ..)
variable (a C) in
def length:Len (Slices a C) ℝ where
 toFun:=mass
 nonneg' X:=Finset.sum_nonneg fun i _ => mul_nonneg (a.pos i).le (len_nonneg _)
 zero' h:=Finset.sum_eq_zero fun i _ => by rw [len_eq_zero.mpr (isZero_iff.mp h i),mul_zero]
 iso' e:=by
  rw [mass_eq (support_of_mono e.hom)]
  exact Finset.sum_congr rfl fun i _ =>
   congrArg _ (len_iso ((eval a C i).mapIso e))
 exact' {S} h:=by
  have:=h.mono_f
  have:=h.epi_g
  rw [mass_eq (support_of_mono S.f),mass_eq (support_of_epi S.g), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
   rw [← mul_add]
   exact congrArg _ (len_shortExact (h.map_of_exact (eval a C i)))
instance:Length (Slices a C):=
 Length.ofLen (length a C) (fun {X} h => isZero_iff.mpr fun i => by
  have k:a.scale i*len (X.pieces i)≤0:=(scale_len_le X i).trans_eq h
  exact len_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right k (a.pos i)) (len_nonneg _)))
lemma len_sum {s:Finset I} (h:X.support⊆s):
  len X = ∑ i∈s,a.scale i*len (X.pieces i):=mass_eq h
lemma size_part (s:Subobject X) (i:I):
  size (part s i)=len ((s:Slices a C).pieces i):=by
 change size (s.fmap (eval a C i))=_
 rw [Subobject.fmap_eq_mk,size_mk]
 rfl
lemma size_sum (s:Subobject X) {t:Finset I} (h:X.support⊆t):
  size s = ∑ i∈t,a.scale i*size (part s i):=by
 simp only [size_part]
 exact len_sum ((support_of_mono s.arrow).trans h)
lemma dist_sum (s t:Subobject X) {u:Finset I} (h:X.support⊆u):
  dist s t = ∑ i∈u,a.scale i*dist (part s i) (part t i):=by
 rw [LengthLattice.dist_eq,size_sum _ h,size_sum _ h, ← Finset.sum_sub_distrib]
 exact Finset.sum_congr rfl fun i _ => by
  rw [LengthLattice.dist_eq,mul_sub,part_inf,part_sup]
lemma scale_dist_le (s t:Subobject X) (i:I):
  a.scale i*dist (part s i) (part t i)≤dist s t:=by
 classical
 rw [dist_sum _ _ (Finset.subset_insert i _)]
 exact Finset.single_le_sum (f:=fun i => a.scale i*dist (part s i) (part t i))
  (fun i _ => mul_nonneg (a.pos i).le dist_nonneg) (Finset.mem_insert_self ..)
open Filter Topology
lemma lipschitz_part (X:Slices a C) (i:I):
  LipschitzWith (a.val i:ℝ≥0)⁻¹ (fun s:Subobject X => part s i):=by
 refine LipschitzWith.of_dist_le_mul fun s t => ?_
 erw [NNReal.coe_inv,le_inv_mul_iff₀ (a.pos i)]
 exact scale_dist_le s t i
lemma tendsto_iff {K:Type*} {f:K → Subobject X} {l:Filter K} {s:Subobject X}:
  Tendsto f l (𝓝 s) ↔ ∀ i,Tendsto (fun k => part (f k) i) l (𝓝 (part s i)):=by
 refine ⟨fun h i => ((lipschitz_part X i).continuous.tendsto _).comp h,fun h => ?_⟩
 rw [tendsto_iff_dist_tendsto_zero]
 simp_rw [dist_sum _ _ (show X.support⊆X.support from fun _ h => h)]
 simpa using tendsto_finsetSum X.support (fun i _ =>
  (tendsto_iff_dist_tendsto_zero.mp (h i)).const_mul (a.scale i))
instance [∀ i,Length.Complete (C i)]:Length.Complete (Slices a C):=by
 refine Length.Complete.of_completeSpace (fun X => ⟨fun {l} hl => ?_⟩)
 refine ⟨(cuts X).symm (fun i => (l.map (fun s => part s i)).lim), ?_⟩
 apply tendsto_id'.mp
 refine tendsto_iff.mpr fun i => ?_
 rw [part_cuts_symm]
 exact (hl.map (lipschitz_part X i).uniformContinuous).le_nhds_lim
lemma InGrade.len {i:I} (h:InGrade i X):
  len X=a.scale i*len (X.pieces i):=by
 rw [len_sum (inGrade_iff_support.mp h),Finset.sum_singleton]
variable (a C)
@[simp] lemma len_single (i:I) (x:C i):
  len ((single a C i).obj x)=a.scale i*len x:=by
 rw [(inGrade_single ..).len,len_iso (atSingle ..)]
end Slices
lemma exact_of_sum {A D:Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]
  (F:A ⥤ D) [F.Additive]
  (G:I → A ⥤ D) (p : ∀ i,F ⟶ G i) (q : ∀ i,G i ⟶ F)
  (hex : ∀ i,PreservesFiniteLimits (G i)∧PreservesFiniteColimits (G i))
  (h : ∀ X, ∃ s:Finset I, ∑ i∈s,(p i).app X ≫ (q i).app X=𝟙 _):
  PreservesFiniteLimits F∧PreservesFiniteColimits F:=by
 refine ((F.exact_tfae).out 2 4).mp (fun S hS => ?_)
 rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
 change kernel.ι (F.map S.g) ≫ cokernel.π (F.map S.f)=0
 obtain ⟨s,hs⟩:=h S.X₂
 rw [← Category.id_comp (cokernel.π _), ← hs,Preadditive.sum_comp,Preadditive.comp_sum]
 refine Finset.sum_eq_zero fun i _ => ?_
 obtain ⟨_,_⟩:=hex i
 rw [Category.assoc ((p i).app _), ← Category.assoc]
 apply (hS.map (G i)).comp_eq_zero
 · change _ ≫ (G i).map S.g=0
   rw [Category.assoc, ← (p i).naturality,kernel.condition_assoc,zero_comp]
 · change (G i).map S.f ≫ _=0
   rw [(q i).naturality_assoc,cokernel.condition,comp_zero]
namespace Slices
variable {a:SliceWeight I} {C:I → Type u} [∀ i,Category.{v} (C i)]
variable [∀ i,Abelian (C i)] {D:Type*} [Category* D] [Abelian D]
lemma exact_of_single (F:Slices a C ⥤ D) [F.Additive]
  (h : ∀ i,PreservesFiniteLimits (single a C i ⋙ F) ∧
   PreservesFiniteColimits (single a C i ⋙ F)):
  PreservesFiniteLimits F∧PreservesFiniteColimits F:=by
 refine exact_of_sum F (fun i => eval a C i ⋙ single a C i ⋙ F)
  (fun i => Functor.whiskerRight (outPart a C i) F)
  (fun i => Functor.whiskerRight (inPart a C i) F) (fun i => ?_) (fun X => ?_)
 · obtain ⟨_,_⟩:=h i
   exact ⟨comp_preservesFiniteLimits .., comp_preservesFiniteColimits ..⟩
 · refine ⟨X.support, ?_⟩
   rw [← F.map_id, ← total X (Finset.Subset.refl _),F.map_sum]
   exact Finset.sum_congr rfl fun _ _ => (F.map_comp ..).symm
variable (R:Type*) [Semiring R] [∀ i,Linear R (C i)]
instance:Linear R (Slices a C) where
 homModule X Y:=
  let e:(X ⟶ Y) ≃+ (∀ i,X.pieces i ⟶ Y.pieces i):=
   { toEquiv:=homEquiv,map_add':=fun _ _ => rfl }
  e.module R
 smul_comp _ _ _ r f g:=hom_ext fun i => Linear.smul_comp _ _ _ r (f.hom i) (g.hom i)
 comp_smul _ _ _ f r g:=hom_ext fun i => Linear.comp_smul _ _ _ (f.hom i) r (g.hom i)
variable {R} in
@[simp] lemma smul_hom {X Y:Slices a C} (f:X ⟶ Y) (r:R) (i:I):
  (r•f).hom i=r•f.hom i:=rfl
instance (i:I):(eval a C i).Linear R where
 map_smul _ _:=rfl
instance (i:I):(single a C i).Linear R where
 map_smul f r:=(inGrade_single ..).hom_ext (by
  rw [← cancel_mono (atSingle a C i _).hom,atSingle_naturality,smul_hom,
   Linear.comp_smul,Linear.smul_comp,atSingle_naturality])
end Slices
namespace Pieces
variable [AddCommMonoid I] (w:Multiplicative I →* ℝ≥0ˣ) (C:Type u)
variable [Category.{v} C] [Abelian C]
def weight (i:I):ℝ:=(w (Multiplicative.ofAdd i):ℝ≥0)
@[simp] lemma weight_zero:weight w 0=1:=by simp [weight]
@[simp] lemma weight_add (i j:I):weight w (i+j)=weight w i*weight w j:=by
 simp [weight]
lemma weight_pos (i:I):0<weight w i:=SliceWeight.pos (.char w) i
abbrev eval (i:I):Pieces w C ⥤ C:=
 Slices.eval (.char w) (fun _ => C) i
abbrev single (i:I):C ⥤ Pieces w C:=
 Slices.single (.char w) (fun _ => C) i
abbrev embed:C ⥤ Pieces w C:=
 single w C 0
variable [Length C]
lemma len_single (i:I) (X:C):
  len ((single w C i).obj X)=weight w i*len X:=
 Slices.len_single ..
variable {w C}
lemma len_sum (X:Pieces w C) {s:Finset I} (h:X.support⊆s):
  len X = ∑ i∈s,weight w i*len ((eval w C i).obj X):=
 Slices.len_sum h
variable (w C)
lemma embed_lenPres:(embed w C).LenPres:=
 fun X => by rw [embed,len_single,weight_zero,one_mul]
end Pieces
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common
namespace Sch
open IsDiscreteValuationRing IsLocalRing PowerSeries
variable {R:Type} [CommRing R] {X:Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
variable (p:X.scheme.left)
lemma eqn_regular_zero_iff {f:X.ffˣ} {a:X.stalk p} (e:X.stalkFF p a=f.val):
  eqn p f=0 ↔ IsUnit a:=by
 rw [eqn_zero_iff]
 constructor
 · rintro ⟨u,rfl⟩
   have:a=u.val:=X.stalkFF_injective p e
   exact this ▸ u.isUnit
 · rintro ⟨u,rfl⟩; exact ⟨u,Units.ext e⟩
lemma eqn_regular_pos {f:X.ffˣ} {a:X.stalk p} (e:X.stalkFF p a=f.val)
  (h : ¬ IsUnit a):0<eqn p f:=
 lt_of_le_of_ne (eqn_nonneg.mpr ⟨a,e⟩) (Ne.symm (mt (eqn_regular_zero_iff p e).mp h))
@[simp] theorem eqn_zpow (f:X.ffˣ) (n:ℤ):
  eqn p (f^n)=n•eqn p f:=rfl
@[simp] theorem eqn_pow (f:X.ffˣ) (n:ℕ):
  eqn p (f^n)=n•eqn p f:=rfl
section
variable [IsDiscreteValuationRing (X.stalk p)]
lemma zsmul_surjective_of_irreducible {f:X.ffˣ} {a:X.stalk p}
  (h:Irreducible a) (e:X.stalkFF p a=f.val):
  Function.Surjective (fun n:ℤ => n•eqn p f):=by
 intro b
 obtain ⟨g,rfl⟩:=eqn_surjective p b
 obtain ⟨n,u,hu⟩:=exists_units_eq_smul_zpow_of_irreducible h g.ne_zero
 have:g=ffUnit p u*f^n:=by
  apply Units.ext
  rw [hu,Units.val_mul,Units.val_zpow_eq_zpow_val,Units.smul_def,Algebra.smul_def, ← e]
  rfl
 exact ⟨n,by simp [this]⟩
lemma nonempty_equation_iso:Nonempty (OrderAddMonoidIso (Equation p) ℤ):=by
 obtain ⟨a,h⟩:=exists_irreducible (X.stalk p)
 let f:X.ffˣ:=Units.mk0 _ ((map_ne_zero_iff _ (X.stalkFF_injective p)).mpr h.ne_zero)
 have pos:0<eqn p f:=eqn_regular_pos p rfl h.not_isUnit
 let o:=(zsmul_left_strictMono pos).orderIsoOfSurjective _
  (zsmul_surjective_of_irreducible p h rfl)
 let e:OrderAddMonoidIso ℤ (Equation p):={ o with
  map_le_map_iff':=o.le_iff_le
  map_add':=fun i j => add_zsmul (eqn p f) i j }
 exact ⟨e.symm⟩
def Equation.ord:OrderAddMonoidIso (Equation p) ℤ:=
 Classical.choice (nonempty_equation_iso p)
lemma Equation.ord_irreducible {f:X.ffˣ} {a:X.stalk p}
  (h:Irreducible a) (e:X.stalkFF p a=f.val):
  ord p (eqn p f)=1:=by
 have pos:0<ord p (eqn p f):=by
  rw [← map_zero (ord p),map_lt_map_iff]
  exact eqn_regular_pos p e h.not_isUnit
 obtain ⟨b,hb⟩:=(ord p).surjective 1
 obtain ⟨n,rfl⟩:=zsmul_surjective_of_irreducible p h e b
 rw [map_zsmul,zsmul_eq_mul] at hb
 exact Int.eq_one_of_dvd_one pos.le (Dvd.intro_left _ hb)
end
end Sch
namespace Sch
open IsDiscreteValuationRing IsLocalRing PowerSeries
variable {K:Type} [Field K] {X:Sch K}
variable (x:X.pts K)
lemma Param.support_arc {x:X.pts K} (p:X.Param x):
  X.support p.arc=X.support x:=by
 have:IsLocalHom (constantCoeff (R:=K)):=
  ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
 refine Eq.trans ?_ (congrArg X.support p.center)
 rw [Sch.center,support_map]
variable [SmoothOfRelativeDimension 1 X.scheme.hom]
lemma Param.exists_generator {x:X.pts K} (p:X.Param x):
  ∃ (i:X.stalk (X.support x) →+* K⟦X⟧)
   (e:i.comp (algebraMap K _)=algebraMap K K⟦X⟧)
   (t:X.stalk (X.support x)),
   X.map i e (X.localPt _)=p.arc∧Ideal.span {t}=IsLocalRing.maximalIdeal _∧(i t).order=1:=by
 obtain ⟨i,e,h,j⟩:=exists_map_localPt_of_eq p.support_arc
 have:Mono (X.probe (X.localPt (X.support x))):=by
  rw [probe_localPt]
  haveI:AlgebraicGeometry.IsPreimmersion (X.scheme.left.fromSpecStalk (X.support x)):=inferInstance
  exact inferInstanceAs (Mono (X.scheme.left.fromSpecStalk (X.support x)))
 obtain ⟨t,a,b⟩:=exists_arc_generator (X.localPt (X.support x)) i e (by rw [h];exact p.regular)
 exact ⟨i,e,t,h,a,b⟩
variable [AlgebraicGeometry.IsIntegral X.scheme.left]
instance:IsDiscreteValuationRing (X.stalk (X.support x)):=by
 have:=SmoothOfRelativeDimension.smooth 1 X.scheme.hom
 have:=LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
 have:IsNoetherianRing (X.stalk (X.support x)):=by unfold stalk; infer_instance
 obtain ⟨p⟩:=X.nonempty_param x
 obtain ⟨i,e,t,-,m,h⟩:=p.exists_generator
 have hfield : ¬ IsField (X.stalk (X.support x)):=by
  rw [isField_iff_maximalIdeal_eq, ← m,Ideal.span_singleton_eq_bot]
  rintro rfl
  simp at h
 apply ((TFAE _ hfield).out 5 1).mp
 exact ⟨⟨t,m.symm⟩⟩
lemma support_ne_generic_curve:
  X.support x≠genericPoint X.scheme.left:=by
 intro e
 have b:Function.Bijective (X.stalkFF (X.support x)):=by rw [e]; exact X.stalkFF_generic
 exact not_isField (X.stalk (X.support x))
  ((RingEquiv.ofBijective _ b).isField (Field.toIsField _))
namespace Cartier
def coeff (D:X.Cartier) (x:X.pts K):ℤ:=
 Equation.ord _ (D (X.support x))
variable {x}
@[simp] theorem coeff_zero:(0:X.Cartier).coeff x=0:=
 map_zero (Equation.ord _)
@[simp] theorem coeff_add (D E:X.Cartier):
  (D+E).coeff x=D.coeff x+E.coeff x:=
 map_add (Equation.ord _) _ _
@[simp] theorem coeff_neg (D:X.Cartier):
  (-D).coeff x = -D.coeff x:=
 map_neg (Equation.ord _) _
@[simp] theorem coeff_sub (D E:X.Cartier):
  (D-E).coeff x=D.coeff x-E.coeff x:=
 map_sub (Equation.ord _) _ _
lemma coeff_mono {D E:X.Cartier} (h:D≤E):
  D.coeff x≤E.coeff x:=
 (map_le_map_iff _).mpr (h _)
lemma coeff_eq_zero {D:X.Cartier}:
  D.coeff x=0 ↔ D (X.support x)=0:=
 (map_eq_zero_iff _ (Equation.ord _).injective)
end Cartier
end Sch
namespace LineBundle
open Sch
namespace Section
variable {R:Type} [CommRing R] {X:Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]
 {L M:LineBundle X} {s:L.Section}
lemma app_eta_ne_zero (h:s≠0):s.app X.eta≠0:=
 fun e => h (ext_eta e)
def rframe (s:L.Section) (h:s≠0):L.RFrame:=
 .ofNe _ (app_eta_ne_zero h)
lemma ne_zero_of_eta {t:L.RFrame} (e:s.app X.eta=t.val):s≠0:=
 fun h => ((L.fiber X.eta).isFrame_field _).mp t.spans (by rw [← e,h];rfl)
def cDiv (s:L.Section) (h:s≠0):X.Cartier:=
 L.div (s.rframe h)
theorem cDiv_nonneg (h : s ≠ 0) : 0 ≤ s.cDiv h :=
 (div_nonneg _).mpr ⟨s,rfl⟩
lemma cDiv_apply_zero (h:s≠0) (p):
  s.cDiv h p=0 ↔ p∈s.basicOpen.opens:=
 (div_apply_zero _).trans s.basisAt_iff
lemma cDiv_of_eta {t:L.RFrame} (e:s.app X.eta=t.val):
  s.cDiv (ne_zero_of_eta e)=L.div t:=
 congrArg L.div (LineMod.Frame.ext e)
lemma exists_cDiv_local (h:s≠0) (p:X.scheme.left) (e:(L.fiber (X.localPt p)).Frame):
  ∃ f:X.ffˣ,X.stalkFF p (e.coord (s.app _))=f.val∧eqn p f=s.cDiv h p:=by
 rw [cDiv,div_apply _ e]
 refine ⟨_, ?_,rfl⟩
 rw [← rationalCoord_germFF,germFF_app]
 rfl
end Section
namespace Section
open PowerSeries IsDiscreteValuationRing
variable {K:Type} [Field K] {X:Sch K} [SmoothOfRelativeDimension 1 X.scheme.hom]
 [AlgebraicGeometry.IsIntegral X.scheme.left] {L:LineBundle X} {s:L.Section}
lemma order_coeff (h:s≠0) (x:X.pts K):
  ∃ n:ℕ,s.order x=n∧(s.cDiv h).coeff x=n:=by
 obtain ⟨p⟩:=X.nonempty_param x
 obtain ⟨i,e,t,r,m,o⟩:=p.exists_generator
 have irr:=(irreducible_iff_uniformizer t).mpr m.symm
 let z:=X.localPt (X.support x)
 let a:(L.fiber z).Frame:=Classical.ofNonempty
 obtain ⟨f,hf,g⟩:=exists_cDiv_local h _ a
 obtain ⟨n,u,hu⟩:=eq_unit_mul_pow_irreducible
  (show a.coord (s.app z)≠0 from fun v => f.ne_zero (by rw [← hf,v,map_zero])) irr
 refine ⟨n, ?_, ?_⟩
 · rw [order_param_smooth _ p ((L.map i e r).frame a)]
   change (PowerSeries.order (((L.map i e r).frame a).coord (s.app p.arc)))=_
   rw [← s.naturality i e r, ← LineMod.Trans.coord,hu,map_mul,map_pow,
    PowerSeries.order_mul,PowerSeries.order_pow,o,PowerSeries.order_zero_of_isUnit (u.isUnit.map i)]
   simp
 · let b:=Units.mk0 _ ((map_ne_zero_iff _ (X.stalkFF_injective _)).mpr irr.ne_zero)
   have:f=ffUnit _ u*b^n:=by
    apply Units.ext
    rw [← hf,hu,map_mul,map_pow,Units.val_mul,Units.val_pow_eq_pow_val]
    rfl
   rw [Cartier.coeff, ← g,this,eqn_mul,eqn_ffUnit,zero_add,eqn_pow,
    map_nsmul,Equation.ord_irreducible _ irr rfl]
   simp
lemma order_ne_top_integral (h:s≠0) (x:X.pts K):s.order x≠⊤:=by
 obtain ⟨n,e,-⟩:=order_coeff h x
 simp [e]
lemma coeff_cDiv (h:s≠0) (x:X.pts K):
  (s.cDiv h).coeff x=(s.order x).toNat:=by
 obtain ⟨n,e,k⟩:=order_coeff h x
 simp [e,k]
lemma cDiv_coeff_zero (h:s≠0) (x:X.pts K):
  (s.cDiv h).coeff x=0 ↔ s.app x≠0:=by
 obtain ⟨n,e,k⟩:=order_coeff h x
 simp [← order_eq_zero,e,k]
end Section
end LineBundle
end BSD.Common
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Filter Topology
namespace BSD.H2.Raw
open CAT
variable {G:Rig} {X:Raw G} {A B C:G} (s:SumFrame A B C)
def render (x:X.pt C):=(Raw.blk _ s ((Raw.proj _) s x) ((Raw.restr _) s x))
@[simp] theorem render_blk (x:X.pt A) (y:X.pt B):
  render s (Raw.blk _ s x y)=(Raw.blk _ s x y):=by simp [render]
@[simp] theorem vol_render (x:X.pt C):vol (render s x)=vol x:=by
 rw [render,vol_blk,vol_grade]
lemma dist_render_le (x y:X.pt C):dist (render s x) (render s y)≤dist x y:=by
 apply le_of_sq_le_sq _ dist_nonneg
 rw [render,render,dist_blk_sq]
 exact dist_grade_sq ..
variable [X.Geo] [X.Conical]
private lemma grade_scale (t:ℝ) (x:X.pt C):
  (Raw.proj _) s (scale t x)=scale t ((Raw.proj _) s x)∧(Raw.restr _) s (scale t x)=scale t ((Raw.restr _) s x):=
 grade_map s s (scale t) (scale t) (scale t) (scale_sup t) (scale_inf t)
  (fun _ _ => (blk_scale ..).symm) x
lemma proj_scale (t:ℝ) (x:X.pt C):(Raw.proj _) s (scale t x)=scale t ((Raw.proj _) s x):=
 (grade_scale ..).1
lemma restr_scale (t:ℝ) (x:X.pt C):(Raw.restr _) s (scale t x)=scale t ((Raw.restr _) s x):=
 (grade_scale ..).2
lemma render_scale (t:ℝ) (x:X.pt C):render s (scale t x)=scale t (render s x):=by
 rw [render,proj_scale,restr_scale,render,blk_scale]
lemma flag_blk (t:ℝ) (x:X.pt A) (y:X.pt B):
  plus (Raw.blk _ s 0 (shift t 0)) (Raw.blk _ s x y)=(Raw.blk _ s x (shift t y)):=by
 rw [← blk_plus,plus_zero_left,plus_shift_left,plus_zero_left]
lemma scale_flag (X:Raw G) [X.Geo] [X.Conical] {t:ℝ} (ht:0≤t):
  scale t (X.blk s 0 (shift 1 0))=(Raw.blk _ s 0 (shift t 0)):=by
 rw [← blk_scale,scale_shift ht,mul_one]
 simp
variable [X.AllTight]
lemma separate_exact (x:X.pt C) {t:ℝ} (ht:0≤t)
  (gap : (Raw.proj _) s.swap x ≤ shift t ((Raw.restr _) s x)) :
  plus (Raw.blk _ s 0 (shift t 0)) x=plus (Raw.blk _ s 0 (shift t 0)) (render s x):=by
 symm
 refine (near _ _).eq_of_vol ?_ (by simp [vol_plus])
 have hx:(Raw.restr _) s.swap x≤(Raw.proj _) s x:=by
  simpa using X.proj_mono s (X.lower_le s x)
 rw [render,flag_blk,← sup_blk s hx gap]
 apply sup_le
 · have h0:0≤X.blk s 0 (shift t 0):=by
    rw [← show X.blk s 0 0=(0:X.pt C) from X.blk_zero _]
    apply blk_mono _ le_rfl
    simpa using shift_mono ht (le_refl (0:X.pt B))
   simpa using plus_mono h0 (le_refl x)
 · rw [← flag_blk]
   exact plus_mono le_rfl (X.lower_le ..)
lemma separate_limit (x:X.pt C):
  Tendsto (fun t => dist (plus (Raw.blk _ s 0 (shift t 0)) x)
   (plus (Raw.blk _ s 0 (shift t 0)) (render s x))) atTop (𝓝 0):=by
 refine Metric.tendsto_nhds.mpr fun ε he => ?_
 obtain ⟨y,hy,hxy⟩:=Metric.mem_closure_iff.mp (near 0 x) (ε/2) (by positivity)
 obtain ⟨r,hr,h₁,h₂⟩:=hy
 have l:shift (-r) 0≤(Raw.restr _) s y:=by simpa using X.restr_mono s h₁
 have u : (Raw.proj _) s.swap y ≤ shift r 0 := by simpa using X.proj_mono s.swap h₂
 filter_upwards [eventually_ge_atTop (2*r)] with t ht
 have g : (Raw.proj _) s.swap y ≤ shift t ((Raw.restr _) s y) := by
  apply u.trans
  have h:=shift_mono (le_refl t) l
  rw [shift_shift] at h
  exact (shift_mono (by linarith:r≤t + -r) le_rfl).trans h
 rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
 apply (dist_triangle _ (plus (Raw.blk _ s 0 (shift t 0)) y) _).trans_lt
 apply lt_of_lt_of_le (add_lt_add (b:=ε/2) (d:=ε/2) ?_ ?_) (by linarith)
 · apply (dist_plus_plus_le ..).trans_lt
   simpa using hxy
 · rw [separate_exact s y (by linarith) g,dist_comm]
   apply (dist_plus_plus_le ..).trans_lt
   simpa using lt_of_le_of_lt (dist_render_le s x y) hxy
lemma separation (x:X.pt C) (L:ℝ) (_hL:0≤L):
  Tendsto (fun t => dist (plus (Raw.blk _ s 0 (shift t 0)) (scale L x))
   (plus (Raw.blk _ s 0 (shift t 0)) (scale L (render s x)))) atTop (𝓝 0):=by
 simpa only [render_scale] using separate_limit s (scale L x)
omit [X.AllTight] in
lemma pair_le_render (x:X.pt C) (u:X.pt A) (v:X.pt B):
  pair x (Raw.blk _ s u v)≤pair (render s x) (Raw.blk _ s u v):=by
 by_contra! h
 have hpos:=sub_pos.mpr h
 obtain ⟨t,ht⟩:=exists_gt (dist 0 x^2/(pair x (Raw.blk _ s u v)-pair (render s x) (Raw.blk _ s u v)))
 have h0:0≤t:=(div_nonneg (sq_nonneg _) hpos.le).trans ht.le
 rw [div_lt_iff₀ hpos] at ht
 have d:=pow_le_pow_left₀ dist_nonneg (dist_render_le s x (scale t (Raw.blk _ s u v))) 2
 rw [render_scale,render_blk,dist_sq_pair,dist_sq_pair x,
  pair_scale_right h0,pair_scale_right h0] at d
 linarith only [d,ht,sq_nonneg (dist 0 (render s x)),sq_nonneg (dist 0 x)]
section
omit [X.Geo] [X.Conical] [X.AllTight]
lemma flag_dist (u:X.pt A) (v:X.pt B) (t:ℝ):
  dist (Raw.blk _ s u (shift t v)) (Raw.blk _ s 0 (shift t 0))=dist (Raw.blk _ s u v) 0:=by
 apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
 rw [← X.blk_zero s,dist_blk_sq,dist_blk_sq,dist_shift_shift]
lemma flag_ray (u:X.pt A) (v:X.pt B):
  Ray (fun t => (Raw.blk _ s u (shift t v))) (Real.sqrt (share B A)):=by
 intro r t hr ht
 apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
 rw [dist_blk_sq,dist_shift_line,mass_eq,Real.sqrt_one,mul_one,dist_self,
  mul_pow |r-t|, Real.sq_sqrt (share_pos _ _).le]
 ring
end
lemma pair_grade_limit (x:X.pt C) (u:X.pt A) (v:X.pt B):
  Tendsto (fun t => pair x (Raw.blk _ s u (shift t v))-pair x (Raw.blk _ s 0 (shift t 0)))
   atTop (𝓝 (share A B*pair ((Raw.proj _) s x) u+share B A*pair ((Raw.restr _) s x) v)):=by
 let c:=share A B*pair ((Raw.proj _) s x) u+share B A*pair ((Raw.restr _) s x) v
 have h:=Solar.pair_increment (separation s x)
  (Eventually.of_forall fun t => (flag_dist s u v t).le)
 have h':=h.add_const c
 rw [zero_add] at h'
 apply h'.congr
 intro t
 unfold c render
 rw [pair_blk,pair_blk,pair_shift_right,pair_shift_right]
 simp
 ring
end BSD.H2.Raw
end CurveBSD
end
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2
structure LocTests.Maps {X Y:Type*} (s:LocTests X) (t:LocTests Y)
  (f:X → Y):Prop where
 costLe {x r}:s.costLe x r → t.costLe (f x) r
 span {v k x y}:s.span v k x y → t.span v (f k) (f x) (f y)
 le {v d x y}:s.le v d x y → t.le v d (f x) (f y)
namespace Primary
open CurveBSD.BSD.P2.Count CategoryTheory CategoryTheory
structure World.Local {σ:Scale} {F:Level} (w:World σ F) (r:Option Level → ℝ)
  (c:Coords σ):Prop where
 costLe_fmap (u) (x):(w.loc c u).costLe (Subobject.fmap w.inc x) 0
 costLe_inf {u x y s t}
  (hx:(w.loc c u).costLe x s) (hy:(w.loc c u).costLe y t):
  (w.loc c u).costLe (x⊓y) (s+t)
 le_of_le {u v d x y}:x≤y → (w.loc c u).le v d x y
 period {u} (hu:0<u):Period r (Set.Iic F) u (w.loc c u) (w.cut c u) true
 push {u v} (f:wire F c u ⟶ wire F c v) [Mono f]:
  (w.loc c u).Maps (w.loc c v) (Subobject.push (w.inc.map f))
end Primary
end CurveBSD.BSD.P2
end
