import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D036
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D031
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square HX HX.Obj
open Pas Igneous Igneous.Freeze
open NSA.Transfer NSA.Transfer.Prog
namespace Prism.Rotor
variable (z:Archive) {m:(fixed ℕ)} (D:Rotor z.Spect m) (s:Slot)
set_option synthInstance.maxSize 2048 in
def sorted (r:Orders z.Spect):(z.main.X s).Flag:=
 (z.main.rampX s).scale (min 1 (max D.a 0)) (B35.down z.main.G.mod_one (le_min zero_le_one (le_max_right ..)) (min_le_left ..))+(z.helm s).stripe (D.paint r)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma legal_sorted:Legal (@sorted z):=by
 refine legal_fun fun I m hm=>plot_fun fun J j D hd=>plot_fun fun K c s hs=>plot_fun fun L q r hr=>?_
 have S:=hs.reindex q
 have X:=z.main.legal_X.map S
 have M:=((hm.reindex j).reindex c).reindex q
 have H:=(hd.reindex c).reindex q
 have A:Plot (fun i=>(D (c (q i))).a):=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ L) M) H)
 have R:Plot (fun i=>Rows (m (j (c (q i))))):=
  plot_readType _ _ (plot_push _ _ (legal_auto empty L)
   (Lift.plot_map₂ (· * · :ℕ→ℕ→ℕ) (legal_auto (2:Hy ℕ) L) M))
 have P:Plot (fun i=>(D (c (q i))).pos (r i)):=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ L) M) H) hr)
 have B:Plot (fun i=>(D (c (q i))).brush):=plot_read _ _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty L) M)
   (legal_auto comb L)) (legal_auto z.Spect L)) H)
 have Y:Plot (fun i=>(D (c (q i))).paint (r i)):=plot_read _ _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (legal_auto _ L) R) (legal_auto (fixed ℝ) L)) B) P)
 have T:=((((Board.legal_stripe.map (legal_auto z.Spect L)).app (legal_auto (inferInstance:HIdx z.Spect) L)).app
  (legal_auto (inferInstance:Nonempty z.Spect) L)).app X).app (z.legal_helm.map S)
 refine ((Obj.Flag.legal_add.map X).app ?_).app (T.app Y)
 exact (((Obj.Flag.legal_scale.map X).app (z.main.legal_rampX.map S)).app
  (Lift.plot_map₂ (min:ℝ→ℝ→ℝ) (legal_auto (1:Hy ℝ) L)
   (Lift.plot_map₂ (max:ℝ→ℝ→ℝ) A (legal_auto (0:Hy ℝ) L)))).app (plot_proof _)
set_option synthInstance.maxSize 2048 in
def plain:(z.main.X s).Flag:=
 (D.pulse z s).move (D.sorted z s (natural _))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
lemma legal_plain:Legal (@plain z):=by
 refine legal_fun fun I m hm=>plot_fun fun J j D hd=>plot_fun fun K c s hs=>?_
 have x:=z.main.legal_X.map hs
 have a:=(hm.reindex j).reindex c
 have b:=hd.reindex c
 exact (((Obj.Iso.legal_move.map x).app x).app (((legal_pulse z).map a).app b |>.app hs)).app
  (((((legal_sorted z).map a).app b).app hs).app (legal_auto (natural z.Spect) K))
variable {z}
set_option synthInstance.maxSize 2048 in
def gate (T:Torch z) {m:(fixed ℕ)} (D:Rotor z.Spect m) (s:Slot):(z.main.X s).Flag:=
 (T.yaw s (-D.k)).move (D.plain z s)
open NSA.Pin21
private def reverse60 {S:NSA.Obj.{0}} (a:Arr S (fixed ℤ)):Arr S (fixed ℤ):=by
 refine (im (ad (ad start S) a) _).pick ?_
 rintro ⟨⟨_,S⟩,a⟩
 exact fun i=> -a i
private lemma reverse60_eq {S:NSA.Obj.{0}} (a:Arr S (fixed ℤ)):
  -a=reverse60 a:=by
 apply arr_ext
 intro i
 rw [Arr.neg_apply]
 exact (Pin21.ask (ad (ad (ad start S) a) i) _).use fun _=>rfl
set_option maxHeartbeats 2000000 in
lemma legal_gate (T:Torch z):
  Legal (@gate z T):=by
 refine legal_fun fun I m hm=>plot_fun fun J j D hd=>plot_fun fun K c s hs=>?_
 have x:=z.main.legal_X.map hs
 have a:=(hm.reindex j).reindex c
 have b:=hd.reindex c
 have k:Plot (fun i=>(D (c i)).k):=
  plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ K) a) b)
 have n:Plot (fun i=> -(D (c i)).k):=
  by
   simp only [reverse60_eq]
   unfold reverse60 Pin21.Image.pick
   exact plot_read _ _ _ (plot_push _ _ (legal_auto _ K) k)
 exact (((Obj.Iso.legal_move.map x).app x).app ((T.legal_yaw.map hs).app n)).app
  ((((legal_plain z).map a).app b).app hs)
section
variable {D} {t:(fixed ℝ)}
namespace Valid
variable (h:D.Valid t)
include h
lemma ink (r):Printable z.main.G (D.paint r):=
 h.paint_printable ((ScaleSeq.QS_strictMono (by decide:400000<200000000)).trans_le VF.N36.camp) r
set_option synthInstance.maxSize 2048 in
lemma ma:z.main.G.Mod D.a:=B35.down z.main.G.mod_one h.a_pos.le h.a
lemma sorted_eq (r):
  D.sorted z s r=
   (z.main.rampX s).scale D.a h.ma+(z.helm s).stripe (D.paint r):=by
 simp [sorted,max_eq_left h.a_pos.le,min_eq_right h.a]
variable {s}
variable (hs:z.main.Live s)
include hs
lemma stripe_box (r):
  ((z.helm s).stripe (D.paint r)).box 1:=
 ((z.hawser.cold_covers hs).stripe (h.ink r)).box (z.hawser.cold_covers hs) (D.paint_abs r)
lemma sorted_box (r):
  (D.sorted z s r).box (1+D.a/2):=by
 rw [h.sorted_eq]
 exact (((z.main.rampX_box s).scale D.a h.ma).add (h.stripe_box hs r)).mono (by rw [max_eq_left h.a_pos.le];linarith)
lemma plain_box:(D.plain z s).box (1+D.a/2):=
 (h.sorted_box hs _).move _
set_option synthInstance.maxSize 2048 in
lemma gate_box (T:Torch z):(D.gate T s).box (1+D.a/2):=
 (h.plain_box hs).move _
end Valid
end
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀i,A (s i)} {x:I} {f: ∀t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits
open DeskTheory Spectrum
open scoped NumberField
structure Stripe (K A:Type) [Field K] where
 form:(A→ℤ) →+ 𝓞 K
 emb:K →+* K
 band:Band
 m:ℕ
structure SKU (K A:Type) [Field K] where
 width:A→ℝ
 stripes:Set (Stripe K A)
namespace SKU
variable {K A α:Type} [Field K]
def In (c:Stripe K A) (trim:ℝ) (j:Band):Prop:=
 c.band.a*Real.exp trim<j.a∧j.b<c.band.b
def Short (T:SKU K A) (w:ℝ) (x:A→ℤ):Prop:=
 ∀a, |(x a:ℝ)| ≤Real.exp (T.width a+w)
variable [NumberField K] {S:Scene} {P:Setup K S}
def TrueAt (T:SKU K A) (trim:ℝ) (v:FinPlace K)
  (w:World S v.1 α) (x:α→A→ℤ):Prop:=
 ∀c∈T.stripes, ∀(G:Frame S) (j:Band),In c trim j→
  w.Tag G (G.slab j) (v.2.comp c.emb) c.m (c.form∘x)
def TrueOn (T:SKU K A) (trim:ℝ) (d:Desk P α) (x:α→A→ℤ):Prop:=
 ∀v,T.TrueAt trim v (d.world v) x
def Fit (T:SKU K A) (w trim:ℝ) (d:Desk P α) (x:α→A→ℤ):Prop:=
 (∀y,T.Short w (x y))∧T.TrueOn trim d x
def Supply (T:SKU K A) (P:Setup K S) (h e:ℝ):Prop:=
 ∃(I α:Type) (_:Fintype I) (_:Nonempty I) (d:Desk P α) (x:α→I→A→ℤ),
  d.ht≤h*Nat.card I∧
  e*Nat.card I≤d.e∧
  Function.Injective x∧
  ∀i,T.Fit 0 0 d (fun y=>x y i)
lemma trueOn_zero (T:SKU K A) (d:Desk P α) (x:α→A→ℤ):
  T.TrueOn 0 d x↔
   ∀c∈T.stripes,Sharp.PowerTag c.emb c.band c.m d (c.form∘x):=by
 simp only [TrueOn,TrueAt,In,Real.exp_zero,mul_one,Sharp.PowerTag,Band.Inside]
 exact ⟨fun h c hc v=>h v c hc,fun h v c hc=>h c hc v⟩
end SKU
end OAI.NumberTheory.EllipticRank.ANG
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Burke OAI.NumberTheory.EllipticRank.Apex.Flag MvPolynomial
namespace Fleet
variable (F:Fleet)
variable {K:Type} [CommRing K]
theorem witness (f:Fuel (MvPolynomial F.Slot K)) (s:ℝ) (e:F.I→ℝ)
   (var: ∀i,f.ok s (X i))
   (out: ∀j,f.ok (2*s+e j.1) (F.quad K j))
   (a:F.Slot→₀ ℕ):
   ∃p,Lead F.weight p a∧
     f.ok (linear (fun _=>s) a+F.income e a) p:=by
 have pack k:Packs (fun i j=>a (F.x k i j))
     (fun i j=>a (F.y k j i)) ((F.patch k).win a):=
   Burke.win ..
 choose U fin r hx hy goal using pack
 let b:= ∑k, ∑u,path k (r k u)
 have budget:b≤a:=by
   rintro ⟨k,t⟩
   simp only [b,Finsupp.finsetSum_apply]
   rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)
     (fun _ _ ne=>Finset.sum_eq_zero fun u _=>path_out _ (r _ u) k ne t)]
   rcases t with ⟨i,j⟩|⟨j,i⟩
   · change ∑u,path k (r k u) (F.x k i j)≤_
     simp_rw [path_at_x]
     exact hx k i j
   · change ∑u,path k (r k u) (F.y k j i)≤_
     simp_rw [path_at_y]
     exact hy k i j
 obtain ⟨c,eq⟩:=exists_add_of_le budget
 rw [add_comm] at eq
 refine ⟨monomial c 1* ∏k, ∏u,(mat k (r k u) K).det, ?_, ?_⟩
 · rw [eq]
   exact (Lead.mon _ _).mul (Lead.prod _ fun k _=>Lead.prod _ fun u _=>lead k (r k u) _)
 · nth_rw 1 [eq]
   rw [map_add,add_assoc]
   apply f.mul (f.mon (s:=fun _=>s) var _)
   rw [income,show b= ∑k, ∑u,path k (r k u) from rfl,
     map_sum,←Finset.sum_add_distrib]
   refine f.prod _ fun k _=> ?_
   rw [map_sum,goal,Nat.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
   exact f.prod _ fun u _=>coupon k (r k u) f s e var out
end Fleet
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set Filter Topology
variable {S:Scene} {p:Nat.Primes} {α:Type}
namespace Hoist
variable (F:Frame S) (b:Band) {d ε:ℝ}
variable (ratio:b.b= p.val*b.a) (pos:0<d) (room:d*b.b≤Real.log p.val)
def lit (p:Nat.Primes):Word S (Cp p) Bool:= .leaf (fun z=>if z then 1 else 0)
def Lit (d:ℝ) (N:Word S (Cp p) Bool→ℝ):=
 Meets N (lit p) F (F.slab b) (d* ·)
def Beam (N:Word S (Cp p) Bool→ℝ) (d ε:ℝ) (j:Band):=
 N ((lit p).cut F (F.slab j) (F.slab_cell j))≤Real.exp (ε-d*j.a)
def cast (z:Bool):ℤ:=if z then 1 else 0
open scoped Pointwise
include ratio pos room
lemma beam [WAPI] (w:World S p Bool) (fw:w.Forward)
   (h:Lit F b d w.N) (j:Band):Beam F w.N d 0 j:=by
 rw [Beam,zero_sub]
 refine World.Rules.digit fw cast b.pos 1 F pos.le ?_ id ?_ j
 · change w.M.Clears F (strip b.a (p.val*b.a)) 1 0 d _
   rw [←ratio]
   intro U u sub a low
   rcases U.eq_empty_or_nonempty with rfl|⟨q,hq⟩
   · rw [w.M.wact.empty]
     exact W.deep_zero
   have lo (x) (hx:x∈U):a≤d*x.fst:=by simpa [mul_comm] using low x hx
   have le:=(lo q hq).trans ((mul_le_mul_of_nonneg_left (sub hq).2.le pos.le).trans room)
   refine (W.deep_ghost (j:=0) (by simpa)).mpr (fun i hi=> ?_)
   obtain rfl:i=0:=by omega
   rw [Function.iterate_zero_apply,w.M.ghost_e F u,zpow_zero,one_mul,one_smul ℝ U,w.x.ghost_wval]
   simpa [cast,apply_ite,World.N,Model.Symbol.eval,lit] using h U sub u a lo
 · intro x y he
   have pos' :(1:ℤ)< p.val:=by exact_mod_cast p.prop.one_lt
   have small (x):0≤cast x∧cast x< p.val:=by cases x<;>unfold cast<;> simp<;>omega
   rw [pow_one,Int.ModEq,Int.emod_eq_of_lt (small x).1 (small x).2,
     Int.emod_eq_of_lt (small y).1 (small y).2] at he
   cases x<;>cases y<;> first | rfl | simp [cast] at he
lemma lamp [WAPI] (model:ModelCompact S (Cp p))
  (bs:Finset Band) (he:0< ε):
  ∃t,0≤ t∧ ∀N,Realizable.{1} N→Long N t→Lit (p:=p) F b d N→
   ∀j∈bs,Beam F N d ε j:=by
 by_contra! bad
 choose N real long hit j mem miss using fun n:ℕ=>bad n (by positivity)
 let l:=Ultrafilter.of (atTop (α:=ℕ))
 obtain ⟨Q,⟨M,x,e⟩,lim⟩:=(model Bool).ultrafilter_le_nhds (l.map N)
  (le_principal_iff.mpr (show ∀ᶠ n in (l:Filter ℕ),Realizable.{1} (N n) from
   Eventually.of_forall real))
 let w:World S p Bool:=⟨M,x⟩
 obtain rfl:w.N=Q:=funext e
 change Tendsto N l (𝓝 w.N) at lim
 have fw:w.Forward:=easy (tendsto_natCast_atTop_atTop.mono_left (Ultrafilter.of_le _))
  lim (Eventually.of_forall long)
 have h:Lit F b d w.N:=fun U sub u a low=>
  le_of_tendsto' (tendsto_pi_nhds.mp lim _) (fun n=>hit n U sub u a low)
 have ev: ∀ᶠ n in (l:Filter ℕ), ∀i∈bs,Beam F (N n) d ε i:=by
  refine (eventually_all_finset _).mpr fun i _=>
   (tendsto_pi_nhds.mp lim _).eventually (ge_mem_nhds ?_)
  exact lt_of_le_of_lt (beam F b ratio pos room w fw h i)
   (Real.exp_lt_exp.mpr (by linarith))
 obtain ⟨n,hn⟩:=ev.exists
 exact miss n (hn _ (mem n))
variable {K:Type} [Field K] [NumberField K] {H:Config.Costs S K} {v:FinEmb K p}
lemma copy [WAPI] (R:Arena H v) (he:0< ε):
  ∃t,0≤ t∧ ∀{α:Type} [Finite α] [Nonempty α] {c:Config S K α} {ts},Valid c ts→
   ∀{z:α→Bool},c.Holds (S.core 0) z→c.Holds (S.core (-t)) z→
   Meets (R.N c ts 0) (.leaf (fun i=>if z i then 1 else 0)) F (F.slab b) (d* ·)→
   R.cost (c+Config.record (S.core d) z) ts≤R.cost c ts+ ε:=by
 obtain ⟨bs,q⟩:=R.copy_bit F d ε pos he
 obtain ⟨t,ht,h⟩:=lamp F b ratio pos room R.compact bs he
 refine ⟨t,ht,fun ok _ held wall meet=> ?_⟩
 have s:=h _ (R.model ok held) (long_wall R ok held ht wall)
  (fun _ sub u _ low=>meet _ sub u _ low)
 simpa only [zero_add] using q ok held s
end Hoist
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Wind
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian
open MeasureTheory Filter ProbabilityTheory
open scoped Topology RealInnerProductSpace
variable {ι:Type} [Fintype ι]
def Sector.normals (K:Sector ι):=K.faces.image (dual ι)
@[simp] theorem Sector.zero_notMem_normals (K:Sector ι):0∉K.normals:=by
 simp [Sector.normals]
def camp (K:Sector ι) (t:ℝ) (U:Finset (Face ι)):Finset (Space ι):=
 K.normals.image (t• ·)∪U.image (dual ι)
theorem tilt_homogeneous (K:Sector ι) (H:Mom ι→ℝ) (hH:Continuous H)
   (hn: ∀p,0≤H p) (hsm: ∀p, ∀r:ℝ,0≤r→H (r•p)=r*H p):
   (∫x in (K:Set (Slope ι)),H (dir x) ∂angular ι)=
     rootTau* ∫p,K.cone.indicator H (mom ι p) ∂stdGaussian (Space ι):=by
 rw [←integral_indicator (show MeasurableSet (K:Set (Slope ι)) from K.compact.measurableSet),
   ←integral_const_mul,integral_eq_lintegral_of_nonneg_ae,
   integral_eq_lintegral_of_nonneg_ae]
 · congr 1
   rw [tilt]
   · refine lintegral_congr fun p=> ?_
     by_cases hp:0< mom ι p none
     · by_cases h:mom ι p∈K.cone
       · rw [Set.indicator_of_mem h,Set.indicator_of_mem
          (show slope _∈(K:Set (Slope ι)) from (Sector.cone_iff hp).mp h)]
         rw [←ENNReal.ofReal_mul (mul_nonneg rootTau_pos.le (show 0≤ p.fst from hp.le)),
          mul_assoc, ←hsm _ _ (show 0≤ p.fst from hp.le), ←mom_none,smul_dir_slope hp.ne']
       · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem
          (show slope _∉(K:Set (Slope ι)) from (Sector.cone_iff hp).not.mp h)]
         simp
     · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos rootTau_pos.le
         (show p.fst≤0 from not_lt.mp hp))]
       by_cases h:mom ι p∈K.cone
       · have H0:H 0=0:=by simpa using hsm 0 0 le_rfl
         rw [Set.indicator_of_mem h,Sector.eq_zero h ((not_lt.mp hp).antisymm (Sector.nonneg h))]
         simp [H0]
       · rw [Set.indicator_of_notMem h]
         simp
   · exact ((hH.comp continuous_dir).measurable.indicator K.compact.measurableSet).ennreal_ofReal
 · exact .of_forall fun p=>mul_nonneg rootTau_pos.le (Set.indicator_nonneg (fun p _=>hn p) _)
 · exact (measurable_const.mul
     ((hH.measurable.indicator K.cone_closed.measurableSet).comp
       (mom ι).continuous.measurable)).aestronglyMeasurable
 · exact .of_forall (Set.indicator_nonneg (fun p _=>hn _))
 · exact (((hH.comp continuous_dir).measurable).indicator K.compact.measurableSet).aestronglyMeasurable
variable {U V:Finset (Face ι)}
def faceTop (U:Finset (Face ι)) (p:Mom ι):ℝ:= ⨆ f:U,f.val p
theorem faceTop_le (hU:U.Nonempty) (p) (z:ℝ):
  faceTop U p≤z↔ ∀f∈U,f p≤z:=by
 have:Nonempty (↥U):=hU.to_subtype
 simp [faceTop,ciSup_le_iff (Finite.bddAbove_range _)]
theorem faceTop_mono (hU:U.Nonempty) (h:U⊆V) (p):faceTop U p≤ faceTop V p:=
 (faceTop_le hU ..).mpr fun _ hf=>(faceTop_le (hU.mono h) ..).mp le_rfl _ (h hf)
theorem faceTop_smul (hU:U.Nonempty) (p) {r:ℝ} (hr:0≤r):
  faceTop U (r•p)=r*faceTop U p:=by
 have:Nonempty (↥U):=hU.to_subtype
 simp [faceTop,Real.mul_iSup_of_nonneg hr]
theorem faceTop_image (hU:U.Nonempty) (p:Space ι):
  faceTop U (mom ι p)= support (U.image (dual ι)) p:=by
 exact eq_of_forall_ge_iff fun z=>by
  simp only [Finset.forall_mem_image,dual_inner,faceTop_le hU,support_le (hU.image (dual ι))]
theorem faceTop_sup (hU:U.Nonempty) (p):faceTop U p=U.sup' hU (· p):=
 eq_of_forall_ge_iff fun z=>by simp [faceTop_le hU]
theorem continuous_faceTop (hU:U.Nonempty):Continuous (faceTop U):=by
 simp_rw [show faceTop U=_ from funext (faceTop_sup hU)]
 exact .finset_sup'_apply _ fun _ _=>ContinuousLinearMap.continuous _
variable (K:Sector ι)
theorem camp_nonempty (t U):(camp K t U).Nonempty:=
 ((K.faces_nonempty.image _).image _).mono Finset.subset_union_left
private theorem max_support {t:ℝ} (ht:0≤ t) (hU:U.Nonempty) (p):
  support (camp K t U) p= max (t*faceTop K.faces (mom ι p)) (faceTop U (mom ι p)):=by
 rw [←faceTop_smul K.faces_nonempty _ ht]
 refine eq_of_forall_ge_iff fun z=> ?_
 rw [support_le (camp_nonempty ..)]
 simp only [camp,Sector.normals,Finset.forall_mem_union,Finset.forall_mem_image,
  real_inner_smul_left,dual_inner,max_le_iff,faceTop_le K.faces_nonempty,faceTop_le hU,
  map_smul,smul_eq_mul]
private theorem away:
  ∀ᵐ p ∂stdGaussian (Space ι),faceTop K.faces (mom ι p)≠0:=by
 have ae: ∀ᵐ p ∂stdGaussian (Space ι), ∀n∈K.normals, ⟪n,p⟫ ≠0:=
  (eventually_all_finset _).mpr fun n hn=>projection_ae (by rintro rfl;simp at hn)
 filter_upwards [ae] with p h
 obtain ⟨n,hn,e⟩:=attains (K.faces_nonempty.image (dual ι)) p
 rw [faceTop_image K.faces_nonempty,e]
 exact h _ hn
theorem width_limit (hU:U.Nonempty) (h:U⊆V):
   Tendsto (fun t=>gwidth (camp K t V)-gwidth (camp K t U)) atTop
     (𝓝 (∫x in (K:Set (Slope ι)),faceTop V (dir x)-faceTop U (dir x) ∂angular ι)):=by
 have hV:=hU.mono h
 rw [tilt_homogeneous K (fun p=>faceTop V p-faceTop U p)
   ((continuous_faceTop hV).sub (continuous_faceTop hU))
   (fun p=>sub_nonneg.mpr (faceTop_mono hU h p))
   (fun p r hr=>by rw [faceTop_smul hV _ hr,faceTop_smul hU _ hr,mul_sub])]
 simp_rw [width_eq, ←mul_sub, ←integral_sub (integrable _) (integrable _)]
 apply Tendsto.const_mul
 apply tendsto_integral_filter_of_dominated_convergence
   (fun p=>faceTop V (mom ι p)-faceTop U (mom ι p))
 · exact .of_forall fun _=>((integrable _).sub (integrable _)).aestronglyMeasurable
 · filter_upwards [eventually_ge_atTop 0] with t ht
   apply Eventually.of_forall
   intro p
   rw [max_support K ht hV,max_support K ht hU,Real.norm_eq_abs]
   have:=faceTop_mono hU h (mom ι p)
   rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl this)),sub_le_iff_le_add,
     max_le_iff]
   exact ⟨(le_max_left ..).trans (le_add_of_nonneg_left (sub_nonneg.mpr this)),
     (sub_add_cancel ..).symm.le.trans (add_le_add le_rfl (le_max_right ..))⟩
 · simp_rw [faceTop_image hV,faceTop_image hU]
   exact (integrable _).sub (integrable _)
 · filter_upwards [away K] with p hp
   apply tendsto_const_nhds.congr'
   have equivalence:mom ι p∈K.cone↔faceTop K.faces (mom ι p)≤0:=by
     rw [Sector.cone_faces,faceTop_le K.faces_nonempty]
   rcases hp.lt_or_gt with hn|hn
   · rw [Set.indicator_of_mem (equivalence.mpr hn.le)]
     filter_upwards [eventually_ge_atTop 0,
      eventually_ge_atTop (faceTop U (mom ι p)/faceTop K.faces (mom ι p))] with t ht ht'
     have hm:=(div_le_iff_of_neg hn).mp ht'
     rw [max_support K ht hV,max_support K ht hU,
      max_eq_right (hm.trans (faceTop_mono hU h _)),max_eq_right hm]
   · rw [Set.indicator_of_notMem (equivalence.not.mpr hn.not_ge)]
     filter_upwards [eventually_ge_atTop 0,
      eventually_ge_atTop (faceTop V (mom ι p)/faceTop K.faces (mom ι p))] with t ht ht'
     have hm:=(div_le_iff₀ hn).mp ht'
     rw [max_support K ht hV,max_support K ht hU,max_eq_left hm,
      max_eq_left ((faceTop_mono hU h _).trans hm),sub_self]
end OAI.NumberTheory.EllipticRank.Wind
end
end
-- Provided by B065Market
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Window
def Recipe.edge (d:Recipe) {r} (G:Gear r):=if d.rank then G.g else 0
namespace Layout
variable {I E:Type} [Fintype I] [Fintype E] (L:Layout I E)
def blemish:= ∑i,(L.slot i).blemish
def error (θ):=L.ret.error L.d θ*L.cover
omit [Fintype E] in
lemma error_nonneg (θ):0≤L.error θ:=mul_nonneg (L.ret.error_nn ..) L.cover_nn
variable {g:Scale} {S:Set Nat.Primes} {θ:Nat.Primes→ℝ} {r:ℝ}
 (G:Gear r) (R:Tracks S θ) (χ:Color) (K:ℝ)
structure Ledger (scores:I×Bool→L.d.Reg→ g.R):Prop where
 net (i):Capped (- ∑j,scores i j) (K*(L.slot i).loss L.d)
 bank (i):
  let q:=L.slot i
  Capped (g.ofReal q.buy*scores i none)
   (G.charge*L.d.rush none+K*(q.blemish+q.buy*q.loss L.d)
    -L.d.edge G*q.mass)
 pay (j:L.d.Run):
  Capped (g.ofReal (L.d.tag j)*
    (∑i,g.ofReal (L.slot i).buy*scores i (some j)))
   (G.charge*L.d.rush j+L.d.pulse j*(K*L.blemish)+
    L.d.load j^2*(L.cover+K*L.error θ-L.reward R χ))
namespace Ledger
variable {L G R χ K} {scores:I×Bool→L.d.Reg→ g.R}
 (h:L.Ledger G R χ K scores)
include h
private lemma lower (hc:G.charge≤K) (hk:0≤K):
  Capped (-(∑j:L.d.Run, ∑i,g.ofReal (L.slot i).buy*scores i (some j)))
   (256*K*L.cost-L.d.edge G*L.mass):=by
 rw [Finset.sum_comm,←Finset.sum_neg_distrib,cost,mass,Finset.mul_sum,Finset.mul_sum,
  ←Finset.sum_sub_distrib]
 apply Capped.sum
 intro i _
 have t:=(h.net i).scale (L.slot i).buy_pos.le
 rw [Fintype.sum_option] at t
 change Capped (g.ofReal _*_) _ at t
 have s:=(h.bank i).add t
 rw [←mul_add,show ∀a b:g.R,a+ -(a+b)= -b by intros;abel,
   mul_neg,Finset.mul_sum] at s
 apply s.mono
 generalize L.slot i=q
 rw [Recipe.rush]
 have hl:=q.loss_pos L.d
 have hb:=q.buy_pos
 have hf:=L.d.fee_pos
 have z:16*L.d.fee+q.blemish+2*(q.buy*q.loss L.d)≤256*q.cost L.d:=by
  linarith [q.blemish_budget L.d,q.loss_budget L.d,mul_pos hb hl]
 linear_combination K*z+16*L.d.fee*hc
private lemma upper (hr:0<r) (hk:0≤K):
  Capped (∑j:L.d.Run, ∑i,g.ofReal (L.slot i).buy*scores i (some j))
   (G.charge*(L.d.wind*(1+30/L.d.N))+16*K*L.cost+
    L.d.wind*(L.cover+K*L.error θ-L.reward R χ)):=by
 let Remainder:=L.cover+K*L.error θ-L.reward R χ
 have s (j:L.d.Run):
   Capped (∑i,g.ofReal (L.slot i).buy*scores i (some j))
    (G.charge*(L.d.peak j^2/L.d.tag j)+
     L.d.load j/L.d.tag j*(K*L.blemish/4)+
     L.d.load j^2/L.d.tag j*Remainder):=by
  have pos:0<L.d.tag j:=by linarith [(L.d.tag_range j).1]
  have p:g.ofReal (L.d.tag j)≠0:=
   ne_of_gt ((St.cast_lt ..).mpr pos)
  have k:=(h.pay j).div pos.le
  change Capped ((_*_)/g.ofReal _) _ at k
  rw [mul_div_cancel_left₀ _ p] at k
  apply k.mono
  rw [Recipe.rush,Recipe.pulse]
  unfold Remainder
  exact le_of_eq (by ring)
 refine (Capped.sum _ (fun j _=>s j)).mono ?_
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,
  ←Finset.sum_mul,L.d.wind_eq,L.d.load_sum,one_mul]
 refine add_le_add (add_le_add
  (mul_le_mul_of_nonneg_left L.d.peak_sum (G.charge_nonneg hr)) ?_) le_rfl
 have t:L.blemish≤64*L.cost:=by
  rw [cost,Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _=>Strip.blemish_budget ..)
 linear_combination (K/4)*t
theorem bound (hr:0<r) (hc:G.charge≤K):L.Bound G R χ (1024*K):=by
 have hk:=(G.charge_nonneg hr).trans hc
 have n:=(h.lower hc hk).add (h.upper hr hk)
 rw [neg_add_cancel] at n
 obtain ⟨wb,_,wd⟩:=L.d.wind_bounds
 have e:L.d.wind*L.debit G≤L.d.edge G*L.mass:=by
  rw [debit,Recipe.edge]
  split
  · have:=G.hg;have:=L.mass_nn
    linear_combination (G.g*L.mass)*wd
  · simp
 apply le_of_mul_le_mul_left _ (show 0<L.d.wind by linarith)
 change _≤_*(_+1024*K*(L.cost+L.error θ))
 have:=L.cost_nn;have:=L.error_nonneg θ
 have t:272*K*L.cost≤L.d.wind*(1024*K*L.cost):=by
  have:(272:ℝ)≤L.d.wind*1024:=by linarith
  linear_combination K*L.cost*this
 have u:0≤1023*K*L.d.wind*L.error θ:=by
  have:0≤L.d.wind:=by linarith
  positivity
 linear_combination n.nonneg+t+e+u
end Ledger
end Layout
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- Provided by B071Bar
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
namespace Slope
open Stairs
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κD:HX.Sig G} {D:HX G κD} {V:C.Obj} {W:D.Obj}
variable (S:Slope V) (u:(NSA.fixed ℝ))
set_option synthInstance.maxSize 2048 in
def apron (r:(NSA.fixed ℝ)):=if r≤u then (⊤ :V.Sub) else S.tail r
set_option synthInstance.maxSize 2048 in
theorem legal_apron:Legal (S.apron u):=by
 exact legal_fun fun I _ a=>plot_ite (legal_truth.map
  (Lift.plot_map₂ (fun x y:ℝ=>x≤y) a (legal_auto u I)))
  (legal_auto (⊤:V.Sub) I) (S.legal.map a)
private theorem lifted65 {x:G.R}:
  Much 2 x 1↔(⊥:Scale).Tiny x.val:=by
 have h:=not_congr (C38.changeG (g:=⊥) (G:=G) (x:=1) (y:=x) bot_le)
 rw [Scale.Tiny,Scale.v_bot]
 rw [Scale.v_bot,Scale.res_ofNat,Scale.R.val_one] at h
 exact h
private theorem base65 {x:Hy ℝ}:
  Much 2 x 1↔(⊥:Scale).Tiny x:=by
 rw [Scale.Tiny,Scale.v_bot]
private theorem read65 {x:Hy ℝ} (h:Much 2 x 1):Much 2 (G.res x) 1:=by
 have m:=(base65.mp h)
 have a:=(Scale.res_approx (m.mod.mono (bot_le:G≥⊥)))
 exact lifted65.mpr (by simpa only [sub_sub_cancel] using m.sub (Scale.Tiny.mono a bot_le))
private theorem down65 {x y:Hy ℝ} (a:0≤x) (b:x≤y) (h:(⊥:Scale).Tiny y):
  (⊥:Scale).Tiny x:=
 Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg a).le.trans (b.trans (le_abs_self _)))) h
set_option synthInstance.maxSize 2048 in
def shelf:=ramp (S.apron u) (S.legal_apron u)
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma shelf_follows:Follows (S.apron u) (S.shelf u):=
 Nested.follows (by
  intro r q hr hq h
  unfold apron
  split_ifs with a b
  · exact le_rfl
  · exact (b (h.trans a)).elim
  · exact le_top
  · exact S.nested hr hq h) (S.legal_apron u)
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma shelf_lift {f:CutMap V W} (R:Slope W)
   (h: ∀r,StairFrac r→f (S.tail r)=R.tail r):
   f.map (S.shelf u)=R.shelf u:=by
 apply HX.Obj.Flag.ext
 intro x
 rw [CutMap.cut_map]
 refine (S.shelf_follows u).through (R.shelf_follows u)
   (fun a b=>f a=b) f.top f.bot ?_ x
 intro r hr
 unfold apron;split
 · exact f.top
 · exact h r hr
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma shelf_small (p:0≤u) (hu:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (u) (1)):OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((S.shelf u).nd S.flag) (1):=by
 have on:=(S.shelf_follows u).on
 have off:=S.follows.on
 have n:(S.shelf u).Nudged S.flag (2*u):=by
  constructor
  · intro t
    by_cases l:t-2*u≤(grid G).lo
    · rw [off.low l];exact le_top
    apply le_trans _ (S.flag.antitone (show t-2*u≤ t by linarith only [p]))
    rcases (grid G).cases t with a|b|⟨i,h⟩
    · rw [off.low a];exact le_top
    · rw [on.high b];exact bot_le
    rw [lo] at l
    rw [(S.shelf_follows u).cell h,S.follows.cell h,
       apron,ite_eq_right (by linarith [(frac_spec i).1,(frac_spec i).2.1,h.2])]
  · intro t
    apply le_trans _ ((S.shelf u).antitone (show t-2*u≤ t by linarith only [p]))
    refine S.follows.through (S.shelf_follows u) (· ≤ ·) le_rfl le_rfl ?_ t
    intro r _;unfold apron;split
    · exact le_top
    · exact le_rfl
 have tiny:Much 2 (2*u) 1:=by rw [two_mul];exact Much.add hu hu
 have m:G.Mod (2*u):=Grow.weaken (Much.grow tiny)
 have r:0≤G.res (2*u):=B35.nonneg m (by linarith only [p])
 have a:=n.nd₁ m
 rw [max_eq_left r] at a
 have l:((S.shelf u).nd S.flag)^2≤(G.res (2*u))^2:=by
  rw [sq (G.res _)]
  exact (n.nd_sq m).trans (mul_le_mul_of_nonneg_left a r)
 have b:=(sq_le_sq₀ ((S.shelf u).nd_nonneg S.flag) r).mp l
 exact Grow.trans_much (Grow.of_abs_le (by
  rw [abs_of_nonneg ((S.shelf u).nd_nonneg S.flag),abs_of_nonneg r];exact b)) (read65 tiny)
private theorem frac65:Legal (@frac G):=by
 refine legal_fun fun I _ i=>?_
 have g:=legal_auto (grid G) I
 exact PV.add (PV.div (PV.add (Grain.plot_left g i) (Grain.plot_right g i)) (legal_auto (2:Hy ℝ) I))
  (legal_auto (1/2:Hy ℝ) I)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
private lemma drop {f:index G→G.R} (l:Legal f)
  (h: ∀i,OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (frac i)→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (f i) (1)):
  ∃u:(NSA.fixed ℝ),0≤u∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (u) (1)∧ ∀i, ¬frac i≤u→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (f i) (1):=by
 letI:=Scale.Small.testable G (grid G).cell
 obtain ⟨g,t⟩:=l.approxRes
 have k (j:index G):(⊥:Scale).Tiny (g j-(f j).val):=Scale.Tiny.mono (G:=G) (t j) bot_le
 have m (j:index G):(⊥:Scale).Tiny (min (frac j) |g j|):=by
  have p:=le_min (part j).1.le (abs_nonneg (g j))
  by_cases a:Grow 2 1 (frac j)
  · apply down65 p (min_le_right ..)
    have w:=(k j).add (lifted65.mp (h j a))
    rw [sub_add_cancel] at w
    exact w.abs
  exact down65 p (min_le_left ..) (base65.mp a)
 have ag:Legal (fun j:index G=>|g j|):=
  legal_fun fun _ _ i=>NSA.legal_abs.map ((legal_ieval_const g).map i)
 have reg:Legal (fun j:index G=>min (frac j) |g j|):=legalR₂ min frac65 ag
 obtain ⟨v,mv,p,e⟩:=Legal.exists_tiny_bound (G:=⊥) reg m
 refine ⟨v,p.le,base65.mpr mv,fun i hi=>lifted65.mpr ?_⟩
 have r₀:min (frac i) |g i|≤v:=(le_abs_self _).trans (e i)
 have q:|g i|≤v:=(min_le_iff.mp r₀).resolve_left hi
 have r:(⊥:Scale).Tiny (g i):=Grow.trans_much (Grow.of_abs_le (q.trans (le_abs_self _))) mv
 simpa only [sub_sub_cancel] using r.sub (k i)
set_option synthInstance.maxSize 2048 in
def beep (X:V.Flag) (i:index G):=
 profile (S.apron u) X i*V.volumeUnit⁻¹
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma legal_beep:Legal (S.beep u):=by
 refine legal_fun fun _ _ x=>plot_fun fun I r _ i=>?_
 have up:=x.reindex r
 have g:=legal_auto (grid G) I
 have a:=PV.add (PV.div (PV.add (Grain.plot_left g i) (Grain.plot_right g i)) (legal_auto (2:Hy ℝ) I))
  (legal_auto (1/2:Hy ℝ) I)
 have m:=((Obj.Flag.legal_moment.map (legal_auto V I)).app up).app ((S.legal_apron u).map a)
 have t:=(Scale.legal_mul.map (legal_wish.map i)).app ((Obj.Flag.legal_tr.map (legal_auto V I)).app up)
 exact (Scale.legal_mul.map ((Scale.legal_sub.map m).app t)).app (legal_auto V.volumeUnit⁻¹ I)
set_option synthInstance.maxSize 2048 in
private lemma shelf_pair (X:V.Flag):
  (S.shelf u).npair X=avg (S.beep u X):=by
 rw [Flag.npair_eq,(S.shelf_follows u).pair,div_eq_mul_inv]
 exact (avg_mul _ _ ((S.shelf_follows u).profile_legal X)).symm
set_option synthInstance.maxSize 2048 in
private lemma beep_eq (X:V.Flag) (i):
   S.beep u X i= if frac i≤u then G.res (frac i)*X.ntr else S.signal X i:=by
 rw [beep,profile,apron]
 split
 · rw [wish_eq,Flag.moment_top,Flag.ntr_eq]
   ring
 rfl
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma compare (R:Slope W) (X:V.Flag) (Y:W.Flag)
  (t:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.ntr-Y.ntr) (1))
  (h: ∀i,OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (frac i)→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (S.signal X i-R.signal Y i) (1)):
  ∃u:(NSA.fixed ℝ),0≤u∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (u) (1)∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) ((S.shelf u).npair X-(R.shelf u).npair Y) (1):=by
 have sub {f g:index G→G.R} (l:Legal f) (k:Legal g):Legal (fun i=>f i-g i):=
  legal_fun fun _ _ a=>(Scale.legal_sub.map (l.map a)).app (k.map a)
 obtain ⟨u,p,q,e⟩:=drop (sub (S.legal_signal.app (legal_auto X)) (R.legal_signal.app (legal_auto Y))) h
 have a:=(S.legal_beep u).app (legal_auto X)
 have d:=(R.legal_beep u).app (legal_auto Y)
 obtain ⟨i,k⟩:=some_average _ (sub a d)
 have b:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (S.beep u X i-R.beep u Y i) (1):=by
  rw [beep_eq,beep_eq]
  split
  · rename_i s
    rw [←mul_sub]
    have j:=down65 (part i).1.le s (base65.mp q)
    exact Much.mul_bounded (read65 (base65.mpr j)) t
  exact e i (by assumption)
 refine ⟨u,p,q,?_⟩
 rw [shelf_pair,shelf_pair,←avg_sub _ _ a d]
 exact Grow.trans_much (Grow.of_abs_le k) b
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma neutral_of_signal (X Y:V.Flag) (d:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (X.nd Y) (1))
  (h: ∀i,OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (frac i)→OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (S.signal X i-S.signal Y i) (1)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (S.flag.npair X-S.flag.npair Y) (1):=by
 have w:Grow 2 (X.ntr-Y.ntr) 1:=
  (Grow.of_abs_le ((X.abs_ntr_sub_le_nd₁ Y).trans ((X.nd₁_le_nd Y).trans (le_abs_self _)))).trans d
 obtain ⟨u,p,q,k⟩:=S.compare S X Y w h
 have e:=(S.shelf u).abs_npair_diff S.flag X Y
 have t:=Grow.trans_much (Grow.of_abs_le (e.trans (le_abs_self _))) (Much.mul_bounded (S.shelf_small u p q) d)
 have j:=Much.add k (Grow.trans_much (Grow.of_abs_le (abs_neg _).le) t)
 convert j using 1
 abel
end Slope
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Prism Assembly Window
set_option synthInstance.maxSize 2048 in
def Pitch (a:(NSA.fixed ℝ)) (x:ℝ):=HasSt a (Real.exp x)
set_option synthInstance.maxSize 2048 in
lemma Pitch.root {a x} (p:Pitch a x):HasSt (hsqrt a) (Real.exp (x/2)):=by
 have n:0<a:=lt_of_not_ge fun he=>
  (HasSt.lt .zero p).mp (Real.exp_pos x) (AlmostLE.of_le he)
 have sq:(hsqrt a)^2=a:=(trop_hsqrt a).2.trans (max_eq_left n.le)
 have b:Grow 2 (hsqrt a) 1:=by
  refine Grow.trans ?_ (Grow.add (HasSt.bdd p) (Grow.refl 1))
  apply Grow.of_abs_le
  rw [abs_of_nonneg (trop_hsqrt a).1,abs_of_pos (by positivity:0<a+1)]
  nlinarith [sq_nonneg (hsqrt a-1)]
 have h:=has_sts b
 have st:=h.pow 2
 rw [sq] at st
 have nn:=(HasSt.le .zero h).mpr (AlmostLE.of_le (trop_hsqrt a).1)
 rwa [Real.exp_half,←st.unique p,Real.sqrt_sq nn]
variable (d:Recipe) (q:Strip)
set_option synthInstance.maxSize 2048 in
def pitchFactor (q:Strip) (x:ℝ):=Real.exp ((q.x-x)/2)
set_option synthInstance.maxSize 2048 in
def stroke (g:ℝ):=q.δ d*g
set_option synthInstance.maxSize 2048 in
lemma normRate {a x g v} (p:Pitch a x) (h:HasSt v g)
  {ε:(NSA.fixed ℝ)} (e:0< ε):
  HasSt (ε/std (d.N:ℝ)*v/(ε*hsqrt a))
    (stroke d q g*pitchFactor q x):=by
 rw [stroke,pitchFactor,mul_right_comm,q.exp_transfer,
  neg_div,Real.exp_neg]
 rw [mul_div_assoc,div_mul_eq_div_div]
 have n:0<(d.N:ℝ):=by nlinarith [d.casts]
 convert ((p.root.inv (Real.exp_ne_zero _)).div (.of_std _) n.ne').mul h using 1
 field_simp
variable (i:lane)
set_option synthInstance.maxSize 2048 in
def whirr:=stroke d q (-2*(q.σ*sign d i))
set_option synthInstance.maxSize 2048 in
def wow:=stroke d q (-2*d.η*jit i)
set_option synthInstance.maxSize 2048 in
def note (x:ℝ):=q.paint d (sign d i) (jit i) x
set_option synthInstance.maxSize 2048 in
lemma note_eq (x v:ℝ):
  note d q i x v=
   (1-1/2)*(whirr d q i*clip q.C (pitchFactor q x*v))+
   1/2*(wow d q i*clip (q.C/d.η) (pitchFactor q x*v)):=by
 unfold note Strip.paint whirr wow stroke pitchFactor
 ring
set_option synthInstance.maxSize 2048 in
lemma whirrWidth:HasSt (std (halfWidth d q)) (|whirr d q i| *q.C):=by
 have h: |q.σ*sign d i| =1:=by
  rcases q.sign with a|a<;>rcases sign_val d i with b|b<;> simp [a,b]
 rw [whirr,stroke,abs_mul,abs_of_pos (q.δ_pos d),abs_mul,h]
 convert HasSt.of_std (halfWidth d q) using 1
 rw [abs_neg,abs_of_pos (by norm_num:(0:ℝ)<2),mul_one,mul_assoc]
 rfl
set_option synthInstance.maxSize 2048 in
lemma wowWidth:HasSt (lip d q i) (|wow d q i| *(q.C/d.η)):=by
 rw [lip_eq,wow,stroke,abs_mul,abs_of_pos (q.δ_pos d),abs_mul,abs_mul,
  abs_neg,abs_of_pos (by norm_num:(0:ℝ)<2),abs_of_pos d.jitter]
 convert (HasSt.of_std (halfWidth d q)).mul (jit_st i).abs using 1
 rw [show halfWidth d q=q.δ d*(2*q.C) by rfl]
 field_simp [d.jitter.ne']
set_option synthInstance.maxSize 2048 in
def Bandpass (d:Recipe) (q:Strip):=d.rank= true→q.σ=1
variable {a:(NSA.fixed ℝ)} {x:ℝ} {ε:(NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
lemma whirr_rate (p:Pitch a x) (e:0< ε) (c:Bandpass d q):
  HasSt (ask d q ε i/(ε*hsqrt a)) (whirr d q i*pitchFactor q x):=by
 rw [ask_eq,signed d q c]
 exact normRate d q p ((HasSt.ofNat 2).neg.mul (.of_std _)) e
set_option synthInstance.maxSize 2048 in
lemma wow_rate (p:Pitch a x) (e:0< ε):
  HasSt (murmur d ε i/(ε*hsqrt a)) (wow d q i*pitchFactor q x):=by
 rw [murmur_eq]
 exact normRate d q p (((HasSt.ofNat 2).neg.mul (.of_std _)).mul (jit_st i)) e
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Flow (Test)
variable {F:Flow}
def Cap (c:Flow.Ctx F) (v) (s) (t x) (b:ℝ):=
 ∀u,c.Q v s (t+u+x)≤c.Q v s (t+u)+b
namespace Cap
variable {c:Flow.Ctx F} {v:Option F.V} {s:c.I→ℝ}
variable {t x y:Test (F.ports v) c.Ω} {a b:ℝ}
variable {α ι:Type}
lemma add_base (h:Cap c v s t x a) (z):Cap c v s (t+z) x a:=by
 intro u
 rw [add_assoc t z u]
 exact h _
lemma chain (h:Cap c v s t x a) (g:Cap c v s (t+x) y b):
  Cap c v s t (x+y) (a+b):=by
 intro u
 have e:=g u
 rw [add_right_comm t x u] at e
 rw [←add_assoc, ←add_assoc]
 exact e.trans (add_le_add (h u) le_rfl)
lemma add (h:Cap c v s t x a) (g:Cap c v s t y b):
  Cap c v s t (x+y) (a+b):=
 h.chain (g.add_base _)
lemma zero:Cap c v s t 0 0:=by intro u;simp
lemma sum (I:Finset ι) {x:ι→_} {b:ι→_} (h: ∀i∈ I,Cap c v s t (x i) (b i)):
  Cap c v s t (∑i∈ I,x i) (∑i∈ I,b i):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simpa only [Finset.sum_empty] using (zero (t:=t))
 | @insert _ _ ne ih=>
  rw [Finset.sum_insert ne,Finset.sum_insert ne]
  exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ i=>h _ (Finset.mem_insert_of_mem i))
lemma enlarge (h:Cap c v s t x a) (le:a≤b):Cap c v s t x b:=
 fun u=>(h u).trans (add_le_add le_rfl le)
variable [F.Laws]
lemma down (h:Cap c v s t x a) (le:y≤x):Cap c v s t y a:=
 fun u=>(c.Q_mono v s (add_le_add le_rfl le)).trans (h u)
lemma via (h:Cap c v s t x a) (g:Cap c v s (t+x) y b):Cap c v s t y (a+b):=
 (h.chain g).down Test.snd_le
lemma eval (h:Cap c v s 0 x a):c.Q v s x≤a:=by simpa using h 0
lemma of_sep [Fintype ι] {d:ℝ} {β:ι→Type}
  (z: ∀i,c.Ω→β i) (b:ι→ℝ)
  (h: ∀i,Cap c v s t (Test.exact d (z i)) (b i))
  {f:c.Ω→α} (sep: ∀j k,(∀i,z i j=z i k)→f j= f k):
  Cap c v s t (Test.exact d f) (∑i,b i):=by
 refine (sum Finset.univ (fun i _=>h i)).down (Test.exact_le.mpr ?_)
 intro j k e
 exact sep j k fun i=>e.eq (Test.le_total (fun r=>Test.exact d (z r)) i)
lemma via_bits {f:c.Ω→α} {d:ℝ}
  (bit: ∀g:α→Bool,Cap c v s t (Test.exact d (g∘f)) 0):
  Cap c v s t (Test.exact d f) 0:=by
 classical
 let:=Fintype.ofFinite c.Ω
 let g (j:c.Ω) (b:α):=decide (f j=b)
 have sep: ∀j k,(∀i,(g i∘f) j=(g i∘f) k)→f j= f k:=by
  intro j k e
  simpa [g] using (e j).symm
 simpa using of_sep (fun i=>g i∘f) (fun _=>0) (fun _=>bit _) sep
end Cap
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
namespace OAI.NumberTheory.RankCircuits.EC
namespace Existence
variable {a b:ℤ}
lemma positive (hd:4*a^3+27*b^2≠0) {r} (hr:0<r)
   (P:Fin r→Points a b ℚ) (hP:LinearIndependent ℤ P):
   ∃E:Env,E.Matches (shortCurve a b) r:=by
 obtain ⟨T,h⟩:=exists_fits hd
 let M:=h.model
 let D:=standard.curve (F:=ℚ) (smooth_char_zero hd)
 let i:=algebraMap ℚ ℂ
 let s:=(D.map M.curve i).comp (Steps.combine P)
 have inj:Function.Injective s:=
   (D.map_injective ..).comp (Steps.injective hP)
 have rat x:M.Rational (s x):=by
   intro g
   unfold s
   rw [AddMonoidHom.comp_apply]
   apply M.curve.ext (by simp)
   · rw [Model.curve_x,M.auto_x,←M.curve_x,D.x_map M.curve]
     exact map_ratCast ..
   · rw [Model.curve_y,M.auto_y,←M.curve_y,D.y_map M.curve]
     exact map_ratCast ..
 obtain ⟨E,ha,hb,rank,rad⟩:=Model.env (rad:=1) hr one_ne_zero inj rat
 refine ⟨E, .inr ⟨rank.symm,rad⟩,E.cos_twist ?_ ?_⟩
 · rw [rad,one_pow,one_mul];exact ha
 · rw [rad,one_pow,one_mul];exact hb
lemma quarter {d:ℤ} (h:d=1+16*a+64*b):
  On (d^2*a) (d^3*b) ((d:ℂ)/4) ((d:ℂ)^2/8):=by
 unfold On
 have hc:(d:ℂ)=1+16*a+64*b:=by exact_mod_cast h
 push_cast
 linear_combination (d:ℂ)^3/64*hc
lemma deep {M:Model} {d:ℤ} (odd: ¬2∣d)
  {P} (ne:P≠0) (hx:M.T.x P=d/4):
  ¬IsOfFinAddOrder P:=by
 intro ht
 let p:Nat.Primes:=⟨2,Nat.prime_two⟩
 obtain ⟨e⟩:=nonempty_ringEquiv_Cp p
 have unit:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_int_unit e d).mpr (by exact_mod_cast odd)
 have hv:(World.fin e).v (M.T.x P)=(4:ℝ):=by
  rw [hx,show (4:ℂ)=(p.val:ℂ)^2 by norm_num [p],
    map_div₀,map_pow,unit,World.v_p]
  norm_num [p]
 have hsq:=OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_x M (.fin e) ne
 rw [hv,max_eq_right (by norm_num:(1:ℝ)≤4)] at hsq
 have hsq' :M.rho (.fin e) P^2=(1:ℝ)/4:=by
  linarith only [hsq]
 have h4:M.rho (.fin e) P^4=(1:ℝ)/16:=by
  calc
    _=(M.rho (.fin e) P^2)^2:=by ring
    _=_:=by rw [hsq'];norm_num
 have ht' :=M.rho_tors e ne ht
 rw [h4] at ht'
 norm_num [p] at ht'
lemma rank_zero (hd:4*a^3+27*b^2≠0):
   ∃E:Env,E.Matches (shortCurve a b) 0:=by
 let d:=1+16*a+64*b
 have odd: ¬2∣d:=by unfold d;omega
 have dn:d≠0:=by
   intro h0
   exact odd (by rw [h0];exact dvd_zero _)
 have smooth:4*(d^2*a)^3+27*(d^3*b)^2≠0:=by
   rw [discr_twist];exact mul_ne_zero (pow_ne_zero _ dn) hd
 obtain ⟨T,h⟩:=exists_fits smooth
 let M:=h.model
 obtain ⟨P,ne,hx,hy⟩:=M.curve.exists_pt (quarter (a:=a) (b:=b) (d:=d) rfl)
 rw [Model.curve_x] at hx
 rw [Model.curve_y] at hy
 have rp:M.Rational P:=by
   intro g
   apply M.curve.ext (by simp)
   · rw [Model.curve_x,M.auto_x,hx,map_div₀,map_intCast,map_ofNat]
   · rw [Model.curve_y,M.auto_y,hy,map_div₀,map_pow,map_intCast,map_ofNat]
 let s:Steps 1 →+Pt:=
   { toFun:=fun x=>x 0•P
     map_zero' :=zero_smul _ _
     map_add' :=fun _ _=>add_smul .. }
 have inj:Function.Injective s:=by
   intro x y e
   ext i
   rw [Subsingleton.elim i 0]
   exact (injective_zsmul_iff_not_isOfFinAddOrder.mpr (deep odd ne hx)) e
 have rat x:M.Rational (s x):=by
   intro g
   change M.auto g (x 0•P)=_
   rw [map_zsmul,rp g]
   rfl
 obtain ⟨E,ha,hb,_,rad⟩:=Model.env (E:=M) (r:=1) (rad:=d) (a:=s) (by decide) dn inj rat
 refine ⟨E, .inl rfl,E.cos_twist ?_ ?_⟩
 · rw [rad];exact ha
 · rw [rad];exact hb
end Existence
theorem existence:Existence:=by
 intro W hw
 obtain ⟨a,b,rfl⟩: ∃a b,W= shortCurve a b:=
   ⟨W.a₄,W.a₆,by ext<;> simp [shortCurve,hw.1,hw.2.1,hw.2.2.1]⟩
 have hd:=hw.2.2.2
 rw [shortCurve_delta] at hd
 have nd:=right_ne_zero_of_mul hd
 intro r P h
 rcases r.eq_zero_or_pos with rfl|hp
 · exact Existence.rank_zero nd
 · exact Existence.positive nd hp P h
end OAI.NumberTheory.RankCircuits.EC
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
open HX.Obj
variable {z:Station} {m:Scale} {r:Aperture} {s:Slot}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
theorem CanTrim.moment {t} (u:r.CanTrim z r.w t) (f:r.Fits z s) (X):
  let a:=r.crop r.w t
  (r.φ z s X).moment ((r.chamber z).rollIm (a.depth z))=
   (r.φ z s X).tr-(a.φ z s X).tr:=by
 dsimp only
 rw [←u.trim_depth_ker]
 rw [f.φ_eq,(u.crop_fits f).φ_eq,Flag.moment]
 have k (V):
   ((r.trim z r.w t).ker⊓f.φMap V).dim=
    (f.φMap V).dim-((u.crop_fits f).φMap V).dim:=by
  have e:(r.trim z r.w t).image (f.φMap V)=(u.crop_fits f).φMap V:=
   u.trim_φCut f V
  rw [inf_comm,←e,eq_sub_iff_add_eq]
  exact Hom.dim_inf_ker_add_image ..
 rw [Flag.lift_layer _ _ (Flag.legal_dim_at _),Flag.tr_layer,Flag.tr_layer, ←Piece.integral_sub]
 apply congrArg Piece.integral
 apply Piece.ext
 intro c
 simp only [Flag.density_val,Piece.sub_val]
 rw [←f.φMap.map_zero,←(u.crop_fits f).φMap.map_zero]
 simp only [CutMap.cut_map,k];ring
namespace Backlit
variable (b:r.Backlit z m s) (a:r.Solid z m)
include b a
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
theorem moment {X} (x:X.Fits m) (e):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) ((r.φ z s X).moment ((r.chamber z).rollIm e)) (
    ((r.chamber z).rollIm e).dim*X.ntr):=by
 have tr:=b.tr_rate (b.slot a) x
 rcases le_or_gt e 0 with l|p
 · have h:=(r.chamber z).rollIm_anti l
   rw [Obj.rollIm_zero] at h
   rw [top_unique h,Flag.moment_top,Sub.dim_top]
   exact tr
 rcases le_or_gt (r.depth z) e with l|q
 · have h:=(r.chamber z).rollIm_anti l
   rw [a.ok.free.kill] at h
   rw [bot_unique h,Flag.moment_bot,Sub.dim_bot,zero_mul]
   exact AlmostEq.refl _
 rw [a.ok.depth] at q
 have lo:0≤e.val:=by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr p.le
 have hi:e.val≤r.h:=by
   by_contra! h
   exact q.not_ge ((B35.res (b.2.2.2.1.mono (b.2.1.trans z.ug35)) e.mod h.le).trans_eq (Scale.res_val e))
 have c:r.CanTrim z r.w e.val:=⟨a.ok,a.ok.width.1,le_rfl,lo,hi⟩
 have d:(r.crop r.w e.val).depth z=e:=by
   rw [c.crop_ok.depth]
   change z.G.res e.val=e;simp
 have t:=(b.crop lo hi).tr_rate (b.slot a) x
 rw [←d,c.moment b.fits, ←c.trim_depth_ker]
 have k:=(r.trim z r.w e.val).dim_ker_add_range
 rw [c.trim_surj.range,Sub.dim_top,←eq_sub_iff_add_eq] at k
 rw [k,sub_mul]
 exact AlmostEq.sub tr t
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
theorem neutral {X P} (x:X.Fits m) (p:Prism.Suffix m r P):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) (P.npair (r.φ z s X)) (0):=by
 have h:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) (P.pair (r.φ z s X)) (P.tr*X.ntr):=by
  rw [Flag.pair,Flag.lift_layer _ _ (Flag.legal_moment_at _),mul_comm P.tr,Flag.tr_layer,←Piece.integral_smul]
  refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v)) ?_
  intro t
  simp only [Piece.Layer.Rule.Goal,Flag.density_val,Piece.smul_val]
  by_cases u:m.Mod t
  · right
    obtain ⟨e,i⟩:=p.2.2 t
    rw [i,mul_sub,Flag.cut_zero]
    refine ⟨?_,C38.rise (b.2.1.trans z.ug35) u⟩
    rw [mul_comm X.ntr,mul_comm X.ntr]
    split
    · rw [Flag.moment_top,Sub.dim_top]
      exact AlmostEq.sub (b.moment a x e) (b.tr_rate (b.slot a) x)
    · rw [Flag.moment_bot,Sub.dim_bot,zero_mul,sub_zero,sub_zero]
      exact b.moment a x e
  left
  rw [p.1.far u];ring
 have mg:=b.2.1.trans z.ug35
 have u:=a.spacious b.2.1
 have iv:Grow (z.G.res m.v) (r.chamber z).volumeUnit⁻¹ 1:=by
  rw [u.2.2]
  apply (C38.changeG mg).mpr
  rw [Scale.R.val_inv,Scale.R.val_one]
  exact Scale.mod_inv_of_nontiny u.2.1
 have n:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) P.ntr 0:=by
  apply (C38.same mg).mpr
  unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq
  rw [Scale.R.val_zero,sub_zero]
  exact p.2.1
 have mX:Grow (z.G.res m.v) X.ntr 1:=(C38.changeG mg).mpr (by rw [Scale.R.val_one];exact x.ntr)
 have w:=AlmostEq.mul_right n mX
 rw [zero_mul,Flag.ntr_eq] at w
 rw [Flag.npair_eq,div_eq_inv_mul]
 apply AlmostEq.trans (AlmostEq.mul_left h iv)
 rwa [div_eq_inv_mul,mul_assoc] at w
end Backlit
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Prism
open NSA HX Growth NSA.Pin21
open Filter NSA.ShelfModel NSA.Lift in
private theorem division65 {L ξ:Hy ℝ} (p:0<L) (q:0<ξ)
   (a:Grow 2 1 L) (b:Much 2 ξ 1):
   ∃n:Hy ℕ,0<n∧0<(n:Hy ℝ)∧ξ≤L/(n:Hy ℝ)∧L/(n:Hy ℝ)≤2*ξ:=by
 have g:=Much.abs_lt (Much.trans_grow b a)
 rw [abs_of_pos q,abs_of_pos p] at g
 have le:1≤L/ξ:=(one_le_div q).mpr g.le
 obtain ⟨j,w,h⟩:=exists_rep_hy (L/ξ)
 let n:Hy ℕ:=Lift.map (fun x:ℝ=> ⌊x⌋₊) (L/ξ)
 have r:=rep_map (fun x:ℝ=> ⌊x⌋₊) h
 have t:=phnat (α:=ℝ) r
 have u:=(ple (po j) h).mp le
 have nl:(1:Hy ℝ)≤ ↑n:=by
   apply (ple (po j) t).mpr
   filter_upwards [u] with i hi
   have m:(1:ℕ)≤ ⌊w i⌋₊ :=Nat.le_floor (by simpa only [Nat.cast_one] using hi)
   exact_mod_cast m
 have lo:(n:Hy ℝ)≤L/ξ:=by
   apply (ple t h).mpr
   filter_upwards [u] with i hi
   exact Nat.floor_le (zero_le_one.trans hi)
 have hi:L/ξ<(n:Hy ℝ)+1:=by
   apply (plt h (pa t (po j))).mpr
   exact Eventually.of_forall fun i=>Nat.lt_floor_add_one (w i)
 have nn:=zero_lt_one.trans_le nl
 refine ⟨n,(hnatCast_lt (α:=ℝ)).mp (by rw [hnatCast_zero];exact nn),nn,?_,?_⟩
 · rw [le_div_iff₀ nn,mul_comm]
   exact (le_div_iff₀ q).mp lo
 · rw [div_le_iff₀ nn]
   have lb:=mul_le_mul_of_nonneg_right nl q.le
   linarith only [lb,(div_lt_iff₀ q).mp hi]
open Filter NSA.ShelfModel NSA.Lift in
private theorem diff65 (x y:Hy ℝ):hlog (hexp y/hexp x)=y-x:=by
 obtain ⟨j,a,b,h,k⟩:=pair_rep_hy x y
 apply ((rep_map Real.log (pd (rep_map Real.exp k) (rep_map Real.exp h))).eq_iff (ps k h)).mpr
 exact Eventually.of_forall fun i=>by
  change Real.log (Real.exp (b i)/Real.exp (a i))=b i-a i
  rw [←Real.exp_sub,Real.log_exp]
variable {G:Scale}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem sweep {L ξ:(NSA.fixed ℝ)} {E:G.R} {F:(NSA.fixed ℝ)→G.R}
   (scale:0<L∧OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (L)∧OAI.NumberTheory.RankCircuits.Growth.Grow (2) (L) (1)∧0< ξ∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ξ) (1)∧G.Mod ξ⁻¹)
   (cell: ∀x y,0≤x→ξ≤y-x→y-x≤2*ξ→y≤L→
    OAI.NumberTheory.RankCircuits.Square.Prism.Lax (G.res ξ*E) (F x) (F y))
   (legal:Legal F:=by first | assumption | exact legal_auto _):
   OAI.NumberTheory.RankCircuits.Square.Prism.Lax (E) (F 0) (F L):=by
 obtain ⟨lp,b,c,xp,xi,m⟩:=scale
 obtain ⟨n,np,nn,bounds⟩:=division65 lp xp b xi
 have le:(n:Hy ℝ)*ξ≤L:=by rw [mul_comm];exact (le_div_iff₀ nn).mp bounds.1
 have lo:(n:Hy ℝ)≤L/ξ:=(le_div_iff₀ xp).mpr le
 let d:=L/(n:Hy ℝ)
 have lg:Legal (fun i:Hy ℕ=>F (i*d)):=by
   exact legal_fun fun J _ v=>legal.map (Lift.plot_map₂ (·*·)
    (Lift.plot_map (Nat.cast:ℕ→ℝ) v) (legal_auto d J))
 have ml:G.Mod L:=Grow.weaken c
 have mn:G.Mod n:=by
   rw [div_eq_mul_inv] at lo
   exact (ml.mul m).of_between nn.le lo
 obtain ⟨i,hi',low⟩:=lg.nat_step np mn
 have endp:n*d=L:=mul_div_cancel₀ _ nn.ne'
 rw [endp,hnatCast_zero,zero_mul] at low
 have inc:(↑(i+1):(NSA.fixed ℝ))*d-(i:(NSA.fixed ℝ))*d=d:=by
   rw [hnatCast_add,hnatCast_one,add_one_mul];ring
 have bound:0≤(i:(NSA.fixed ℝ))∧((i+1:(NSA.fixed ℕ)):(NSA.fixed ℝ))≤n:=by
   revert hi'
   refine (ask (ad (ad start i) n) _).use ?_
   rintro ⟨⟨_,i⟩,n⟩ l
   exact ⟨Nat.cast_nonneg _,by exact_mod_cast (show i+1≤n from l)⟩
 have v:=cell (i*d) (((i+1:(NSA.fixed ℕ)):(NSA.fixed ℝ))*d) (mul_nonneg bound.1 (div_pos lp nn).le) (inc.ge.trans' bounds.1)
   (inc.le.trans bounds.2)
   ((mul_le_mul_of_nonneg_right bound.2 (div_pos lp nn).le).trans_eq endp)
 have l:Grow 2 ((n:Hy ℝ)*ξ) 1:=(Grow.of_abs_le
   ((abs_of_pos (mul_pos nn xp)).le.trans (le.trans (le_abs_self _)))).trans c
 have ml:Grow 2 (G.res n*G.res ξ) 1:=by
   rw [←Scale.res_mul mn (Grow.weaken (Much.grow xi))]
   have t:(⊥:Scale).Mod ((n:Hy ℝ)*ξ):=Grow.weaken l
   have u:Grow (G.res (⊥:Scale).v) (G.res ((n:Hy ℝ)*ξ)) 1:=
    (C38.changeG bot_le).mpr (B35.resMod bot_le t)
   simpa only [Scale.v_bot,Scale.res_ofNat] using u
 have q:=v.mul (B35.nonneg mn nn.le)
   (show Grow 2 (G.res n*(G.res ξ*E)) E by simpa only [mul_assoc,one_mul] using ml.mul (Grow.refl E))
 dsimp-failIfUnchanged only at low
 have j:F 0-F L≤G.res n*F (i*d)-G.res n*F (((i+1:Hy ℕ):Hy ℝ)*d):=by
   linarith only [low]
 rcases q with q|q
 · exact .inl (sub_nonpos.mp (j.trans (sub_nonpos.mpr q)))
 rcases le_total (F 0) (F L) with w|w
 · exact .inl w
 exact .inr (Grow.trans_much (Grow.of_abs_le
   ((abs_of_nonneg (sub_nonneg.mpr w)).le.trans (j.trans (le_abs_self _)))) q)
namespace Tuning
open Filter NSA.ShelfModel NSA.Lift
set_option synthInstance.maxSize 2048 in
def freq (s:Slot) (x:(NSA.fixed ℝ)):(NSA.fixed ℝ):=s.a*hexp x
set_option synthInstance.maxSize 2048 in
theorem freq_zero (s:Slot):freq s 0= s.a:=by
 unfold freq
 obtain ⟨j,_,_⟩:=exists_rep_hy s.a
 have h:hexp 0=1:=
  ((rep_map Real.exp (pz j)).eq_iff (po j)).mpr (Eventually.of_forall fun _=>Real.exp_zero)
 rw [h,mul_one]
set_option synthInstance.maxSize 2048 in
theorem slot_ell (s:Slot):s.ell=hlog (s.b/s.a):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy s.I
 exact (rep_map Band.ell h).unique
  (rep_map Real.log (pd (rep_map Band.b h) (rep_map Band.a h)))
set_option synthInstance.maxSize 2048 in
theorem freq_full (s:Slot):freq s s.ell= s.b:=by
 unfold freq
 rw [slot_ell]
 have p:=div_pos s.b_pos s.a_pos
 obtain ⟨j,w,h⟩:=exists_rep_hy (s.b/s.a)
 have e:hexp (hlog (s.b/s.a))= s.b/s.a:=by
  apply ((rep_map Real.exp (rep_map Real.log h)).eq_iff h).mpr
  filter_upwards [(plt (pz j) h).mp p] with i hi
  exact Real.exp_log hi
 rw [e,mul_div_cancel₀ _ s.a_pos.ne']
set_option synthInstance.maxSize 2048 in
theorem freq_strict (s:Slot):StrictMono (freq s):=by
 intro x y h
 apply mul_lt_mul_of_pos_left _ s.a_pos
 obtain ⟨j,a,b,r,t⟩:=pair_rep_hy x y
 apply (plt (rep_map Real.exp r) (rep_map Real.exp t)).mpr
 filter_upwards [(plt r t).mp h] with i hi
 exact Real.exp_lt_exp.mpr hi
set_option synthInstance.maxSize 2048 in
theorem interval {s:Slot} {x y} (l:0≤x) (m:x<y) (r:y≤ s.ell):
  ∃u:Slot,u.RadSub s∧u.a= freq s x∧u.b= freq s y∧u.ell=y-x:=by
 have i:s.Cell (freq s x) (freq s y):=
  ⟨(freq_zero s).ge.trans ((freq_strict s).monotone l),(freq_strict s m).le,
    ((freq_strict s).monotone r).trans (freq_full s).le⟩
 obtain ⟨a,b⟩:=i.trim (freq_strict s m)
 refine ⟨_,Slot.RadSub.trim ..,a,b,?_⟩
 rw [slot_ell,a,b,freq,freq,mul_div_mul_left _ _ s.a_pos.ne']
 exact diff65 x y
end Tuning
open Tuning
variable {l r:Slot} {ξ:(NSA.fixed ℝ)} {E:G.R} {F:(NSA.fixed ℝ)→(NSA.fixed ℝ)→G.R}
set_option synthInstance.maxSize 2048 in
theorem sweep_cell (d:Dilates l r (r.a/l.a))
   (scale:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (1) (l.ell)∧0< ξ∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ξ) (1)∧G.Mod ξ⁻¹)
   (cell: ∀u v,Cell ξ l r u v→
    OAI.NumberTheory.RankCircuits.Square.Prism.Lax (G.res ξ*E) (F u.a v.a) (F u.b v.b))
   (legal:Legal F:=by first | assumption | exact legal_auto _):
   OAI.NumberTheory.RankCircuits.Square.Prism.Lax (E) (F l.a r.a) (F l.b r.b):=by
 have m:Grow 2 l.ell 1:=Grow.of_abs_le
   ((abs_of_pos l.ell_pos).le.trans (l.ell_lt.le.trans (le_abs_self _)))
 have freq_l (s:Slot):Legal (freq s):=legal_fun fun J _ v=>
   Lift.plot_map₂ (·*·) (legal_auto s.a J) (Lift.plot_map Real.exp v)
 have f:Legal (fun x=>F (freq l x) (freq r x)):=legal_fun fun _ _ h=>
   (legal.map ((freq_l l).map h)).app ((freq_l r).map h)
 have ans:=fun j=>sweep (F:=fun x=>F (freq l x) (freq r x)) (E:=E)
   (ξ:=ξ) (L:=l.ell) ⟨l.ell_pos,scale.1,m,scale.2⟩ j f
 rw [←freq_zero l,←freq_zero r,←freq_full l,←freq_full r,d.ell]
 apply ans
 intro x y lo a b hi
 have m:x<y:=sub_pos.mp (lt_of_lt_of_le scale.2.1 a)
 obtain ⟨u,uₗ,ua,ub,e⟩:=interval lo m hi
 obtain ⟨v,vᵣ,va,vb,_⟩:=interval lo m (hi.trans_eq d.ell.symm)
 rw [←ua,←va,←ub,←vb]
 apply cell
 refine ⟨uₗ,vᵣ,by rwa [e],by rwa [e],?_,?_,?_⟩
 · rw [ua,va,freq,freq,←mul_assoc,←d.1]
 · rw [ub,vb,freq,freq,←mul_assoc,←d.1]
 · rw [uₗ.t,vᵣ.t,←d.2.2]
end OAI.NumberTheory.RankCircuits.Square.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace Aperture
open HX.Obj
variable {z:Station} {m:Scale} {r:Aperture} {s:Slot}
namespace Fits
variable (h:r.Fits z s)
include h
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem kernel_leak (U V:(z.X s).Sub):
  let R:=z.paint s r.p .canon
  let K:=(z.powY s r.p .canon (z.step r.p r.w)).range
  (r.φCut z s U).leak (r.φCut z s V)≤(R (U⊔V)).leak K-(R V).leak K:=by
 intro R K
 have i:R U⊔R V≤R (U⊔V):=
  sup_le ((z.barModel _ h.ok.has _).mono le_sup_left)
   ((z.barModel _ h.ok.has _).mono le_sup_right)
 rw [φCut,φCut,Hom.leak_image,Hom.preimage_image,h.shutter_ker h.ok.step,sup_comm]
 apply le_sub_iff_add_le.mpr
 apply le_trans _ (Sub.leak_mono_left i K)
 rw [Sub.sup_leak]
 exact add_le_add_left (Sub.leak_anti_right _ (sup_le_sup_left le_sup_left _)) _
variable (a:r.Solid z m) (g:m≤z.u) (d:s.Good m)
include a g d
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem fee {U:(z.X s).Sub} (u:z.Stable s m U):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) ((z.paint s r.p .canon U).leak (z.powY s r.p .canon (z.step r.p r.w)).range) (
     z.G.res r.w*(z.rad s).hl s U):=by
 have v:=z.vlModel h.live h.ok.has z.valid_canon
 have mg:=g.trans z.ug35
 have gd:=g.trans z.gaps_d.1.le
 have j:m.Mod U.dim.val:=by
  have t:=B35.resMod mg (Slot.mu35 d.1)
  rw [←z.dim_X h.live] at t
  exact D37.md t U.dim_nonneg U.dim_le
 have l:m.Mod r.p.log:=a.2.1.of_between r.p.log_pos.le r.p.log_bounds.2
 have fm:m.Mod Mode.canon.flag:=by
  unfold Mode.flag
  split
  · exact m.mod_zero
  · exact m.mod_one
 have w:=a.2.2.1
 have i:m.Mod (z.fare r.p (z.step r.p r.w)):=
  B35.subeq (Scale.Tiny.mono h.ok.step (mg.trans z.sharp_ge)) w
 have e:z.G.res r.w=z.G.res (z.fare r.p (z.step r.p r.w)):=
  (Scale.res_eq_iff (w.mono mg) (i.mono mg)).mpr (Scale.Tiny.mono h.ok.step z.sharp_ge)
 rw [e]
 exact (C38.same mg).mpr (v.fee_stable gd d.1 ((d.1.2.2.mul l).mul fm) i j u)
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem weave_leak {U V} (u:z.Stable s m U) (v:z.Stable s m V):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res m.v) ((r.φCut z s U).leak (r.φCut z s V)) (
    (z.G.res r.w*z.weftRate s)*
   (z.weaver s U).leak (z.weaver s V)):=by
 rw [mul_assoc,z.weaver_leak h.live,mul_sub]
 have i:=h.kernel_leak U V
 dsimp only at i
 exact AlmostLE.trans (AlmostLE.of_le i)
  (AlmostEq.le (AlmostEq.sub (h.fee a g d (u.sup v)) (h.fee a g d v)))
variable {X Y:(z.X s).Flag}
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem weave_over (x:X.Fits m) (y:Y.Fits m)
   (u: ∀t,z.Stable s m (X.cut t)) (v: ∀t,z.Stable s m (Y.cut t)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res m.v) ((r.φ z s X).over (r.φ z s Y)) ((z.G.res r.w*z.weftRate s)*
    (z.weave s X).over (z.weave s Y)):=by
 rw [Flag.over_layer,Flag.over_layer,←Piece.integral_smul]
 refine Piece.Layer.both (R:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res m.v)) ?_
 intro t
 simp only [Piece.Layer.Rule.Goal,Piece.smul_val,Flag.overDensity_val]
 rw [h.cut_φ,h.cut_φ,z.cut_weave,z.cut_weave]
 by_cases p:m.Mod t
 · right
   exact ⟨h.weave_leak a g d (u t) (v t),C38.rise (g.trans z.ug35) p⟩
 · left
   rw [x.far p,y.far p,Sub.leak_self,Sub.leak_self,mul_zero]
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem weave_owe (x:X.Fits m) (y:Y.Fits m)
  (u: ∀t,z.Stable s m (X.cut t)) (v: ∀t,z.Stable s m (Y.cut t))
  {q:z.G.R} (p:m.Mod q.val):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res m.v) ((r.φ z s X).owe (r.φ z s Y) q) ((z.G.res r.w*z.G.res s.nu)*
    (z.weave s X).nowe (z.weave s Y) q):=by
 have i:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res m.v) ((r.φ z s X).owe (r.φ z s Y) q) (
     (z.G.res r.w*z.weftRate s)*(z.weave s X).owe (z.weave s Y) q):=by
  rw [Flag.owe_eq_val,Flag.owe_eq_val,h.φ_eq,Station.weave,
    ←CutMap.map_shift,←CutMap.map_shift,←h.φ_eq]
  exact h.weave_over a g d (x.shift p) y (fun _=>by rw [Flag.cut_shift];apply u) v
 have ux:(z.weave s X).Fits m:=x.map _
 have uy:(z.weave s Y).Fits m:=y.map _
 have e:=(z.weave s X).nowe_eq (z.weave s Y) q
 rw [eq_div_iff (z.weft s).volumeUnit_pos.ne',
  (z.weftOK (Slot.good37 d g)).unit_weft] at e
 rw [←e] at i
 rw [mul_assoc,mul_left_comm (z.weftRate s),mul_comm _ (z.weftRate s*_), ←mul_assoc] at i
 have e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.res m.v) (z.G.res r.w*(z.weftRate s*(z.weft s).dim)) (
     z.G.res r.w*z.G.res s.nu):=by
  have mg:=g.trans z.ug35
  have md:=g.trans z.gaps_d.1.le
  refine AlmostEq.mul_left ?_ ((C38.changeG mg).mpr (B35.resMod mg a.2.2.1))
  apply (C38.same mg).mpr
  exact AlmostEq.trans (Scale.Tiny.mono h.live.weft_dim md)
    (Scale.Tiny.mono (Scale.res_approx ((Slot.nu35 d.1).mono mg)) mg)
 have mX:Grow (z.G.res m.v) ((z.weave s X).nowe (z.weave s Y) q) 1:=
  (C38.changeG (g.trans z.ug35)).mpr (by rw [Scale.R.val_one];exact ux.nowe uy p)
 exact AlmostLE.trans i (AlmostEq.le (AlmostEq.mul_right e mX))
end Fits
set_option synthInstance.maxSize 2048 in
abbrev capacity (r:Aperture) (z:Station):=z.G.res (r.h*r.mass)
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem Solid.area (a:r.Solid z m) (g:m≤z.u):
  (r.chamber z).volumeUnit=z.G.res r.w*r.capacity z:=by
 rw [(a.spacious g).2.2,a.ok.dim,mul_left_comm]
 have mg:=g.trans z.ug35
 have v:=a.ok.mass
 exact Scale.res_mul (a.2.2.1.mono mg)
  ((a.2.2.2.2.1.mul (m.mod_one.of_between v.1 v.2)).mono mg)
set_option maxHeartbeats 950000 in
set_option synthInstance.maxSize 2048 in
theorem Fits.fee_bound (h:r.Fits z s) (a:r.Solid z m)
  (g:m≤z.u) (d:s.Good m)
  {X Y:(z.X s).Flag} (x:X.Fits m) (y:Y.Fits m)
  (u: ∀t,z.Stable s m (X.cut t)) (v: ∀t,z.Stable s m (Y.cut t))
  {q:z.G.R} (p:m.Mod q.val):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.G.res m.v) (r.capacity z*(r.φ z s X).nowe (r.φ z s Y) q) (
    z.G.res s.nu*(z.weave s X).nowe (z.weave s Y) q):=by
 have i:=h.weave_owe a g d x y u v p
 have e:=(r.φ z s X).nowe_eq (r.φ z s Y) q
 rw [eq_div_iff (r.chamber z).volumeUnit_pos.ne',mul_comm,a.area g,mul_assoc] at e
 rw [←e,mul_assoc] at i
 have mg:=g.trans z.ug35
 have wm:=a.2.2.1.mono mg
 have nn:¬m.Tiny (z.G.res r.w).val:=by
  intro w
  have b:=Scale.Tiny.mono (Scale.res_approx wm) mg
  exact a.2.2.2.1 (by simpa only [sub_add_cancel] using b.add w)
 have nz:z.G.res r.w≠0:=by
  intro w
  exact nn (by rw [w,Scale.R.val_zero];exact m.tiny_zero)
 have inv:Grow (z.G.res m.v) (z.G.res r.w)⁻¹ 1:=by
  apply (C38.changeG mg).mpr
  rw [Scale.R.val_inv,Scale.R.val_one]
  exact Scale.mod_inv_of_nontiny nn
 have j:=AlmostLE.mul_left_nonneg i (inv_nonneg.mpr (B35.nonneg wm a.ok.width.1)) inv
 rwa [inv_mul_cancel_left₀ nz,inv_mul_cancel_left₀ nz] at j
end Aperture
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas.Compression
open NSA Growth ScaleSeq HX HX.Obj Arena
variable {G:Scale}
set_option synthInstance.maxSize 2048 in
lemma mean {f:(fixed Bool)→G.R} (h:Legal f):
  rexpect (HDist.unif (fixed Bool)) f=(f (std false)+f (std true))/2:=by
 exact OAI.NumberTheory.EllipticRank.SAM.ravg_bit f h
open NSA.Pin21
variable {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {S:NSA.Obj.{0}} {m:(NSA.fixed ℕ)} {Y:V.Flag}
variable {b:Board S V} {d:Dial S V}
set_option synthInstance.maxSize 2048 in
lemma bit_bound (x:HP S (HFin (2*m))) (i):
  0≤(bitShift x i:(NSA.fixed ℝ))∧(bitShift x i:(NSA.fixed ℝ))≤ m:=by
 refine (Pin21.ask (ad (ad (ad (ad start S) m) x) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,i⟩
 change 0≤((Port.coinCut x i:ℤ):ℝ)∧((Port.coinCut x i:ℤ):ℝ)≤(m:ℝ)
 unfold Port.coinCut Port.coinShift
 split<;> simp
set_option synthInstance.maxSize 2048 in
lemma bit_ready (x:HP S (HFin (2*m))) (hm:Vol m):
   Ready (smallAxis x) (bitShift x):=
 ⟨hm,fun i=>Grow.trans (Igneous.bn (bit_bound x i).1 (bit_bound x i).2) hm,free_bitShift x⟩
set_option synthInstance.maxSize 2048 in
lemma bit0 (x:HP S (HFin (2*m))):
  atPort (bit x) (-(bitShift x)) (std true)=0:=by
 apply arr_ext
 intro i
 rw [atPort_apply,Arr.neg_apply,Arr.zero_apply]
 refine (Pin21.ask (ad (ad (ad (ad start S) m) x) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,i⟩
 simp [Port.coinCut,Port.coinShift]
set_option synthInstance.maxSize 2048 in
lemma bitM (x:HP S (HFin (2*m))):
  atPort (bit x) (-(bitShift x)) (std false)= -(iconst S (m:(NSA.fixed ℤ))):=by
 apply arr_ext
 intro i
 rw [atPort_apply,Arr.neg_apply,Arr.neg_apply,iconst_apply]
 refine (Pin21.ask (ad (ad (ad (ad start S) m) x) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,i⟩
 simp [Port.coinCut,Port.coinShift]
variable [HIdx S] [Nonempty S]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1250000 in
lemma bit_prize (x:HP S (HFin (2*m))) (hm:Vol m)
   (hy:Linen b Y) (hd:b.Tuned d) (zero:(b.move d) (smallAxis x) 0=1):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (bite ((b.move d) (smallAxis x) (-(bitShift x))•Y) Y) (
     3/4*bite ((b.move d) (smallAxis x) (-(iconst S (m:(NSA.fixed ℤ))))•Y) Y):=by
 have r:=hy.ramp_port (bit x)
 have s:=r.smul (hd.route_move ((bit_ready x hm).neg) (bit_orth_small x).symm)
 have e:=s.parcel.tail_sq r.parcel (a:=0) (Grow.zero _)
 have lm (u v:fixed Bool→V.unitView.Pt) (p:Legal u) (q:Legal v):
    Legal (fun i=>(u i).tail (v i) 0^2):=
   legal_fun fun J _ h=>(Scale.legal_pow 2).map
    ((((Pt.legal_tail.map (legal_auto V.unitView J)).app (p.map h)).app (q.map h)).app (legal_auto (0:G.R) J))
 rw [mean (lm _ _ s.reg r.reg),bit0,bitM,zero,one_smul] at e
 apply of_square (mul_nonneg (by norm_num) (Pt.tail_nonneg ..))
 rw [mul_pow]
 have w:=bite_self Y
 unfold bite HX.Obj.Flag.ntail at w
 rw [w,zero_pow (by decide:2≠(0:ℕ)),add_zero] at e
 apply AlmostLE.trans (y:=bite ((b.move d) (smallAxis x) (-(iconst S (m:(NSA.fixed ℤ))))•Y) Y^2/2)
 · exact fun k=>AlmostEq.le e (Grow.weaken k)
 · exact AlmostLE.of_le (by nlinarith [sq_nonneg (bite ((b.move d) (smallAxis x) (-(iconst S (m:(NSA.fixed ℤ))))•Y) Y)])
end OAI.NumberTheory.RankCircuits.Pas.Compression
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
namespace Port
variable {S A:Type*}
set_option synthInstance.maxSize 2048 in
structure Tie (x y:Port S A) (r:Equiv.Perm S):Prop where
 get (s):x.get (r s)=y.get s
 put (s a):x.put (r s) a=r (y.put s a)
set_option synthInstance.maxSize 2048 in
lemma exists_tie [Finite S] [Finite A] (x y:Port S A):
   ∃r,Tie x y r:=by
 cases isEmpty_or_nonempty S
 · exact ⟨1,fun s=>isEmptyElim s,fun s=>isEmptyElim s⟩
 let a:=x.get Classical.ofNonempty
 have:Nonempty A:=⟨a⟩
 let r:{s // y.get s=a}≃{s // x.get s=a}:=
   Classical.choice (Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_left
    (Nat.card_pos (α:=A)) (by
    simpa only [Nat.card_prod] using Nat.card_congr ((y.split a).symm.trans (x.split a)))))
 refine ⟨((y.split a).trans (Equiv.prodCongr (Equiv.refl _) r)).trans (x.split a).symm,
   by intro;simp [Port.split],by intro;simp [Port.split]⟩
end Port
variable {S:NSA.Obj.{0}} {m:(NSA.fixed ℕ)}
open NSA.Pin21
set_option synthInstance.maxSize 2048 in
def Tether (x y:HP S (HFin m)) (r:HPerm S):Prop:=
 (zw (zu (zu (zu (zu (zu Prog.empty (fun ρ=>Type) S) (fun ρ=>ℕ) m) (fun ρ=>Pas.Port ρ.1.2 (Fin ρ.2)) x) (fun ρ=>Pas.Port ρ.1.1.2 (Fin ρ.1.2)) y) (fun ρ=>Equiv ρ.1.1.1.2 ρ.1.1.1.2) r) (fun ρ=>Pas.Port.Tie ρ.1.1.2 ρ.1.2 ρ.2))
variable {x y:HP S (HFin m)} {r:HPerm S}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
lemma tether [f:HFinite S] (x y:HP S (HFin m)):
  ∃r,Tether x y r:=by
 refine (liftC ((ask (ad (ad (ad (ad start S) m) x) y) (HFinite S)).keep f) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,S⟩,m⟩,x⟩,y⟩,f⟩
 letI:=f
 exact x.exists_tie y
private lemma tieRot65 {S:Type} [Fintype S] [DecidableEq S] {m:ℕ}
   {x y:Port S (Fin m)} {r:Equiv.Perm S} (h:Port.Tie x y r)
   (A:Matrix (Fin m) (Fin m) ℤ):
   (Matrix.of fun i j=>if r i=j then (1:ℤ) else 0)*x.vary (fun _=>A)=
   y.vary (fun _=>A)*(Matrix.of fun i j=>if r i=j then (1:ℤ) else 0):=by
 apply Matrix.ext
 intro i j
 obtain ⟨j,rfl⟩:=r.surjective j
 rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_eq_single (r i)]
 · rw [Finset.sum_eq_single j]
   · by_cases hj:y.put i (y.get j)=j<;> simp [Port.vary,Port.Fiber,h.get,h.put,hj]
   · intro b _ e;simp [e]
   · simp
 · intro b _ e;simp [Ne.symm e]
 · simp
variable [HIdx S]
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {j:Stage} {s t:Sample→Type} {A:NSA.Obj.{0}} {x:HP S A} {X:∀i,Port (s i) (t i)}
 {f:∀i,Fintype (s i)} {d:∀i,DecidableEq (s i)}
private lemma indices65 (a:Rep j S s):
  ∃(r:Reidx j) (u:∀i,Fintype (s (r i))) (v:∀i,DecidableEq (s (r i))),
  Rep r.stage (idxFin (I:=S)) u∧Rep r.stage (idxDec (I:=S)) v:=by
 obtain ⟨r,_,u⟩:=(rep_FintObj a).exists_rep (idxFin (I:=S))
 obtain ⟨q,_,v⟩:=(rep_DecEqObj (a.reidx r)).exists_rep (idxDec (I:=S))
 exact ⟨r.comp q,_,_,u.reidx q,v⟩
private lemma rInf65 {P:zMat A} {M:∀i,Matrix (t i) (t i) ℤ} (a:Rep j S s) (b:Rep j A t)
  (p:Rep j x X) (q:Rep j P M):Rep j (hpInf x P) (fun i=>(X i).infM (M i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b) p) q)
private lemma rMul65 {P Q:zMat S} {M N:∀i,Matrix (s i) (s i) ℤ} (a:Rep j S s) (u:Rep j (idxFin (I:=S)) f)
  (v:Rep j (idxDec (I:=S)) d) (p:Rep j P M) (q:Rep j Q N):
  Rep j (P*Q) (fun i=>letI:=f i;M i*N i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) a) a) u) v) p) q)
private lemma rot65 {σ:HPerm S} {Y:∀i,Equiv.Perm (s i)}
 (a:Rep j S s) (u:Rep j (idxFin (I:=S)) f) (v:Rep j (idxDec (I:=S)) d)
 (p:Rep j σ Y):Rep j (zRot σ) (fun i=>letI:=d i;Matrix.of fun r c=>if Y i r=c then (1:ℤ) else 0):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) p) u) v)
private lemma link65 {n:Sample→ℕ} {p q:HP S (HFin m)} {σ:HPerm S}
 {X Y:∀i,Port (s i) (Fin (n i))} {Z:∀i,Equiv.Perm (s i)}
 (a:Rep j S s) (e:Rep j m n) (x:Rep j p X) (y:Rep j q Y) (w:Rep j σ Z):
 Tr j (Tether p q σ) (fun i=>Port.Tie (X i) (Y i) (Z i)):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) e) x) y) w)
end
open NSA.ShelfModel NSA.Transfer
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
lemma Tether.shift (h:Tether x y r) (k:(NSA.fixed ℤ)):
  zRot r*hpShift x (iconst S k)=hpShift y (iconst S k)*zRot r:=by
 rw [hpShift_const,hpShift_const]
 generalize zShift m k=M
 obtain ⟨j,w,⟨⟨⟨⟨⟨⟨_,a⟩,e⟩,p⟩,q⟩,g⟩,l⟩⟩:=(ad (ad (ad (ad (ad (ad start S) m) x) y) r) M).ok
 obtain ⟨o,F,D,u,v⟩:=indices65 a
 have c:=a.reidx o
 have m':=e.reidx o
 have z:=rot65 c u v (g.reidx o)
 have i:=rInf65 c (rep_hfin m') (p.reidx o) (l.reidx o)
 have k':=rInf65 c (rep_hfin m') (q.reidx o) (l.reidx o)
 refine ((rMul65 c u v z i).eq_iff (rMul65 c u v k' z)).mpr ?_
 refine ((link65 c m' (p.reidx o) (q.reidx o) (g.reidx o)).mp h).mono fun t he=>?_
 letI:=F t
 letI:=D t
 exact tieRot65 he (w (o t)).2
variable {b:Board S V} {d:Dial S V} {Y:V.Flag} {k:(NSA.fixed ℤ)}
set_option synthInstance.maxSize 2048 in
lemma Linen.rotation (hy:Linen b Y) (r:HPerm S):
  Mist (G.res (Q 1000000)) (b.rot r•Y) Y:=
 Bye.mist hy.toLoft (by rw [hy.fueled.rot_hom];exact hy.seat (hy.fueled.ok_rot _))
set_option maxHeartbeats 480000 in
set_option synthInstance.maxSize 2048 in
lemma Tether.move (h:Tether x y r) (hd:b.Tuned d) (hm:Vol m)
  (hk:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((k:(NSA.fixed ℝ))) (Igneous.pencilWidth)):
  SemiconjBy (b.rot r)
   (b.move d x (iconst S k)) (b.move d y (iconst S k)):=by
 have hx:=Ready.const hm x hk
 have hy:=Ready.const hm y hk
 have ok:=hd.ok_rot r
 have e:hrotate r (hpNode x)=hpNode y:=by
  revert h
  refine (ask (ad (ad (ad (ad (ad start S) m) x) y) r) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,S⟩,m⟩,x⟩,y⟩,r⟩ h
  exact funext fun i=>congrArg (fun j:Fin m=>(j:ℤ)) (h.get i)
 have hfit:=fits_hrotate r (hpNode x)
 rw [e] at hfit
 have knot:=hd.fits ok hx.node_raw hy.node_raw (hfit.smul drive)
 have kfit:Fits (zRot r) (drive•iconst S k) (drive•iconst S k):=
  (Fits.const (zRot r) k).smul drive
 apply Iso.hom_injective
 rw [Iso.hom_mul,Iso.hom_mul,hd.rot_hom]
 refine (hd.fits ok hx.loads.driven hy.loads.driven kfit).mul_right
  (((Board.semi_hom_inv knot).mul_right ?_).mul_right knot)
 unfold SemiconjBy
 rw [hd.toFueled.shift_seat hx.neg,hd.toFueled.shift_seat hy.neg,
  ←hd.mul ok hx.neg.matrix,←hd.mul hy.neg.matrix ok,
  show-iconst S k= iconst S (-k) by
   apply arr_ext;intro i;rw [Arr.neg_apply,iconst_apply,iconst_apply],
  h.shift]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 750000 in
lemma Mist.nd {X X' Y Y' :V.Flag} {z:G.R} (h:Mist z X X') (k:Mist z Y Y'):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z) (X.nd Y) (X'.nd Y'):=by
 have l {X X' :V.Flag} (h:Mist z X X') (Y:V.Flag):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z) (X.nd Y) (X'.nd Y):=by
  refine Grow.trans_much (Grow.of_abs_le ?_) h
  unfold Flag.nd
  apply le_trans _ (le_abs_self _)
  have t:=X.unitPt.d_triangle X'.unitPt Y.unitPt
  have u:=X'.unitPt.d_triangle X.unitPt Y.unitPt
  rw [Pt.d_comm X'.unitPt X.unitPt] at u
  exact abs_le.mpr ⟨neg_le.mpr (by rw [neg_sub];exact sub_le_iff_le_add.mpr u),sub_le_iff_le_add.mpr t⟩
 refine AlmostEq.trans (l h Y) ?_
 unfold Flag.nd
 rw [Pt.d_comm,Pt.d_comm _ Y'.unitPt]
 exact l k X'
set_option synthInstance.maxSize 2048 in
lemma Mist.swapped (hy:Linen b Y) (r:HPerm S) {a c} (h:SemiconjBy (b.rot r) a c):
  Mist (G.res (Q 1000000)) (b.rot r•a•Y) (c•Y):=by
 rw [←mul_smul,h.eq,mul_smul]
 exact (hy.rotation r).smul c
set_option synthInstance.maxSize 2048 in
lemma retie_nd (hd:b.Tuned d) (hy:Linen b Y) (hm:Vol m)
  (x y:HP S (HFin m)) (hk:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) ((k:(NSA.fixed ℝ))) (Igneous.pencilWidth)):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq ((G.res (Q 1000000))) ((b.move d x (iconst S k)•Y).nd Y) ((b.move d y (iconst S k)•Y).nd Y):=by
 obtain ⟨r,h⟩:=tether x y
 rw [←nd_smul _ _ (b.rot r)]
 exact (Mist.swapped hy r (h.move hd hm hk)).nd (hy.rotation r)
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Pas
open scoped Radio
open EC
open NSA.Pin21 hiding ask ad im
open NSA.Pin25
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
lemma cycle [PlaceAPI] {E:Env} {J:Job E} {p} (h:J.Test p):Cycle J p where
 test:=h
 clean:=J.clean_unram h.1
 small w _ hp:=by
  dsimp only
  have g:=J.froben_char h.1 (PlaceAPI.frobeniusAt_spec w) (J.main_full hp)
  rw [J.auto_act_mul _ _ (J.main_full hp),neg_smul,natCast_zsmul]
  convert g using 2;abel
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
def traceP (E:Env) (p:HPrime):(NSA.fixed ℤ):=Transfer.Prog.read ((_:PUnit.{1})×Nat.Primes) (fun _=>ℤ) (fun r=>E.tr r.2)
 (Transfer.Prog.push PUnit.{1} (fun _=>Nat.Primes) (fixed Nat.Primes) Transfer.Prog.empty p)
 (fixed ℤ) (by
  obtain ⟨t,a,h⟩:=exists_rep_hy p
  exact Transfer.Prog.fits _ _ _ _ _ _
   (Transfer.Prog.models_push PUnit.{1} (fun _=>Nat.Primes) (fixed Nat.Primes) _ p _ a
    (@Transfer.Prog.models_empty t) h) (@Transfer.tr_std t Type ℤ))
variable {z:Archive} (T:Torch z) (p:HPrime)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
def triple (j:(NSA.fixed ℤ)) (k:Steps z):Radio z p:=
 broadcast p j (T.rock ((p.nat:(NSA.fixed ℤ))•k))*
 broadcast p (j+1) (T.rock ((-(traceP z.E p))•k))*
 broadcast p (j+2) (T.rock k)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
def sting (k:Steps z):Radio z p:=
 by
  refine (im (ad (ad (ad (ad (ad sx (job z.E)) p) z.Spect) T.y) k) _).pick ?_
  rintro ⟨⟨⟨⟨⟨_,J⟩,p⟩,S⟩,y⟩,k⟩
  exact fun v σ i=>Keys.chip J (Keys.join J (k i•correction J y (verticalAt v σ)) 0)
variable {p}
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
lemma ringing_triple (h:TestPrime z.E p) (j k):Ringing (triple T p j k):=
 ((ringing_broadcast (T.rock_cooled h _) _).mul (ringing_broadcast (T.rock_cooled h _) _)).mul
  (ringing_broadcast (T.rock_cooled h _) _)
open NSA.ShelfModel Filter NF
private abbrev Sw65 {E:EC.Env} (J:EC.Job E) (S:Type):=
 J.Gal→S→Keys.Board J→J.K
private abbrev Ra65 {E:EC.Env} (J:EC.Job E) (P:Nat.Primes) (S:Type):=
 FinEmb J.K P→Sw65 J S
private abbrev ctx65 (z:Archive) (p:HPrime):=
 Prog.push _ (fun _=>Type) _ (Prog.push _ (fun _=>Nat.Primes) _ (Prog.push _ (fun _=>EC.Job z.E) _ Prog.empty (job z.E)) p) z.Spect
private abbrev A65 (E:EC.Env):=Σ _:(Σ _:(Σ _:Unit,EC.Job E),Nat.Primes),Type
private abbrev channel65 {E:EC.Env} (r:A65 E):=Ra65 r.1.1.2 r.1.2 r.2
variable {u w:Radio z p}
private abbrev withU65 (u:Radio z p):=Prog.push _ channel65 _ (ctx65 z p) u
private abbrev withW65 (u w:Radio z p):=Prog.push _ (fun r=>channel65 r.1) _ (withU65 u) w
section
variable {j:Stage} {J:Sample→EC.Job z.E} {P:Sample→Nat.Primes} {S:Sample→Type}
 {U W:∀i,Ra65 (J i) (P i) (S i)} {Y:∀i,Sw65 (J i) (S i)}
set_option maxHeartbeats 600000 in
private lemma fld65 (a:Rep j (job z.E) J):Rep j z.k (fun i=>Igneous.Job.nf (J i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
set_option maxHeartbeats 600000 in
private lemma sen65 (a:Rep j (job z.E) J):Rep j (Igneous.Freeze.Sensor z.E) (fun i=>Keys.Board (J i)):=by
 have r:Rep j (masterN z.E) (fun i=>(J i).d):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
 exact rep_arr (rep_std _ (Keys.Button z.E)) (EC.rep_hgrid r)
set_option maxHeartbeats 600000 in
private lemma sw65 (a:Rep j (job z.E) J) (c:Rep j z.Spect S):
  Rep j (Swarm z) (fun i=>Sw65 (J i) (S i)):=
 rep_arr (rep_Gal (fld65 a)) (rep_arr c (rep_arr (sen65 a) (rep_K (fld65 a))))
set_option maxHeartbeats 600000 in
private lemma rad65 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (Radio z p) (fun i=>Ra65 (J i) (P i) (S i)):=
 rep_arr (rep_fin (fld65 a) b) (sw65 a c)
set_option maxHeartbeats 600000 in
private lemma ctxRep65 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Models j (ctx65 z p) (fun i=>⟨⟨⟨(),J i⟩,P i⟩,S i⟩):=
 models_push _ _ _ _ _ _ _ (NSA.Pin27.model₂ a b) c
private abbrev airCtx65 (p:HPrime) (b:Swarm z) (j:Hy ℤ):=
 Prog.push _ (fun _=>ℤ) _ (Prog.push _ (fun r=>Sw65 r.1.1.2 r.2) _ (ctx65 z p) b) j
set_option maxHeartbeats 600000 in
private lemma airRep65 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):
  Models j (airCtx65 p b t) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,Y i⟩,n i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (ctxRep65 a q c) l) e
set_option maxHeartbeats 600000 in
private lemma air65 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):Rep j (broadcast p t b) (fun i (v:FinEmb (J i).K (P i)) σ=>Y i (tag v (n i) σ)):=
 rep_read _ _ _ _ _ _ _ (airRep65 a q c l e)
set_option maxHeartbeats 600000 in
private lemma mul65 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U) (e:Rep j w W):Rep j (u*w) (fun i=>U i*W i):=by
 have l:=models_push _ (@channel65 z.E) _ _ u _ U (ctxRep65 a b c) d
 have m:=models_push _ (fun t=>channel65 t.1) _ _ w _ W l e
 exact rep_read _ _ _ _ _ _ _ m
variable {Y0:Sample→Labels z.E} {K:∀i,S i→ℤ} {k:Steps z}
set_option maxHeartbeats 600000 in
private lemma pivot65 (a:Rep j (job z.E) J) (c:Rep j z.Spect S) (d:Rep j T.y Y0) (l:Rep j k K):
  Rep j (T.pivot k) (fun i (σ:(J i).Gal) t=>Keys.chip (J i) (K i t•Keys.gauge (J i) (Y0 i) σ)):=by
 let e:=ad (ad (ad (ad sx (job z.E)) z.Spect) T.y) k
 have b:e.valid j (fun i=>⟨⟨⟨⟨(),J i⟩,S i⟩,Y0 i⟩,K i⟩):=⟨⟨⟨⟨rfl,a⟩,c⟩,d⟩,l⟩
 unfold Igneous.Freeze.Torch.pivot Image.pick
 exact rep_read _ _ _ _ _ _ _ (e.sound b)
set_option maxHeartbeats 600000 in
private lemma sting65 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S) (d:Rep j T.y Y0) (l:Rep j k K):
  Rep j (sting T p k) (fun i (v:FinEmb (J i).K (P i)) σ t=>Keys.chip (J i)
   (Keys.join (J i) (K i t•correction (J i) (Y0 i) (verticalAt v σ)) 0)):=by
 let e:=ad (ad (ad (ad (ad sx (job z.E)) p) z.Spect) T.y) k
 have w:e.valid j (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,Y0 i⟩,K i⟩):=⟨⟨⟨⟨⟨rfl,a⟩,b⟩,c⟩,d⟩,l⟩
 unfold sting Image.pick
 exact rep_read _ _ _ _ _ _ _ (e.sound w)
set_option maxHeartbeats 600000 in
private lemma step65 (c:Rep j z.Spect S) (l:Rep j k K) {t:Hy ℤ} {n:Sample→ℤ} (e:Rep j t n):
  Rep j (t•k) (fun i=>n i•K i):=by
 suffices r:Rep j (opack (fun i=>(t•k) i)) (fun i=>n i•K i) by rw [opack_arr] at r;exact r
 refine opack_rep _ _ _ _ _ _ c (rep_std _ ℤ) ?_
 intro y b Y hy
 rw [Arr.smul_apply]
 exact pm (e.reidx b) (rep_ieval (c.reidx b) (rep_std _ ℤ) (l.reidx b) hy)
private lemma image65 {Γ:Type} {C:Pin21.Context Γ} {j:Stage} {s:Sample→Γ}
  {I:NSA.Obj.{0}} {d:Pin21.Image C I} {f:∀t,d.ty t}
  (h:C.valid j s):Rep j (d.pick f) (fun i=>f (s i)):=
 rep_read _ _ _ _ _ _ s (C.sound h)
set_option maxHeartbeats 500000 in
private lemma seed65 {E:EC.Env} (l:Level) {J:Sample→EC.Job E} {B:Sample→ℝ}
  (a:Rep j (job E) J) (b:Rep j (ySpan E l) B):
  Rep j (labels E l) (fun i=>seedLabel E (J i) (B i)):=by
 let C:=Pin21.ad (crE E) (ySpan E l)
 have w:C.valid j (fun i=>⟨⟨(),J i⟩,B i⟩):=⟨⟨rfl,a⟩,b⟩
 unfold labels
 refine image65 (C:=C) (s:=fun i=>⟨⟨(),J i⟩,B i⟩) ?_
 exact w
set_option maxHeartbeats 600000 in
private lemma trace65 (E:Env) (b:Rep j p P):Rep j (traceP E p) (fun i=>E.tr (P i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty b)
set_option maxHeartbeats 850000 in
private lemma stack65 {v w:Swarm z} {Z:∀i,Sw65 (J i) (S i)}
  (a:Rep j (job z.E) J) (c:Rep j z.Spect S) (l:Rep j v Y) (m:Rep j w Z):
  Rep j (v*w) (fun i=>Y i*Z i):=by
 have g:=rep_Gal (fld65 a)
 have b:=sen65 a
 have k:=rep_K (fld65 a)
 refine opack_rep _ _ _ _ _ _ g (rep_arr c (rep_arr b k)) ?_
 intro σ t f u
 have L:=rep_ieval (g.reidx t) ((rep_arr c (rep_arr b k)).reidx t) (l.reidx t) u
 have M:=rep_ieval (g.reidx t) ((rep_arr c (rep_arr b k)).reidx t) (m.reidx t) u
 refine opack_rep _ _ _ _ _ _ (c.reidx t) ((rep_arr b k).reidx t) ?_
 intro x q X h
 have A:=rep_ieval ((c.reidx t).reidx q) (((rep_arr b k).reidx t).reidx q) (L.reidx q) h
 have B:=rep_ieval ((c.reidx t).reidx q) (((rep_arr b k).reidx t).reidx q) (M.reidx q) h
 refine opack_rep _ _ _ _ _ _ ((b.reidx t).reidx q) ((k.reidx t).reidx q) ?_
 intro y r H W
 exact NF.rep_fieldMul ((((fld65 a).reidx t).reidx q).reidx r)
  (rep_ieval (((b.reidx t).reidx q).reidx r) (((k.reidx t).reidx q).reidx r) (A.reidx r) W)
  (rep_ieval (((b.reidx t).reidx q).reidx r) (((k.reidx t).reidx q).reidx r) (B.reidx r) W)
set_option maxHeartbeats 850000 in
private lemma all65 (p:HPrime) (z:Archive):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type),Rep j (job z.E) J∧Rep j p P∧Rep j z.Spect S:=by
 obtain ⟨j,J,P,a,b⟩:=pair_rep_hy (job z.E) p
 obtain ⟨r,S,c⟩:=(rep_std j Type).exists_rep z.Spect
 exact ⟨_,_,_,_,a.reidx r,b.reidx r,c⟩
set_option maxHeartbeats 650000 in
private lemma split65 (p:HPrime) (u:Swarm z) (v:Vibe z) (t:Hy ℤ):
  broadcast p t (u*uniform v)=emit p v*broadcast p t u:=by
 obtain ⟨j,J,P,S,a,b,c⟩:=all65 p z
 obtain ⟨o,U,d⟩:=(sw65 a c).exists_rep u
 obtain ⟨r,V,e⟩:=(rep_arr (c.reidx o) (rep_arr (sen65 (a.reidx o)) (rep_K (fld65 (a.reidx o))))).exists_rep v
 obtain ⟨w,L,m⟩:=(rep_std r.stage ℤ).exists_rep t
 have a:=((a.reidx o).reidx r).reidx w
 have b:=((b.reidx o).reidx r).reidx w
 have c:=((c.reidx o).reidx r).reidx w
 have d:=(d.reidx r).reidx w
 have f:=rep_iconst (rep_Gal (fld65 a)) (rep_arr c (rep_arr (sen65 a) (rep_K (fld65 a)))) (e.reidx w)
 have g:=air65 a b c (stack65 a c d f) m
 have l:=mul65 a b c (air65 a b c f (pz w.stage)) (air65 a b c d m)
 apply (g.eq_iff l).mpr
 exact .of_forall fun i=>by funext v σ;exact mul_comm ..
set_option maxHeartbeats 850000 in
private lemma shuffle65 (u w v y:Radio z p):
  (u*w)*(v*y)=(u*v)*(w*y):=by
 obtain ⟨j,J,P,S,a,b,c⟩:=all65 p z
 have m:=rad65 a b c
 obtain ⟨o,U,d⟩:=m.exists_rep u
 obtain ⟨r,W,f⟩:=(m.reidx o).exists_rep w
 obtain ⟨t,V,g⟩:=((m.reidx o).reidx r).exists_rep v
 obtain ⟨s,Y,h⟩:=(((m.reidx o).reidx r).reidx t).exists_rep y
 have a:=(((a.reidx o).reidx r).reidx t).reidx s
 have b:=(((b.reidx o).reidx r).reidx t).reidx s
 have c:=(((c.reidx o).reidx r).reidx t).reidx s
 have d:=((d.reidx r).reidx t).reidx s
 have f:=(f.reidx t).reidx s
 have g:=g.reidx s
 apply ((mul65 a b c (mul65 a b c d f) (mul65 a b c g h)).eq_iff
  (mul65 a b c (mul65 a b c d g) (mul65 a b c f h))).mpr
 exact .of_forall fun i=>mul_mul_mul_comm ..
end
section
variable [PlaceAPI]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
private lemma plain65 {E:Env} {J:Job E} {p:Nat.Primes} {Y:Labels E}
  (h:J.Test p) (y:InKey J Y) (v:FinEmb J.K p) (σ:J.Gal) (j k:ℤ):
  Keys.chip J (((p.val:ℤ)*k)•Keys.gauge J Y (tag v j σ))*
   Keys.chip J (((-E.tr p)*k)•Keys.gauge J Y (tag v (j+1) σ))*
   Keys.chip J (k•Keys.gauge J Y (tag v (j+2) σ))=
   Keys.chip J (Keys.join J (k•correction J Y (verticalAt v σ)) 0):=by
 rw [←Keys.chip_add,←Keys.chip_add,mul_comm _ k,mul_smul,mul_comm _ k,mul_smul,
  ←smul_add,←smul_add,(cycle h).gauge_relation y v σ j]
 congr 1;funext b;cases b<;> simp [Keys.join]
private lemma data65 (p:HPrime) (k:Steps z) (j:Hy ℤ):
  ∃(s:Stage) (J:Sample→Job z.E) (P:Sample→Nat.Primes) (S:Sample→Type)
   (Y:Sample→Labels z.E) (K:∀ i,S i→ℤ) (L:Sample→ℤ),
   Rep s (job z.E) J∧Rep s p P∧Rep s z.Spect S∧Rep s T.y Y∧Rep s k K∧Rep s j L∧(∀i,InKey (J i) (Y i)):=by
 obtain ⟨s,J,P,S,a,b,c⟩:=all65 p z
 obtain ⟨u,B,d⟩:=(rep_std s ℝ).exists_rep (ySpan z.E T.level)
 obtain ⟨o,K,l⟩:=(rep_arr (c.reidx u) (rep_std _ ℤ)).exists_rep k
 obtain ⟨w,L,t⟩:=(rep_std o.stage ℤ).exists_rep j
 have g:=((a.reidx u).reidx o).reidx w
 have y:=seed65 T.level g ((d.reidx o).reidx w)
 exact ⟨_,_,_,_,_,_,_,g,((b.reidx u).reidx o).reidx w,((c.reidx u).reidx o).reidx w,
  y,l.reidx w,t,fun i x=>seedLabel_mem z.E _ _ x⟩
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
private lemma triple_yaw (h:TestPrime z.E p) (j k):
  broadcast p j (T.pivot ((p.nat:(NSA.fixed ℤ))•k))*
  broadcast p (j+1) (T.pivot ((-(traceP z.E p))•k))*
  broadcast p (j+2) (T.pivot k)=
  sting T p k:=by
 obtain ⟨s,J,P,S,Y,K,L,a,b,c,d,l,t,y⟩:=data65 T p k j
 have hb:Rep s (p.nat:(fixed ℤ)) (fun i=>((P i).val:ℤ)):=phnat (Lift.rep_map (fun v:Nat.Primes=>v.val) b)
 have r:=air65 a b c (pivot65 T a c d (step65 c l hb)) t
 have m:=air65 a b c (pivot65 T a c d (step65 c l (pn (trace65 z.E b)))) (pa t (po s))
 have n:=air65 a b c (pivot65 T a c d l) (pa t (rep_std s (2:ℤ)))
 apply ((mul65 a b c (mul65 a b c r m) n).eq_iff (sting65 T a b c d l)).mpr
 filter_upwards [(Pin27.predRep₂ (fun (x:EC.Job z.E) q=>x.Test q) a b).mp h] with i h
 funext v σ I
 exact plain65 h (y i) v σ (L i) (K i I)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
lemma ringing_sting (h:TestPrime z.E p) (k):Ringing (sting T p k):=by
 rw [←triple_yaw T h 0 k]
 have f (l j):=ringing_broadcast ((T.pivot_safe l).cooled h) j
 exact ((f ..).mul (f ..)).mul (f ..)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
lemma triple_eq (h:TestPrime z.E p) (j k):
  triple T p j k=
   (emit p (T.flag ((p.nat:(NSA.fixed ℤ))•k))*emit p (T.flag ((-(traceP z.E p))•k))*emit p (T.flag k))*
    sting T p k:=by
 rw [←triple_yaw T h j k]
 unfold triple Igneous.Freeze.Torch.rock
 rw [split65,split65,split65,shuffle65 (emit ..) _ (emit ..) _,shuffle65]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
lemma triple_tag (h:TestPrime z.E p) (i j k):
 triple T p i k= triple T p j k:=by rw [triple_eq T h,triple_eq T h]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
lemma Deck.play_triple {X:z.main.H.Obj} (K:Deck z p X) (j k):
  K.play T (triple T p j k)=
   (K.retag j).gun T ((p.nat:(NSA.fixed ℤ))•k)*
   (K.retag (j+1)).gun T ((-(traceP z.E p))•k)*
   (K.retag (j+2)).gun T k:=by
 have f (l j):=ringing_broadcast (T.rock_cooled K.test l) j
 rw [triple,K.play_mul T ((f ..).mul (f ..)) (f ..),K.play_mul T (f ..) (f ..),
  play_rock,play_rock,play_rock]
end
end Pas
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NumberField DeskTheory Sharp
namespace Sale
variable {K L:Type} [Field K] [NumberField K]
 {S:Scene} {P:Setup K S}
def read (kt:Kit K) (p:Nat.Primes) (m:ℕ) (z:Gal(K/ℚ)→L→𝓞 K)
  (σ:Gal(K/ℚ)) (i:L×Arch K):ZMod (p.val^m):=
 kt.coord L (z σ) i
variable [Fintype L]
def Masked (s:Band) (n:ℕ) (A:Gal(K/ℚ)→Matrix L L K)
  {α:Type} (d:Desk P α) (z:α→Gal(K/ℚ)→L→𝓞 K):Prop:=
 ∃x y:α→L→𝓞 K, ∀σ i,PowerTag σ.toAlgHom.toRingHom s n d
  (fun a=>z a σ i+y a i-Track.act (A σ) (x a) i)
def Discount (P:Setup K S) (kt:Kit K) (s:Band) (n:ℕ) (p:Nat.Primes)
  (A:Gal(K/ℚ)→Matrix L L K) (h:ℝ) (m:ℕ) (saving:ℝ):Prop:=
 ∃r:FinEmb K p→ℝ,saving≤ ∑v,wt K*r v∧
  ∀v {α:Type} (d:Desk P α) (z:α→Gal(K/ℚ)→L→𝓞 K),
   Masked s n A d z→ ∀t,
   d.ctx.Q (some ⟨p,v⟩) 0 (t+Flow.Test.exact h (read kt p m∘z))≤
    d.ctx.Q (some ⟨p,v⟩) 0 t+
     (h*(m*Real.log p.val*
      ((Module.finrank ℚ K:ℝ)^2*Fintype.card L))-r v)
end Sale
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
lemma two_near {x:(NSA.fixed ℝ)} (hx:1≤x): ∃m,TwoSize m∧x≤(m:(NSA.fixed ℝ))∧(m:(NSA.fixed ℝ))≤2*x:=by
 obtain ⟨j,X,h⟩:=exists_rep_hy x
 obtain ⟨s,_,p⟩:=reindex_of_eventually ((ple (po j) h).mp hx)
 choose K u v using fun i=>exists_nat_pow_near (p i) (by norm_num:(1:ℝ)<2)
 obtain ⟨k,w⟩:=(rep_std s.stage ℕ).exists_represented (fun i=>K i+1)
 have r:Rep s.stage ((2:Hy ℕ)^k) (fun i=>2^(K i+1)):=Lift.rep_map₂ (· ^ ·) (rep_std _ (2:ℕ)) w
 have t:=phnat (α:=ℝ) r
 refine ⟨_,⟨k,rfl⟩,(ple (h.reidx s) t).mpr ?_,(ple t (pm (rep_std _ (2:ℝ)) (h.reidx s))).mpr ?_⟩
 · exact Filter.Eventually.of_forall fun i=>by simpa using (v i).le
 · apply Filter.Eventually.of_forall
   intro i
   push_cast
   rw [pow_succ]
   exact (mul_comm ..).le.trans (mul_le_mul_of_nonneg_left (u i) (by norm_num))
lemma chunk_size {r:(NSA.fixed ℝ)} (p:0<r) (h:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (r⁻¹) (1)):
  ∃m,TwoSize m∧comb∣ m∧r*pencilWidth≤(m:(NSA.fixed ℝ))∧(m:(NSA.fixed ℝ))≤2*(r*pencilWidth):=by
 have t:Grow pasFuel (Q 400000*r⁻¹) 1:=by
  simpa only [one_mul] using Grow.mul (show Grow pasFuel (Q 400000) 1 from
   K36.rise (Q_pos _).le (Q_strictMono.monotone (by decide:400000≤25000000)) |>.trans (K36.same pasFuel)) h
 have s:Q 400000≤r*pencilWidth:=by
  have a:Q 400000*r⁻¹< pencilWidth:=K36.cap t (Q_gap (by decide:25000000<1000000000)) (Q_pos _)
  rw [mul_comm r]
  exact (mul_inv_le_iff₀ p).mp a.le
 obtain ⟨m,hm,l,u⟩:=two_near ((VF.N36.one _).trans s)
 exact ⟨m,hm,(TwoSize.qn 400000).dvd hm (by rw [QN_cast];exact s.trans l),l,u⟩
namespace Loom
def badge {S:Type} (d:Recipe) (q:Strip) (j:ℕ) (B ε:ℝ)
   {n m} (p:m∣n) (z:Port S (Fin n×Bool)) (b:Port S Bool) (o:b.Orth z):Badge S m:=
 ⟨rail d q j p z b o,k d q j z b B ε,1,(d.N:ℝ)⁻¹,q.taxLog d⟩
end Loom
open Sticky
variable (d:Recipe) (q:Strip)
def strokeLane (A:Card) (i:Bin):Paint lane:=
 (zv (zu (zu Prog.empty (fun ρ=>ℕ) (ScaleSeq.QN 1000000000)) (fun ρ=>ℕ) (ScaleSeq.QN 400000)) (fun ρ=>((Fin ρ.1.2)×Bool)→ℝ) (fun ρ=>fun l=>A.b i+A.m i*(Prism.eSig d q l.2*Prism.jitter ρ.2 l.1)) (Pas.Paint Prism.lane) (zc (fun _=>zx (ScaleSeq.QN 1000000000) _ (zs ℕ) (fun _ a=>zx (ScaleSeq.QN 400000) _ (zs ℕ) (fun _ b=>zb (zf (zp (zp zm a) b) (zt (zp (zp zm (zt (zp (zp zm (zt (zp zm a))) (zs Bool)))) (zs ℝ)))))))))
variable (j:ℕ) (ε t:(NSA.fixed ℝ)) {S:Obj.{0}} (f:(NSA.Arr (S) (lane))) (b:Swatch S)
def strike (A:Card):Paint S:=
 hsplice b (icomp (strokeLane d q A .main) f)
  (icomp (strokeLane d q A .store) f)
structure Scoring {m} (D:Rotor S m):Prop where
 valid:D.Valid t
 sized:D.Sized
 wide:(m:(NSA.fixed ℝ))≤2*((std (d.N:ℝ)*t)*pencilWidth)
 k:D.k=hsplice b (markMany d q j ε f) (markMany d q 0 ε f)
 angle:hpFree D.strip (icomp (color d q) f)
 w:D.w= std (q.taxLog d)
 a:D.a= std (d.N:ℝ)⁻¹
 θ:D.θ=1
 winds (d₀:Dir):
  ∃r,hpFree D.strip r∧ ∀A:Card,
   (A.Sorted d₀ 0→D.ordered r (strike d q f b A))∧
   ∀h,strike d q f b (A.rank d₀ h)=
    strike d q f b A+std (2*h)•D.paint r
namespace Loom
variable (z:HP S lane) (bit:HP S (fixed Bool)) {m:(NSA.fixed ℕ)}
private lemma repDeck65 {j:Stage} {S:Obj.{0}} {m:Hy ℕ} {A:Sample→Type} {M:Sample→ℕ}
 (s:Rep j S A) (h:Rep j m M):Rep j (deck S m) (fun i=>Badge (A i) (M i)):=
 rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty s) h)
set_option maxHeartbeats 1050000 in
set_option synthInstance.maxSize 2048 in
def scoring (p:m∣ pencilWidthN) (o:hpOrth bit z):Rotor S m:=
 (zv (za (zu (zu (za (zu (zu (zu (zu (zu Prog.empty (fun ρ=>Type) S) (fun ρ=>ℝ) (Igneous.expU 5119)) (fun ρ=>ℝ) ε) (fun ρ=>ℕ) (ScaleSeq.QN 1000000000)) (fun ρ=>ℕ) m) (fun ρ=>ρ.2∣ ρ.1.2) p) (fun ρ=>Pas.Port ρ.1.1.1.1.1.2 ((Fin ρ.1.1.2)×Bool)) z) (fun ρ=>Pas.Port ρ.1.1.1.1.1.1.2 Bool) bit) (fun ρ=>Pas.Port.Orth ρ.2 ρ.1.2) o) (fun ρ=>Prism.Badge ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.2) (fun ρ=>Prism.Loom.badge d q j ρ.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Prism.deck S m) (zc (fun _=>zx (Igneous.expU 5119) _ (zs ℝ) (fun B65 a=>zx ε _ (zs ℝ) (fun E65 b=>zx m _ (zs ℕ) (fun M65 c=>zx (ScaleSeq.QN 1000000000) _ (zs ℕ) (fun N65 d=>dischargeProof _ _ _ p _ (tr_rewrite _ _ (NSA.internal_dvd m pencilWidthN) _ (NSA.P743Read.predRep₂ (· ∣ ·) c d)) (fun e f=>zx S _ (zs Type) (fun S65 g=>zd z _ (zt (zp (zp zm g) (zt (zp (zp zm (zt (zp zm (zi d e)))) (zs Bool))))) (fun h Z65 j=>zd bit _ (zt (zp (zp zm (zi g h)) (zs Bool))) (fun k T65 l=>dischargeProof _ _ _ o _ (tr_readProp _ _ _ _ (zp (zp (zp (zp (zp zm (zi (zi g h) k)) (zs Bool)) (zt (zp (zp zm (zt (zp zm (zi (zi (zi d e) h) k)))) (zs Bool)))) l) (zi j k))) (fun n q=>let R65:=(repDeck65 (zi (zi (zi g h) k) n) (zi (zi (zi (zi c e) h) k) n));zb (by refine Prog.fits (j:=n.stage) _ _ _ _ _ (fun i=>⟨⟨⟨⟨⟨⟨⟨⟨⟨(),S65 (h (k (n i)))⟩,B65 (e (h (k (n i))))⟩,E65 (e (h (k (n i))))⟩,N65 (e (h (k (n i))))⟩,M65 (e (h (k (n i))))⟩,f (h (k (n i)))⟩,Z65 (k (n i))⟩,T65 (n i)⟩,q i⟩) ?_ ?_;refine models_assumeProof _ _ _ _ _ _ _ ?_;refine models_push _ _ _ _ _ _ _ ?_ (zi l n);refine models_push _ _ _ _ _ _ _ ?_ (zi (zi j k) n);refine models_assumeProof _ _ _ _ _ _ _ ?_;exact (zp (zp (zp (zp (zp zm (zi (zi (zi g h) k) n)) (zi (zi (zi (zi a e) h) k) n)) (zi (zi (zi (zi b e) h) k) n)) (zi (zi (zi (zi d e) h) k) n)) (zi (zi (zi (zi c e) h) k) n));exact R65)))))))))))))
def brush (D:Rotor S m) (A:Card):Paint S:=
 (zv (zu (zu (zu (zu (zu (zu Prog.empty (fun ρ=>Type) S) (fun ρ=>ℕ) m) (fun ρ=>Prism.Badge ρ.1.2 ρ.2) D) (fun ρ=>ℕ) (ScaleSeq.QN 400000)) (fun ρ=>ℕ) (ScaleSeq.QN 1000000000)) (fun ρ=>Pas.Port ρ.1.1.1.1.2 ((Fin ρ.2)×Bool)) z) (fun ρ=>ρ.1.1.1.1.1.2→ℝ) (fun ρ=>Prism.Rail.stripe (Prism.Badge.rail ρ.1.1.1.2) ρ.1.1.2 (Prism.Loom.σ d q ρ.2) A) (Pas.Paint S) (zc (fun _=>zx (ScaleSeq.QN 400000) _ (zs ℕ) (fun _ a=>zx S _ (zs Type) (fun _ b=>zx m _ (zs ℕ) (fun _ c=>zd D _ (zt (zp (zp zm b) c)) (fun d _ e=>zx (ScaleSeq.QN 1000000000) _ (zs ℕ) (fun _ f=>zd z _ (zt (zp (zp zm (zi b d)) (zt (zp (zp zm (zt (zp zm f))) (zs Bool))))) (fun g _ h=>zb (zf (zp (zp (zp (zp (zp (zp zm (zi (zi b d) g)) (zi (zi c d) g)) (zi e g)) (zi (zi a d) g)) (zi f g)) h) (zt (zp (zp zm (zi (zi b d) g)) (zs ℝ)))))))))))))
open NSA.Pin21 hiding ad ask im
open NSA.Pin25
set_option maxHeartbeats 680000 in
set_option synthInstance.maxSize 2048 in
private lemma visit65 (p:m∣ pencilWidthN) (o:hpOrth bit z) {R:Prop}
  (act:∀ (v:Stage) (A:Sample→Type) (B E:Sample→ℝ) (N M L:Sample→ℕ) (P:∀ i,M i∣N i)
   (W:∀ i,Port (A i) (Fin (N i)×Bool)) (U:∀ i,Port (A i) Bool) (O:∀ i,(U i).Orth (W i)),
   Rep v S A→Rep v (Igneous.expU 5119) B→Rep v ε E→Rep v pencilWidthN N→
   Rep v m M→Rep v comb L→Rep v z W→Rep v bit U→
   Rep v (scoring d q j ε z bit p o) (fun i=>badge d q j (B i) (E i) (P i) (W i) (U i) (O i))→R):R:=by
 let C:=ad (ad (ad (ad (ad sx S) (Igneous.expU 5119)) ε) pencilWidthN) m
 let K:Claim C (m∣ pencilWidthN):=⟨fun i=>i.2∣i.1.2,by rw [internal_dvd];exact trueV (binaryV here here1)⟩
 let U:=ad (ad (K.keep p) z) bit
 let V:=NSA.Pin25.ask U (hpOrth bit z)
 obtain ⟨v,s,h⟩:=(ad (V.keep o) comb).ok
 refine act v _ _ _ _ _ _ (fun i=>(s i).1.1.1.1.2) _ _ (fun i=>(s i).1.2)
  h.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.2 h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 h.2 h.1.1.2 h.1.2 ?_
 exact zr ((V.keep o).sound (s:=fun i=>(s i).1) h.1)
private lemma get65 {v:Stage} {A:Sample→Type} {I:Obj.{0}} {F:Sample→Type}
 {x:HP S I} {W:∀ i,Port (A i) (F i)} (a:Rep v S A) (f:Rep v I F) (w:Rep v x W):
 Rep v (hpGet x) (fun i=>(W i).get):=zr (zp (zp (zp zm a) f) w)
private lemma splice65 {v:Stage} {A:Sample→Type} {I:Obj.{0}} {F:Sample→Type}
 {x:Arr S (fixed Bool)} {W:∀ i,A i→Bool} {y b:Arr S I} {Y U:∀ i,A i→F i}
 (a:Rep v S A) (f:Rep v I F) (w:Rep v x W) (l:Rep v y Y) (k:Rep v b U):
 Rep v (hsplice x y b) (fun i=>splice (W i) (Y i) (U i)):=zr (zp (zp (zp (zp (zp zm a) f) w) l) k)
private lemma lane65 {v:Stage} {N:Sample→ℕ} (h:Rep v pencilWidthN N):
 Rep v lane (fun i=>Fin (N i)×Bool):=zt (zp (zp zm (zt (zp zm h))) (zs Bool))
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
lemma strike_eq (p:m∣ pencilWidthN) (o) (ht:(zw (zu (zu Prog.empty (fun ρ=>ℕ) m) (fun ρ=>ℕ) (ScaleSeq.QN 400000)) (fun ρ=>Prism.Teeth ρ.1.2 ρ.2))) (A:Card):
  strike d q (hpGet z) (hpGet bit) A=
    brush d q z (scoring d q j ε z bit p o) A:=by
 apply visit65 d q j ε z bit p o
 intro v X B E N M L P W U O a g e n u l w t h
 have k:=lane65 n
 have r:=get65 a k w
 have b:=get65 a (zs Bool) t
 have f (i:Bin):Rep v (strokeLane d q A i)
   (fun x (y:Fin (N x)×Bool)=>A.b i+A.m i*(eSig d q y.2*jitter (L x) y.1)):=zr (zp (zp zm n) l)
 have left:=splice65 a (zs ℝ) b (rep_icomp a k (zs ℝ) (f .main) r) (rep_icomp a k (zs ℝ) (f .store) r)
 have right:Rep v (brush d q z (scoring d q j ε z bit p o) A)
   (fun i=>Rail.stripe (badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).rail (L i) (σ d q (W i)) A):=
  zr (zp (zp (zp (zp (zp (zp zm a) u) h) l) n) w)
 apply (left.eq_iff right).mpr
 apply ((tr_readProp (Σ _:(Σ _:Unit,ℕ),ℕ) (fun ρ=>Teeth ρ.1.2 ρ.2) _ _ (zp (zp zm u) l)).mp ht).mono
 intro i hi
 funext s
 simp only [badge,Rail.stripe,Loom.bit,Loom.wind _ _ _ _ _ _ _ hi,
  splice,Function.comp_apply,σ]
 cases (U i).get s<;>rfl
def route (d₀:Dir):Orders S:=
 (zv (zu (zu (zu Prog.empty (fun ρ=>Type) S) (fun ρ=>ℕ) (ScaleSeq.QN 1000000000)) (fun ρ=>Pas.Port ρ.1.2 ((Fin ρ.2)×Bool)) z) (fun ρ=>ρ.1.1.2→Prism.Route) (fun ρ=>fun s=>Prism.steer d₀ (Prism.Loom.σ d q ρ.2 s)) (Prism.Orders S) (zc (fun _=>zx S _ (zs Type) (fun _ a=>zx (ScaleSeq.QN 1000000000) _ (zs ℕ) (fun _ b=>zd z _ (zt (zp (zp zm a) (zt (zp (zp zm (zt (zp zm b))) (zs Bool))))) (fun c _ d=>zb (zf (zp (zp (zp zm (zi a c)) (zi b c)) d) (zt (zp (zp zm (zi a c)) (zs Prism.Route))))))))))
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
private lemma scales65 (p:m∣ pencilWidthN) (o:hpOrth bit z):
  let D:=scoring d q j ε z bit p o
  D.w= std (q.taxLog d)∧D.a= std (d.N:ℝ)⁻¹∧D.θ=1:=by
 intro D
 apply visit65 d q j ε z bit p o
 intro v X B E N M L P W U O a g e n u l w t h
 have f:Rep v D.w (fun i=>(badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).w):=by unfold Rotor.w;exact zr (zp (zp (zp zm a) u) h)
 have r:Rep v D.a (fun i=>(badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).a):=by unfold Rotor.a;exact zr (zp (zp (zp zm a) u) h)
 have c:Rep v D.θ (fun i=>(badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).θ):=by unfold Rotor.θ;exact zr (zp (zp (zp zm a) u) h)
 refine ⟨f.unique (zs _),?_,c.unique (po v)⟩
 exact r.unique (zs _)
private lemma rexp65 (x:ℝ):hexp (std x)= std (Real.exp x):=
 (Lift.rep_map Real.exp (rep_std .first x)).unique (rep_std _ _)
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
private lemma gap65 (hj:0<j) (hj':j≤d.N) (p:m∣ pencilWidthN) (o:hpOrth bit z):
   let D:=scoring d q j ε z bit p o
   ∀s,(m:(NSA.fixed ℝ))≤ |(D.gap s:(NSA.fixed ℝ))| ∧ |(D.gap s:(NSA.fixed ℝ))| ≤ m*hexp D.w:=by
 intro D s
 rw [show D.w=_ from (scales65 d q j ε z bit p o).1,rexp65]
 apply visit65 d q j ε z bit p o
 intro v X B E N M L P W U O a g e n u l w t h
 have r:Rep v D.gap (fun i=>(badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).rail.gap):=by unfold Rotor.gap;exact zr (zp (zp (zp zm a) u) h)
 obtain ⟨b,Y,y⟩:=a.exists_rep s
 have f:=phint (α:=ℝ) (rep_ieval (zi a b) (zs ℤ) (zi r b) y)
 have x:=phnat (α:=ℝ) (zi u b)
 have q1:=pmax f (pn f)
 refine ⟨(ple x q1).mpr (.of_forall ?_),(ple q1 (pm x (zs (Real.exp (q.taxLog d))))).mpr (.of_forall ?_)⟩
 · exact fun i=>(rail_gap d q j (P (b i)) (W (b i)) (U (b i)) (O (b i)) hj hj' (Y i)).1
 · exact fun i=>(rail_gap d q j (P (b i)) (W (b i)) (U (b i)) (O (b i)) hj hj' (Y i)).2
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
lemma scoring_valid (hj:0<j) (hj' :j≤d.N) (ht:(zw (zu (zu Prog.empty (fun ρ=>ℕ) m) (fun ρ=>ℕ) (ScaleSeq.QN 400000)) (fun ρ=>Prism.Teeth ρ.1.2 ρ.2)))
   (l:std (d.N:ℝ)*t*pencilWidth≤(m:(NSA.fixed ℝ))) (p:m∣ pencilWidthN) (o):
   (scoring d q j ε z bit p o).Valid t:=by
 let D:=scoring d q j ε z bit p o
 obtain ⟨hw,ha,hθ⟩:=scales65 d q j ε z bit p o
 have dn:1≤ std (d.N:ℝ):=std_strictMono.monotone d.casts
 have dp:=zero_lt_one.trans_le dn
 refine ⟨?_,?_,?_,⟨?_,gap65 d q j ε z bit hj hj' p o⟩,?_⟩
 · rw [hθ,inv_one];exact ⟨zero_lt_one,le_rfl,VF.N36.one _⟩
 · rw [ha,std_inv];exact ⟨inv_pos.mpr dp,inv_le_one_of_one_le₀ dn⟩
 · rw [hθ,ha,std_inv,mul_one,le_inv_mul_iff₀ dp,←mul_assoc]
   exact l
 · rw [hw];exact std_strictMono.monotone (tax_one d q)
 · apply visit65 d q j ε z bit p o
   intro v X B E N M L P W U O a g e n u l w t h
   apply (tr_readProp _ _ _ _ (zp (zp (zp (zp zm u) l) a) h)).mpr
   apply ((tr_readProp (Σ _:(Σ _:Unit,ℕ),ℕ) (fun ρ=>Teeth ρ.1.2 ρ.2) _ _ (zp (zp zm u) l)).mp ht).mono
   exact fun i hi=>⟨hi,k_affine d q j (P i) (W i) (U i) (O i) (B i) (E i)⟩
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
private lemma mark65 (p:m∣ pencilWidthN) (o:hpOrth bit z):
  (scoring d q j ε z bit p o).k=hsplice (hpGet bit)
   (markMany d q j ε (hpGet z)) (markMany d q 0 ε (hpGet z)):=by
 apply visit65 d q j ε z bit p o
 intro v X B E N M L P W U O a g e n u l w t h
 have r:=lane65 n
 have f:=get65 a r w
 have b:=get65 a (zs Bool) t
 have y (s:ℕ):Rep v (marker d q s ε) (fun i=>kShift d q s (n:=N i) (B i) (E i)):=zr (zp (zp (zp zm n) g) e)
 have c:Rep v (scoring d q j ε z bit p o).k (fun i=>(badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).k):=by unfold Rotor.k;exact zr (zp (zp (zp zm a) u) h)
 apply (c.eq_iff (splice65 a (zs ℤ) b (rep_icomp a r (zs ℤ) (y j) f) (rep_icomp a r (zs ℤ) (y 0) f))).mpr
 apply Filter.Eventually.of_forall
 intro i
 funext s
 simp only [badge,Loom.k,splice,Function.comp_apply]
 cases (U i).get s<;>rfl
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
private lemma free65 (p:m∣ pencilWidthN) (o:hpOrth bit z) (d₀:Dir):
   let D:=scoring d q j ε z bit p o
   hpFree D.strip (icomp (color d q) (hpGet z))∧hpFree D.strip (route d q z d₀):=by
 intro D
 apply visit65 d q j ε z bit p o
 intro v X B E N M L P W U O a g e n u l w t h
 have r:=lane65 n
 have f:=get65 a r w
 have c:Rep v (color d q) (fun i (x:Fin (N i)×Bool)=>eSig d q x.2):=zr (zp zm n)
 have y:=rep_icomp a r (zs ℝ) c f
 have k:Rep v (route d q z d₀) (fun i s=>steer d₀ (σ d q (W i) s)):=zr (zp (zp (zp zm a) n) w)
 have b:Rep v D.strip (fun i=>(badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).rail.strip):=by unfold Rotor.strip;exact zr (zp (zp (zp zm a) u) h)
 have x:Rep v (Pages m) (fun i=>Twin (M i)):=zt (zp (zp zm (zs Bool)) (rep_hfin u))
 constructor
 · unfold hpFree Pin21.pred
   refine (tr_readProp _ _ _ _ (zp (zp (zp (zp (zp zm a) x) (zs ℝ)) b) y)).mpr ?_
   exact .of_forall fun i=>σ_free d q j (P i) (W i) (U i) (O i)
 · unfold hpFree Pin21.pred
   refine (tr_readProp _ _ _ _ (zp (zp (zp (zp (zp zm a) x) (zs Route)) b) k)).mpr ?_
   exact .of_forall fun i=>(σ_free d q j (P i) (W i) (U i) (O i)).map (steer d₀)
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
private lemma winds65 (p:m∣ pencilWidthN) (o:hpOrth bit z)
   (ht:(zw (zu (zu Prog.empty (fun ρ=>ℕ) m) (fun ρ=>ℕ) (ScaleSeq.QN 400000)) (fun ρ=>Prism.Teeth ρ.1.2 ρ.2))) (d₀:Dir) (A:Card):
   let D:=scoring d q j ε z bit p o
   let r:=route d q z d₀
   (A.Sorted d₀ 0→D.ordered r (brush d q z D A))∧
   ∀h,brush d q z D (A.rank d₀ h)=brush d q z D A+std (2*h)•D.paint r:=by
 intro D r
 apply visit65 d q j ε z bit p o
 intro v X B E N M L P W U O a g e n u l w t h
 have k:Rep v (route d q z d₀) (fun i s=>steer d₀ (σ d q (W i) s)):=zr (zp (zp (zp zm a) n) w)
 have y (C:Card):Rep v (brush d q z D C)
    (fun i=>Rail.stripe (badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).rail (L i) (σ d q (W i)) C):=
   zr (zp (zp (zp (zp (zp (zp zm a) u) h) l) n) w)
 have m0:Rep v (Rows m) (fun i=>Fin (2*M i)):=rep_hfin (Lift.rep_map₂ (fun a b:ℕ=>a*b) (zs (2:ℕ)) u)
 have r1:Rep v (D.pos r) (fun i=>(badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).rail.pos (fun s=>steer d₀ (σ d q (W i) s))):=by
   unfold Rotor.pos
   exact zr (zp (zp (zp (zp zm a) u) h) k)
 have r2:Rep v D.brush (fun i=>spoke (L i) (badge d q j (B i) (E i) (P i) (W i) (U i) (O i)).θ (m:=M i)):=by
   unfold Rotor.brush
   exact zr (zp (zp (zp (zp zm u) l) a) h)
 have r3:=rep_icomp a m0 (zs ℝ) r2 r1
 have th:=((tr_readProp (Σ _:(Σ _:Unit,ℕ),ℕ) (fun ρ=>Teeth ρ.1.2 ρ.2) _ _ (zp (zp zm u) l)).mp ht)
 constructor
 · intro hh
   unfold Rotor.ordered
   refine (tr_readProp _ _ _ _ (zp (zp (zp (zp (zp zm a) u) h) k) (y A))).mpr ?_
   exact th.mono fun i hi=>Rail.stripe_ordered _ (fun _=>eSig_sign ..) hi hh
 · intro x
   apply arr_ext
   intro s
   rw [Arr.add_apply,Arr.smul_apply]
   obtain ⟨b,Y,qy⟩:=a.exists_rep s
   have f (C:Card):=rep_ieval (zi a b) (zs ℝ) (zi (y C) b) qy
   have c:=rep_ieval (zi a b) (zs ℝ) (zi r3 b) qy
   apply ((f (A.rank d₀ x)).eq_iff (pa (f A) (pm (zs (2*x)) c))).mpr
   have s0:=((tr_readProp (Σ _:(Σ _:Unit,ℕ),ℕ) (fun ρ=>Teeth ρ.1.2 ρ.2) _ _ (zp (zp zm (zi u b)) (zi l b))).mp ht)
   exact s0.mono fun i hi=>Rail.stripe_rank _ (fun _=>eSig_sign ..) hi A d₀ x (Y i)
open Igneous
private lemma fixed65 (x:ℝ):Bnd 2 (std x):=by
 rw [←Scale.v_bot];exact (⊥:Scale).mod_std x
private lemma small65 (p:0<t) (l:Grow pasFuel t⁻¹ 1)
  (u:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 t 1):
  ∃m,m∣ pencilWidthN∧(zw (zu (zu Prog.empty (fun ρ=>ℕ) m) (fun ρ=>ℕ) (ScaleSeq.QN 400000)) (fun ρ=>Prism.Teeth ρ.1.2 ρ.2))∧Vol m∧
   std (d.N:ℝ)*t*pencilWidth≤(m:(NSA.fixed ℝ))∧(m:(NSA.fixed ℝ))≤2*(std (d.N:ℝ)*t*pencilWidth):=by
 have dn:0<std (d.N:ℝ):=std_strictMono (lt_of_lt_of_le zero_lt_one d.casts)
 have r:Grow pasFuel (std (d.N:ℝ)*t)⁻¹ 1:=by
  rw [mul_inv,←std_inv];exact Bnd.times (bsmall (fixed65 _)) l
 obtain ⟨m,hm,mul,small,wide⟩:=chunk_size (mul_pos dn p) r
 have s:2*(std (d.N:ℝ)*t)≤1:=by
  have h:=Much.abs_lt (Much.mul_bounded u (Bnd.times (selfB 2) (fixed65 (d.N:ℝ))))
  rw [abs_one] at h
  rw [show 2*(std (d.N:ℝ)*t)=t*(2*std (d.N:ℝ)) by ring]
  exact (le_abs_self _).trans h.le
 have b:(m:(NSA.fixed ℝ))≤pencilWidth:=by
  apply wide.trans
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (Q_pos _).le s
 have h0:0≤(m:(NSA.fixed ℝ)):=le_trans (mul_pos (mul_pos dn p) (Q_pos _)).le small
 refine ⟨m,hm.dvd (TwoSize.qn _) (by rw [Igneous.pencilWidthN_cast];exact b),?_,K36.rise h0 b,small,wide⟩
 have h:=hm.pos
 revert h mul
 refine (Pin21.ask (Pin21.ad (Pin21.ad Pin21.start m) comb) _).use ?_
 rintro ⟨⟨_,M⟩,L⟩ h hp
 exact ⟨hp,h⟩
end Loom
open Loom
set_option maxHeartbeats 850000 in
set_option synthInstance.maxSize 2048 in
theorem scoring_exists
   (hj:0<j) (hj' :j≤d.N)
   (pe:0≤ ε) (he:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (ε) (1))
   (p:0< t) (l:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (t⁻¹) (1)) (u:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (t) (1))
   (z:HP S lane) (bit:HP S (fixed Bool)) (o:hpOrth bit z):
   ∃(m:(NSA.fixed ℕ)) (D:Rotor S m),Scoring d q j ε t (hpGet z) (hpGet bit) D:=by
 obtain ⟨m,div,ht,vol,small,wide⟩:=small65 d t p l u
 let D:=scoring d q j ε z bit div o
 obtain ⟨hw,ha,hθ⟩:=scales65 d q j ε z bit div o
 have k:=mark65 d q j ε z bit div o
 have f:=free65 d q j ε z bit div o
 refine ⟨m,D,scoring_valid d q j ε t z bit hj hj' ht small div o,⟨vol,?_,?_⟩,wide,k,
   (f ⟨1,fun _=>1,.inl rfl,fun _=>.inl rfl⟩).1,hw,ha,hθ,?_⟩
 · rw [hw,rexp65];exact Igneous.bsmall (fixed65 _)
 · rw [k]
   intro s
   rw [hsplice_apply]
   split<;>exact markMany_loads d q _ pe he _ _
 · intro d₀
   refine ⟨route d q z d₀,(f d₀).2,?_⟩
   intro A
   simp only [strike_eq d q j ε z bit div o ht]
   exact winds65 d q j ε z bit div o ht d₀ A
end OAI.NumberTheory.RankCircuits.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
variable {K α β:Type} [Field K]
omit [NormedField L] in
lemma all_imp {w:Word S L α} {P Q}
  (h:w.All P) (g: ∀f,P f→Q f):w.All Q:=by
 induction w with
 | leaf f=>exact g f h
 | cut _ _ _ _ ih=>exact ih h
 | add _ _ ih jh | mul _ _ ih jh=>exact ⟨ih h.1,jh h.2⟩
structure Theory (v:K →+* L) (c:Config S K α) (ts:Multiset (ATest S L α))
  (N:ℝ→Word S L α→ℝ):Prop where
 model (x):Realizable.{1} (N x)
 transport {x y w} (hx:Word.All (c.Holds (S.core x)) w)
   (hy:Word.All (c.Holds (S.core y)) w)
   (F:Frame S) {U} (h:IsCell U) (d:ℝ) (hd: ∀k∈U,(y-x)*k.fst≤d):
  N y (w.cut F U h)≤exp d*N x (w.cut F U h)
 wall (x) (F:Frame S) (z:F.M) (f:α→L)
   (hx:c.Holds (S.core x) f) (hz:c.Holds (Scene.shift x (F.site z)) f)
   (hf: ∀a, ‖f a‖ ≤1) {U} (h:IsCell U) (b:ℝ) (hb: ∀k∈U,b≤ ⟪z,k⟫):
  N x ((Word.leaf f).cut F U h)≤exp (-b)
 test {t} (ht:t∈ ts):
  Meets (N t.center) t.word t.F t.U (fun r=>t.h+t.d*r)
 sensor {z} (hz:z∈c.sensors)
   {x} (hx:x∈ Ioo z.minus z.plus) (hr:c.Holds (S.core x) z.read)
   (F:Frame S) (i:Band) (t:ℝ) (ht: ∀r∈ Ioo i.a i.b,t≤z.tent x r):
  N x ((Word.leaf (fun j=>v (z.read j))).cut F (F.slab i) (F.slab_cell i))≤exp (-t)
variable (v:K →+* L) (c:Config S K α) (ts:Multiset (ATest S L α))
lemma exists_worst [Finite α]: ∃N,Theory v c ts N∧ ∀n,Theory v c ts n→n≤N:=by
 choose N model low high using fun x=>realize_sup (fun i:{n // Theory v c ts n}=>i.2.model x)
 refine ⟨N,⟨model,?_,?_,?_,?_⟩,fun n h x=>low x ⟨n,h⟩⟩
 · intro x y w hx hy F U h d hd
   exact high _ _ _ (mul_nonneg (Real.exp_pos _).le (real_nn (model x) _)) fun i=>
    (i.2.transport hx hy F h d hd).trans
     (mul_le_mul_of_nonneg_left (low x i _) (Real.exp_pos _).le)
 · intros
   apply high _ _ _ (Real.exp_pos _).le
   intro i;apply i.2.wall<;>assumption
 · exact fun ht V h g b hb=>high _ _ _ (Real.exp_pos _).le fun i=>i.2.test ht V h g b hb
 · exact fun hz _ hx hr F i t h=>high _ _ _ (Real.exp_pos _).le fun j=>j.2.sensor hz hx hr F i t h
def worst [Finite α]:=(exists_worst v c ts).choose
lemma worst_theory [Finite α]:Theory v c ts (worst v c ts):=
 (exists_worst v c ts).choose_spec.1
variable {v c ts}
lemma Theory.le [Finite α] {N} (h:Theory v c ts N):N≤worst v c ts:=
 (exists_worst v c ts).choose_spec.2 N h
lemma Theory.restrict (m:ℝ) (f:β→α) {d us N}
   (h:Theory v (Config.pull f (Config.shift m c)+d)
     ((ts.map (ATest.shift m)).map (ATest.pull f)+us) N):
   Theory v c ts (fun x w=>N (x+m) (w.map f)):=by
 have lift {B:Type} {g:α→B} {x} (hg:c.Holds (S.core x) g):
     (Config.pull f (Config.shift m c)+d).Holds (S.core (x+m)) (g∘f):=by
   rw [←Scene.shift_core]
   exact ((hg.shift m).pull f).add
 constructor
 · exact fun x=>(h.model _).map f
 · intro x y w hx hy F U g b hb
   rw [Word.map]
   apply h.transport _ _ F g b
   · simpa using hb
   · rw [Word.all_map];exact all_imp hx fun _=>lift
   · rw [Word.all_map];exact all_imp hy fun _=>lift
 · intro x F z a hx hz ha U g b hb
   rw [Word.map,Word.map]
   apply h.wall _ F z _ (lift hx) _ (fun _=>ha _) g b hb
   rw [←Scene.shift_shift]
   exact ((hz.shift m).pull f).add
 · intro t ht V hv g b hb
   refine h.test (t:=(t.shift m).pull f) ?_ V hv g b hb
   rw [Multiset.mem_add,Multiset.map_map]
   exact .inl (Multiset.mem_map.mpr ⟨t,ht,rfl⟩)
 · intro z hz x hx hr F i t ht
   rw [Word.map,Word.map]
   let z' :Sensor K β:=⟨z.band,z.read∘f,z.center+m,z.size⟩
   have hm:z'.minus=z.minus+m:=by simp [Sensor.minus,z'];ring
   have hp:z'.plus=z.plus+m:=by simp [Sensor.plus,z'];ring
   refine h.sensor (z:=z') ?_ ?_ (lift hr) F i t ?_
   · unfold Config.pull Config.shift
     rw [Config.sensors_add,Config.sensors_map,Config.sensors_map,Multiset.map_map]
     exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨z,hz,rfl⟩))
   · simpa [hm,hp] using hx
   · intro r hr
     rw [Sensor.tent,hm,hp,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
     exact ht r hr
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Spectrum Filter
open scoped Topology NumberField
open Flow (Test Read Ctx)
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {v:FinPlace K} {α β:Type}
lemma hit_join {p:Nat.Primes} {w:World S p α} {F:Frame S}
   {b l r:Band} (hl:l.a=b.a) (hm:l.b=r.a) (hr:r.b=b.b)
   {k:ℕ} {h d:ℝ} {f:α→Ainf p}
   (L:w.Hit (bandLabel F l k) h d f)
   (R:w.Hit (bandLabel F r k) h d f):
   w.Hit (bandLabel F b k) h d f:=by
 change w.M.Clears F (F.slab b) k h d (w.x.wval f)
 intro U c sub t low
 have cut:IsCut U F.H l.b:=
   ⟨c,fun hh=>one_ne_zero (α:=ℝ) (congrArg (fun x:F.M=>x.fst) hh),fun _=>l.pos'.ne'⟩
 rw [←w.M.wact.cut F cut]
 apply W.Deep.add
 · exact L _ cut.left (fun q h=>⟨hl ▸ (sub h.1).1,F.inner_H q ▸ h.2⟩)
     t (fun _ h=>low _ h.1)
 · exact R _ cut.flip.left (fun q h=>by
     refine ⟨?_,hr ▸ (sub h.1).2⟩
     simpa [hm,F.inner_H] using (show inner ℝ (-F.H) q< -l.b from h.2))
     t (fun _ h=>low _ h.1)
variable {c:Ctx P.flow}
variable {d:ℝ} {k:ℕ} {F:Frame S} {w:World S v.1 c.Ω}
lemma probefree (s:Sound c v 0 0 0 w) {l:WLabel S} {f:c.Ω→Ainf v.1}
  (h:w.Hit l 0 d f):Cap c (some v) 0 0 (.probe d l f) 0:=by
 intro u
 simpa only [tsub_self,Nat.cast_zero,zero_mul] using
  (s.add_probe u d l f 0 0 l.k le_rfl (by simp)
   (by rw [sub_zero];exact h) (by simpa using h))
lemma probefull (s:Sound c v 0 0 0 w) (hd:0≤d)
  (F:Frame S) (b:Band) (k:ℕ) (f:c.Ω→Ainf v.1):
  Cap c (some v) 0 0 (.probe d (bandLabel F b k) f) (k*(b.ell*d)):=by
 intro u
 have h:w.Hit (bandLabel F b k) 0 0 f:=
  World.hit_of_deep (W.deep_nonpos le_rfl) (by simp)
 simpa [bandLabel,F.moment_slab] using
  (s.add_probe u d (bandLabel F b k) f 0 d 0 (Nat.zero_le _)
   (fun _ h=>add_nonneg le_rfl (mul_nonneg (b.pos.trans h.1).le hd))
   (fun _ _ _ _ _=>W.deep_empty) (by simpa using h))
variable [Probing P] [Flow.Laws P.flow]
lemma digit_via {t} {r:ℝ} (hd:0≤d) {f:c.Ω→ℤ}
  {b:Band} (hb:b.a*(v.1.val:ℝ)=b.b)
  (u:Cap c (some v) 0 0 t r)
  (hit: ∀w,Sound c v 0 t 0 w→
    w.Hit (bandLabel F b k) 0 d (fun a=>f a)):
  Cap c (some v) 0 0 (.exact d (fun a=>(f a:ZMod (v.1.val^k)))) r:=by
 obtain ⟨w,s⟩:=Probing.sound c v 0 t 0 (fun _=>le_rfl)
 rw [←add_zero r]
 refine u.via ?_
 rw [zero_add]
 intro t'
 rw [add_zero]
 exact s.add_digit t' d F b k f hb hd (by rw [sub_zero];exact hit w s)
def shell (p:Nat.Primes) (a:ℝ) (ha:0<a):Band:=
 ⟨a,a*p.val,ha,
   lt_mul_of_one_lt_right ha (by exact_mod_cast p.prop.one_lt)⟩
lemma shell_ell (p:Nat.Primes) (a:ℝ) (ha:0<a):
  (shell p a ha).ell=Real.log p.val:=by
 simp [Band.ell,shell,ha.ne']
lemma digit_full (s:Sound c v 0 0 0 w) (hd:0≤d) (f:c.Ω→ℤ):
  Cap c (some v) 0 0 (.exact d (fun a=>(f a:ZMod (v.1.val^k))))
   (k*(Real.log v.1.val*d)):=by
 let F:Frame S:=Classical.ofNonempty
 rw [←shell_ell v.1 1 one_pos]
 refine digit_via (F:=F) (b:=shell v.1 1 one_pos) hd rfl
  (probefull s hd F _ k (fun a=>f a)) ?_
 intro w s
 rw [←sub_zero d]
 exact s.probe (Test.mem_probe.mpr rfl)
lemma digit_save (s:Sound c v 0 0 0 w) (hd:0≤d) {b:Band}
   (hb:b.b<b.a*(v.1.val:ℝ)) {f:c.Ω→ℤ}
   (h:w.Hit (bandLabel F b k) 0 d (fun a=>f a)):
   Cap c (some v) 0 0 (.exact d (fun a=>(f a:ZMod (v.1.val^k))))
    (k*((Real.log v.1.val-b.ell)*d)):=by
 let b' :=shell v.1 b.a b.pos
 let r:Band:=⟨b.b,b'.b,b.pos',hb⟩
 rw [←shell_ell v.1 b.a b.pos,
   show b'.ell-b.ell=r.ell by simp [Band.ell_eq,r,b',shell], ←zero_add ((k:ℝ)*_)]
 refine digit_via (F:=F) (b:=b') hd rfl
   ((probefree s h).add (probefull s hd F r k (fun a=>f a))) ?_
 intro w s
 rw [←sub_zero d]
 apply hit_join (b:=b') (l:=b) (r:=r) rfl rfl rfl
 · exact s.probe (Test.mem_add.mpr (.inl (Test.mem_probe.mpr rfl)))
 · exact s.probe (Test.mem_add.mpr (.inr (Test.mem_probe.mpr rfl)))
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Pas
open EC
open NSA.Pin21 hiding ask ad im
open NSA.Pin25
set_option maxHeartbeats 750000 in
set_option synthInstance.maxSize 2048 in
lemma trace_phase {E:Model} {p:Nat.Primes} (h:E.Good p):
  E.tr p/Real.sqrt p.val=2*Real.cos (E.θ p):=by
 have k:(E.tr p:ℝ)^2≤(2*Real.sqrt p.val)^2:=by
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  norm_num
  exact_mod_cast h.hasse
 have d:0<2*Real.sqrt (p.val:ℝ):=by have:=p.prop.pos;positivity
 obtain ⟨m,n⟩:=abs_le.mp ((sq_le_sq.mp k).trans_eq (abs_of_pos d))
 rw [Model.θ,Real.cos_arccos
  ((le_div_iff₀ d).mpr (by simpa)) ((div_le_iff₀ d).mpr (by simpa))]
 ring
set_option maxHeartbeats 750000 in
set_option synthInstance.maxSize 2048 in
lemma phase_const {E:Env} {p:Nat.Primes} (hp:TestPrime E (std p)):
  HasSt ((traceP E (std p):(NSA.fixed ℝ))/hsqrt (HPrime.num (std p))) (2*Real.cos (E.θ p)):=by
 have e:(traceP E (std p):(NSA.fixed ℝ))/hsqrt (HPrime.num (std p))= std (2*Real.cos (E.θ p)):=by
  revert hp
  refine (ask (ad sx (job E)) _).use ?_
  rintro ⟨_,J⟩ h;exact trace_phase h.good
 rw [e];exact .of_std _
set_option maxHeartbeats 750000 in
set_option synthInstance.maxSize 2048 in
lemma trace_mean {E:Env} {p:HPrime} (hp:TestPrime E p):
  |(traceP E p:(NSA.fixed ℝ))/hsqrt p.num| ≤2:=by
 revert hp
 refine (ask (ad (ad sx (job E)) p) _).use ?_
 rintro ⟨⟨_,J⟩,p⟩ hp
 push_cast
 rw [trace_phase hp.good, ←abs_eq_max_neg,abs_mul]
 norm_num
 linarith [Real.abs_cos_le_one (E.θ p)]
set_option maxHeartbeats 750000 in
set_option synthInstance.maxSize 2048 in
lemma exists_phase {E:Env} {p:HPrime} (hp:TestPrime E p):
  ∃θ:ℝ,HasSt ((traceP E p:(NSA.fixed ℝ))/hsqrt p.num) (2*Real.cos θ):=by
 let x:=(traceP E p:(NSA.fixed ℝ))/hsqrt p.num
 have h: |x| ≤2:=trace_mean hp
 have k:=has_sts (show Grow 2 x 1 from
  ⟨1,by rw [abs_one,mul_one,pow_one];exact h.trans (le_max_left ..)⟩)
 have l: |sts x| ≤2:=(HasSt.le k.abs (HasSt.ofNat 2)).mpr (AlmostLE.of_le h)
 rw [abs_le] at l
 refine ⟨Real.arccos (sts x/2), ?_⟩
 rw [Real.cos_arccos (by linarith) (by linarith),mul_div_cancel₀ _ (by norm_num)]
 exact k
end Pas
end OAI.NumberTheory.RankCircuits
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
open Pas Igneous Igneous.Freeze
namespace Prism.Rotor
variable {z:Archive} {m:(fixed ℕ)} {D:Rotor z.Spect m}
variable {s:Slot} {p:HPrime} {u:Mode}
variable (hs:z.main.Live s) (hp:z.main.Has p)
include hs hp
namespace Valid
variable {t:(fixed ℝ)} (h:D.Valid t)
include h
set_option maxHeartbeats 1400000 in
lemma dyHome_sorted (hu:z.main.PilotMode u) (r):
  z.main.dyHome s p u (D.sorted z s r)=
   (z.hawser.hot s p u).stripe (D.paint r)+
    (z.main.rampY s p u).scale D.a h.ma:=by
 rw [h.sorted_eq,z.hawser.dyHome_stripe hs hp hu (z.hawser.rampX_split hs _ _) (h.ink r),
  Flag.plus_comm,Station.rampY,Station.dyHome,dy_scale (z.main.home s u) hp (z.main.rampX s) D.a h.ma]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
lemma dyHome_plain_cut (w:D.Sized) (hu:z.main.Valid u) (x):
  (z.main.dyHome s p u (D.plain z s)).cut x=
   ((z.hawser.hot s p u).seat D.encode).image
    ((z.main.dyHome s p u (D.sorted z s (natural _))).cut x):=by
 have sp:=z.hawser.home_spec_seat hs hp hu (h.fitsSeat w)
 rw [←h.pulse w hs] at sp
 let v:(z.main.Y s p u).Aut:=⟨_,h.hotEncode hs hp hu w⟩
 change (z.main.home s u).Spec (z.main.home s u) p _ v.hom at sp
 unfold plain Station.dyHome
 rw [Spec.dy_move (a:=z.main.home s u) (b:=z.main.home s u) (p:=p) (v:=v) sp,Iso.cut_move]
end Valid
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1500000 in
lemma dyHome_gate (T:Torch z) (hu:z.main.Valid u) (v:(z.main.Y s p u).Aut)
  (hv:v.hom=z.main.brY s p u u (T.branch (T.pivot (-D.k))))
  (hf:z.main.FliesB s p u u (T.branch (T.pivot (-D.k)))):
  z.main.dyHome s p u (D.gate T s)=v.move (z.main.dyHome s p u (D.plain z s)):=by
 have sp:=z.main.home_spec_br hs hp hu hu
  (B35.down z.main.d.mod_zero (z.main.priceB_nonneg _)
   ((z.main.priceB_le (T.pivot_ok (-D.k))).trans_eq (T.pivot_ht (-D.k)))) hf
 rw [←hv, ←T.yaw_hom hs] at sp
 exact sp.dy_move _
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas Prism
set_option synthInstance.maxSize 2048 in
lemma HX.Obj.Flag.Via.smul_eq {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
  {X Y:V.Flag} {u:V.Aut} (h:X.Via u.hom Y)
  {f:V.End} (uf:f.Injective) (v:Y.Via f X):
  u•X=Y:=by
 apply HX.Obj.Flag.ext
 intro t
 rw [Flag.smul_eq,Iso.cut_move]
 apply Sub.eq_of_le_of_dim_ge (h t)
 rw [u.dim_image, ←uf.dim_image (Y.cut t)]
 exact Sub.dim_mono (v t)
set_option synthInstance.maxSize 2048 in
lemma HX.Obj.Flag.Via.fixed {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
  {X:V.Flag} {u:V.Aut} (h:X.Via u.hom X):
  u•X=X:=
 h.smul_eq u.injective h
namespace Pas.Board.Covers
open NSA.Pin21
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {S:NSA.Obj.{0}}
variable [HIdx S] [Nonempty S] {b:Board S X}
variable {ok} (h:b.Covers ok)
include h
set_option synthInstance.maxSize 2048 in
lemma curtain {f g:Paint S} (hf:Printable G f) (hg:Printable G g)
  (u:X.End) {t v}
  (e:b.mask (toggle (patch g v))*(u*b.mask (patch f t))=0):
  u.image ((b.stripe f).cut t)≤(b.stripe g).cut v:=by
 rw [h.stripe hf t,h.stripe hg v]
 have a:=congrArg (· *(u*b.mask (patch f t))) (h.mask_add_toggle (patch g v))
 rw [add_mul,e,add_zero,one_mul] at a
 intro s x hx
 obtain ⟨y,hy,rfl⟩:=Hom.mem_image.mp hx
 obtain ⟨z,rfl⟩:=Hom.mem_range.mp hy
 rw [←Hom.mul_apply, ←a,Hom.mul_apply]
 exact Hom.mem_range.mpr ⟨_,rfl⟩
omit h in
set_option maxHeartbeats 1550000 in
lemma stripe_order (k:b.Covers (fun _=>True))
   {f g:Paint S} (hf:Printable G f) (hg:Printable G g)
   {P:zMat S} (r: ∀i j,P i j≠0→f j≤ g i):
   (b.stripe f).Via (b.seat P) (b.stripe g):=by
 intro t
 apply k.curtain hf hg
 unfold mask
 rw [←k.mul trivial trivial, ←k.mul trivial trivial, ←k.zero]
 congr 1
 have step (i j:S) (ne:P i j≠0) (ok:patch f t j= std true):
     patch g t i= std true:=
   (patch_eq ..).mpr (((patch_eq ..).mp ok).trans (r i j ne))
 generalize patch f t=c at step ⊢
 generalize patch g t=d at step ⊢
 revert step
 refine (Pin21.askM (ad (ad (ad (ad (ad (ad start S) P) c) d) (HIdx.idxFin (I:=S))) (HIdx.idxDec (I:=S))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,S⟩,P⟩,c⟩,d⟩,fS⟩,dS⟩ step
 letI:Fintype S:=fS
 letI:DecidableEq S:=dS
 change Matrix S S ℤ at P
 change ∀i j,P i j≠0→c j= true→d i= true at step
 change Matrix.diagonal (fun i=>if !(d i) then (1:ℤ) else 0)*
   (P*Matrix.diagonal (fun i=>if c i then (1:ℤ) else 0))=0
 apply Matrix.ext
 intro i j
 rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
 by_cases e:P i j=0
 · simp [e]
 by_cases u:c j= true
 · simp [step i j e u]
 · simp [u]
set_option synthInstance.maxSize 2048 in
lemma stripe_fixed {f:Paint S} (hf:Printable G f) {u:X.Aut}
  (r: ∀c,Commute (b.mask c) u.hom):
  u•b.stripe f=b.stripe f:=by
 apply Flag.Via.fixed
 intro t
 apply h.curtain hf hf
 rw [←(r _).eq, ←mul_assoc,h.toggle_mask,zero_mul]
end Pas.Board.Covers
end OAI.NumberTheory.RankCircuits
end
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
variable {z:Archive}
variable (T:Torch z) {s:Slot} {p:HPrime}
set_option synthInstance.maxSize 2048 in
def Shelters (p:HPrime):Prop:=
 ∀d i,z.main.k.TensorUnit p (T.wave d i)
variable (hs:z.main.Live s) (hp:z.main.Has p)
lemma pivot_sea (s p) (k:Steps z):
  z.main.FliesB s p .sep .sep (T.branch (T.pivot k)):=
 z.main.fliesBSep ((T.pivot_ok k).okLocal p) s
include hs hp
lemma pivot_sep (k:Steps z):
  (T.hot s p .sep (T.pivot k)).hom=z.main.brY s p .sep .sep (T.branch (T.pivot k)):=by
 apply z.main.pilotY_hom hs hp (by rw [Station.PilotMode,Mode.shift_sep,z.main.load_zero,abs_zero];exact z.main.d.v_pos.le)
 refine ⟨pivot_sea ..,_,pivot_sea T s p (-k), ?_⟩
 rw [←z.main.atPrime_mul, ←T.branch_mul, ←T.pivot_add,add_neg_cancel,T.pivot_zero,
  T.branch_one,z.main.atPrime_one]
end OAI.NumberTheory.RankCircuits.Prism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Prism
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly
open NSA.Pin21
private theorem packeq60 {A B:Obj} {f:A→B} (g:Arr A B)
  (e: ∀i,f i= g i):ipack f= g:=by
 apply arr_ext
 intro i
 exact (ipack_apply_of_internal (show IsInternal f from ⟨g,funext e⟩) i).trans (e i)
open EC
private theorem unit60 {E:Env} (J:Job E) (y:Fin E.r→EC.Z)
   (h: ∀i,pr (y i)∈E.level J.d) (p:Keys.Board J):
   Square.TensorUnit E.ell (fun σ=>Keys.chip J (Keys.gauge J y σ) p):=
 ⟨Keys.tensorLift_chip_gauge J y h p,fun σ v=>Keys.chip_norm J _ p v⟩
section
variable {E:Env} {L:NSA.Obj.{0}} (y:Strings E) (d:Arr L (Igneous.Freeze.Sensor E))
private def sig60:Arr L (Arr (Igneous.field E).Gal (Igneous.field E).K):=by
 refine (im (ad (ad (ad (ad start (job E)) L) y) d) _).pick ?_
 rintro ⟨⟨⟨⟨_,j⟩,L⟩,y⟩,a⟩
 exact fun i σ=>Keys.chip j (Keys.gauge j y σ) (a i)
set_option maxHeartbeats 1500000 in
private lemma sig60_eq:
  ipack (fun i:L=>ipack (fun σ:(Igneous.field E).Gal=>
  Igneous.Freeze.chip (Igneous.Freeze.gauge y σ) (d i)))= sig60 y d:=by
 apply packeq60
 intro i
 apply packeq60
 intro σ
 exact (Pin21.ask (ad (ad (ad (ad (ad (ad start (job E)) L) y) d) i) σ) _).use fun _=>rfl
set_option maxHeartbeats 1500000 in
private lemma sig60_unit (h:Stringed y) (i:L):
  (Igneous.field E).TensorUnit (std E.ell) (sig60 y d i):=by
 unfold Stringed at h
 revert h
 refine (Pin21.ask (ad (ad (ad (ad (ad start (job E)) L) y) d) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,J⟩,L⟩,y⟩,d⟩,i⟩ h
 exact unit60 J y h (d i)
end
set_option synthInstance.maxSize 2048 in
theorem shelters_ell {z:Archive} (T:Torch z):Shelters T (std z.E.ell):=by
 intro d i
 unfold Igneous.Freeze.Torch.wave
 rw [sig60_eq]
 exact sig60_unit T.y d T.y_good i
end OAI.NumberTheory.RankCircuits.Prism
end
end
end
