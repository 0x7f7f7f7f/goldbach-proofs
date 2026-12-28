import Conjectures.Goldbach.Bsd386Dispersion.Volume097
import Conjectures.Goldbach.Bsd386Dispersion.Volume099
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Model
open NumberField P2 MeasureTheory Filter Twist
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
variable {a:BoxShape p K} {P:Page} {s:Shell p}
variable {A:BandAlg (CPlus p)} {I:Type} [Finite I] {q:Plane}
variable {c:Twist (Ink p) K} {k:ℕ} {f:Plane → ℝ} {b:ℝ}
def washOne (c:Twist (Ink p) K) (k:ℕ) (f:Plane → ℝ):
  Etch p (Letter K ((p:ℕ)^k)) where
 ι:=Idx K
 row:=washRow c k
 threshold _:=f
lemma washOne_pass (h:Ink.Nib 0 a.σ a.m (f q) k c)
  (l:Listener (𝓞 K) A):
  (washOne c k f).Pass a.page q (l.comp (stamp K _)) ↔
   A.GTint a.page q 0 a.σ a.m (f q) (l.readK id):=by
 rw [Listener.readK_eq,h.germ_twist (RingOfIntegers.basis K)]
 refine forall_congr' fun i => ?_
 rw [Listener.comp_font]
 exact l.gDepth_congr (fun x => washRow_read c k i x)
lemma washOne_pull (h:Ink.Nib 0 a.σ a.m b k c)
  (hf : ∀ q∈a.shell.region,f q≤b):
  ((washOne c k f).gaze a.page a.shell).pull (stamp K _) =
   a.gaze id f:=by
 apply Gaze.ext
 intro A l
 apply eventually_congr
 filter_upwards [a.shell.ae_region] with q hq
 exact washOne_pass (h.mono (hf _ hq)) l
lemma washTests_pass (l:Listener (Letters K I ((p:ℕ)^k)) A):
  (washTests c k I f).Pass P q l ↔
   ∀ i,(washOne c k f).Pass P q (l.comp (fun x => x i)):=by
 simp only [Tests.Pass,Listener.comp_font]
 exact ⟨fun h i j => h (i,j),fun h i => h i.1 i.2⟩
lemma washTests_gaze:
  (washTests c k I f).gaze P s =
   ⨅ i,((washOne c k f).gaze P s).pull (fun x => x i):=by
 apply Gaze.ext
 simp [Tests.gaze,washTests_pass]
variable {B:FreqBox} {t:ℝ → ℝ}
omit [Finite I] in
private lemma wet_test {j:jumps p B} {i:I} {u:Idx K} {e:Axis}
  (l:Listener (Letters K I ((p:ℕ)^k)) A):
  let r:=washSlot c k I i u
  let j':ℤ:=j
  let d:=stretch p j'
  A.GDepth P q (r.twist (-j')).k (t (d*horizontal e q)/d)
   (l.font (r.twist (-j')).read) ↔
  A.GDepth P (d•q) r.k (t (horizontal e (d•q))) (l.font r.read):=by
 intro r j' d
 rw [show d=(p:ℝ)^j' from rfl,map_smul,smul_eq_mul,l.gDepth_dilate_iff,
  zpow_neg,div_eq_inv_mul]
 rfl
lemma wet_gaze (ha:s.a=B.a) (off : ∀ r∉Set.Ioo B.a B.b,t r=0):
  ((wet c k I B t).reindex (horizontal s.axis)).gaze P (.std p s.axis) =
   (washTests c k I (fun q => t (horizontal s.axis q))).gaze P s:=by
 apply Gaze.ext
 intro A l
 let E:=washTests c k I (fun q => t (horizontal s.axis q))
 change _ ↔ E.gaze P s _ l
 let S:=Shell.std p s.axis
 have ef (q:Plane) (hq:horizontal s.axis q∉Set.Ioo B.a B.b):
   ∀ i,E.threshold i q≤0:=fun _ => (off _ hq).le
 have ef' (q:Plane) (n:q∉s.region) : ∀ i,E.threshold i q≤0:=by
  apply ef
  intro h
  apply n
  rw [Shell.mem,abs_of_pos (B.a_pos.trans h.1),Shell.b,ha]
  exact ⟨h.1,h.2.trans (B.b_lt p)⟩
 rw [E.gaze_global_iff ef',S.ae_shell_iff, ← ae_all_iff]
 apply eventually_congr
 filter_upwards [S.ae_region] with q hq
 constructor
 · intro h j
   by_cases m:j∈jumps p B
   · rintro ⟨i,u⟩
     exact (wet_test (t:=t) (c:=c) (j:=⟨j,m⟩) (i:=i) (u:=u)
      (P:=P) (q:=q) (e:=s.axis) l).mp (h (⟨j,m⟩,i,u))
   apply Tests.pass_nonpos
   apply ef
   rw [map_smul,smul_eq_mul]
   intro ht
   have hr:=pos_of_mul_pos_right (B.a_pos.trans ht.1) (stretch_pos p j).le
   simp only [Shell.mem,S,Shell.std,abs_of_pos hr,Shell.b,mul_one] at hq
   exact m (jump_mem p B ⟨hq.1,hq.2.le⟩ ((mem_slice p B).mpr ⟨ht.1,ht.2.le⟩))
 · rintro h ⟨j,i,u⟩
   exact (wet_test (t:=t) (c:=c) (j:=j) (i:=i) (u:=u)
    (P:=P) (q:=q) (e:=s.axis) l).mpr (h j.val (i,u))
lemma wet_nice (ht:Continuous t) (e:Axis):
  ((wet c k I B t).reindex (horizontal e)).Nice (.std p e) where
 lower i:=by
  apply ContinuousOn.lowerSemicontinuousOn
  change ContinuousOn (fun q => t (stretch p i.1*horizontal e q)/stretch p i.1) _
  apply Continuous.continuousOn
  fun_prop
 int i:=by
  let g (r):=t (stretch p i.1*r)/stretch p i.1
  have hg:Continuous g:=by unfold g; fun_prop
  let s:=Shell.std p e
  change Integrable (fun q => g (horizontal e q)) s.μ
  obtain ⟨C,hC⟩:=(isCompact_Icc (a := -s.b) (b:=s.b)).exists_bound_of_continuousOn
   hg.continuousOn
  refine (integrable_const C).mono' (by fun_prop) ?_
  filter_upwards [s.ae_region] with q hq
  exact hC _ (abs_le.mp hq.2.le)
end CurveBSD.BSD.H.Model
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device
open CAT Filter Filter
section
variable {G:Rig}
def Contains (W Z:G):Prop := ∃ T,Nonempty (W ≅ Z ⊗ T)
lemma Allows.floor (S:Allows G) (Z:ℕ → G) (hz : ∀ n,S.ok (Z n)) (m:ℕ):
  ∃ W, S.ok W ∧ ∀ n < m, Contains W (Z n) := by
 induction m with
 | zero => exact ⟨_,S.unit,by simp⟩
 | succ m ih =>
   obtain ⟨W,hW,h⟩:=ih
   refine ⟨_,S.ten hW (hz m),fun n hn => ?_⟩
   rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | hnm
   · exact ⟨W,⟨β_ _ _⟩⟩
   obtain ⟨T,⟨e⟩⟩:=h _ hnm
   exact ⟨_,⟨e ▷ᵢ Z m ≪≫ α_ _ _ _⟩⟩
lemma Contains.parks {Z W:G} (h:Contains W Z) (X:Raw G):Parks X Z W:=by
 obtain ⟨T,⟨e⟩⟩:=h
 refine ⟨(Z ◁ᵢ (e ≪≫ β_ Z T)) ≪≫ (α_ _ _ _).symm ≪≫ (e.symm ▷ᵢ Z),fun A x =>
  ⟨(Device.act _ (A ◁ᵢ e.symm) (pad T x)), ?_⟩⟩
 apply X.act_injective ((A ◁ᵢ e) ▷ᵢ Z)
 refine gem_test (.tensor (.tensor .atom (.tensor .atom .atom)) .atom) ?_
 rintro ⟨⟨a,⟨i,j⟩⟩,k⟩
 simp [slots,pad]
 ac_rfl
def Allows.bare (G:Rig):Allows G where
 ok Z:=cnt Z=1
 unit:=cnt_unit G
 ten hz hw:=by rw [cnt_tensor,hz,hw,one_mul]
end
variable {G:ℕ → Rig}
def Allows.pi (S : ∀ i,Allows (G i)):Allows (piRig G) where
 ok Z := ∀ i,(S i).ok (Z i)
 unit i:=(S i).unit
 ten hz hw i:=(S i).ten (hz i) (hw i)
variable {S : ∀ i,Allows (G i)}
lemma pi_bare (Z:piRig G) (h:cnt Z=1):
  (Allows.pi (fun i => .bare (G i))).ok Z:=
 fun i => (piRig_cnt Z i).trans h
lemma ample_pi (h : ∀ i Z,(S i).ok Z → cnt Z=1)
  (X:Raw (piRig G))
  (park : ∀ Z W:piRig G,(∀ᶠ i in atTop,Contains (W i) (Z i)) → Parks X Z W):
  Ample (Allows.pi S) X:=by
 intro Z hz
 choose W hw hw' using fun i =>
  (S i).floor (fun n => Z n i) (fun n => hz n i) i
 exact ⟨piObj W 1 (fun i => h i _ (hw i)),hw,
  fun n => park _ _ ((eventually_gt_atTop n).mono fun i hi => hw' i n hi)⟩
variable {Z W:piRig G}
lemma joint_park (h : ∀ᶠ i in atTop,Contains (W i) (Z i))
  (X : ∀ i,Raw (G i)):
  ∃ e:Z ⊗ W ≅ W ⊗ Z, ∀ (A:piRig G) (x : ∀ i,(X i).pt (A i ⊗ Z i)),
   ∃ y : ∀ i,(X i).pt (A i ⊗ W i), ∀ᶠ i in atTop,
    (Device.act _ ((piEval G i).mapIso (slots A e)) (((Device.ten _ (x i) ((0:(X i).pt (W i))))))) =
     (Device.ten _ (y i) ((0:(X i).pt (Z i)))):=by
 have ex (i) : ∃ e:Z i ⊗ W i ≅ W i ⊗ Z i,
   ∀ (B) (x:(X i).pt (B ⊗ Z i)), ∃ y:(X i).pt (B ⊗ W i),
    Contains (W i) (Z i) → (Device.act _ (slots B e) (((Device.ten _ x 0))))=(Device.ten _ y 0):=by
  by_cases hi:Contains (W i) (Z i)
  · obtain ⟨e,k⟩:=hi.parks (X i)
    refine ⟨e,fun B x => ?_⟩
    obtain ⟨y,hy⟩:=k B x
    exact ⟨y,fun _ => hy⟩
  · exact ⟨β_ _ _,fun _ _ => ⟨0,fun hc => (hi hc).elim⟩⟩
 choose e he using ex
 refine ⟨piIso e,fun A x => ?_⟩
 choose y hy using fun i => he i (A i) (x i)
 exact ⟨y,h.mono fun i => hy i⟩
open Raw
def peels {H:Rig} {V:Raw H} (p:V.Region):Prop:=
 ∀ A B (x:V.pt A),(Device.ten _ x 0)∈p.set (A ⊗ B) → x∈p.set A
lemma peels_tight {H:Rig} (V:Raw H):peels V.tightRegion:=by
 intro A B x h
 change Near 0 ((Device.ten _ x (0:V.pt B))) at h
 change Near 0 x
 rw [near_iff_tendsto_crop,tendsto_iff_dist_tendsto_zero] at h ⊢
 refine h.congr (fun t => ?_)
 rw [← V.ten_zero_zero A B,crop,crop, ← V.shift_ten, ← V.shift_ten]
 simp only [← V.inf_ten, ← V.sup_ten,dist_ten_right]
variable {l:Ultrafilter ℕ} {X : ∀ i,Raw (G i)} {p:(piAmbient l X).Region}
lemma peel_joint {u:p.raw.pt (Z ⊗ W)} {y : ∀ i,(X i).pt (Z i)}
  (hp:peels p)
  (k:Sits u (fun i => (Device.ten _ (y i) 0))):
  ∃ v:p.raw.pt Z,u=(Device.ten _ v 0):=by
 have hb:UL.Bd l 0 y:=UL.bd_of_le k.bd.tendsto (.of_forall fun i => by
  change dist (y i) 0≤dist ((Device.ten _ (y i) ((0:(X i).pt (W i))))) 0
  rw [← (X i).ten_zero_zero (Z i) (W i),dist_ten_right])
 have hv:=sits_mk (p:=(piAmbient l X).univRegion) hb trivial
 have e:=k.seat.unique (hv.ten (sits_zero (A:=W))).seat
 change u.1=(Device.ten _ (piMk l X (A:=Z) y) ((0:(piAmbient l X).pt W))) at e
 exact ⟨⟨_,hp Z W _ (e ▸ u.2)⟩,Subtype.ext e⟩
lemma ample_ul
  (hl:(l:Filter ℕ)≤atTop)
  (h : ∀ i Z,(S i).ok Z → cnt Z=1)
  (hp:peels p):Ample (Allows.pi S) p.raw:=by
 apply ample_pi h
 intro Z W h
 obtain ⟨e,k⟩:=joint_park h X
 refine ⟨e,fun A x => ?_⟩
 obtain ⟨y,hy⟩:=k A (piRow x)
 exact peel_joint (y:=y) hp
  ((((sits x).ten sits_zero).act (slots A e)).congr (hl hy))
lemma room_ul
  (hl:(l:Filter ℕ)≤atTop)
  (h : ∀ i Z,(S i).ok Z → cnt Z=1)
  {P:Places} (U : ∀ i,HeightSystem P (G i)):
  Room (Allows.pi S) (HeightSystem.ul l U) where
 gen:=ample_ul hl h (peels_tight _)
 loc _:=ample_ul hl h (fun _ _ _ _ => trivial)
end Stab
end CurveBSD.BSD.H2
end
namespace CurveBSD.BSD.P2
open Common
lemma Pencil.line_isGeom:Pencil.line.IsGeom:=by
 exact Pencil.line_isGeom_impl
end CurveBSD.BSD.P2
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject
namespace BSD.P2.Clone
open SharedCat Gauss
universe u
variable {C D D':TensorCat.{u}}
section Embed
variable (e:TensorEmb D D')
private abbrev move (a:Card C D):Card C D' where
 x:=a.x
 y:=e.F.obj a.y
 tag U V := ∃ T,a.tag U T∧V=T.fmap e.F
open Functor.Monoidal
private lemma moveValid (W:World C D):
  Valid (fun a' => ∃ a,W.keeps a∧a'=move e a) where
 reads:=by
  have l:e.F.LenPres:=e.len_obj
  have:=e.F.additive_of_preserves_binary_products
  rintro _ ⟨a,h,rfl⟩
  obtain ⟨R,r,top,t⟩:=W.reads h
  refine ⟨fun U V => ∃ T,R U T∧V=T.fmap e.F, ?_,⟨_,top,(fmap_top ..).symm⟩, ?_⟩
  · constructor
    · exact ⟨_,r.bot,(fmap_bot ..).symm⟩
    · rintro _ _ _ _ ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
      exact ⟨_,r.inf u v,(fmap_inf ..).symm⟩
    · rintro _ _ _ _ ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
      exact ⟨_,r.sup u v,(fmap_sup ..).symm⟩
    · rintro _ _ ⟨_,u,rfl⟩
      exact (r.size_eq u).trans (l.size_fmap _).symm
  · rintro _ _ ⟨_,u,rfl⟩
    exact ⟨_,t u,rfl⟩
 tensor:=by
  rintro _ _ ⟨a,h,rfl⟩ ⟨b,k,rfl⟩
  refine ⟨_,⟨_,W.tensor h k,rfl⟩,Iso.refl _,μIso e.F _ _, ?_⟩
  rintro _ _ (⟨_,_,⟨_,t,rfl⟩,rfl,rfl⟩|⟨_,_,⟨_,t,rfl⟩,rfl,rfl⟩) <;>
   rw [Iso.refl_hom,push_id]
  · refine ⟨_,Card.tag_left b t, ?_⟩
    rw [fmap_tensor,fmap_top]
    rfl
  · refine ⟨_,Card.tag_right a t, ?_⟩
    rw [fmap_tensor,fmap_top]
    rfl
end Embed
namespace Desk
private def weights:Multiplicative (ℕ×Additive NNRealˣ) →* NNRealˣ where
 toFun i:=Additive.toMul i.toAdd.2
 map_one':=rfl
 map_mul' _ _:=rfl
lemma promote (d:Desk C):
  ∃ d':Desk C,(∀ x L,d.Covers x L → d'.Covers x L) ∧
   ∀ z:C, ∃ w:d'.D,len z=len w:=by
 let D':=TensorCat.of (Pieces weights d.D)
 let e:TensorEmb d.D D':={
  F:=Pieces.embed weights d.D
  len_obj:=Pieces.embed_lenPres weights d.D
 }
 have g:Gaussian D':=d.gaussian.pieces weights
 refine ⟨⟨D',g,(moveValid e d.world).world⟩, ?_, ?_⟩
 · rintro x L ⟨y,T,k,t⟩
   refine ⟨_,_,(moveValid e d.world).keeps ⟨_,k,rfl⟩,fun U u => ?_⟩
   obtain ⟨_,v⟩:=t _ u
   exact ⟨_,_,v,rfl⟩
 · intro z
   change ∃ w:D',len z=len w
   rcases (len_nonneg z).eq_or_lt with h|h
   · exact ⟨_,h.symm.trans len_zero.symm⟩
   · exact ⟨_,(Pieces.len_twist weights d.D (1,Pieces.gradeOf h)).symm⟩
end Desk
end BSD.P2.Clone
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter
namespace BSD.P2.Clone
open SharedCat Gauss
universe v
variable {ι:Type v}
abbrev ultra (C:ι → TensorCat.{v}) (u:Ultrafilter ι):=
 Ultra.std (fun i => (C i).carrier) u
abbrev ulCat (C:ι → TensorCat.{v}) (u:Ultrafilter ι) [CountablyIncomplete u]:=
 TensorCat.of (ultra C u).UL
variable {C D:ι → TensorCat.{v}} {u:Ultrafilter ι} [CountablyIncomplete u]
def ulRel (x:ulCat C u) (y:ulCat D u)
  (R : ∀ i,Subobject (x.rep i) → Subobject (y.rep i) → Prop)
  (S:Subobject x) (T:Subobject y):Prop:=
 ∃ U V,(∀ᶠ i in u,R i (U i) (V i))∧S=(ultra C u).cut x U∧T=(ultra D u).cut y V
namespace World
variable (W : ∀ i,World (C i) (D i))
def ulSeed (a:Card (ulCat C u) (ulCat D u)):Prop:=
 ∃ R,(∀ᶠ i in u,(W i).keeps ⟨a.x.rep i,a.y.rep i,R i⟩) ∧
  ∀ ⦃S T⦄,a.tag S T → ulRel _ _ R S T
lemma ulValid:Valid (ulSeed (u:=u) W) where
 reads a ha:=by
  obtain ⟨P,k,t⟩:=ha
  choose! R r using fun i (h:(W i).keeps ⟨_,_,P i⟩) => (W i).reads h
  have good:=k.mono r
  refine ⟨ulRel _ _ R, ?_,⟨_,_,good.mono (fun _ h => h.2.1),
   (Ultra.cut_top ..).symm,(Ultra.cut_top ..).symm⟩, ?_⟩
  · constructor
    · exact ⟨_,_,good.mono (fun _ h => h.1.bot),(Ultra.cut_bot ..).symm,(Ultra.cut_bot ..).symm⟩
    · rintro _ _ _ _ ⟨_,_,r,rfl,rfl⟩ ⟨_,_,s,rfl,rfl⟩
      rw [← Ultra.cut_inf, ← Ultra.cut_inf]
      exact ⟨_,_,(good.and (r.and s)).mono (fun _ h => h.1.1.inf h.2.1 h.2.2),rfl,rfl⟩
    · rintro _ _ _ _ ⟨_,_,r,rfl,rfl⟩ ⟨_,_,s,rfl,rfl⟩
      rw [← Ultra.cut_sup, ← Ultra.cut_sup]
      exact ⟨_,_,(good.and (r.and s)).mono (fun _ h => h.1.1.sup h.2.1 h.2.2),rfl,rfl⟩
    · rintro _ _ ⟨_,_,r,rfl,rfl⟩
      exact tendsto_nhds_unique_of_eventuallyEq (Ultra.std_tendsto_size ..)
       (Ultra.std_tendsto_size ..) ((good.and r).mono fun _ h => h.1.1.size_eq h.2)
  · intro _ _ p
    obtain ⟨_,_,r,rfl,rfl⟩:=t p
    exact ⟨_,_,(good.and r).mono (fun _ h => h.1.2.2 h.2),rfl,rfl⟩
 tensor a b ha hb:=by
  refine ⟨a.tensor b, ?_, .intro (Iso.refl _) ⟨Iso.refl _,fun _ _ h => by simpa⟩⟩
  obtain ⟨P,k,t⟩:=ha
  obtain ⟨Q,l,s⟩:=hb
  refine ⟨_,(k.and l).mono (fun i h => (W i).tensor h.1 h.2),?_⟩
  rintro _ _ (⟨_,_,p,rfl,rfl⟩|⟨_,_,q,rfl,rfl⟩)
  · obtain ⟨_,_,r,rfl,rfl⟩:=t p
    rw [← Ultra.cut_top, ← Ultra.cut_top (X:=b.y), ← Ultra.cut_tensor, ← Ultra.cut_tensor]
    exact ⟨_,_,r.mono (fun _ h => .inl ⟨_,_,h,rfl,rfl⟩),rfl,rfl⟩
  · obtain ⟨_,_,r,rfl,rfl⟩:=s q
    rw [← Ultra.cut_top, ← Ultra.cut_top (X:=a.y), ← Ultra.cut_tensor, ← Ultra.cut_tensor]
    exact ⟨_,_,r.mono (fun _ h => .inr ⟨_,_,h,rfl,rfl⟩),rfl,rfl⟩
end World
namespace Desk
variable (d : ∀ i,Desk (C i)) (u:Ultrafilter ι) [CountablyIncomplete u]
abbrev ul:Desk (ulCat C u) where
 D:=ulCat (fun i => (d i).D) u
 gaussian:=Gaussian.ul_std u (fun i => (d i).gaussian)
 world:=(World.ulValid (fun i => (d i).world)).world
lemma ul_keeps (x:ulCat C u) (y:(ul d u).D) {R}
  (h : ∀ᶠ i in u,(d i).world.keeps ⟨x.rep i,y.rep i,R i⟩):
  (ul d u).world.keeps ⟨x,y,ulRel x y R⟩:=
 (World.ulValid _).keeps ⟨_,h,fun _ _ t => t⟩
lemma ul_covers (x:ulCat C u) {L : ∀ i,Subobject (x.rep i) → Prop}
  (h : ∀ᶠ i in u,(d i).Covers (x.rep i) (L i)):
  (ul d u).Covers x (fun S => ∃ U,(∀ᶠ i in u,L i (U i))∧S=(ultra C u).cut x U):=by
 have : ∀ i,Nonempty (d i).D:=fun _ => ⟨𝟙_ _⟩
 choose! y R k t using fun i (hi:(d i).Covers (x.rep i) (L i)) => hi
 have e:(fun i => len (x.rep i)) =ᶠ[u] (fun i => len (y i)):=by
  filter_upwards [h] with i hi
  obtain ⟨_,link,top,_⟩:=(d i).world.reads (k i hi)
  simpa only [size_top] using link.size_eq top
 let Y:(ul d u).D:=⟨y,Ultra.std_bounded_of_tendsto ((Ultra.std_tendsto_len x).congr' e)⟩
 refine ⟨_,_,ul_keeps d u x Y (R:=R) (h.mono k),?_⟩
 rintro _ ⟨U,g,rfl⟩
 choose! V v using fun i hi => t i hi (U i)
 exact ⟨_,U,V,(h.and g).mono (fun i p => v i p.1 p.2),rfl,rfl⟩
end Desk
end BSD.P2.Clone
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.P2.Clone
open SharedCat Gauss H
variable {A:Arith.{0}}
open Subobject Functor.Monoidal in
private lemma tensor (d:Desk (TensorCat.of A.G))
  (len : ∀ z:(TensorCat.of A.G), ∃ w:d.D,len z=len w)
  (x w:A.C) (L:Cut x → Prop) (h:d.Covers (A.η.obj x) L):
  d.Covers (A.η.obj (x ⊗ w)) (fun S => ∃ U,L U∧S=(BSD.P2.H.tensorCut U (⊤:Cut w))):=by
 apply ((h.tensor (len (A.η.obj w))).transport (μIso A.η x w).symm).sub
 rintro _ ⟨U,u,rfl⟩
 refine ⟨U,u,?_⟩
 rw [tensorCut,image_comp, ← push_comp,Iso.symm_hom,Iso.hom_inv_id,push_id]
 rfl
lemma Desk.Covers.cylinders {d:Desk (TensorCat.of A.G)}
  {x:A.C} {L:Cut x → Prop} (h:d.Covers (A.η.obj x) L) (w:A.C):
  ∃ d':Desk (TensorCat.of A.G),
   d'.Covers (A.η.obj (x ⊗ w)) (fun S => ∃ U,L U∧S=(BSD.P2.H.tensorCut U (⊤:Cut w))):=by
 obtain ⟨d',old,len⟩:=d.promote
 exact ⟨d',BSD.P2.Clone.tensor d' len x w L (old _ _ h)⟩
lemma Desk.packs (d:Desk (TensorCat.of A.G)):
  ∃ d':Desk (TensorCat.of A.G),
   ∀ {ι:Type} [Fintype ι] (x w:ι → A.C) (L : ∀ i,Cut (x i) → Prop),
   (∀ i,d.Covers (A.η.obj (x i)) (L i)) →
   d'.Covers (A.η.obj (⨁ fun i => x i ⊗ w i)) (fun S => ∃ U,(∀ i,L i (U i))∧S=pack w U):=by
 obtain ⟨d',old,len⟩:=d.promote
 refine ⟨d', ?_⟩
 intro ι _ x w L h
 let b (i:ι):=x i ⊗ w i
 have f:IsSum (C:=TensorCat.of A.G) (fun i => A.η.map (biproduct.ι b i)):=
  ⟨blocks_top b,mass_biproduct b⟩
 apply (d'.covers_sum f (fun i => tensor d' len (x i) (w i) (L i) (old _ _ (h i)))).sub
 rintro _ ⟨U,u,rfl⟩
 exact ⟨_,fun i => ⟨U i,u i,rfl⟩,rfl⟩
end BSD.P2.Clone
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Filter Topology
namespace BSD.H.Restrict
open P2 P2.H SharedCat
abbrev shares (F:Level) (v:FPlace F):ℝ:=F.mass (.finite v)
namespace Body
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
def miss {V:Type} {wt:V → ℝ} (B:Body Y wt) (S:Finset V)
  (t:ℝ) (k a b:Y):ℝ:=
 ∑ v∈S,wt v*H2.gap (B.red v t a⊓B.red v t b) (B.red v t k)
variable {F:Level} (B:Body Y (shares F))
open OrderDual
structure Checked (L:LocTests Yᵒᵈ):Prop where
 cost {x c}:L.costLe (toDual x) c → B.cost x ≤ ↑c
 span {s} (hs:Sector.Here s F) {k a b}
  (h:L.span s (toDual k) (toDual a) (toDual b)):
  ∀ v∈s.district F, ∀ t,0≤t →
   B.red v t a⊓B.red v t b≤B.red v t k
 le {s} (hs:Sector.Here s F) {d} (hd:0<d) {a b}
  (h:L.le s d (toDual a) (toDual b)):
  ∀ v∈s.district F,B.red v d b≤B.red v d a
structure Glass (Δ:ℝ) where
 A:Arith.{0}
 depth:Pole → Depth A
 qualities:Qualities A
 field:Mat.Data depth F
 T:A.C
 [neutral:Neutral T]
 cast:Y → Cut T → Prop
 clone : ∃ d:Clone.Desk (Gauss.TensorCat.of A.G),
  d.Covers (A.η.obj T) (fun U => ∃ y,cast y U)
 rank:RoomLink (fun y => cast (ofDual y))
 empty:cast ⊥ ⊤
 rational {y K}:cast y K → Rational K
 sells {y c} (h:B.cost y≤((c*Δ:ℝ):WithTop ℝ)):
  ∃ K,cast y K ∧ -cutDeg K≤c
 gap {k a b K U V} (hk:cast k K) (ha:cast a U) (hb:cast b V)
  {s} (hs:Sector.Here s F) {t:ℝ} (ht:0≤t):
  (depth (t•s.pole)).miss K U V=B.miss (s.district F) (t*Δ) k a b/Δ
noncomputable instance projection2151L83p1:BsdAux.TypeOf (@Glass.neutral) := @Glass.neutral
def Acceptable:Prop := ∀ Δ,0<Δ → Nonempty (B.Glass Δ)
end Body
namespace Microscope
variable {u:Ultrafilter ℕ} {p:Plate u}
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] (M:Microscope Y p)
abbrev Cuts := ∀ i,M.Piece i
variable [∀ n,MetricSpace (Y n)] [∀ n,LengthLattice (Y n)]
 {F:ℕ → Level}
 (B : ∀ n,Body (Y n) (shares (F n)))
abbrev priced (x:M.Cuts) (c:ℝ):Prop:=
 M.CostLE (fun n => (B n).cost) x c
def miss (s:Sector) (t:ℝ) (k a b:M.Cuts) (i):=
 (M.row i).w*((B (p.n i)).miss (s.district (F (p.n i))) (t*(M.row i).Δ)
  (k i) (a i) (b i)/(M.row i).Δ)
namespace Film
variable {M} (R:M.Film)
open OrderDual
structure Monitor where
 A:Arith.{0}
 [shifts:Shifts A]
 provider:Provider A
 T:A.C
 neutral:Neutral T
 cast:R.T → Cut T → Prop
 clone : ∃ d:Clone.Desk (Gauss.TensorCat.of A.G),
  d.Covers (A.η.obj T) (fun U => ∃ y,cast y U)
 pick:R.T → Cut T
 rank:RoomLink (fun y => cast (ofDual y))
 empty:cast ⊥ ⊤
 sells {x c} (h:M.priced B x c):
  cast (R.q x) (pick (R.q x)) ∧
  (cutTests T).costLe (pick (R.q x)) c
 gap {k a b ck ca cb}
  (hk:M.priced B k ck) (ha:M.priced B a ca) (hb:M.priced B b cb)
  (s) {t} (ht:0≤t):
  Tendsto (M.miss B s t k a b) ↑p.v
   (𝓝 ((A.sector s t).miss (pick (R.q k)) (pick (R.q a)) (pick (R.q b))))
noncomputable instance projection2151L134p1:BsdAux.TypeOf (@Monitor.shifts) := @Monitor.shifts
end Film
end Microscope
end BSD.H.Restrict
end CurveBSD
end
end
section
open CategoryTheory
open CurveBSD CategoryTheory Filter
namespace CurveBSD
open CurveBSD
noncomputable section
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.H.Restrict.Lens
open P2 P2.H SharedCat
variable {Y:Type} [CompleteLattice Y] (l:Lens Y)
variable [MetricSpace Y] [LengthLattice Y]
 {F:Level} (B:Body Y (shares F))
structure Console where
 A:Arith.{0}
 depth:Pole → Depth A
 qualities:Qualities A
 field:Mat.Data depth F
 Q:A.C
 bundle:Bundle Q
 mass_eq:P2.H.mass Q=l.rank
 cast:l.Piece → Cut Q → Prop
 clone : ∃ d:Clone.Desk (Gauss.TensorCat.of A.G),
  d.Covers (A.η.obj Q) (fun V => ∃ x,cast x V)
 empty:cast ⊥ ⊤
 full:cast ⊤ ⊥
 sup {x y U V}:cast x U → cast y V → cast (x⊔y) (U⊓V)
 inf {x y U V}:cast x U → cast y V → cast (x⊓y) (U⊔V)
 codim {x U}:cast x U → P2.H.mass Q-size U=l.w*size x
 sells {x:l.Piece} {c:ℝ}
  (h:B.cost x≤((c*l.Δ:ℝ):WithTop ℝ)):
  ∃ U,cast x U∧Rational U ∧ -cutDeg U≤l.w*c
 gap {k a b K U V} (hk:cast k K) (ha:cast a U) (hb:cast b V)
  {s} (hs:Sector.Here s F) {t:ℝ} (ht:0≤t):
  (depth (t•s.pole)).miss K U V=l.w*(
   B.miss (s.district F) (t*l.Δ) k a b/l.Δ)
 h1:H1 Q 0=0
section Cylinder
variable {l B}
 (g:B.Glass l.Δ)
 (W:g.A.C)
def Shows (x:Y) (U:Cut (g.T ⊗ W)):Prop:=
 ∃ f:Cut g.T,g.cast x f∧(BSD.P2.H.tensorCut f ⊤)=U
namespace Shows
private lemma empty:Shows g W ⊥ ⊤:=
 ⟨_,g.empty,by simp⟩
variable {g W}
variable {x y:Y} {U V:Cut (g.T ⊗ W)}
private lemma sup (h:Shows g W x U) (h':Shows g W y V):
  Shows g W (x⊔y) (U⊓V):=by
 obtain ⟨f,hf,rfl⟩:=h
 obtain ⟨f',hf',rfl⟩:=h'
 refine ⟨f⊓f', ?_,inf_tensorCut ..⟩
 exact g.rank.inf (a:=OrderDual.toDual x) (c:=OrderDual.toDual y)
  hf hf'
private lemma inf (h:Shows g W x U) (h':Shows g W y V):
  Shows g W (x⊓y) (U⊔V):=by
 obtain ⟨f,hf,rfl⟩:=h
 obtain ⟨f',hf',rfl⟩:=h'
 refine ⟨f⊔f', ?_,sup_tensorCut ..⟩
 exact g.rank.sup (a:=OrderDual.toDual x) (c:=OrderDual.toDual y)
  hf hf'
private lemma anti (h:Shows g W x U) (h':Shows g W y V) (hle:x≤y):
  V≤U:=by
 obtain ⟨f,hf,rfl⟩:=h
 obtain ⟨f',hf',rfl⟩:=h'
 exact tensorCut_mono ((g.rank.le_iff (a:=OrderDual.toDual y) (c:=OrderDual.toDual x)
   hf' hf).mp hle) le_rfl
private lemma rational (h:Shows g W x U):Rational U:=by
 obtain ⟨_,hf,rfl⟩:=h
 exact (g.rational hf).tensor (rational_top _)
variable (hw:P2.H.mass W=l.w)
include hw
private lemma codim (h:Shows g W x U):
  P2.H.mass (g.T ⊗ W)-size U=l.w*size x:=by
 obtain ⟨f,hf,rfl⟩:=h
 have h₁:=g.rank.size_eq (a:=OrderDual.toDual x) hf
 have h₂:=g.rank.size_eq (a:=OrderDual.toDual ⊥) g.empty
 rw [size_toDual,size_bot,sub_zero,size_top] at h₂
 change _=P2.H.mass g.T at h₂
 rw [size_tensorCut,size_top,mass_tensor]
 change _-_*P2.H.mass W=_
 rw [hw, ← sub_mul,mul_comm, ← h₁,size_toDual,h₂,sub_sub_cancel]
variable [Neutral W]
private lemma sells (c:ℝ) (h:B.cost x≤((c*l.Δ:ℝ):WithTop ℝ)):
  ∃ U,Shows g W x U ∧ -cutDeg U≤l.w*c:=by
 obtain ⟨f,hf,hcost⟩:=g.sells h
 refine ⟨_,⟨_,hf,rfl⟩,?_⟩
 rw [(g.rational hf).cutDeg_tensor_top,deg_eq_zero,mul_zero,zero_add,
  hw,mul_comm,← mul_neg]
 exact mul_le_mul_of_nonneg_left hcost l.w_pos.le
private lemma gap {k K}
  (hk:Shows g W k K) (hu:Shows g W x U) (hv:Shows g W y V)
  {s} (hs:Sector.Here s F) {t:ℝ} (ht:0≤t):
  (g.depth (t•s.pole)).miss K U V=l.w*(
   B.miss (s.district F) (t*l.Δ) k x y/l.Δ):=by
 obtain ⟨_,hk,rfl⟩:=hk
 obtain ⟨_,hu,rfl⟩:=hu
 obtain ⟨_,hv,rfl⟩:=hv
 rw [Depth.miss_tensor_top _ _ (g.rational hk) (g.rational hu) (g.rational hv),
  hw,mul_comm,g.gap hk hu hv hs ht]
end Shows
private lemma clone:
  ∃ d:Clone.Desk (Gauss.TensorCat.of g.A.G),
   d.Covers (g.A.η.obj (g.T ⊗ W)) (fun V => ∃ x,Shows g W x V):=by
 obtain ⟨d,h⟩:=g.clone
 obtain ⟨_,k⟩:=h.cylinders W
 refine ⟨_,k.sub ?_⟩
 rintro _ ⟨x,f,hf,rfl⟩
 exact ⟨f,⟨x,hf⟩,rfl⟩
end Cylinder
section Quotient
variable {A:Arith.{0}} {X Y':A.C}
private lemma lower (π:X ⟶ Y') [Epi π] (U:Cut Y') (h:Rational (pullCut π U)):
  Rational U:=by
 simpa [pushCut_pullCut,pushCut_top_of_epi] using h.push π
private lemma colower (π:X ⟶ Y') [Epi π] (U:Cut Y'):
  P2.H.mass Y'-size U=P2.H.mass X-size (pullCut π U):=by
 have h:=size_pullCut π ⊤
 rw [pullCut_top,pushCut_top_of_epi,top_inf_eq,size_top,size_top] at h
 change P2.H.mass X=P2.H.mass Y'+_ at h
 rw [size_pullCut,pushCut_top_of_epi,top_inf_eq,h,add_sub_add_right_eq_sub]
private lemma peel [Neutral X] {U:Cut X} (h:Rational U):
  ∃ (Q:A.C) (π:X ⟶ Q),Bundle Q∧Epi π∧pullCut π ⊥=U ∧
   H0 Q 0 = -cutDeg U∧H1 Q 0=0:=by
 have h1:H1 (sat U).quot 0=0:=le_antisymm
  ((H1_quot_le _ _).trans (H1_neutral _ le_rfl).le) (H1_nonneg ..)
 refine ⟨_,(sat U).proj,inferInstance,inferInstance, ?_, ?_,h1⟩
 · rw [pullCut_proj_bot,h.liftCut_sat]
 · have h0:=H0_sub_H1 (sat U).quot 0
   simpa only [h1,sub_zero,chi,mul_zero,zero_mul,add_zero,deg_quot,deg_eq_zero,
    zero_sub] using! h0
end Quotient
lemma exists_console (h:B.Acceptable) (c:ℝ)
  (hc:B.cost l.C≤((c*l.Δ:ℝ):WithTop ℝ)):
  ∃ C:l.Console B,H0 C.Q 0≤l.w*c:=by
 obtain ⟨g⟩:=h _ l.Δ_pos
 obtain ⟨W,hn,hw⟩:=g.qualities.neutral l.w_pos.le
 obtain ⟨U,hU,hcost⟩:=Shows.sells hw c hc
 obtain ⟨Q,π,b,e,ker,h0,h1⟩:=peel hU.rational
 let cast (x:l.Piece) (V:Cut Q):=Shows g W x (pullCut π V)
 have rat (x V) (h:cast x V):=lower π V (Shows.rational h)
 refine ⟨{
  A:=_
  depth:=g.depth
  qualities:=g.qualities
  field:=g.field
  Q:=Q
  bundle:=b
  mass_eq := ?_
  cast:=cast
  clone:=by
   obtain ⟨_,h⟩:=clone g W
   rw [pullCut,Subobject.pull_bot] at ker
   refine ⟨_,(h.epi (g.A.η.map π) (ker.symm ▸ ⟨_,hU⟩)).sub ?_⟩
   rintro V ⟨x,hx⟩
   refine ⟨pullCut π V,⟨_,hx⟩, ?_⟩
   change _=pushCut _ _
   rw [pushCut_pullCut,pushCut_top_of_epi,top_inf_eq]
  empty := ?_
  full := ?_
  sup := ?_
  inf := ?_
  codim := ?_
  sells := ?_
  gap := ?_
  h1:=h1
 },h0.trans_le hcost⟩
 · have h:=colower π ⊥
   rw [ker,size_bot,sub_zero] at h
   exact h.trans (Shows.codim hw hU)
 · unfold cast
   rw [pullCut_top]
   exact Shows.empty ..
 · unfold cast
   rw [ker]
   exact hU
 · intros x y V Z hx hy
   unfold cast
   rw [pullCut_inf]
   exact Shows.sup hx hy
 · intros x y V Z hx hy
   unfold cast
   rw [pullCut_sup]
   exact Shows.inf hx hy
 · intro x V hx
   exact (colower π V).trans (Shows.codim hw hx)
 · intro x d hx
   obtain ⟨V,hV,hc'⟩:=Shows.sells (x:=x.val) hw d hx
   have hle:=hV.anti hU x.2
   refine ⟨_, ?_,hV.rational.push π,(neg_le_neg (hV.rational.cutDeg_le_push π)).trans hc'⟩
   unfold cast
   rwa [pullCut_pushCut,ker,sup_eq_right.mpr hle]
 · intro k a r K V Z hk ha hr s hs t ht
   rw [← Depth.miss_pull _ π (rat _ _ hk) (rat _ _ ha) (rat _ _ hr)]
   exact Shows.gap hw hk ha hr hs ht
end BSD.H.Restrict.Lens
end
noncomputable section
open Filter Filter Topology
namespace BSD.H.Restrict.Microscope
open P2 P2.H SharedCat
open Bundles.ALimit
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)]
variable {u:Ultrafilter ℕ} {p:Plate u}
variable [∀ n,MetricSpace (Y n)] [∀ n,LengthLattice (Y n)]
 {F:ℕ → Level}
 (B : ∀ n,Body (Y n) (shares (F n)))
structure House (M:Microscope Y p) where
 C (n):(M.row n).Console (B (p.n n))
 rank : ∃ W,Tendsto (fun n => (M.row n).rank) ↑p.v (𝓝 W)
 h0:Tendsto (fun n => H0 (C n).Q 0) ↑p.v (𝓝 0)
 cofinal:Tendsto (fun i => F (p.n i)) ↑p.v atTop
variable {M:Microscope Y p}
private lemma open_house (hb : ∀ n,(B n).Acceptable)
  (hf:Tendsto F ↑u atTop)
  {W} (hr:Tendsto (fun n => (M.row n).rank) ↑p.v (𝓝 W))
  (hp:M.priced B ⊤ 0):
  Nonempty (M.House B):=by
 obtain ⟨c,hc,ht⟩:=hp
 choose C h0 using fun n => (M.row n).exists_console (B _) (hb _) (c n) (hc n)
 refine ⟨C,⟨_,hr⟩,tendsto_order.2 ⟨?_,?_⟩,hf.comp p.tendsto⟩
 · exact fun _ h => .of_forall (fun n => h.trans_le (H0_nonneg ..))
 · exact fun d h => (ht d h).mono fun n hn => (h0 n).trans_lt hn
variable {B}
namespace House
variable (H:M.House B)
abbrev A (n):=(H.C n).A
instance frame (n):FrameCompat (H.A n):=(H.C n).qualities.frame
lemma h1:Tendsto (fun n => H1 (H.C n).Q 0) ↑p.v (𝓝 0):=
 tendsto_const_nhds.congr (fun n => (H.C n).h1.symm)
abbrev seat:Fam H.A p.v where
 rep n:=(H.C n).Q
 bundle n:=(H.C n).bundle
 bound:=by
  obtain ⟨W,h⟩:=H.rank
  obtain ⟨b,hb⟩:=exists_gt W
  exact ⟨b,(h.eventually (ge_mem_nhds hb)).mono fun n hn => (H.C n).mass_eq.trans_le hn⟩
 h0 := .of_zero 0 H.h0
 h1 := .of_zero 0 H.h1
variable [CountablyIncomplete p.v] (r:Receipt H.A p.v)
abbrev target:=r.F.obj H.seat
variable (R:M.Film)
def Works (y:R.T) (K:Cut (H.target r)):Prop:=
 ∃ x,R.q x=y ∧ ∃ k,(∀ n,(H.C n).cast (x n) (k n)) ∧
  r.cut H.seat k=K
private lemma codim (x:M.Cuts) (k) (h : ∀ n,(H.C n).cast (x n) (k n)):
  P2.H.mass (H.target r)-size (r.cut H.seat k)=size (R.q x):=
 tendsto_nhds_unique ((r.tendsto_mass H.seat).sub (r.tendsto_size H.seat k))
  ((R.size_limit x).congr (fun n => ((H.C n).codim (h n)).symm))
private lemma works_room:RoomLink (fun y => H.Works r R (OrderDual.ofDual y)):=by
 have hmass:=H.codim r R ⊤ (fun _ => ⊥) (fun n => (H.C n).full)
 rw [TopHomClass.map_top,r.cut_bot,size_bot,sub_zero] at hmass
 refine ⟨?_, ?_, ?_, ?_⟩
 · exact ⟨⊤,TopHomClass.map_top _,_,fun n => (H.C n).full,r.cut_bot _⟩
 · rintro a U b V ⟨x,hx,k,hk,rfl⟩ ⟨y,hy,l,hl,rfl⟩
   exact ⟨x⊔y,by rw [SupHomClass.map_sup,hx,hy]; rfl,_,fun n => (H.C n).sup (hk n) (hl n),
    r.cut_inf ..⟩
 · rintro a U b V ⟨x,hx,k,hk,rfl⟩ ⟨y,hy,l,hl,rfl⟩
   exact ⟨x⊓y,by rw [InfHomClass.map_inf,hx,hy]; rfl,_,fun n => (H.C n).inf (hk n) (hl n),
    r.cut_sup ..⟩
 · rintro a U ⟨x,hx,k,hk,rfl⟩
   rw [size_dual, ← hmass, ← hx, ← H.codim r R x k hk,sub_sub_cancel]
open Classical in
private def pick (y:R.T):=if h : ∃ K,H.Works r R y K then h.choose else ⊥
private lemma pick_eq {y K} (h:H.Works r R y K):H.pick r R y=K:=by
 have e : ∃ K,H.Works r R y K:=⟨_,h⟩
 rw [pick,dite_eq_left e]
 exact ((H.works_room r R).eq_iff (a:=OrderDual.toDual y) (c:=OrderDual.toDual y)
  e.choose_spec h).mp rfl
private lemma priced {x c} (h:M.priced B x c):
  ∃ k,(∀ n,(H.C n).cast (x n) (k n))∧r.Paid H.seat k ∧
   H.pick r R (R.q x)=r.cut H.seat k ∧
   -cutDeg (r.cut H.seat k)≤c:=by
 obtain ⟨b,hb,ht⟩:=h
 choose k hk kr kc using fun n =>
  (H.C n).sells (x:=x n) (hb n)
 have pay (d) (hd:c<d):=
  r.le_cut H.seat k (tendsto_const_nhds (x := -d)) ((ht d hd).mono fun n hn =>
   ⟨kr n,neg_le.mp ((kc n).trans hn.le)⟩)
 exact ⟨k,hk,⟨.of_forall kr,(pay _ (lt_add_one _)).1⟩,
  H.pick_eq r R ⟨x,rfl,k,hk,rfl⟩,le_of_forall_gt_imp_ge_of_dense (fun d hd =>
   neg_le.mpr (pay d hd).2)⟩
omit [CountablyIncomplete p.v] in
lemma field (E:Level) : ∀ᶠ n in p.v,Mat.Data (H.C n).depth E:=
 (H.cofinal.eventually (eventually_ge_atTop E)).mono
  (fun n hn => (H.C n).field.restrict hn)
omit [CountablyIncomplete p.v] in
private lemma budget (s:Sector) {t:ℝ} (ht:0≤t):
  CostBound p.v (fun n => (H.C n).depth (t•s.pole)):=by
 refine .of_tendsto (tendsto_const_nhds (x:=(t•s.pole).width) |>.congr' ?_)
 refine (H.cofinal.eventually s.eventually_here).mono (fun n hn => ?_)
 refine ((H.C n).field.cost ((show Mat.Effective (F (p.n n)) s.pole from ?_).smul ht)).symm
 rw [hn.expand]
 exact Finset.sum_induction _ (Mat.Effective (F (p.n n))) (fun _ _ => Mat.Effective.add)
  .zero (fun _ _ => .place ..)
include H in
lemma monitor:Nonempty (R.Monitor B):=by
 obtain ⟨r⟩:=exists_receipt H.A p.v
 obtain ⟨sh,pro,dep⟩:=r.provider (fun n => (H.C n).qualities) _ H.field
 refine ⟨{
  A:=_
  shifts:=sh
  provider:=pro
  T:=H.target r
  neutral:=r.neutral_of_tendsto H.seat H.h0 H.h1
  cast:=H.Works r R
  clone:=by
   choose d h using fun i => (H.C i).clone
   refine ⟨_,(Clone.Desk.ul_covers d p.v H.seat.gen (.of_forall h)).sub ?_⟩
   rintro _ ⟨_,x,rfl,k,hk,rfl⟩
   exact ⟨_,.of_forall (fun i => ⟨_,hk i⟩),rfl⟩
  pick:=H.pick r R
  rank:=H.works_room r R
  empty:=⟨⊥,BotHomClass.map_bot _,_,fun n => (H.C n).empty,r.cut_top _⟩
  sells := ?_
  gap := ?_
 }⟩
 · intro x c hx
   obtain ⟨k,hk,kr,e,kc⟩:=H.priced r R hx
   rw [e]
   exact ⟨⟨_,rfl,k,hk,rfl⟩,kr.2,kc⟩
 · intro k a b ck ca cb hk ha hb s t ht
   obtain ⟨K,hK,pK,eK,-⟩:=H.priced r R hk
   obtain ⟨U,hU,pU,eU,-⟩:=H.priced r R ha
   obtain ⟨V,hV,pV,eV,-⟩:=H.priced r R hb
   rw [eK,eU,eV,sector_pole,posPart_eq_self.mpr ht]
   refine (Receipt.tendsto_miss pK pU pV (H.budget s ht) (dep _)).congr' ?_
   exact (H.cofinal.eventually s.eventually_here).mono
    (fun n hn => (H.C n).gap (hK n) (hU n) (hV n) hn ht)
end House
lemma Film.exists_monitor (R:M.Film)
  (hb : ∀ n,(B n).Acceptable)
  (hf:Tendsto F ↑u atTop)
  (hp:M.priced B ⊤ 0):
  Nonempty (R.Monitor B):=by
 have:CountablyIncomplete p.v:=⟨_,p.tendsto.mono_right R.cofinal⟩
 obtain ⟨H⟩:=open_house B hb hf R.mass hp
 exact H.monitor R
end BSD.H.Restrict.Microscope
end
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
namespace BSD.P2.H
open SharedCat CategoryTheory CategoryTheory
variable {A:Arith.{0}} {X:A.C}
namespace Depth
private lemma miss_to_gap (d:Depth A) (K U V:Cut X):
  d.miss K U V=d.gap (sat K) (sat U⊔sat V):=by
 rw [gap,Subobject.push_sup]; rfl
lemma miss_sum {ι:Type} {s:Finset ι} {D:ι → Depth A}
  (h:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j)))
  (K U V:Cut X):
  (∑ i∈s,D i).miss K U V = ∑ i∈s,(D i).miss K U V:=by
 simp only [miss_to_gap]
 exact gap_sum _ _ h
end Depth
variable {a:ℝ} (ha:0<a)
private lemma Rescale.miss (d:Depth A) (K U V:Cut X):
  (depth ha d).miss (cut ha K) (cut ha U) (cut ha V)=d.miss K U V/a:=by
 simp only [Depth.miss,Rescale.spec,dirDist,sub_div]
 rfl
private lemma Rescale.qualities (h:Qualities A):Qualities (A.rescale ha):=by
 have:=h.frame
 refine {
  frame:=inferInstance
  deck:=h.deck.map (fun d => d.rescale ha)
  neutral := ?_
 }
 intro m hm
 obtain ⟨Y,hy,hY⟩:=h.neutral hm
 exact ⟨obj ha Y,inferInstance,hY⟩
end BSD.P2.H
namespace BSD.H.Restrict.Body
open P2 P2.H
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [SharedCat.LengthLattice Y]
 {F:Level} {B:Body Y (shares F)}
lemma Glass.acceptable (g:B.Glass 1):B.Acceptable:=by
 intro a ha
 refine ⟨{
  A:=g.A.rescale ha
  depth:=fun p => Rescale.depth ha (g.depth (a•p))
  qualities:=Rescale.qualities ha g.qualities
  field:=g.field.rescale ha
  T:=Rescale.obj ha g.T
  cast:=g.cast
  clone:=g.clone
  rank:=g.rank
  empty:=g.empty
  rational:=g.rational
  sells := ?_
  gap := ?_
 }⟩
 · intro y c h
   obtain ⟨K,hK,ck⟩:=g.sells (c:=c*a) (y:=y) (by rwa [mul_one])
   refine ⟨Rescale.cut ha K,hK, ?_⟩
   rwa [Rescale.cutDeg, ← neg_div,div_le_iff₀ ha]
 · intro k x y K U V hk hx hy s hs t ht
   rw [smul_smul,mul_comm a t]
   refine (Rescale.miss (X:=g.T) ha _ K U V).trans ?_
   rw [g.gap hk hx hy hs (mul_nonneg ht ha.le),mul_one,div_one]
end BSD.H.Restrict.Body
end CurveBSD
end
noncomputable section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {ι:Type} [Fintype ι] {c:Coords σ}
open Finset
open scoped Topology
lemma steps_ratio (σ:Scale) {x:ℝ} (hx:0≤x):
  Tendsto (fun n ↦ (⌊(σ.k n:ℝ)*x⌋₊ : ℝ)/σ.k n) σ.f (𝓝 x):=by
 have h:Tendsto (fun n ↦ x-1/(σ.k n:ℝ)) σ.f (𝓝 x):=by
  simpa using (tendsto_const_nhds (x:=x)).sub (tendsto_const_nhds.div_atTop σ.k_real
   (a:=(1:ℝ)))
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  (fun n ↦ ?_) (fun n ↦ ?_) <;>
  have hp:0<(σ.k n:ℝ):=Nat.cast_pos.mpr (σ.k_pos n)
 · rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne',mul_comm x]
   exact (Nat.sub_one_lt_floor _).le
 · rw [div_le_iff₀ hp,mul_comm x]
   exact Nat.floor_le (mul_nonneg hp.le hx)
namespace Reel.Good
variable {r:Reel} (hr:r.Good σ F)
include hr
lemma eventually_card {y:ℝ} (hy:0≤y) (hle:y<1):
  ∀ᶠ n in σ.f, ⌊(σ.k n:ℝ)*(r.a*y)⌋₊ < r.card n:=by
 have ht:=steps_ratio σ (mul_nonneg hr.pos.le hy)
 filter_upwards [ht.eventually_lt hr.card (mul_lt_of_lt_one_right hr.pos hle)] with n hn
 exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (σ.k_pos n))).mp hn)
omit hr in
def pickEquiv (r:Reel) (σ:Scale) {y:ℝ} (hy:y<1) (n)
  (h : ⌊(σ.k n:ℝ)*(r.a*y)⌋₊ ≤ r.card n):
  {u:r.A n | r.Pick σ y u} ≃ Fin ⌊(σ.k n:ℝ)*(r.a*y)⌋₊ where
 toFun u:=⟨r.num u.val,u.prop.resolve_left hy.not_ge⟩
 invFun j:=⟨(r.order n).symm (Fin.castLE h j),Or.inr (by simp [num]; exact j.isLt)⟩
 left_inv u:=Subtype.ext (by simp [num]; exact (r.order n).symm_apply_apply u.val)
 right_inv j:=Fin.ext (by simp [num]; rfl)
lemma rate {y:ℝ} (hy:0≤y) (hle:y≤1):
  Tendsto (fun n ↦ (Fintype.card {u:r.A n | r.Pick σ y u}:ℝ)/σ.k n)
   σ.f (𝓝 (r.a*y)):=by
 obtain hlt|rfl:=hle.lt_or_eq
 · refine (steps_ratio σ (mul_nonneg hr.pos.le hy)).congr' ?_
   filter_upwards [hr.eventually_card hy hlt] with n hn
   simp only [Fintype.card_congr (pickEquiv r σ hlt n hn.le),Fintype.card_fin]
 · rw [mul_one]
   simpa [Reel.card,Pick.one] using hr.card
end Reel.Good
namespace Loom
variable (l:Loom ι c)
lemma frame_card (n):c.card n = ∏ i,(l.reel i).card n:=by
 rw [Index.card,Fintype.card_congr (l.e n),Fintype.card_pi]
 rfl
lemma card_pick (y) (n):
  (l.pick y).coords.card n =
   ∏ i,Fintype.card {u:(l.reel i).A n | (l.reel i).Pick σ (y i) u}:=by
 let e:(l.pick y).coords n ≃ (∀ i,{u:(l.reel i).A n | (l.reel i).Pick σ (y i) u}):=
  { toFun:=fun u i ↦ ⟨l.e n u.val i,u.prop i⟩
    invFun:=fun v ↦ ⟨(l.e n).symm (fun i ↦ (v i).val),fun i ↦ by simpa only [Equiv.apply_symm_apply,Set.mem_ofPred] using (v i).prop⟩
    left_inv:=fun u ↦ Subtype.ext (by simp)
    right_inv:=fun v ↦ funext fun i ↦ Subtype.ext (by simp) }
 rw [Index.card,Fintype.card_congr e,Fintype.card_pi]
lemma Good.cap_pick {l} (hl:Good (ι:=ι) (c:=c) l F) {y} (hy:Cube y):
  cap F (l.pick y).coords=cap F c * ∏ i,y i:=by
 let d:=(l.pick y).coords
 let k n:=(σ.k n:ℝ)^Fintype.card ι
 let a := ∏ i,(l.reel i).a
 have ha:a≠0:=(prod_pos fun i _ ↦ (hl i).pos).ne'
 have hc:Tendsto (fun n ↦ (c.card n:ℝ)/k n) σ.f (𝓝 a):=by
  simpa [prod_div_distrib,k,l.frame_card] using tendsto_finsetProd univ (fun i _ ↦ (hl i).card)
 have hd:Tendsto (fun n ↦ (d.card n:ℝ)/k n) σ.f (𝓝 (a * ∏ i,y i)):=by
  simpa [prod_div_distrib,k,d,l.card_pick,a,prod_mul_distrib] using
   tendsto_finsetProd univ (fun i _ ↦ (hl i).rate (hy.1 i) (hy.2 i))
 have he:d.volume*a=c.volume*(a * ∏ i,y i):=
  tendsto_nhds_unique ((d.tendsto.mul hc).congr (fun n ↦ by ring)) (c.tendsto.mul hd)
 have hd':d.volume=c.volume * ∏ i,y i:=mul_right_cancel₀ ha (he.trans (by ring))
 change cap F d=_
 rw [cap,hd',cap,mul_right_comm]
def weave (w:World σ F) (W:ℝ):Layout (l.ink F) (w.Cond c W) where
 rect x B p y:=w.probe W (l.basis p) (l.pick y) B {x}
variable {l}
omit [Fintype ι] in
lemma ink_cnt:(l.ink F).cnt=F.degree:=by
 rw [← F.card_G,Nat.card_eq_fintype_card]
 rfl
namespace Good
variable (hl:l.Good F) (w:World σ F) [w.Good] {W:ℝ}
include hl
lemma col (hw:0≤W) (x B):
  (l.weave w W).col x B=OrderDual.toDual (w.box c W B x):=by
 simp only [Layout.col,weave,l.pick_one]
 rw [w.probe_top hw (hl.moderate _) (hl.inj _)]
 simp [World.parcel]
lemma single (hw:0≤W) (x B p i) {y}
  (hf : ∀ j,j≠i → y j=1) {V} (hv:W≤V)
  (hs:(l.reel i).Costs σ F (p i) (y i) (V-W)):
  ((l.weave w W).rect x B p y).ofDual=(w.box c V B x).pull
   (w.through W V (l.solo i ((l.reel i).head σ (p i) (y i)))):=by
 dsimp only [weave]
 rw [hl.one_axis w hw _ _ hf,w.send_eq hw hv (l.solo_allowed i hs)]
 simp [conduct,World.parcel]
lemma rect_size (x) {B:FreqBox} (hB:B.μ≤W) (p) {y} (hy:Cube y):
  size ((l.weave w W).rect x B p y) =
   cap F c*(B.μ/F.degree) * ∏ i,y i:=by
 dsimp only [weave]
 rw [w.size_probe (hl.moderate p) (hl.inj p) _ hB,hl.cap_pick hy]
 simp [mul_right_comm]
lemma rect_le (x) {B B':FreqBox} (h:B≤B') (hw:0≤W)
  {p p':l.Labels} {y y':ι → ℝ} (hy:y≤y') (hy':y'≤1)
  (hp : ∀ i,y' i<1 → p i=p' i):
  (l.weave w W).rect x B p y≤(l.weave w W).rect x B' p' y':=by
 dsimp only [weave]
 rw [← hl.change_label w hw _ hy' hp]
 exact w.probe_mono hw (hl.moderate p) (hl.pick_mono hy) h le_rfl
lemma rect_axis_size (x) {B:FreqBox} (hB:B.μ≤W) (p) (i)
  {y} (hy:Cube y) (hf : ∀ j,j≠i → y j=1):
  size ((l.weave w W).rect x B p y)=cap F c*(B.μ/F.degree)*y i:=by
 rw [hl.rect_size w x hB p hy,prod_eq_single i (fun j _ ↦ hf j) (by simp)]
lemma axis (x) {B:FreqBox} (hB:B.μ≤W) (i)
  {K:Type} [Fintype K] (p:K → l.Labels) (y:K → ι → ℝ)
  (hp:Function.Injective (fun j ↦ p j i))
  (hy : ∀ j,Cube (y j)) (hf : ∀ j i',i'≠i → y j i'=1)
  (hs : ∑ j,y j i≤1):
  ∑ j,size ((l.weave w W).rect x B (p j) (y j)) ≤
   size (⨆ j,(l.weave w W).rect x B (p j) (y j)):=by
 let f := ∑ j,size ((l.weave w W).rect x B (p j) (y j))
 have ht:Tendsto (fun r ↦ f*r) (𝓝[<] 1) (𝓝 f):=by
  simpa using (tendsto_const_nhds (x:=f)).mul
   (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id (s:=Set.Iio (1:ℝ)) (a:=1))
 apply le_of_tendsto ht
 filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
 let z j k:=if k=i then y j i*r else y j k
 have hzy j:z j≤y j:=fun k ↦ by
  unfold z; split
  · subst k; exact mul_le_of_le_one_right ((hy j).1 i) hr.2.le
  · exact le_rfl
 have hz j:Cube (z j):=
  ⟨fun k ↦ by
   unfold z; split
   · exact mul_nonneg ((hy j).1 i) hr.1.le
   · exact (hy j).1 k,
  (hzy j).trans (hy j).2⟩
 have hf' j k (hne:k≠i):z j k=1:=by simp [z,hne,hf j k hne]
 have hs' : ∑ j,z j i<1:=by
  simp only [z, ↓reduceIte,← sum_mul]
  exact (mul_le_of_le_one_left hr.1.le hs).trans_lt hr.2
 have h:f*r = ∑ j,size ((l.weave w W).rect x B (p j) (z j)):=by
  dsimp only [f]
  rw [sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hl.rect_axis_size w x hB _ i (hy j) (hf j),hl.rect_axis_size w x hB _ i (hz j) (hf' j)]
  simp [z,mul_assoc]
 rw [h]
 refine le_trans (hl.free w hB {x} i p z hp (fun j ↦ (hz j).1 _) hf' hs').symm.le ?_
 apply size_mono
 exact iSup_mono fun j ↦ hl.rect_le w x le_rfl (B.μ_pos.le.trans hB)
  (hzy j) (hy j).2 (fun _ _ ↦ rfl)
open OrderDual
omit [w.Good] hl in
lemma tape_size (hw:0≤W):size (⊤:w.Cond c W)=cap F c*W:=by
 change size (toDual (⊥:Subobject (w.tape c W)))=_
 rw [size_toDual,size_top,w.len_tape,posPart_eq_self.mpr hw,size_bot,sub_zero]
lemma size_col (x) {B:FreqBox} (hB:B.μ≤W):
  size ((l.weave w W).col x B)=cap F c*(B.μ/F.degree):=by
 rw [Layout.col,hl.rect_size w x hB _ cube_one]; simp
lemma weave_good (hc:0<cap F c) (hw:0<W):(l.weave w W).Good W where
 pos:=hw
 mass:=by rw [tape_size w hw.le]; exact mul_pos hc hw
 rect_size x _ hB p _ hy:=by
  rw [hl.rect_size w x hB p hy,ink_cnt,tape_size w hw.le,mul_div_cancel_right₀ _ hw.ne']
  ring
 rect_le x _ _ _ _ _ _ h _ _:=hl.rect_le w x h hw.le
 col_comp x B _:=by
  have ht:(Tint.single F x).Good F:=show F≤F from le_rfl
  rw [hl.col w hw.le, ← w.dye_single]
  obtain ⟨z,hz,hz'⟩:=w.comp_dye c hw.le B ht
  exact ⟨_,hz',hz⟩
 col_indep s x B hB hd hs:=by
  rw [ink_cnt] at hs
  rw [sum_congr rfl (fun j hj ↦ hl.size_col w (x j) (hB j hj)), ← mul_sum]
  simp only [hl.col w hw.le]
  change size (toDual (⨅ i∈s,w.box c W (B i) (x i)))=_
  rw [size_toDual,size_top,w.len_tape,posPart_eq_self.mpr hw.le,
   World.Good.size_joint c hw.le s B x hd,posPart_eq_self.mpr (sub_nonneg.mpr hs)]
  ring
 axis_indep x B hB i J s p y hy hf hp hs:=by
  apply le_antisymm
  · rw [← Finset.sup_eq_iSup]
    exact size_finset_sup_le ..
  have h:=hl.axis w x hB i (fun j:s ↦ p j) (fun j ↦ y j)
   (fun j k h ↦ Subtype.ext (hp j.prop k.prop h))
   (fun _ ↦ hy _ (Subtype.prop _)) (fun _ ↦ hf _ (Subtype.prop _))
   (le_trans (Finset.sum_attach s (fun j ↦ y j i)).le hs)
  rw [iSup_subtype] at h
  exact (s.sum_attach _).ge.trans h
end Good
end Loom
end BSD.P2.Primary
end CurveBSD
end
namespace CurveBSD.BSD.P2.Primary
open CurveBSD.BSD.P2.H SharedCat
def realizable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
  [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
  (L : ∀ n,LocTests (X n)):
  Rider X:=
 fun _ _ _ _ _ _ tr =>
  tr.Receives L ∧
  ∃ (A:Arith.{0}) (_:Shifts A) (_:Provider A) (T:A.C),
   Nonempty (tr.Realized L T)
def specialist:Addenda where
 tests r _ _ w c _:=w.Local r c
 support w c W:=realizable (fun n => (w n).loc (c n) W)
end CurveBSD.BSD.P2.Primary
noncomputable section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
open Raw Filter Filter Topology
namespace Anchored
variable {P:Places} {σ:Scale} {I:Type} [Nonempty I] {G:I → Rig}
 (l:Ultrafilter I) (B : ∀ i,Anchored P (G i) σ)
abbrev array:Assigned P (piRig G) σ where
 toHSystem:=HSystem.ul l (fun i => (B i).toHSystem)
 F:=piLabel (fun i => (B i).F) (fun i => (B i).count)
 count A:=(B _).count A
variable {A C D:Label σ}
abbrev Row (j:Option P) (A:Label σ) := ∀ i,(B i).st j A
def Slot:{j:Option P} → (array l B).st j A → Row B j A → Prop
 | none => Sits
 | some _ => Sits
def Fits (x:Row B none A):Prop:=
 Near 0 (piMk l (fun i => (B i).gen) (A:=(array l B).F.obj A) x)
def load:{j:Option P} → Row B j A → (array l B).st j A
 | none => pack (A:=(array l B).F.obj A)
    ((piAmbient l (fun i => (B i).gen)).tightRegion)
 | some v => pack (A:=(array l B).F.obj A)
    ((piAmbient l (fun i => (B i).loc v)).univRegion)
def sample:{j:Option P} → (array l B).st j A → Row B j A
 | none => piRow
 | some _ => piRow
def Tuned:Prop:=
 ∀ A t,Fits l B (fun i => (B i).c none t A)
variable {j:Option P} {v:P}
lemma slot_sample (a:(array l B).st j A):Slot l B a (sample l B a):=by
 cases j <;> exact sits a
lemma slot_zero:Slot l B (0:(array l B).st j A) (fun _ => 0):=by
 cases j <;> exact sits_zero
lemma slot_none {x:Row B none A} (hx:UL.Bd l 0 x) (hf:Fits l B x):
  Slot l B (load l B x) x:=
 sits_pack hx hf
lemma slot_some {x:Row B (some v) A} (hx:UL.Bd l 0 x):
  Slot l B (load l B x) x:=
 sits_pack hx trivial
namespace Slot
variable {l B}
lemma gen {a:(array l B).st none A} {x} (h:Slot l B a x):Sits a x:=h
lemma loc {a:(array l B).st (some v) A} {x} (h:Slot l B a x):Sits a x:=h
section
variable {a a':(array l B).st j A} {b:(array l B).st j C}
 {x x':Row B j A} {y:Row B j C}
 (h:Slot l B a x)
include h
lemma bd:UL.Bd l 0 x:=by
 cases j
 · exact h.gen.bd
 · exact h.loc.bd
lemma load_eq:load l B x=a:=by
 cases j
 · exact h.gen.pack_eq
 · exact h.loc.pack_eq
lemma dist_lim (k:Slot l B a' x'):
  Tendsto (fun i => dist (x i) (x' i)) l (𝓝 (dist a a')):=by
 cases j
 · exact h.gen.dist_lim k.gen
 · exact h.loc.dist_lim k.loc
lemma norm_lim:Tendsto (fun i => dist 0 (x i)) l (𝓝 (dist 0 a)):=
 (slot_zero l B).dist_lim h
lemma iff:Slot l B a x' ↔ Tendsto (fun i => dist (x' i) (x i)) l (𝓝 0):=by
 cases j
 · exact h.gen.iff
 · exact h.loc.iff
lemma congr (e : ∀ᶠ i in (l:Filter I),x i=x' i):Slot l B a x':=by
 cases j
 · exact h.gen.congr e
 · exact h.loc.congr e
lemma unique (k:Slot l B a' x):a=a':=h.load_eq.symm.trans k.load_eq
lemma eq (k:Slot l B a' x') (e : ∀ᶠ i in (l:Filter I),x i=x' i):
  a=a':=(h.congr e).unique k
lemma centered (hc : ∀ᶠ i in (l:Filter I),Centered (x i)):
  Centered a:=by
 cases j
 · exact h.gen.centered hc
 · exact h.loc.centered hc
lemma mix (k:Slot l B a' x') (t:ℝ):
  Slot l B (mix t a a') (fun i => mix t (x i) (x' i)):=by
 cases j
 · exact h.gen.mix k.gen t
 · exact h.loc.mix k.loc t
lemma act (e:A ≅ C):
  Slot l B ((array l B).act e a) (fun i => (B i).act e (x i)):=by
 cases j
 · exact h.gen.act ((array l B).F.mapIso e)
 · exact h.loc.act ((array l B).F.mapIso e)
open Functor.Monoidal in
lemma ten (k:Slot l B b y):
  Slot l B ((array l B).ten a b) (fun i => (B i).ten (x i) (y i)):=by
 cases j
 · exact (h.gen.ten k.gen).act (μIso (array l B).F A C)
 · exact (h.loc.ten k.loc).act (μIso (array l B).F A C)
lemma emits (k:Slot l B b y) {f:Label.Map A C}
  (e : ∀ᶠ i in (l:Filter I),(B i).emits (x i) f (y i)):
  (array l B).emits a f b:=
 ((h.ten k).act (Label.S f)).eq (h.ten k) e
end
section
variable {a:(array l B).st none A} {x} (h:Slot l B a x)
include h
lemma scale (t:ℝ):
  Slot l B (scale t a) (fun i => scale t (x i)):=
 h.gen.scale t
lemma plus {b:(array l B).st none A} {y} (k:Slot l B b y):
  Slot l B (plus a b) (fun i => plus (x i) (y i)):=
 h.gen.plus k.gen
lemma R (v:P):
  Slot (j:=some v) (A:=A) l B ((array l B).R v a) (fun i => (B i).R v (x i)):=
 Sits.R h.gen v
lemma h_le {r:WithTop ℝ}
  (k : ∀ᶠ i in (l:Filter I),(B i).h (x i)≤r):
  (array l B).h a≤r:=Sits.h_le h.gen k
end
end Slot
omit [Nonempty I] in
lemma bounded_c (j t A):
  UL.Bd l 0 (fun i => (B i).c j t A):=by
 refine ⟨|t| * √A.rate, .of_forall fun i => ?_⟩
 simpa using ((B i).dist_c j A t 0).le
def anchorUL (j) (t:ℝ) (A):(array l B).st j A:=
 load l B (fun i => (B i).c j t A)
namespace Tuned
variable {l B} (g:Tuned l B)
include g
lemma slot (j t A):
  Slot l B (anchorUL l B j t A) (fun i => (B i).c j t A):=by
 cases j
 · exact slot_none l B (bounded_c ..) (g A t)
 · exact slot_some l B (bounded_c ..)
lemma coil (j):
  Device.Coil (X:=(array l B).dev ((array l B).site j)) Set.univ
   (anchorUL l B j):=by
 constructor
 · intro t ht
   constructor
   · intro A C e
     exact ((g.slot j t A).act e).eq (g.slot j t C)
      (.of_forall fun i => (B i).act_c j ht e)
   · intro A C
     exact (g.slot j t (A ⊗ C)).eq ((g.slot j t A).ten (g.slot j t C))
      (.of_forall fun i => ((B i).ten_c j ht A C).symm)
 · intro s t hs ht h A C e
   have k:=(g.slot j s A).ten (g.slot j t C)
   exact (k.act (Label.control e)).eq k
    (.of_forall fun i => ((B i).coil j).control hs ht h e)
 · intro t ht A C D f k a
   have ha:Slot (j:=j) (A:=A) l B a _:=slot_sample l B a
   have u:=ha.ten (g.slot j t D)
   have v:=ha.ten (g.slot j t C)
   exact le_of_tendsto_of_tendsto'
    ((u.act (Label.S (fun n => k n∘f n))).dist_lim u)
    (((v.act (Label.S f)).dist_lim v).const_mul 4)
    (fun i => ((B i).coil j).ea t ht f k _)
private lemma slot_exists {a:(array l B).st j A} {x} (ha:Slot l B a x) (t:ℝ):
  ∃ b:(array l B).st j A,Slot l B b (fun i => ((B i).spin j A).shift t (x i)):=by
 cases j with
 | none =>
   refine ⟨_,(ha.plus (g.slot none t A)).congr (.of_forall fun i => ?_)⟩
   exact (B i).plus_c (x i) t
 | some v =>
   refine ⟨_,slot_some l B ?_⟩
   obtain ⟨r,hr⟩:=ha.bd
   refine ⟨|t| * √A.rate+r, ?_⟩
   filter_upwards [hr] with i hi
   refine (dist_triangle _ (x i) _).trans (add_le_add ?_ hi)
   rw [dist_comm,Splitter.dist_shift,spin_speed]
def motion (a:(array l B).st j A) (t:ℝ):(array l B).st j A:=
 load l B (fun i => ((B i).spin j A).shift t (sample l B a i))
lemma slot_motion {a:(array l B).st j A} {x} (ha:Slot l B a x) (t:ℝ):
  Slot l B (motion a t) (fun i => ((B i).spin j A).shift t (x i)):=by
 have k:=slot_sample l B a
 obtain ⟨b,hb⟩:=g.slot_exists k t
 rw [motion,hb.load_eq,hb.iff]
 simpa using k.iff.mp ha
lemma slot_default (a:(array l B).st j A) (t:ℝ):
  Slot l B (motion a t) (fun i => ((B i).spin j A).shift t (sample l B a i)):=
 g.slot_motion (slot_sample ..) t
def splitter (j A):Splitter ((array l B).st j A) where
 shift t a:=motion a t
 speed := √A.rate
 shift_zero a:=(g.slot_default a 0).eq (slot_sample ..) (.of_forall fun _ => Splitter.shift_zero ..)
 line a s t:=
  tendsto_nhds_unique_of_eventuallyEq ((g.slot_default a s).dist_lim (g.slot_default a t))
   tendsto_const_nhds (.of_forall fun i => by simp only [Splitter.line,spin_speed])
 short a b t:=
  le_of_tendsto_of_tendsto' ((g.slot_default a t).dist_lim (g.slot_default b t))
   ((slot_sample l B a).dist_lim (slot_sample l B b)) (fun _ => Splitter.short ..)
end Tuned
abbrev ul (g:Tuned l B):Anchored P (piRig G) σ where
 toAssigned:=array l B
 c:=anchorUL l B
 c_zero j A:=(g.slot j 0 A).eq (slot_zero l B) (.of_forall fun i => (B i).c_zero ..)
 coil:=g.coil
 ray_c j A:=by
  intro s t _ _
  exact tendsto_nhds_unique_of_eventuallyEq ((g.slot j s A).dist_lim (g.slot j t A))
   tendsto_const_nhds (.of_forall fun i => (B i).dist_c ..)
 centered_c j {t} ht A:=(g.slot ..).centered (.of_forall fun i => (B i).centered_c j ht A)
 h_c {t} ht A:=le_antisymm
  ((g.slot none t A).h_le (.of_forall fun i => ((B i).h_c ht A).le))
  ((array l B).h_nonneg _)
 R_c v t A:=((g.slot none t A).R v).eq (g.slot (some v) t A) (.of_forall fun i => (B i).R_c ..)
 spin:=g.splitter
 spin_zero j A t:=
  (g.slot_motion (slot_zero l B) t).eq (g.slot j t A) (.of_forall fun i => (B i).spin_zero ..)
variable {l B} (g:Tuned l B)
lemma slot_c (j t A):
  Slot l B ((ul l B g).c j t A) (fun i => (B i).c j t A):=
 g.slot ..
namespace Slot
variable {a:(array l B).st j A} {x}
lemma pair_lim {b:(array l B).st j A} {y} (h:Slot l B a x) (k:Slot l B b y):
  Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)):=by
 cases j
 · exact h.gen.pair_lim k.gen
 · exact h.loc.pair_lim k.loc
end Slot
end Anchored
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open CAT Filter Filter Topology CategoryTheory MonoidalCategory
open P2.Count (Scale)
variable {P:Places} {G H:Rig} {σ:Scale}
structure Journey (B:PRE P G σ) (C:Anchored P H σ) where
 obeys (j:Option P) (L:Law):(B.site j).Obeys L → (C.site j).Obeys L
 outDense (A:H):Dense {x:C.gen.pt A | C.h x≠⊤}
 pi (j:Option P) {A:Label σ}:B.st j A → C.st j A
 pi_zero (j A):pi j (0:B.st j A)=0
 dist_le (j) {A} (x y:B.st j A):dist (pi j x) (pi j y)≤dist x y
 dist_limit (j) {A} (x y:B.st j A):
  Tendsto (fun t => dist ((B.hot j A).flow x t) ((B.hot j A).flow y t))
   atTop (𝓝 (dist (pi j x) (pi j y)))
 centered (j) {A} {x:B.st j A}:Centered x → Centered (pi j x)
 pi_act (j) {A A'} (e:A ≅ A') (x:B.st j A):
  pi j (B.act e x)=C.act e (pi j x)
 pi_ten (j) {A A'} (x:B.st j A) (y:B.st j A'):
  pi j (B.ten x y)=C.ten (pi j x) (pi j y)
 pi_flow (j) {A} (x:B.st j A) {t} (ht:0≤t):
  pi j ((B.hot j A).flow x t)=(C.spin j A).shift t (pi j x)
 pi_scale {A} (s) (x:B.st none A):
  pi none (scale s x)=scale s (pi none x)
 norm {A} (x:B.st none A):dist 0 (pi none x)=dist 0 x
 height {A} (x:B.st none A):C.h (pi none x)≤B.h x
 pi_special {A} (x:B.st none A) (v:P)
  (h : ∀ t:ℝ,0<t →
   dist 0 (pi (some v) (B.R v (scale t x)))=dist 0 (B.R v (scale t x))):
  pi (some v) (B.R v x)=C.R v (pi none x)
structure Recenter (B:PRE P G σ) (C:Anchored P H σ) extends Journey B C where
 old:B.toHSystem.Embedding C.toHSystem 1
namespace Recenter
variable {B:PRE P G σ} {C:Anchored P H σ} (F:Recenter B C)
lemma pi_anchor (j) (A:Label σ) {t} (ht:0≤t):
  F.pi j (B.c j t A)=C.c j t A:=by
 rw [← B.hot_flow _ ht,F.pi_flow _ _ ht,F.pi_zero,C.spin_zero]
include F in
lemma ornament (o:Ornament P) (h:o.On B.toHSystem):o.On C.toHSystem:=
 ⟨o.embed F.old h.1,fun L hL => F.obeys none L (h.2 L hL)⟩
end Recenter
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2.Recenter
open CategoryTheory MonoidalCategory
open P2.Count (Scale)
variable {P:Places} {G:Rig} {σ:Scale}
structure Aim (S:HSystem P G) where
 d (A:G):S.gen.pt A
 act {A B} (e:A ≅ B):(Device.act _ e (d A))=d B
 ten (A B):(Device.ten _ (d A) (d B))=d (A ⊗ B)
 blk {A B T} (s:SumFrame A B T):(Raw.blk _ s (d A) (d B))=d T
 centered (A):Centered (d A)
 free (A):S.h (d A)=0
 dense (A):Dense {x:S.gen.pt A | S.h x≠⊤}
structure Course (B:PRE P G σ) extends Aim B.toHSystem where
 label (A):d (B.F.obj A)=B.c none 1 A
def Travel {B:PRE P G σ} (b:Course B):Prop:=
 ∃ C:Anchored P G σ,Nonempty (Journey B C) ∧
  ∀ {H:Rig} {S:HSystem P H} (f:S.Embedding B.toHSystem 1),
   (∀ A,b.d (f.F.obj A)=0) → Nonempty (S.Embedding C.toHSystem 1)
end CurveBSD.BSD.H2.Recenter
end
noncomputable section
namespace CurveBSD
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
variable [LinearOrder ι] [Fintype ι]
namespace Mesh
abbrev Blocks (r:Round ι):=WithBot ι → r.Bin
abbrev Trial (M:Mesh r):=r.Bin×Blocks r×Seed r×M.Pixel
abbrev Roll (r:Round ι) (i:WithBot ι):=r.Bin×r.Bin×Shuffle r i
namespace Trial
variable {M:Mesh r} (u:M.Trial) (i:WithBot ι)
def bin:r.Bin:=u.1
def blocks:Blocks r:=u.2.1
def seed:Seed r:=u.2.2.1
def pixel:M.Pixel:=u.2.2.2
def site:=M.site u.pixel
def see (q):=if i=⊥ then q else u.bin
def plug (l:Roll r i) (z:M.Site i):M.Trial:=
 (u.see i l.1,Function.update u.blocks i l.2.1,
  Function.update u.seed i l.2.2,M.plug u.pixel i z)
lemma site_plug (l z):
  (u.plug i l z).site=Function.update u.site i z:=
 M.plug_site_fn ..
lemma bin_plug (l z):(u.plug i l z).bin=u.see i l.1:=rfl
lemma blocks_plug (l z):(u.plug i l z).blocks=Function.update u.blocks i l.2.1:=rfl
lemma seed_plug (l z):(u.plug i l z).seed=Function.update u.seed i l.2.2:=rfl
lemma ext {u v:M.Trial} (b:u.bin=v.bin) (k:u.blocks=v.blocks)
  (e:u.seed=v.seed) (s:u.site=v.site):u=v:=
 Prod.ext b (Prod.ext k (Prod.ext e (M.pixel_ext (congrFun s))))
lemma resample (g:M.Trial → ℝ):
  𝔼 u,g u=𝔼 u:M.Trial,𝔼 l,𝔼 z,g (u.plug i l z):=by
 let P:=M.Trial×Roll r i×M.Site i
 let w:P → P:=fun (v,l,z) ↦ (v.plug i l z,
  ((if i=⊥ then v.bin else l.1),v.blocks i,v.seed i),v.site i)
 have inv:Function.Involutive w:=by
  rintro ⟨v,⟨j,q,e⟩,z⟩
  dsimp only [w]
  apply Prod.ext
  · apply Trial.ext
    · simp [bin_plug,see]; split_ifs <;> rfl
    · simp [blocks_plug]
    · simp [seed_plug]
    · simp [site_plug]
  · simp [bin_plug,see,blocks_plug,seed_plug,site_plug]; split_ifs <;> rfl
 have h:(𝔼 x:P,g (x.1.plug i x.2.1 x.2.2))=𝔼 x:P,g x.1:=
  Fintype.expect_equiv inv.toPerm _ _ (fun _ ↦ rfl)
 simpa only [P,e_prod (α:=M.Trial),e_prod (α:=Roll r i),Fintype.expect_const] using h.symm
def weight:=ind (M.Central u.bin u.pixel)*M.ξ u.pixel.1
lemma weight_nonneg:0≤u.weight:=
 mul_nonneg (ind_nonneg _) (M.ξ_nonneg _)
def Rest:Prop := ∀ a,a≠i → u.site a∈M.central a u.bin
def intercept:=1 - ∑ a∈univ.erase i,M.upper (u.site a).2
lemma weight_cap:
  u.weight=ind (u.Rest i)*ind (u.site i∈M.central i u.bin) *
   cap (u.intercept i) (M.upper (u.site i).2):=by
 have c:M.Central u.bin u.pixel ↔ u.Rest i∧u.site i∈M.central i u.bin:=by
  refine ⟨fun h ↦ ⟨fun a _ ↦ h a,h i⟩,fun h a ↦ ?_⟩
  obtain rfl | ne:=eq_or_ne a i
  · exact h.2
  exact h.1 a ne
 rw [weight,c,ind_and,cap,intercept,sub_sub,sum_erase_add _ _ (mem_univ i)]
 rfl
lemma rest_plug (l z):(u.plug i l z).Rest i ↔ u.Rest i:=by
 unfold Rest
 refine forall_congr' fun a ↦ forall_congr' fun ne ↦ ?_
 rw [site_plug,Function.update_of_ne ne]
 cases a with
 | bot => rw [bin_plug,see,ite_eq_right (Ne.symm ne)]
 | coe _ => rfl
lemma intercept_plug (l z):
  (u.plug i l z).intercept i=u.intercept i:=by
 unfold intercept; congr 1
 exact sum_congr rfl (fun _ m ↦ by rw [site_plug,Function.update_of_ne (mem_erase.mp m).1])
def atAge (y:M.Ages):M.Trial:=
 (u.bin,u.blocks,u.seed,y,u.pixel.2)
lemma sampleAge (g:M.Trial → ℝ):
  𝔼 u,g u=𝔼 y,𝔼 u:M.Trial,g (u.atAge y):=by
 rw [expect_comm,e_resample g (fun u ↦ u.pixel.1) atAge (fun _ _ ↦ ⟨rfl,rfl⟩)]
lemma rest_iff:
  u.Rest i ↔ M.Active u.bin u.pixel i∧M.Old (Set.Ioi i) u.pixel.1:=by
 refine ⟨fun h ↦ ⟨fun a lt ↦ h a lt.ne,fun a lt ↦
  mem_compl.mp (mem_product.mp (h a (Set.mem_Ioi.mp lt).ne')).2⟩,fun h a ne ↦ ?_⟩
 rcases lt_or_gt_of_ne ne with lt|gt
 · exact h.1 a lt
 refine mem_product.mpr ⟨?_,mem_compl.mpr (h.2 _ gt)⟩
 cases a
 · exact (not_lt_bot gt).elim
 · exact mem_univ _
variable (s:Stage r) (P:M.Scheme s)
def trail:M.Trail:=
 ⟨u.pixel,fun a ↦ some ((M.ref s (P.byTime a u.pixel.1) (u.seed a)).key
  (Iic (u.blocks a)) u.bin (u.site a))⟩
lemma ok:(u.trail s P).OK s:=fun _ ↦ Roster.key_ok ..
end Trial
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 (M:Mesh r) (V:Venue r I X)
namespace Trial
variable {M} (u:M.Trial) (s:Stage r) (P:M.Scheme s)
def node:=(u.trail s P).node V s
lemma pick_plug (i l z) {a} (ha : a ≤ i) :
  P.pick a (u.plug i l z).pixel.1=P.pick a u.pixel.1:=
 P.predict a (fun _ lt ↦ Function.update_of_ne (lt.trans_le ha).ne ..)
lemma node_plug (i l z):
  (u.plug i l z).node V s P (past i)=u.node V s P (past i):=by
 refine Trail.node_congr _ _ _ (fun a m ↦ ?_) (fun _ _ ↦ rfl)
 have lt:=mem_past.mp m
 have eq:(u.plug i l z).site a=u.site a:=by rw [site_plug,Function.update_of_ne lt.ne]
 refine ⟨eq,?_⟩
 dsimp only [trail]
 rw [eq,seed_plug,blocks_plug,Function.update_of_ne lt.ne,Function.update_of_ne lt.ne,
  bin_plug,see,ite_eq_right (bot_le.trans_lt lt).ne']
 exact congrArg some (M.key_congr _ _ _ rfl (u.pick_plug _ _ _ _ _ lt.le) ..)
end Trial
variable [CompleteSpace X] {f:Score X} (hf:UnitCost f)
include hf
def desk (s:Stage r) (P:M.Scheme s) (i:WithBot ι) (y:M.Ages):
  Desk M V i f M.Trial where
 station u:=
  let h:=(u.atAge y).ok s P
  ⟨(u.atAge y).node V s P (past i),h.start V i,h.node_len_pos V (initial_past i),hf⟩
 active u:=M.Active u.bin (u.atAge y).pixel i
lemma desk_congr {s t:Stage r} {P:M.Scheme s} {Q:M.Scheme t} {i y z}
  (face : ∀ a < i, s.face a = t.face a)
  (pick : ∀ a < i, P.pick a = Q.pick a) (age : ∀ a < i, y a = z a) :
  M.desk V hf s P i y=M.desk V hf t Q i z:=by
 have site (u : M.Trial) (a) (lt : a < i) :
   (u.atAge y).site a=(u.atAge z).site a:=Prod.ext rfl (age a lt)
 apply Desk.ext
 · funext u; apply Station.ext
   refine Trail.node_congr _ _ _ (fun a m ↦ ?_) (fun a m ↦ face a (mem_past.mp m))
   have lt:=mem_past.mp m
   refine ⟨site u a lt,?_⟩
   dsimp only [Trial.trail]
   rw [site u a lt]
   exact congrArg some (M.key_congr _ _ _ (face a lt)
    ((P.predict _ (fun b h ↦ age b (h.trans lt))).trans (congrFun (pick a lt) z)) ..)
 · funext u; dsimp only [desk,Active]
   exact propext (forall_congr' fun a ↦ forall_congr' fun h ↦ by
    rw [← Trial.site,site u a h,Trial.site])
def stepPlan (s) (P:M.Scheme s):M.Scheme s where
 pick i y:=(M.desk V hf s P i y).choice s
 small i y:=(M.desk V hf s P i y).strict s
 predict _ _ _ age:=by rw [M.desk_congr V hf (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) age]
lemma step_congr {s t} {P:M.Scheme s} {Q:M.Scheme t} {i}
  (face : ∀ a ≤ i, s.face a = t.face a)
  (pick : ∀ a < i, P.pick a = Q.pick a) :
  (M.stepPlan V hf s P).pick i=(M.stepPlan V hf t Q).pick i:=by
 funext y; dsimp only [stepPlan,Desk.choice]
 rw [M.desk_congr V hf (fun a lt ↦ face a lt.le) pick (fun _ _ ↦ rfl),face i le_rfl]
def iterate (s):ℕ → M.Scheme s
 | 0 => { pick:=fun _ _ _ ↦ (0,0,0)
          small:=fun _ _ _ ↦ Nat.zero_lt_succ _
          predict:=fun _ _ _ _ ↦ rfl }
 | n+1 => M.stepPlan V hf s (iterate s n)
lemma iter_stable (s) {i n} (big:(past i).card<n):
  (M.iterate V hf s n).pick i=(M.iterate V hf s (n+1)).pick i:=by
 induction n generalizing i with
 | zero => omega
 | succ n ih =>
   rw [iterate,iterate]
   apply M.step_congr V hf (fun _ _ ↦ rfl)
   intro a lt
   have:(past a).card<(past i).card:=
    card_lt_card ⟨fun _ m ↦ mem_past.mpr ((mem_past.mp m).trans lt),
     fun sub ↦ lt_irrefl a (mem_past.mp (sub (mem_past.mpr lt)))⟩
   exact ih (by omega)
lemma iter_congr {s t:Stage r} (n) {i}
  (face : ∀ a ≤ i, s.face a = t.face a) :
  (M.iterate V hf s n).pick i=(M.iterate V hf t n).pick i:=by
 induction n generalizing i with
 | zero => rw [iterate,iterate]
 | succ n ih =>
   rw [iterate,iterate]
   exact M.step_congr V hf face (fun _ lt ↦ ih (fun _ le ↦ face _ (le.trans lt.le)))
def schedule (s):=M.iterate V hf s (Fintype.card (WithBot ι)+1)
def office (s):=M.desk V hf s (M.schedule V hf s)
lemma chosen (s i y):
  (M.schedule V hf s).pick i y=(M.office V hf s i y).choice s:=by
 have h:=M.iter_stable V hf s (Nat.lt_succ_iff.mpr (card_le_univ (past i)))
 unfold office schedule
 nth_rw 1 [h]
 rw [iterate]
 rfl
lemma office_congr {s t:Stage r} {i}
  (face : ∀ a < i, s.face a = t.face a) (y) :
  M.office V hf s i y=M.office V hf t i y:=
 M.desk_congr V hf face
  (fun _ lt ↦ M.iter_congr V hf _ (fun _ le ↦ face _ (le.trans_lt lt)))
  (fun _ _ ↦ rfl)
def allowance (s i y):=((M.office V hf s i y).err s+r.ε)+r.ε
def margin (s i):=𝔼 y,M.allowance V hf s i y
lemma allowance_nonneg (s i y):0≤M.allowance V hf s i y:= add_nonneg (add_nonneg (Desk.err_nonneg ..) r.ε_pos.le) r.ε_pos.le

lemma margin_nonneg (s i):0≤M.margin V hf s i:=
 expect_nonneg (fun _ _ ↦ M.allowance_nonneg ..)
lemma margin_bound (i):𝔼 s,M.margin V hf s i≤9*r.ε:=by
 unfold margin allowance Desk.err
 rw [expect_comm]
 refine e_bound (fun y ↦ ?_)
 simp only [expect_add_distrib,Fintype.expect_const]
 suffices 𝔼 s,(r.k:ℝ)^(r.k+1)*(M.office V hf s i y).loss (s.face i)≤r.ε by linarith
 let plug (s:Stage r) (l:r.Face):Stage r:=⟨Function.update s.face i l⟩
 rw [← e_resample _ (fun s ↦ s.face i) plug (fun _ _ ↦ by simp [plug])]
 refine e_bound (fun s ↦ ?_)
 have same (l):M.office V hf (plug s l) i y=M.office V hf s i y:=
  M.office_congr V hf (fun _ lt ↦ Function.update_of_ne lt.ne ..) _
 simp_rw [same]
 rw [← mul_expect]
 calc
  _≤(r.k:ℝ)^(r.k+1)*(1/r.turns):=by
   refine mul_le_mul_of_nonneg_left ?_ (by positivity)
   rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
   simpa only [plug,Function.update_self] using
    div_le_div_of_nonneg_right (M.office V hf s i y).sum_loss (Nat.cast_nonneg r.turns)
  _≤_:=by
   rw [mul_one_div,Round.ε,
    div_le_div_iff₀ (by exact_mod_cast NeZero.pos _) (by exact_mod_cast r.k_pos),
    ← pow_succ,one_mul,Round.turns,Nat.cast_pow]
   exact pow_le_pow_right₀ (by exact_mod_cast r.k_pos) (by omega)
namespace Trial
variable {M} (u:M.Trial) (s:Stage r)
lemma node_next (i y l z):
  (((u.atAge y).plug i l z).node V s (M.schedule V hf s) (insert i (past i))).toChord =
   (((M.office V hf s) i y).station u).visit (M.ref s (((M.office V hf s) i y).small s) l.2.2)
    (Iic l.2.1) (u.see i l.1) z:=by
 let v:=(u.atAge y).plug i l z
 rw [node,Trail.node_step,← node,node_plug]
 have site:(v.trail s (M.schedule V hf s)).site i=z:=by
  change ((u.atAge y).plug i l z).site i=_; rw [site_plug,Function.update_self]
 rw [site]
 dsimp only [trail]
 rw [site_plug,seed_plug,blocks_plug,bin_plug,Function.update_self,
  Function.update_self,Function.update_self,
  M.key_congr _ (((M.office V hf s) i y).small s) _ rfl
   (((u.atAge y).pick_plug s (M.schedule V hf s) i l z le_rfl).trans (M.chosen V hf s i y))]
 rfl
def load (F):=u.weight*(u.node V s (M.schedule V hf s) F).value f
def jump (i):=u.load V hf s (insert i (past i))-u.load V hf s (past i)
lemma final_nonneg:0≤u.load V hf s univ:=
 let h:=u.ok s (M.schedule V hf s)
 mul_nonneg u.weight_nonneg
  (Chord.value_bounds (h.le V) (h.node_len_pos V initial_univ) hf).1
lemma rise (i y l z):
  ((u.atAge y).plug i l z).jump V hf s i =
   ind (M.Old (Set.Ioi i) y) *
    (cap (M.room y i) (M.upper z.2) *
     ((M.office V hf s) i y).gain s (fun v ↦ v.see i l.1) u l.2.1 l.2.2 z):=by
 rw [jump,load,load,← mul_sub,node_next,node_plug,weight_cap _ i,
  rest_plug,intercept_plug,site_plug,Function.update_self,bin_plug,rest_iff,ind_and,Desk.gain,
  mul_comm (ind _) (ind _)]
 simp only [mul_assoc]
 rw [mul_left_comm (ind (z∈_)),mul_left_comm (ind (M.Active ..))]
 rfl
end Trial
variable (s:Stage r)
lemma rise_bound (i y):
  𝔼 u:M.Trial,𝔼 l,𝔼 z,((u.atAge y).plug i l z).jump V hf s i≤M.allowance V hf s i y:=by
 simp_rw [Trial.rise,← mul_expect,e_prod (α:=r.Bin) (β:=r.Bin×Shuffle r i),
  e_prod (α:=r.Bin) (β:=Shuffle r i)]
 rw [expect_comm]
 refine (mul_le_mul_of_nonneg_left (e_bound fun q ↦
  (M.office V hf s i y).estimate s (fun v ↦ v.see i q)
   (fun h _ _ ↦ (ite_eq_left h).trans (ite_eq_left h).symm) (M.room_le y i)) (ind_nonneg _)).trans ?_
 exact mul_le_of_le_one_left (M.allowance_nonneg ..) (ind_le _)
def balance (F):=𝔼 u:M.Trial,u.load V hf s F
lemma increment (i):
  M.balance V hf s (insert i (past i))-M.balance V hf s (past i)≤M.margin V hf s i:=by
 rw [balance,balance,← expect_sub_distrib,Trial.resample i,Trial.sampleAge]
 exact expect_le_expect (fun y _ ↦ M.rise_bound V hf s i y)
omit hf in
lemma e_trial (g:M.Trial → ℝ):
  𝔼 u,g u=𝔼 b,𝔼 k,𝔼 e,𝔼 x,g (b,k,e,x):=by
 simp only [Trial,e_prod (α:=r.Bin),e_prod (α:=Blocks r),e_prod (α:=Seed r)]
omit hf in
lemma weight_mean:(𝔼 u:M.Trial,u.weight)≤M.μ/2:=by
 rw [M.e_trial]
 refine e_bound (fun b ↦ e_bound (fun _ ↦ e_bound (fun _ ↦ ?_)))
 rw [← M.e_band_ξ b 0]
 exact expect_le_expect (fun x _ ↦
  mul_le_mul_of_nonneg_right (ind_mono (fun h ↦ Central.band h 0)) (M.ξ_nonneg _))
lemma balance_empty:
  M.balance V hf s ∅ ≤ M.μ/2*(f.trace/size (⊤:X)):=by
 have tr:0≤f.trace:=by
  rw [← charge_top,← charge_bot f]
  exact hf.mono bot_le
 have root:(Slab.root V).value f=f.trace/size (⊤:X):=by
  simp [Slab.root,Chord.value,Chord.len,charge_top,charge_bot]
 simp only [balance,Trial.load,Trial.node,Trail.node_empty,root]
 rw [← expect_mul]
 exact mul_le_mul_of_nonneg_right M.weight_mean (div_nonneg tr V.good.mass.le)
lemma balance_le:
  M.balance V hf s univ≤M.μ/2*(f.trace/size (⊤:X)) + ∑ i,M.margin V hf s i:=by
 rw [← sub_le_iff_le_add']
 apply le_trans (sub_le_sub le_rfl (M.balance_empty V hf s))
 rw [← telescope]
 exact sum_le_sum (fun i _ ↦ M.increment V hf s i)
variable [M.Sharp] (p:Page (M.game s (M.schedule V hf s)))
def share (b:r.Bin) (k:Blocks r) (e:Seed r):=
 𝔼 x,Trial.load (M:=M) V hf (b,k,e,x) s univ
def credit (b:r.Bin) (k:Blocks r):=
 min 1 (2/M.μ*((𝔼 e,M.share V hf s b k e)+(r.D+1)*r.ε))
lemma central_target {e d}
  (h : ∀ i y,(M.plan s (M.schedule V hf s) e p y i).roster =
   M.ref s ((M.schedule V hf s).byTime i y) (d i)) {x} (hx:M.Central p.bin x):
  M.target s (M.schedule V hf s) e p x=Trial.trail (p.bin,p.blocks,d,x) s (M.schedule V hf s):=by
 refine Trail.ext rfl (funext fun i ↦ ?_)
 rw [M.target_active s (M.schedule V hf s) e p (hx.active i),
  (M.plan s (M.schedule V hf s) e p x.1 i).target_central _ (hx i),h]
 rfl
omit hf in
lemma multiplier_nonneg:0≤2/M.μ:=div_nonneg (by norm_num) M.μ_pos.le
lemma page_le {e d}
  (h : ∀ i y,(M.plan s (M.schedule V hf s) e p y i).roster =
   M.ref s ((M.schedule V hf s).byTime i y) (d i)) (c:r.Cell):
  (M.scene V s (M.schedule V hf s) e p).Q (M.slope s) c f ≤
   2/M.μ*(M.share V hf s p.bin p.blocks d+(r.D+1)*r.ε):=by
 rw [M.Q_eq,share]
 refine mul_le_mul_of_nonneg_left ?_ M.multiplier_nonneg
 apply le_trans _ (add_le_add le_rfl (M.central_loss p.bin c))
 rw [← expect_add_distrib]
 apply expect_le_expect; intro x _
 rw [Trial.load,Trial.weight]
 dsimp only [Trial.bin,Trial.pixel]
 by_cases hx:M.Central p.bin x
 · rw [ind_yes hx,ind_yes (hx.band c),endChord,M.central_target V hf s p h hx]
   exact le_add_of_nonneg_right (ind_nonneg _)
 rw [ind_no hx,zero_mul,zero_mul,zero_add]
 by_cases hb:M.Band p.bin c x
 · rw [ind_yes hb,ind_yes (And.intro hb hx),one_mul]
   have b:=Chord.value_bounds (M.end_le V s (M.schedule V hf s) e p x) (M.end_len ..) hf
   exact (mul_le_of_le_one_left b.1 (M.ξ_le _)).trans b.2
 rw [ind_no hb,zero_mul,zero_mul]
 exact ind_nonneg _
lemma credit_page (c:r.Cell):
  𝔼 e,(M.scene V s (M.schedule V hf s) e p).Q (M.slope s) c f≤M.credit V hf s p.bin p.blocks:=by
 apply le_min
 · exact e_bound (fun e ↦ M.Q_bound V s (M.schedule V hf s) e p c hf)
 obtain ⟨σ,h⟩:=M.realize s (M.schedule V hf s) p
 refine (expect_le_expect (fun e _ ↦ M.page_le V hf s p (h e) c)).trans ?_
 rw [← mul_expect,expect_add_distrib,Fintype.expect_const,
  Fintype.expect_equiv σ _ (M.share V hf s p.bin p.blocks) (fun _ ↦ rfl)]
lemma credit_ok:(M.issue V s (M.schedule V hf s)).Credit f (M.credit V hf s) where
 nonneg b k:=le_min zero_le_one (mul_nonneg M.multiplier_nonneg (add_nonneg
  (expect_nonneg (fun _ _ ↦ expect_nonneg (fun _ _ ↦ Trial.final_nonneg V hf _ s)))
  (mul_nonneg (by positivity) r.ε_pos.le)))
 le_one _ _:=min_le_left ..
 le p c:=M.credit_page V hf s p c
omit hf in
lemma slack_cost:
  2/M.μ*(r.D*(9*r.ε)+(r.D+1)*r.ε)≤r.slack:=by
 have:0<FACT r:=by linarith [one_fact r]
 have:=r.ε_pos
 calc
  _≤(4*FACT r)*(10*FACT r*r.ε):=by
   apply mul_le_mul _ _ (by positivity) (by positivity)
   · rw [div_le_iff₀ M.μ_pos]; linarith [M.one_μ]
   · nlinarith [D_fact r]
  _≤_:=by rw [slack_eq]; linear_combination 9960*(FACT r)^2*(le_of_lt r.ε_pos)
lemma credit_le:
  max ((𝔼 b,𝔼 k,M.credit V hf s b k)-f.trace/size (⊤:X)) 0 ≤
   2/M.μ*((∑ i,M.margin V hf s i)+(r.D+1)*r.ε):=by
 refine max_le (sub_le_iff_le_add'.mpr ?_) (mul_nonneg M.multiplier_nonneg (add_nonneg
  (sum_nonneg (fun _ _ ↦ M.margin_nonneg ..)) (mul_nonneg (by positivity) r.ε_pos.le)))
 calc
  _≤𝔼 b,𝔼 k,
    2/M.μ*((𝔼 e,M.share V hf s b k e)+(r.D+1)*r.ε):=
   expect_le_expect (fun _ _ ↦ expect_le_expect (fun _ _ ↦ min_le_right ..))
  _=2/M.μ*(M.balance V hf s univ+(r.D+1)*r.ε):=by
   simp only [← mul_expect,expect_add_distrib,Fintype.expect_const,balance,M.e_trial,share]
  _≤_:=by
   refine (mul_le_mul_of_nonneg_left (add_le_add (M.balance_le V hf s) le_rfl)
    M.multiplier_nonneg).trans ?_
   rw [add_assoc,mul_add,← mul_assoc,show 2/M.μ*(M.μ/2)=1 by
    field_simp [M.μ_pos.ne'],one_mul]
lemma excess_le:
  𝔼 s,max ((𝔼 b,𝔼 k,M.credit V hf s b k)-f.trace/size (⊤:X)) 0≤r.slack:=by
 refine (expect_le_expect (fun s _ ↦ M.credit_le V hf s)).trans (le_trans ?_ M.slack_cost)
 rw [← mul_expect,expect_add_distrib,Fintype.expect_const,expect_sum_comm]
 refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) M.multiplier_nonneg
 refine (sum_le_sum (fun i _ ↦ M.margin_bound V hf i)).trans ?_
 rw [sum_const,card_univ,card_ax r,nsmul_eq_mul]
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Round
open P2 SharedCat Primary
open Geo
variable {ι:Type} [LinearOrder ι] [Fintype ι]
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
lemma certificateImpl
  {r:Round ι}
  {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {s:Showcase I}
  (hr:r.Ok) (hk:r.slack≤1)
  (hg:g.Good r.W) (ht:r.tint=I.frac s.star)
  (qty : ∀ i,Showcase.qty ι r.N≤(s.low i).card)
  (inj : ∀ {c},c∈s.star → ∀ i,
   Set.InjOn (fun l ↦ l c) (s.low i:Set (I.Paint i)))
  (diff : ∀ {c},c∈s.star → ∀ i, ∀ l∈s.low i,s.high i c≠l c)
  {Accept:Stage r → Score X → Prop}
  (hA : ∀ (t:Stage r) (e:r.Band) (b j) (a:Blob I),
   s.Low a →
   a.B.x=r.nominal e+(r.center b j-1/2)*t.ℓ →
   a.B.len=t.ℓ →
   a.B.h=t.h →
   a.k=(fun i:ι => (t.v i)⁻¹) →
   Accept t ((g.simplex a).scale t.σ⁻¹)):
  r.Certificate Accept:=by
 let labels (i:ι):Label r i ↪ ↥(s.low i):=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
   rw [Fintype.card_fin,Fintype.card_coe]
   exact qty i))
 let V:Venue r I X:={
  g:=g
  good:=hg
  tint:=s.star
  tint_eq:=ht
  paint i l:=l.elim (s.high i) (fun k ↦ labels i k)
  inj hc i:=by
   rintro (_|l) (_|k) h
   · rfl
   · exact (diff hc i _ (labels i k).2 h).elim
   · exact (diff hc i _ (labels i l).2 h.symm).elim
   · exact congrArg some ((labels i).injective
      (Subtype.ext (inj hc i (labels i l).2 (labels i k).2 h))) }
 have acc (t) (a:Address r):Accept t ((V.film t a).scale t.σ⁻¹):=by
  obtain ⟨M,_⟩:=mesh_exists hr hk 0
  have p:=M.band_placed t (a.label ⊥) a.bin a.center
  exact hA t (a.label ⊥) a.bin a.center (V.blob t a)
   ⟨rfl,fun i ↦ (labels i (a.label i)).2⟩
   p.x (p.len.trans (by rw [strip_len,one_mul])) (p.h.trans (mul_one _)) rfl
 intro δ hδ
 obtain ⟨M,sharp,approx⟩:=Mesh.focused V hr hk Accept acc δ hδ
 intro f low high
 let hf:UnitCost f:=⟨low,high⟩
 exact ⟨fun s ↦ M.issue V s (M.schedule V hf s),M.credit V hf,
  fun s ↦ M.issue_ok V s _ (approx s),fun s ↦ M.credit_ok V hf s,M.excess_le V hf⟩
end BSD.H.Restrict.Round
end CurveBSD
end
namespace CurveBSD.BSD.H.Restrict.Round
open P2 SharedCat Primary
variable {ι:Type} [LinearOrder ι] [Fintype ι]
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
lemma certificate
  {r:Round ι}
  {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {s:Showcase I}
  (hr:r.Ok) (hk:r.slack≤1)
  (hg:g.Good r.W) (ht:r.tint=I.frac s.star)
  (qty : ∀ i,Showcase.qty ι r.N≤(s.low i).card)
  (inj : ∀ {c},c∈s.star → ∀ i,
   Set.InjOn (fun l ↦ l c) (s.low i:Set (I.Paint i)))
  (diff : ∀ {c},c∈s.star → ∀ i, ∀ l∈s.low i,s.high i c≠l c)
  {Accept:Stage r → Score X → Prop}
  (hA : ∀ (t:Stage r) (e:r.Band) (b j) (a:Blob I),
   s.Low a →
   a.B.x=r.nominal e+(r.center b j-1/2)*t.ℓ →
   a.B.len=t.ℓ →
   a.B.h=t.h →
   a.k=(fun i:ι => (t.v i)⁻¹) →
   Accept t ((g.simplex a).scale t.σ⁻¹)):
  r.Certificate Accept:=by
 exact certificateImpl hr hk hg ht qty inj diff hA
end CurveBSD.BSD.H.Restrict.Round
noncomputable section
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2.Recenter.Aim
open CAT Filter Filter Topology CategoryTheory MonoidalCategory
variable {P:Places} {G:Rig} {S:HSystem P G} (w:Aim S) (v:P)
 {A B T:G}
lemma scale_d (t:ℝ) (A):S.h (scale t (w.d A))=0:=by
 rw [← scale_max,S.h_scale (le_max_right _ _),w.free,smul_zero]
lemma cool (A):Cool (S.solar A v) (w.d A):=by
 refine (w.dense A).mono ?_
 intro x hx
 obtain ⟨a,ha⟩:=WithTop.ne_top_iff_exists.mp (show S.h x≠⊤ from hx)
 refine ⟨a/P.weight v,fun t => ?_⟩
 rw [le_div_iff₀' (P.pos v), ← S.toSystem.Q_singleton, ← WithTop.coe_le_coe,ha]
 exact S.Q_le_h {v} (w.scale_d t A) x
def here:Wind S.gen where
 dir A:=asDir (w.d A)
 act e t:=by
  rw [asDir_flow,asDir_flow,plus_zero_left,plus_zero_left,Raw.act_scale,w.act]
 ten A B t:=by
  simp only [asDir_flow,plus_zero_left]
  rw [Raw.ten_scale,w.ten]
 blk l t:=by
  simp only [asDir_flow,plus_zero_left]
  rw [Raw.blk_scale,w.blk]
 centered A t:=by
  rw [asDir_flow,plus_zero_left]
  exact (w.centered A).scale t
def there:Wind (S.loc v) where
 dir A:=(S.solar A v).dir (w.d A)
 act e t:=by
  simp only [Solar.dir_flow,HeightSystem.solar_apply]
  rw [← S.R_act,Raw.act_scale,w.act]
 ten A B t:=by
  simp only [Solar.dir_flow,HeightSystem.solar_apply]
  rw [← S.R_ten,Raw.ten_scale,w.ten]
 blk l t:=by
  simp only [Solar.dir_flow,HeightSystem.solar_apply]
  rw [← S.R_blk,Raw.blk_scale,w.blk]
 centered A t:=by
  rw [Solar.dir_flow,HeightSystem.solar_apply,HeightSystem.centered_R]
  exact (w.centered A).scale t
lemma here_flow (x:S.gen.pt A) (t):
  w.here.flow x t=plus x (scale t (w.d A)):=rfl
lemma here_zero (t) (A):w.here.flow (0:S.gen.pt A) t=scale t (w.d A):=plus_zero_left _
lemma there_zero (t) (A):
  (w.there v).flow (0:(S.loc v).pt A) t=S.R v (scale t (w.d A)):=
 (S.solar A v).dir_flow ..
lemma here_speed (A):(w.here.dir A).speed=dist 0 (w.d A):=rfl
lemma there_speed (A):((w.there v).dir A).speed=dist 0 (w.d A):=
 (S.solar A v).dir_speed _
lemma h_flow (x:S.gen.pt A) (t):S.h (w.here.flow x t)≤S.h x:=by
 rw [here_flow]
 exact (S.h_plus ..).trans (by rw [w.scale_d,add_zero])
def through:w.here.coast.pt A → (w.there v).coast.pt A:=(w.cool v A).new
lemma continuous_through (A):Continuous (w.through v (A:=A)):=
 (w.cool v A).continuous_new
lemma through_dist (x y:w.here.coast.pt A):
  dist (w.through v x) (w.through v y)≤dist x y:=
 (w.cool v A).dist_new x y
lemma through_norm (x:w.here.coast.pt A):
  dist 0 (w.through v x)=dist 0 x:=
 (w.cool v A).norm_new x
lemma through_tau (a) (x:w.here.coast.pt A):
  w.through v ((w.here.tau A).shift a x) =
   ((w.there v).tau A).shift a (w.through v x):=
 (w.cool v A).new_long a x
lemma agree (x:S.gen.pt A)
  (h : ∀ s,0<s →
   dist 0 ((w.there v).ride 0 (S.R v (scale s x)))=dist 0 (S.R v (scale s x))):
  (w.there v).ride 0 (S.R v x)=w.through v (w.here.ride 0 x):=
 (w.cool v A).agree _ _ x h
def step (x:S.gen.pt A) (t:ℝ):=(S.solar A v).step (w.d A) t x
lemma step_eq (x:S.gen.pt A) (t):
  w.step v x t=((S.solar A v).dir x).flow ((w.there v).flow 0 t) 1:=by
 rw [there_zero]
 rfl
lemma step_act (e:A ≅ B) (x:S.gen.pt A) (t):
  (Device.act _ e (w.step v x t))=w.step v ((Device.act _ e x)) t:=by
 rw [step_eq,step_eq,flowing_act e (E:=(S.solar B v).dir ((Device.act _ e x))),
  (w.there v).act_flow,Raw.act_zero]
 intro u
 simp only [Solar.dir_flow,HeightSystem.solar_apply]
 rw [← S.R_act,Raw.act_scale]
lemma step_ten (x:S.gen.pt A) (y:S.gen.pt B) (t):
  (Device.ten _ (w.step v x t) (w.step v y t))=w.step v ((Device.ten _ x y)) t:=by
 rw [step_eq,step_eq,step_eq,flowing_ten (F:=(S.solar _ v).dir ((Device.ten _ x y))),
  (w.there v).ten_flow,Raw.ten_zero_zero]
 intro u
 simp only [Solar.dir_flow,HeightSystem.solar_apply]
 rw [← S.R_ten,Raw.ten_scale]
lemma step_blk (l:SumFrame A B T) (x:S.gen.pt A) (y:S.gen.pt B) (t):
  (Raw.blk _ l (w.step v x t) (w.step v y t))=w.step v (Raw.blk _ l x y) t:=by
 rw [step_eq,step_eq,step_eq,flowing_blk l (F:=(S.solar T v).dir (Raw.blk _ l x y)),
  (w.there v).blk_flow,Raw.blk_zero]
 intro u
 simp only [Solar.dir_flow,HeightSystem.solar_apply]
 rw [← S.R_blk,Raw.blk_scale]
lemma step_shift (a) (x:S.gen.pt A) (t):
  shift a (w.step v x t)=w.step v (shift a x) t:=by
 rw [step_eq,step_eq]
 have h (s : ℝ) (hs : 0 ≤ s) :
   ((S.solar A v).dir (shift a x)).flow 0 s =
    shift (s*a) (((S.solar A v).dir x).flow 0 s):=by
  rw [Solar.dir_flow,Solar.dir_flow,scale_shift hs,Solar.map_shift]
 rw [flow_shift_dir _ _ a 0 h _ zero_le_one,one_mul]
lemma rep (x:S.gen.pt A):(w.there v).Rep (w.through v (w.here.ride 0 x)) (w.step v x):=by
 have e:w.through v (w.here.ride 0 x)=(w.cool v A).gamma x:=
  (w.cool v A).new_enter x
 rw [e]
 exact (w.cool v A).rep_gamma x
lemma through_act (e:A ≅ B) (x:w.here.coast.pt A):
  (Device.act _ e (w.through v x))=w.through v ((Device.act _ e x)):=by
 refine w.here.ind (A:=A) (P:=fun x => Device.act _ e (w.through v x)=w.through v (Device.act _ e x)) x ?_ ?_
 · exact Wind.closed_comm (w.here.coast.continuous_act e) ((w.there v).coast.continuous_act e)
    (w.continuous_through v A) (w.continuous_through v B)
 intro a x
 rw [← Wind.tau_pi,through_tau,Wind.tau_act,Wind.tau_act,
  through_tau, ← Wind.ride_act]
 exact congrArg _ (((w.rep v x).act e).eq (w.rep v _) (w.step_act v e x))
lemma through_shift (t) (x:w.here.coast.pt A):
  shift t (w.through v x)=w.through v (shift t x):=by
 refine w.here.ind (A:=A) (P:=fun x => shift t (w.through v x)=w.through v (shift t x)) x ?_ ?_
 · exact Wind.closed_comm (f:=shift t) (g:=shift t) (Continuous.h2Shift continuous_id' (continuous_const (y:=t))) (Continuous.h2Shift continuous_id' (continuous_const (y:=t)))
    (w.continuous_through v A) (w.continuous_through v A)
 intro a x
 rw [← Wind.tau_pi,through_tau,Wind.tau_shift,Wind.tau_shift,
  through_tau, ← Wind.ride_shift]
 exact congrArg _ (((w.rep v x).shift t).eq (w.rep v _) (w.step_shift v t x))
lemma through_ten (x:w.here.coast.pt A) (y:w.here.coast.pt B):
  (Device.ten _ (w.through v x) (w.through v y))=w.through v ((Device.ten _ x y)):=by
 refine w.here.ind₂ (A:=A) (B:=B) (P:=fun x y => Device.ten _ (w.through v x) (w.through v y)=w.through v (Device.ten _ x y)) x y ?_ ?_
 · exact Wind.closed_comm₂ (w.here.coast.continuous_ten A B) ((w.there v).coast.continuous_ten A B)
    (w.continuous_through v A) (w.continuous_through v B) (w.continuous_through v _)
 intro a x y
 rw [← Wind.tau_pi, ← Wind.tau_pi _ a y,through_tau,through_tau,Wind.tau_ten,Wind.tau_ten,
  through_tau, ← Wind.ride_ten]
 exact congrArg _ (((w.rep v x).ten (w.rep v y)).eq (w.rep v _) (w.step_ten v x y))
lemma through_blk (l:SumFrame A B T) (x:w.here.coast.pt A) (y:w.here.coast.pt B):
  (Raw.blk _ l (w.through v x) (w.through v y))=w.through v (Raw.blk _ l x y):=by
 refine w.here.ind₂ (A:=A) (B:=B) (P:=fun x y => Raw.blk _ l (w.through v x) (w.through v y)=w.through v (Raw.blk _ l x y)) x y ?_ ?_
 · exact Wind.closed_comm₂ (w.here.coast.continuous_blk l) ((w.there v).coast.continuous_blk l)
    (w.continuous_through v A) (w.continuous_through v B) (w.continuous_through v T)
 intro a x y
 rw [← Wind.tau_pi, ← Wind.tau_pi _ a y,through_tau,through_tau,Wind.tau_blk,Wind.tau_blk,
  through_tau, ← Wind.ride_blk]
 exact congrArg _ (((w.rep v x).blk (w.rep v y) l).eq (w.rep v _) (w.step_blk v l x y))
abbrev harbor:HeightSystem P G where
 gen:=w.here.coast
 loc v:=(w.there v).coast
 R:=w.through
 dist_R:=w.through_dist
 norm_R:=w.through_norm
 R_shift _ _ _ _:=(w.through_shift ..).symm
 R_act _ _ _ _ _:=(w.through_act ..).symm
 R_ten _ _ _ _ _:=(w.through_ten ..).symm
 R_blk _ _ _ _ _ _ _:=(w.through_blk ..).symm
lemma defect_tau (a) (x y:w.here.coast.pt A):
  (w.harbor.solar A v).defect ((w.here.tau A).shift a x) y =
   (w.harbor.solar A v).defect x y:=
 Recenter.defect_tau (w.harbor.solar A v) (w.here.tau A) ((w.there v).tau A)
  (w.through_tau v) _ _ _
lemma J_lim (x:S.gen.pt A) {z:(w.there v).coast.pt A} {g} (hz:(w.there v).Rep z g):
  Tendsto (fun t => (S.solar A v).J x (g t)-(S.solar A v).J x (S.R v (scale t (w.d A))))
   (transverseFilter:Filter ℝ) (𝓝 ((w.harbor.solar A v).J (w.here.ride 0 x) z)):=by
 rw [Solar.J_def]
 let D:=(w.harbor.solar A v).dir (w.here.ride 0 x)
 have s:D.speed=dist 0 x:=(Solar.dir_speed ..).trans (w.here.norm_pi x)
 have r (t):D.flow 0 t=w.through v (w.here.ride 0 (scale t x)):=by
  rw [← w.here.scale_pi]
  exact Solar.dir_flow ..
 exact (w.cool v A).J_increment _ _ x D s r (z:=z) hz
lemma pair_lim (x:S.gen.pt A) {z:w.here.coast.pt A} {f} (hz:w.here.Rep z f):
  Tendsto (fun t => pair x (f t)-pair x (scale t (w.d A)))
   (transverseFilter:Filter ℝ) (𝓝 (pair (w.here.ride 0 x) z)):=
 pair_increment (w.d A) x (z:=z) hz
lemma defect_lim (x:S.gen.pt A) {z:w.here.coast.pt A} {f}
  (hz:w.here.Rep z f) (hv:(w.there v).Rep (w.through v z) (fun t => S.R v (f t))):
  Tendsto
   (fun t => (S.solar A v).defect x (f t)-(S.solar A v).defect x (scale t (w.d A)))
   (transverseFilter:Filter ℝ)
   (𝓝 ((w.harbor.solar A v).defect (w.here.ride 0 x) z)):=
 ((w.J_lim v x hv).sub (w.pair_lim x hz)).congr (fun t => by
  rw [Solar.defect,Solar.defect,HeightSystem.solar_apply,HeightSystem.solar_apply]
  ring)
lemma pi_test {X:Raw G} [X.Geo] (W:Wind X) (m:Test A):
  W.ride 0 (m.eval X)=m.eval W.coast:=by
 induction m <;> simp only [Test.eval_zero,Test.eval_shift,Test.eval_act,Test.eval_blk,
  Test.eval_ten,Wind.pi_zero,Wind.ride_shift,Wind.ride_act,Wind.ride_blk,Wind.ride_ten, *]
private lemma sh_flow {X:Raw G} [X.Geo] (W:Wind X) (a) (x:X.pt A) (t):
  W.flow (shift a x) t=shift a (W.flow x t):=
 flow_shift ..
lemma test_R (m:Test A) (t):
  S.R v (w.here.flow (m.eval S.gen) t)=(w.there v).flow (m.eval (S.loc v)) t:=by
 induction m with
 | zero A => rw [Test.eval_zero,Test.eval_zero,here_zero,there_zero]
 | shift _ _ h =>
   rw [Test.eval_shift,Test.eval_shift,sh_flow,sh_flow,S.R_shift,h]
 | act _ _ h =>
   rw [Test.eval_act,Test.eval_act,← Wind.act_flow,← Wind.act_flow,S.R_act,h]
 | blk _ _ _ h k =>
   rw [Test.eval_blk,Test.eval_blk,← Wind.blk_flow,← Wind.blk_flow,S.R_blk,h,k]
 | ten _ _ h k =>
   rw [Test.eval_ten,Test.eval_ten,← Wind.ten_flow,← Wind.ten_flow,S.R_ten,h,k]
lemma test_reps (m:Test A):
  (w.there v).Rep (w.through v (m.eval w.here.coast))
   (fun t => S.R v (w.here.flow (m.eval S.gen) t)):=by
 have e:w.through v (m.eval w.here.coast)=m.eval (w.there v).coast:=
  w.harbor.R_test v m
 rw [e, ← pi_test]
 exact ((w.there v).rep_pi _).congr (.of_forall fun t => (w.test_R v m t).symm)
lemma Q_lim (u:Finset P) (a) (x:S.gen.pt A) (m:Test A):
  Tendsto
   (fun t => S.Q u x (w.here.flow (m.eval S.gen) t)-S.Q u x (scale t (w.d A)))
   (transverseFilter:Filter ℝ)
   (𝓝 (w.harbor.Q u (w.here.ride a x) (m.eval w.here.coast))):=by
 simp only [HeightSystem.Q, ← Finset.sum_sub_distrib, ← mul_sub]
 refine tendsto_finsetSum _ (fun v _ => Tendsto.const_mul _ ?_)
 rw [← Wind.tau_pi,w.defect_tau v]
 exact w.defect_lim v x (by rw [← pi_test]; exact w.here.rep_pi _) (w.test_reps v m)
def Bound (y:w.harbor.gen.pt A) (c:ℝ):Prop:=
 ∃ (a:ℝ) (x:S.gen.pt A),w.here.ride a x=y∧S.h x ≤ ↑c
lemma admissible:w.harbor.Admissible w.Bound where
 test m:=⟨0,m.eval S.gen,pi_test w.here m,by rw [S.h_test,WithTop.coe_zero]⟩
 ten:=by
  rintro _ _ _ _ c d ⟨a,x,rfl,h⟩ ⟨b,y,rfl,k⟩
  refine ⟨min a b,(Device.ten _ (w.here.flow x (a-min a b)) (w.here.flow y (b-min a b))),?_,?_⟩
  · rw [Wind.ride_ten,w.here.ride_early x (min_le_left a b),w.here.ride_early y (min_le_right a b)]
  · rw [S.h_ten,WithTop.coe_add]
    exact add_le_add ((w.h_flow ..).trans h) ((w.h_flow ..).trans k)
 bound:=by
  rintro _ _ c ⟨a,x,rfl,h⟩ u m
  apply le_of_tendsto' (w.Q_lim u a x m)
  intro t
  have e:S.h (w.here.flow (m.eval S.gen) t)=0:=
   le_antisymm ((w.h_flow ..).trans_eq (S.h_test m)) (S.h_nonneg _)
  exact (sub_le_self _ (S.toSystem.Q_nonneg ..)).trans
   (WithTop.coe_le_coe.mp ((S.Q_le_h u e x).trans h))
lemma exists_height:
  ∃ h,w.harbor.Maximal h ∧ ∀ {A} (a) (x:S.gen.pt A),h (w.here.ride a x)≤S.h x:=by
 obtain ⟨h,b,c⟩:=w.admissible.exists_maximal
 exact ⟨h,b,fun a x => Cost.upper (fun _ he => c ⟨a,x,rfl,he.le⟩)⟩
abbrev port:HSystem P G where
 toSystem:=w.harbor
 h:=w.exists_height.choose
 maximal:=w.exists_height.choose_spec.1
lemma h_ride (a) (x:S.gen.pt A):w.port.h (w.here.ride a x)≤S.h x:=
 w.exists_height.choose_spec.2 a x
lemma port_dense (A):Dense {x:w.port.gen.pt A | w.port.h x≠⊤}:=by
 intro x
 refine w.here.ind x isClosed_closure ?_
 intro a y
 exact map_mem_closure (w.here.continuous_ride a A) (w.dense A y) (fun z hz =>
  ((w.h_ride a z).trans_lt (lt_top_iff_ne_top.2 hz)).ne)
lemma agree_still (h:((w.there v).dir A).speed=0) (x:S.gen.pt A):
  (w.there v).ride 0 (S.R v x)=w.through v (w.here.ride 0 x):=by
 apply agree
 intro s _
 rw [← Wind.pi_zero,Wind.still_dist _ h]
def retain {H:Rig} {U:HSystem P H} {c:ℝ}
  (f:U.Embedding S c) (h : ∀ A,w.d (f.F.obj A)=0):
  U.Embedding w.port c where
 F:=f.F
 cnt_obj:=f.cnt_obj
 gen:=w.here.retain f.gen (fun _ => by rw [here_speed,h,dist_self])
 loc v:=(w.there v).retain (f.loc v) (fun _ => by rw [there_speed,h,dist_self])
 map_R v _ x:=by
  change (w.there v).ride 0 ((f.loc v).map (U.R v x))=_
  rw [f.map_R]
  exact w.agree_still v (by rw [there_speed,h,dist_self]) (f.gen.map x)
 h_le x:=(w.h_ride 0 (f.gen.map x)).trans (f.h_le x)
end CurveBSD.BSD.H2.Recenter.Aim
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2.Recenter.Pin
open CAT CategoryTheory MonoidalCategory
open P2.Count (Scale)
open Functor.Monoidal
variable {P:Places} {G:Rig} {σ:Scale} (B:PRE P G σ)
abbrev heat (a:Label σ):=B.c none 1 a
lemma heat_unit:heat B (𝟙_ (Label σ))=0:=by
 apply Eq.symm
 rw [← dist_eq_zero]
 rw [heat,B.norm_c _ zero_le_one]
 simp
structure Token (A:G) where
 dir:B.gen.pt A
 pad:G
 lab:Label σ
 spec : ∃ e:pad ⊗ B.F.obj lab ≅ A,(Device.act _ e (((Device.ten _ 0 (heat B lab)))))=dir
namespace Token
variable {A A' D D':G}
def neutral (A:G):Token B A where
 dir:=0
 pad:=A
 lab:=𝟙_ _
 spec:=⟨(Iso.refl _ ⊗ᵢ (εIso B.F).symm) ≪≫ ρ_ _,by rw [heat_unit]; simp⟩
def label (a:Label σ):Token B (B.F.obj a) where
 dir:=heat B a
 pad:=𝟙_ _
 lab:=a
 spec:=⟨λ_ _,by simp⟩
variable {B}
lemma count (x:Token B A):cnt A=cnt x.pad:=by
 obtain ⟨e,_⟩:=x.spec
 rw [← cnt_iso e,cnt_tensor,B.count,mul_one]
lemma mu_heat (a b:Label σ):
  (Device.act _ (μIso B.F a b) (((Device.ten _ (heat B a) (heat B b)))))=heat B (a ⊗ b):=
 B.ten_c none (Set.mem_Ici.mpr zero_le_one) a b
def mul (x:Token B A) (y:Token B D):Token B (A ⊗ D) where
 dir:=(Device.ten _ x.dir y.dir)
 pad:=x.pad ⊗ y.pad
 lab:=x.lab ⊗ y.lab
 spec:=by
  obtain ⟨e,he⟩:=x.spec
  obtain ⟨f,hf⟩:=y.spec
  refine ⟨(Iso.refl _ ⊗ᵢ (μIso B.F _ _).symm) ≪≫ shuffle4 .. ≪≫ (e ⊗ᵢ f), ?_⟩
  rw [Device.act_trans,Device.act_trans,Device.act_tensor,Device.act_refl, ← mu_heat,
   Device.symm_act_act, ← B.gen.ten_zero_zero,Device.act_shuffle4,Device.act_tensor,he,hf]
def Same (x:Token B A) (y:Token B D):Prop:=
 Gd x.pad y.pad∧Nonempty (x.lab ≅ y.lab)
variable {x:Token B A} {x':Token B A'} {y:Token B D} {y':Token B D'}
lemma Same.refl (x:Token B A):x.Same x:=⟨.refl _,⟨.refl _⟩⟩
lemma Same.symm (h:x.Same y):y.Same x:=⟨h.1.symm,h.2.map Iso.symm⟩
lemma Same.trans (h:x.Same y) (k:y.Same x'):x.Same x':=
 ⟨h.1.trans k.1,h.2.map2 Iso.trans k.2⟩
lemma Same.mul (h:x.Same x') (k:y.Same y'):
  (x.mul y).Same (x'.mul y'):=⟨h.1.tensor k.1,h.2.map2 (· ⊗ᵢ ·) k.2⟩
lemma Same.act (h:x.Same y) (hc:cnt A=cnt D):
  ∃ e:A ≅ D,(Device.act _ e x.dir)=y.dir:=by
 obtain ⟨p,hp⟩:=x.spec
 obtain ⟨q,hq⟩:=y.spec
 obtain ⟨e⟩:=h.1.iso (by rw [← x.count,hc,y.count])
 obtain ⟨l⟩:=h.2
 have hl:(Device.act _ (B.F.mapIso l) (heat B x.lab))=heat B y.lab:=
  B.act_c none (Set.mem_Ici.mpr zero_le_one) l
 exact ⟨p.symm ≪≫ (e ⊗ᵢ B.F.mapIso l) ≪≫ q,by simp [← hp,hl,hq]⟩
def Arrow (x:Token B A) (y:Token B D) (f:A ⟶ D):Prop:=
 Raw.Carry x.dir f y.dir∧(x.Same y∨f=0)
lemma Same.iso (h:x.Same y) (e:A ≅ D) (he:(Device.act _ e x.dir)=y.dir):
  x.Arrow y e.hom∧y.Arrow x e.inv:=by
 have t:=Raw.trans e x.dir
 rw [he] at t
 exact ⟨⟨t.hom,.inl h⟩,⟨t.inv,.inl h.symm⟩⟩
end Token
open Token
def tags:Tags G.Ob where
 fiber:=Token B
 mul:=mul
 unit:=neutral B _
 ok:=Arrow
 id x:=⟨.id _,.inl (.refl x)⟩
 zero _ _:=⟨Raw.carry_zero ..,.inr rfl⟩
 comp h k:=by
  refine ⟨h.1.comp k.1,?_⟩
  rcases h.2 with h|rfl
  · rcases k.2 with k|rfl
    · exact .inl (h.trans k)
    · simp
  · simp
 add h k:=⟨h.1.add k.1,by rcases h.2 with h|rfl; exact .inl h; simpa using k.2⟩
 neg h:=⟨h.1.neg,h.2.imp_right (fun e => by simp [e])⟩
 tensor h k:=by
  refine ⟨h.1.tensor k.1,?_⟩
  rcases h.2 with h|rfl
  · rcases k.2 with k|rfl
    · exact .inl (h.mul k)
    · simp
  · simp
 assoc _ _ _:=Same.iso ⟨gd_iso (α_ _ _ _),⟨α_ _ _ _⟩⟩ _ (Device.act_assoc ..)
 left _:=Same.iso ⟨gd_iso (λ_ _),⟨λ_ _⟩⟩ _ (Raw.act_leftUnitor _)
 right _:=Same.iso ⟨gd_iso (ρ_ _),⟨ρ_ _⟩⟩ _ (Raw.act_rightUnitor _)
 braid x y:=(Same.iso (x:=x.mul y) (y:=y.mul x) ⟨gd_iso (β_ _ _),⟨β_ _ _⟩⟩ _ (Device.act_braid ..)).1
def liftOld:Tagged.Lift (tags B) (𝟭 G.Ob) where
 tag:=neutral B
 map_ok f:=by
  refine ⟨Raw.carry_origin ..,?_⟩
  by_cases h:f=0
  · exact .inr h
  · exact .inl ⟨gd_of_ne_zero h,⟨.refl _⟩⟩
def liftLabel:Tagged.Lift (tags B) B.F where
 tag:=label B
 map_ok {a b:Label σ} (f:a ⟶ b):=by
  let fi:a ≅ b:=⟨f,Groupoid.inv f,Groupoid.comp_inv f,Groupoid.inv_comp f⟩
  exact (Same.iso (x:=label B a) (y:=label B b) ⟨.refl _,⟨fi⟩⟩
   (B.F.mapIso fi) (B.act_c none (Set.mem_Ici.mpr zero_le_one) fi)).1
instance:(liftOld B).Strong where
 μ a b:=Same.iso (x:=(neutral B a).mul (neutral B b)) (y:=neutral B (a ⊗ b))
  ⟨.refl _,⟨λ_ _⟩⟩ (Iso.refl _)
  ((Device.act_refl ..).trans (B.gen.ten_zero_zero ..))
 ε:=Same.iso (.refl _) (Iso.refl _) (Device.act_refl ..)
instance:(liftLabel B).Strong where
 μ a b:=Same.iso (x:=(label B a).mul (label B b)) (y:=label B (a ⊗ b))
  ⟨gd_iso (λ_ _),⟨.refl _⟩⟩ (μIso B.F a b) (mu_heat a b)
 ε:=Same.iso (x:=neutral B (𝟙_ _)) (y:=label B (𝟙_ _))
  ⟨.refl _,⟨.refl _⟩⟩ (εIso B.F) ((B.gen.act_zero _).trans (heat_unit B).symm)
abbrev Reg:=Tagged (tags B)
abbrev pack (a:Label σ):G ⥤ Reg B:=
 (liftOld B).lift ⋙ tensorRight ((liftLabel B).lift.obj a)
variable {B}
lemma pack_cnt (a:Label σ) (p:G):
  cnt ((pack B a).obj p).obj=cnt p:=by
 change cnt (p ⊗ B.F.obj a)=_
 simp
abbrev token (x:Reg B):Token B x.obj:=x.tag
abbrev grade (x y:Reg B):=(token x).Same (token y)
lemma grade_pack (x:Reg B) {a:Label σ} {p:G}
  (hp:Gd (token x).pad p) (e:(token x).lab ≅ a):
  grade x ((pack B a).obj p):=
 ⟨hp.trans (gd_iso (ρ_ _).symm),⟨e ≪≫ (λ_ _).symm⟩⟩
lemma has_iso {x y:Reg B} (h:grade x y) (hc:cnt x.obj=cnt y.obj):
  Nonempty (x ≅ y):=
 let ⟨e,he⟩:=Same.act h hc
 ⟨Tagged.mkIso e (Same.iso h e he)⟩
private def legChange {C:Type} [Category C] [Preadditive C]
  {X Y T X' Y':C} (s:SumFrame X Y T) (e:X' ≅ X) (f:Y' ≅ Y):
  SumFrame X' Y' T where
 fst:=s.fst ≫ e.inv
 snd:=s.snd ≫ f.inv
 inl:=e.hom ≫ s.inl
 inr:=f.hom ≫ s.inr
 inl_fst:=by simp
 inl_snd:=by simp
 inr_fst:=by simp
 inr_snd:=by simp
 total:=by simp
lemma has_sum {x y:Reg B} (h:grade x y) : ∃ z,Nonempty (SumFrame x y z):=by
 obtain ⟨_,⟨s⟩⟩:=h.1.sum
 obtain ⟨e⟩:=has_iso (grade_pack x (.refl _) h.2.some)
  ((token x).count.trans (pack_cnt ..).symm)
 obtain ⟨f⟩:=has_iso (grade_pack y (.refl _) (.refl _))
  ((token y).count.trans (pack_cnt ..).symm)
 exact ⟨_,⟨legChange (s.image (pack B (token y).lab)) e f⟩⟩
variable (B)
def rig:Rig where
 Ob:=Reg B
 count x:=cnt x.obj
 pos' x:=cnt_pos x.obj
 mul' x y:=cnt_tensor x.obj y.obj
 unit':=cnt_unit G
 iso' e:=cnt_iso ((Tagged.forget _).mapIso e)
 rel:=grade
 equiv':=⟨fun _ => Same.refl _,Same.symm,Same.trans⟩
 single' x:=
  let ⟨_,hp,h⟩:=gd_bare (token x).pad
  ⟨_,grade_pack x hp (.refl _),(pack_cnt ..).trans h⟩
 sum' h:=
  let ⟨z,⟨s⟩⟩:=has_sum h
  ⟨z,(s.image (Tagged.forget _)).cnt_eq,⟨s⟩⟩
 has_iso':=has_iso
 nz' x h:=rig_id_ne_zero x.obj (congrArg Subtype.val h)
 sparse' f h:=f.2.2.resolve_right (fun e => h (Subtype.ext e))
def forget:rig B ⥤ G:=Tagged.forget _
instance:(forget B).Additive:=
 inferInstanceAs (Tagged.forget (tags B)).Additive
instance:(forget B).Braided:=
 inferInstanceAs (Tagged.forget (tags B)).Braided
def old:G ⥤ rig B:=(liftOld B).lift
instance:(old B).Additive:=inferInstanceAs (liftOld B).lift.Additive
instance:(old B).Braided:=inferInstanceAs (liftOld B).lift.Braided
def assign:Assignment (rig B) σ where
 F:=(liftLabel B).lift
 braided:=by exact (inferInstance:(liftLabel B).lift.Braided)
 count a:=B.count a
def d (x:rig B):B.gen.pt ((forget B).obj x):=(token x).dir
lemma carries {x y:rig B} (f:x ⟶ y):
  Raw.Carry (d B x) ((forget B).map f) (d B y):=f.2.1
lemma d_act {x y:rig B} (e:x ≅ y):
  (Device.act _ ((forget B).mapIso e) (d B x))=d B y:=
 (Raw.trans ..).unique ⟨carries B _,carries B _⟩
lemma d_blk {x y z:rig B} (s:SumFrame x y z):
  (Raw.blk _ ((s.image (forget B))) (d B x) (d B y))=d B z:=
 (Raw.split ..).unique ⟨carries B _,carries B _,carries B _,carries B _⟩
lemma d_free (x:rig B):B.h (d B x)=0:=by
 obtain ⟨e,he⟩:=(token x).spec
 change B.h (token x).dir=0
 rw [← he,B.h_act,B.h_ten,B.h_zero,heat,B.h_c (Set.mem_Ici.mpr zero_le_one),add_zero]
lemma d_centered (x:rig B):Centered (d B x):=by
 obtain ⟨e,he⟩:=(token x).spec
 change Centered (token x).dir
 rw [← he,centered_iff,Raw.vol_act,Raw.vol_ten,vol_zero,zero_add, ← centered_iff]
 exact B.centered_c _ (Set.mem_Ici.mpr zero_le_one) _
end CurveBSD.BSD.H2.Recenter.Pin
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2.Recenter
open CAT CategoryTheory MonoidalCategory
open P2.Count (Scale)
open Functor.Monoidal
variable {P:Places} {G:Rig} {σ:Scale}
lemma lower_height {H:Rig} {S:HeightSystem P H}
  (T:HSystem P G) (f:S.Embedding T.toSystem 1):
  ∃ h,S.Maximal h ∧ ∀ {A} (x:S.gen.pt A),h x≤T.h (f.gen.map x):=by
 have ha:S.Admissible (fun x a => T.h (f.gen.map x) ≤ ↑a):=by
  constructor
  · intro A m
    rw [f.gen.map_test,T.h_test,WithTop.coe_zero]
  · intro A D x y a b h k
    rw [f.gen.map_ten,T.h_act,T.h_ten,WithTop.coe_add]
    exact add_le_add h k
  · intro A x a h u m
    have eq:=f.Q_map u x (m.eval S.gen)
    rw [one_pow,one_mul,f.gen.map_test] at eq
    rw [← eq]
    exact WithTop.coe_le_coe.mp ((T.maximal.bound ..).trans h)
 obtain ⟨h,h₁,h₂⟩:=ha.exists_maximal
 exact ⟨h,h₁,fun _ => Cost.upper (fun _ he => h₂ he.le)⟩
namespace Pin
variable (B:PRE P G σ)
abbrev raw (X:Raw G):=X.pull (forget B)
lemma ten (X:Raw G) {a b:rig B}
  (x:(raw B X).pt a) (y:(raw B X).pt b):
  (Device.ten _ x y)=X.ten (A:=(forget B).obj a) (B:=(forget B).obj b) x y:=
 X.act_refl _
lemma label_ten (X:Raw G) {a b:Label σ}
  (x:B.point X a) (y:B.point X b):
  (assign B).ten (X:=raw B X) (A:=a) (C:=b) x y=B.ten x y:=by
 erw [Assignment.ten,ten]
 rfl
abbrev sys:=B.toSystem.pull (forget B)
abbrev emb:(sys B).Embedding B.toSystem 1:=
 B.toSystem.pullEmb (forget B) (fun _ => rfl)
abbrev asn:Assigned P (rig B) σ where
 toSystem:=sys B
 h:=(lower_height B.toHSystem (emb B)).choose
 maximal:=(lower_height B.toHSystem (emb B)).choose_spec.1
 toAssignment:=assign B
lemma h_le {A} (x:(asn B).gen.pt A):
  (asn B).h x≤B.h ((emb B).gen.map x):=
 (lower_height B.toHSystem (emb B)).choose_spec.2 x
lemma h_zero {A} (x:(asn B).gen.pt A) (h:B.h ((emb B).gen.map x)=0):
  (asn B).h x=0:=
 le_antisymm ((h_le B x).trans h.le) ((asn B).h_nonneg x)
def c : ∀ (j:Option P) (_:ℝ) (A),(asn B).st j A
 | none,t,A => B.c none t A
 | some v,t,A => B.c (some v) t A
lemma center (X:Raw G) (A:rig B) (x:(raw B X).pt A):
  Centered (X:=X) (A:=(forget B).obj A) x → Centered x:=
 ((X.pullEmb _).centered_map x).mp
abbrev launched:PRE P (rig B) σ where
 toAssigned:=asn B
 c:=c B
 c_zero
  | none => B.c_zero none
  | some v => B.c_zero (some v)
 coil
  | none => (B.coil none).induce (fun _ x => x) 1 one_pos
     (fun _ _ => (one_mul _).symm) (fun _ _ => rfl) (label_ten B B.gen) (fun _ _ _ => rfl)
  | some v => (B.coil (some v)).induce (fun _ x => x) 1 one_pos
     (fun _ _ => (one_mul _).symm) (fun _ _ => rfl) (label_ten B (B.loc v)) (fun _ _ _ => rfl)
 ray_c
  | none => B.ray_c none
  | some v => B.ray_c (some v)
 centered_c
  | none,ht,A => center B B.gen ((assign B).F.obj A) (B.c none _ A) (B.centered_c none ht A)
  | some v,ht,A => center B (B.loc v) ((assign B).F.obj A) (B.c (some v) _ A) (B.centered_c (some v) ht A)
 h_c ht A:=h_zero B _ (B.h_c ht A)
 R_c:=B.R_c
def course (hd : ∀ A:G,Dense {x:B.gen.pt A | B.h x≠⊤}):
  Course (launched B) where
 d:=d B
 act:=d_act B
 ten A T:=ten B B.gen (a:=A) (b:=T) _ _
 blk:=d_blk B
 centered A:=center B B.gen A (d B A) (d_centered B A)
 free A:=h_zero B _ (d_free B A)
 dense A:=(hd ((forget B).obj A)).mono (fun _ hx => ne_top_of_le_ne_top hx (h_le B (A:=A) _))
 label _:=rfl
def includeRaw (X:Raw G):X.Embedding (raw B X) (old B) 1 where
 pos:=one_pos
 map x:=x
 dist_map _ _:=(one_mul _).symm
 map_zero _:=rfl
 map_sup _ _:=rfl
 map_inf _ _:=rfl
 map_shift t x:=by rw [one_mul]; rfl
 map_act _ _:=rfl
 map_ten x y:=by
  erw [ten]
  exact (X.act_refl _).symm
 map_blk _ _ _:=rfl
abbrev includeOld:B.toHSystem.Embedding (launched B).toHSystem 1 where
 F:=old B
 cnt_obj _:=rfl
 gen:=includeRaw B B.gen
 loc v:=includeRaw B (B.loc v)
 map_R _ _ _:=rfl
 h_le {A} x:=by
  rw [one_pow,Real.toNNReal_one,one_smul]
  exact h_le B (A:=(old B).obj A) x
def start : ∀ (j:Option P) {A},B.st j A → (launched B).st j A
 | none,_,x => x
 | some _,_,x => x
variable (j:Option P) {A D:Label σ}
lemma start_dist (x y:B.st j A):
  dist (start B j x) (start B j y)=dist x y:=by cases j <;> rfl
lemma start_zero:start B j (0:B.st j A)=0:=by cases j <;> rfl
lemma start_centered (x:B.st j A):Centered x → Centered (start B j x):=by
 cases j with
 | none => exact center B B.gen ((assign B).F.obj A) x
 | some v => exact center B (B.loc v) ((assign B).F.obj A) x
lemma start_act (e:A ≅ D) (x:B.st j A):
  start B j (B.act e x)=(launched B).act e (start B j x):=by cases j <;> rfl
lemma start_ten (x:B.st j A) (y:B.st j D):
  start B j (B.ten x y)=(launched B).ten (start B j x) (start B j y):=by
 cases j with
 | none => exact (label_ten B B.gen x y).symm
 | some v => exact (label_ten B (B.loc v) x y).symm
lemma start_flow (x:B.st j A) (t):
  start B j ((B.hot j A).flow x t)=((launched B).hot j A).flow (start B j x) t:=by
 cases j <;> rfl
def prepend {H:Rig} {C:Anchored P H σ}
  (J:Journey (launched B) C):Journey B C where
 obeys
  | none,L,h => J.obeys none L ((emb B).gen.obeys h)
  | some v,L,h => J.obeys (some v) L (((emb B).loc v).obeys h)
 outDense:=J.outDense
 pi j _ x:=J.pi j (start B j x)
 pi_zero _ _:=by rw [start_zero,J.pi_zero]
 dist_le j _ x y:=(J.dist_le j _ _).trans (start_dist B j x y).le
 dist_limit j _ x y:=(J.dist_limit j (start B j x) (start B j y)).congr
  (fun _ => by rw [← start_flow, ← start_flow,start_dist])
 centered j _ _ h:=J.centered j (start_centered B j _ h)
 pi_act _ _ _ _ _:=by rw [start_act,J.pi_act]
 pi_ten _ _ _ _ _:=by rw [start_ten,J.pi_ten]
 pi_flow _ _ _ _ ht:=by rw [start_flow,J.pi_flow _ _ ht]
 pi_scale s x:=J.pi_scale s (start B none x)
 norm x:=J.norm (start B none x)
 height x:=(J.height (start B none x)).trans (h_le B _)
 pi_special x v h:=J.pi_special (start B none x) v h
lemma reduce (hd : ∀ A:G,Dense {x:B.gen.pt A | B.h x≠⊤})
  (h:Travel (course B hd)):
  ∃ (H:Rig) (C:Anchored P H σ),Nonempty (Recenter B C):=by
 obtain ⟨C,⟨J⟩,h⟩:=h
 obtain ⟨f⟩:=h (includeOld B) (fun _ => rfl)
 exact ⟨_,C,⟨prepend B J,f⟩⟩
end CurveBSD.BSD.H2.Recenter.Pin
end
namespace CurveBSD.BSD.H.Restrict.Prob.Libretto
section
open P2 SharedCat Geo Real MeasureTheory ProbabilityTheory Set
section Game
variable {k:ℕ} {g:Game k} (c:g.Candidate)
def terminal (p:g.Seat):Option (g.Bid p):=
 if h:c.1=p then some (h ▸ c.2) else none
lemma terminal_last:terminal c c.1=some c.2:=by simp [terminal]
lemma terminal_other {p} (h:p≠c.1):terminal c p=none:=by
 rw [terminal,dite_eq_right (Ne.symm h)]
lemma terminal_some (p:g.Seat) (b:g.Bid p):
  terminal c p=some b ↔ @Eq g.Candidate ⟨p,b⟩ c:=by
 constructor
 · intro h
   have he:p=c.1:=by
    by_contra k
    rw [terminal_other _ k] at h
    cases h
   subst p
   rw [terminal_last] at h
   cases h
   rfl
 · intro h
   subst c
   exact terminal_last _
lemma used_iff (p:g.Seat):p≤c.1 ↔ ∀ q<p,terminal c q=none:=by
 constructor
 · intro h q hq
   exact terminal_other _ (hq.trans_le h).ne
 · intro h
   by_contra! k
   simpa [terminal_last] using h _ k
lemma terminal_ext {c c':g.Candidate} (h : ∀ p,terminal c p=terminal c' p):
  c=c':=
 (terminal_some c' c.1 c.2).mp ((h _).symm.trans (terminal_last c))
private lemma active_iff (x:g.Slip) (p):
  x.active p ↔ terminal x.won p≠none∧x.play p=terminal x.won p:=by
 unfold Game.Slip.active
 cases x.play p with
 | none =>
   exact ⟨fun h => (by cases h),fun ⟨ne,e⟩ => (ne e.symm).elim⟩
 | some b =>
   change @some g.Candidate ⟨p,b⟩=some x.won ↔ _
   erw [Option.some.injEq]
   erw [← terminal_some]
   constructor
   · intro h
     simp [h]
   · exact fun h => h.2.symm
end Game
variable {ι:Type} [Fintype ι] {r:Round ι} {s:Stage r}
variable {X:Type} [CompleteLattice X] {u:Issue s.race X}
variable {n:ℕ}
section Drum
variable (u) (n)
def drum (i:WithBot ι) (p:(u.g i).Seat):Drum n ((u.g i).count p):=
 ⟨(u.g i).info p,r.ε,(r.N:ℝ)^3, ⌈(r.N:ℝ)^4/((u.g i).info p/n)⌉₊, r.ε_pos,by positivity⟩
abbrev Tape (i:WithBot ι) (p:(u.g i).Seat):=
 Drum.Tape n ((u.g i).count p)
abbrev Crew:=(i:WithBot ι) → (p:(u.g i).Seat) → Tape u n i p
abbrev Leaf:=u.Tag×Crew u n
end Drum
def cue (l:Leaf u n):Queue u n:=
 ⟨l.1,fun j i p => l.2 i p j⟩
abbrev endAt (l:Leaf u n) (i p):=terminal ((cue l).won i) p
abbrev Used (l:Leaf u n) (i p):=p≤((cue l).won i).1
lemma cue_active (l:Leaf u n) (i p j):
  (((cue l).page j).slip i).active p ↔ j∈Drum.active (endAt l i p) (l.2 i p):=by
 rw [active_iff,Drum.active,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
 rfl
def fare (tag:u.Tag) (i) (p) (z:Tape u n i p):=
 if p≤(tag.2.2 i).1 then (drum u n i p).pay (terminal (tag.2.2 i) p) z
 else if z=fun _ => none then 1 else 0
lemma fare_nonneg (tag:u.Tag) (i p) (z:Tape u n i p):0≤fare tag i p z:=by
 unfold fare
 split
 · exact Drum.pay_nonneg ..
 · split <;> norm_num
abbrev ticket (l:Leaf u n) (i p):=fare l.1 i p (l.2 i p)
lemma ticket_used (l:Leaf u n) {i p} (hp:Used l i p):
  ticket l i p=(drum u n i p).pay (endAt l i p) (l.2 i p):=
 ite_eq_left hp
lemma ticket_unused (l:Leaf u n) {i p} (hp : ¬ Used l i p):
  ticket l i p=if l.2 i p=fun _ => none then 1 else 0:=
 ite_eq_right hp
def playlist (u:Issue s.race X) (n:ℕ):Playlist u n (Leaf u n) where
 queue:=cue
 price l:=s.net (cue l).cell * ∏ i, ∏ p,ticket l i p
 nonneg _:=mul_nonneg (s.net_nonneg _) (Finset.prod_nonneg fun _ _ =>
  Finset.prod_nonneg fun _ _ => fare_nonneg ..)
variable [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
structure SetUp (u:Issue s.race X) (n:ℕ):Prop where
 hr:r.Ok
 hs:r.slack≤1/2
 hu:u.Active
 large:s.T^10≤(n:ℝ)
 small:(n:ℝ)≤2*s.T^10
namespace SetUp
variable (h:SetUp u n)
include h
lemma ready (i):Ready s.race i (u.g i) r.slack:=
 let ⟨_,_,hu⟩:=h.hu
 hu.ready i
lemma gain:(r.N:ℝ)^2≤u.gain:=
 let ⟨_,_,hu⟩:=h.hu
 hu.gain
lemma drum_ready (i p):(drum u n i p).Ready s:=by
 have low:=(h.ready i).price_lower p
 refine ⟨h.hr,h.large,h.small,rfl,rfl,rfl,low,(h.ready i).price_upper p,?_⟩
 have hi:0≤(u.g i).info p:=(h.hr.T_pos s).le.trans low
 have hk:(1:ℝ)≤r.k:=by exact_mod_cast r.k_pos
 change ((u.g i).count p:ℝ)*r.ε≤(1-r.ε)*(u.g i).info p
 calc
  _≤((r.k:ℝ)-1)*(u.g i).info p*r.ε:=
   mul_le_mul_of_nonneg_right
    (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hk) hi)) r.ε_pos.le
  _=_:=by
   rw [Round.ε]
   have:(0:ℝ)<r.k:=by linarith only [hk]
   field_simp
private lemma win (tag:u.Tag) (i):
  r.ε*(1-r.ε)^3 ≤
   ∑ z:Tape u n i (tag.2.2 i).1,fare tag i _ z:=by
 simpa only [fare,ite_eq_left le_rfl,terminal_last] using
  (h.drum_ready i (tag.2.2 i).1).success (tag.2.2 i).2
private lemma other (tag:u.Tag) (i) (P:Finset (u.g i).Seat)
  (hp : ∀ p∈P,p≠(tag.2.2 i).1):
  1-r.ε ≤ ∏ p∈P, ∑ z:Tape u n i p,fare tag i p z:=by
 let e:=exp (-(r.N:ℝ))
 have he:e≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr h.hr.N_pos.le)
 have size:(P.card:ℝ)≤(r.N:ℝ)^8:=by
  have:P.card≤r.N^8:=(Finset.card_le_univ P).trans (h.ready i).total_seats
  exact_mod_cast this
 calc
  _≤1-P.card*e:=by
   exact sub_le_sub_left ((mul_le_mul_of_nonneg_right size (exp_pos _).le).trans h.hr.seat_margin) _
  _≤(1-e)^P.card:=by
   rw [sub_eq_add_neg, ← mul_neg]
   exact one_add_mul_le_pow (by linarith only [he]) _
  _≤_:=by
   rw [← Finset.prod_const]
   refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr he) (fun p hmem => ?_)
   by_cases k:p≤(tag.2.2 i).1
   · simp only [fare,ite_eq_left k,terminal_other _ (hp p hmem)]
     exact (h.drum_ready i p).all_rejected
   · simpa [fare,k] using sub_le_self (1:ℝ) (exp_pos (-(r.N:ℝ))).le
private lemma axis (tag:u.Tag) (i):
  (1-r.slack)*r.ε ≤ ∏ p, ∑ z:Tape u n i p,fare tag i p z:=by
 have e:=r.ε_pos
 have a:=sub_nonneg.mpr r.ε_lt.le
 have v:0≤r.ε*(1-r.ε)^3:=by positivity
 calc
  _≤(1-r.ε)^4*r.ε:=by
   refine mul_le_mul_of_nonneg_right ?_ e.le
   rw [sub_eq_add_neg (1:ℝ) r.ε]
   refine le_trans ?_ (one_add_mul_le_pow (by linarith only [a]) _)
   push_cast
   linarith only [r.hundred_eps,e]
  _=(r.ε*(1-r.ε)^3)*(1-r.ε):=by ring
  _≤_:=by
   rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (tag.2.2 i).1)]
   exact mul_le_mul (h.win tag i)
    (h.other tag i _ fun _ hm => (Finset.mem_erase.mp hm).1)
    a (v.trans (h.win tag i))
private lemma ensemble (tag:u.Tag):
  ((1-r.slack)*r.ε)^r.D ≤ ∑ z:Crew u n, ∏ i, ∏ p,fare tag i p (z i p):=by
 calc
  _ = ∏ _:WithBot ι,(1-r.slack)*r.ε:=by
   rw [Finset.prod_const,Finset.card_univ]
   change _=_^Fintype.card (Option ι)
   simp [Round.D,Nat.card_eq_fintype_card]
  _ ≤ ∏ i, ∏ p, ∑ z:Tape u n i p,fare tag i p z:=
   Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by linarith only [h.hs]) r.ε_pos.le)
    (fun i _ => h.axis tag i)
  _ = ∏ i, ∑ z:((p:_) → Tape u n i p), ∏ p,fare tag i p (z p):=
   Finset.prod_congr rfl fun i _ => Fintype.prod_sum _
  _=_:=Fintype.prod_sum _
omit h in
private lemma fiber {A B:Type} [Fintype A] [Fintype B]
  (a:A) [DecidablePred (fun p:A×B => p.1=a)] (f:A×B → ℝ):
  ∑ l with l.1=a,f l = ∑ b,f (a,b):=by
 rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_eq_single a]
 · simp
 · intro t _ ne
   simp [ne]
 · simp
lemma rich:(playlist u n).Rich:=by
 intro tag
 erw [fiber]
 change _ ≤ ∑ z:Crew u n,s.net tag.2.1 * ∏ i, ∏ p,fare tag i p (z i p)
 rw [← Finset.mul_sum,mul_comm]
 exact mul_le_mul_of_nonneg_left (h.ensemble tag) (s.net_nonneg _)
end SetUp
end
section
open P2 SharedCat Geo Real MeasureTheory ProbabilityTheory Set
variable {ι:Type} [Fintype ι] {r:Round ι} {s:Stage r}
variable {X:Type} [CompleteLattice X] {u:Issue s.race X}
variable {n:ℕ}
abbrev Pair (u:Issue s.race X):=Σ i,(u.g i).Seat
def near (u:Issue s.race X) (b:r.Bin) (c:r.Cell):=
 {_z | r.Safe c}∩{z:ℝ | |z-(u.intercept+u.gain*r.center b c)| ≤ r.N}
lemma meas_near (u:Issue s.race X) (b c):MeasurableSet (near u b c):=
 (MeasurableSet.const _).inter (measurableSet_le (by fun_prop) measurable_const)
def choice (u:Issue s.race X) (b:r.Bin) := ⋃ c,near u b c
lemma meas_choice (u:Issue s.race X) (b):MeasurableSet (choice u b):=
 MeasurableSet.iUnion (meas_near _ _)
variable {K:Type} [Fintype K] (e:u.Seed) (d:Deck X K n)
section Scene
variable (l:Leaf u n)
abbrev footprint:=(cue l).feet e d
abbrev probes (i p):=listen ((cue l).probe e d i p)
abbrev reads:=listen ((cue l).read e d)
abbrev pilot:=(cue l).pilot e d
def seatEvent (i) (p:(u.g i).Seat):Set (Fin n → ℝ):=
 if Used l i p then (drum u n i p).event (endAt l i p) (l.2 i p)
 else if l.2 i p=fun _ => none then univ else ∅
def centerEvent:=
 (pilot e d l ⁻¹' near u (cue l).bin (cue l).cell) ∩
 (reads e d l ⁻¹' wins (cue l).cell)
def action:=
 ⋂ j:Pair u,probes e d l j.1 j.2 ⁻¹' seatEvent l j.1 j.2
def scene:=
 centerEvent e d l∩action e d l
lemma meas_seatEvent (i p):MeasurableSet (seatEvent l i p):=by
 unfold seatEvent
 split
 · exact Drum.meas_event ..
 · split <;> simp
lemma meas_center:MeasurableSet (centerEvent e d l):=
 ((meas_near ..).preimage (by fun_prop)).inter
  ((measurable_wins ..).preimage (by fun_prop))
lemma meas_action:MeasurableSet (action e d l):=
 MeasurableSet.iInter fun _ => (meas_seatEvent ..).preimage (by fun_prop)
lemma meas_scene:MeasurableSet (scene e d l):=
 (meas_center ..).inter (meas_action ..)
variable {l e d} {x:K → ℝ} (hx:x∈scene e d l)
include hx
lemma mem_choice:pilot e d l x∈choice u (cue l).bin:=
 mem_iUnion.mpr ⟨_,hx.1.1⟩
lemma mem_wins:reads e d l x∈wins (cue l).cell:=hx.1.2
lemma mem_seatEvent (i p):probes e d l i p x∈seatEvent l i p:=
 mem_iInter.mp hx.2 ⟨i,p⟩
lemma mem_used {i p} (hp:Used l i p):
  probes e d l i p x∈(drum u n i p).event (endAt l i p) (l.2 i p):=by
 simpa only [seatEvent,ite_eq_left hp] using mem_seatEvent hx i p
lemma mem_unused {i p} (hp : ¬ Used l i p):l.2 i p=fun _ => none:=by
 by_contra hne
 simpa [seatEvent,hp,hne] using mem_seatEvent hx i p
end Scene
section
variable [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
namespace SetUp
variable (h:SetUp u n)
include h
lemma dep_reads (l):DependsOn (reads e d l) (footprint e d l):=
 fun _ _ he => funext fun c => (cue l).read_dep e d h.hu c he
lemma dep_probes (l i p):DependsOn (probes e d l i p) (footprint e d l):=
 fun _ _ he => funext fun j => (cue l).probe_dep e d h.hu i p j he
lemma dep_scene (l):DependsOn (· ∈ scene e d l) (footprint e d l):=by
 intro x y he
 have hp:pilot e d l x=pilot e d l y:=(cue l).pilot_dep e d h.hu he
 simp only [scene,action,centerEvent,mem_inter_iff,mem_iInter,mem_preimage,hp,
  h.dep_reads e d l he,h.dep_probes e d l _ _ he]
lemma choice_unique {z:ℝ} {b b'} (hb:z∈choice u b) (hb':z∈choice u b'):
  b=b':=by
 obtain ⟨c,hc⟩:=mem_iUnion.mp hb
 obtain ⟨c',hc'⟩:=mem_iUnion.mp hb'
 simp only [near,mem_inter_iff,Set.mem_ofPred] at hc hc'
 have hx:=abs_le.mp hc.2
 have hy:=abs_le.mp hc'.2
 rcases lt_trichotomy b b' with lt|eq|lt
 · linarith only [hx,hy,h.hr.pilot_sep h.gain lt hc.1 hc'.1]
 · exact eq
 · linarith only [hx,hy,h.hr.pilot_sep h.gain lt hc'.1 hc.1]
end SetUp
end
section Price
variable (l:Leaf u n)
private def tokens:ℝ := ∏ i, ∏ p,ticket l i p
private lemma tokens_nonneg:0≤tokens l:=
 Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => fare_nonneg ..
private abbrev last (i):=((cue l).won i).1
private abbrev winRun (i):=
 Drum.active (endAt l i (last l i)) (l.2 i (last l i))
private def echo:Form K:=
 s.T⁻¹ • ∑ i, ∑ j∈winRun l i,(cue l).probe e d i (last l i) j
private def cost (i):=(drum u n i (last l i)).cost (winRun l i)
private def β:=(∑ i,2*cost l i)/s.T^2
private lemma tail {N:ℝ} (hn:10≤N)
  (μ:Measure (K → ℝ)) [IsGaussian μ] (Z:Form K) (vz:cvs μ Z Z≤1):
  μ.real {x | ¬ |Z x-avg μ Z| ≤ N}≤2*exp (-(2*N)):=by
 have one (Y:Form K) (vy:cvs μ Y Y≤1):
   μ.real {x | N<Y x-avg μ Y}≤exp (-(2*N)):=by
  apply chernoff μ ((4:ℝ)•Y) (measurableSet_lt measurable_const (by fun_prop))
  intro x hx
  change N<Y x-avg μ Y at hx
  simp only [cg,map_smul,smul_apply,smul_eq_mul]
  linarith only [vy,hn,hx]
 rw [two_mul]
 refine le_trans ?_ (add_le_add (one Z vz) (one (-Z) (by simpa)))
 refine le_trans ?_ (measureReal_union_le ..)
 refine measureReal_mono fun x hx => ?_
 simp only [mem_union,Set.mem_ofPred,map_neg,neg_apply]
 by_contra! he
 exact hx (abs_le.mpr ⟨by linarith only [he.2],he.1⟩)
variable [LinearOrder ι] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {l e d} {μ:Measure (K → ℝ)} [IsGaussian μ]
variable (h:SetUp u n) (P:(cue l).Portrait e d μ)
include h
include P
section Factor
variable {W:Form K}
variable (proj : ∀ i p j,cvs μ ((cue l).probe e d i p j) ((cue l).key e d) =
  cvs μ ((cue l).probe e d i p j) W)
include proj
private lemma seat_price (i p):
  ticket l i p=(shift μ (s.T•W)).real (probes e d l i p ⁻¹' seatEvent l i p):=by
 by_cases hp:Used l i p
 · rw [ticket_used l hp, ← map_measureReal_apply (by fun_prop) (meas_seatEvent ..),
    seatEvent,ite_eq_left hp]
   refine Drum.pay_eq _ (h.drum_ready i p).nonneg _ _ _ ?_ ?_
   · intro j
     unfold probes
     rw [avg_listen,avg_shift,P.centered,zero_add,map_smul,smul_apply,cvs_comm,smul_eq_mul,
      ← proj,Queue.key,P.probe_read]
     rw [mul_div_assoc]
     classical
     exact if_congr (cue_active ..) rfl rfl
   · intro j j'
     unfold probes
     rw [cvs_listen,cvs_shift,P.probe_diag i p hp,mul_div_assoc]
     rfl
 · rw [ticket_unused l hp,seatEvent,ite_eq_right hp]
   split <;> simp
private lemma factor {A} (ma:MeasurableSet A):
  (shift μ (s.T•W)).real ((pilot e d l ⁻¹' A)∩action e d l) =
   (shift μ (s.T•W)).real (pilot e d l ⁻¹' A)*tokens l:=by
 rw [tokens,← Fintype.prod_sigma']
 simp_rw [seat_price h P proj]
 refine real_listen_and_prod _ (κ:=fun _:Pair u => Fin n)
  (X:=fun x => (cue l).probe e d x.1 x.2)
  (Y:=fun _:Unit => pilot e d l)
  (A:=fun x => seatEvent l x.1 x.2)
  ?_ ?_ (fun _ => meas_seatEvent ..)
  (ma.preimage (measurable_pi_apply ()))
 · intro i j ne a b
   rw [cvs_shift]
   exact P.probe_pair ne a b
 · intro _ i j
   rw [cvs_shift,cvs_comm]
   exact P.probe_pilot ..
end Factor
private lemma miss (z:ℝ) (safe:r.Safe (cue l).cell):
  μ.real ((reads e d l ⁻¹' s.hit z (cue l).cell) ∩
   ((pilot e d l ⁻¹' (near u (cue l).bin (cue l).cell)ᶜ)∩action e d l)) ≤
    exp (-z)*(s.q*exp (-(r.N:ℝ)))*tokens l:=by
 let A:=(near u (cue l).bin (cue l).cell)ᶜ
 let Z:=pilot e d l
 let key:=(cue l).key e d
 let w:=s.T•key
 let ν:=shift μ w
 have ma:=(meas_near u (cue l).bin (cue l).cell).compl
 have vz:cvs ν Z Z≤1:=(cvs_shift ..).le.trans P.pilot_var
 have mz:avg ν Z=u.intercept+u.gain*r.center (cue l).bin (cue l).cell:=by
  unfold ν w
  rw [avg_shift,P.centered,zero_add,map_smul,smul_apply,smul_eq_mul,cvs_comm]
  exact P.pilot_key
 have miss:ν.real (Z ⁻¹' A)≤2*exp (-(2*r.N)):=by
  have hn:(10:ℝ)≤r.N:=by linarith only [h.hr.cliff,h.hr.steps]
  have k:=tail hn ν Z vz
  rw [mz] at k
  refine le_trans ?_ k
  refine measureReal_mono ?_
  intro x hx h
  exact hx ⟨safe,h⟩
 have key_var:cvs μ key key=1:=(P.across _ _).trans (r.corr_self _)
 refine (real_le_shift μ w (a:=s.T^2/2+z)
  (((s.mhit ..).preimage (by fun_prop)).inter
   ((ma.preimage (by fun_prop)).inter (meas_action ..))) ?_).trans ?_
 · intro x hx
   have hy:s.cut z≤key x:=hx.1
   have he:=mul_le_mul_of_nonneg_left hy (h.hr.T_pos s).le
   rw [h.hr.T_mul_cut] at he
   simp [w,cg,key_var,P.centered]
   linarith only [he]
 · have fee:exp (-(s.T^2/2+z))*(2*exp (-(2*r.N))) ≤
      exp (-z)*(s.q*exp (-(r.N:ℝ))):=by
    rw [Stage.q]
    have:=h.hr.T_pos s
    refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
    simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
    linarith only [h.hr.steps,h.hr.cliff,h.hr.T_log s]
   refine le_trans ?_ (mul_le_mul_of_nonneg_right fee (tokens_nonneg l))
   rw [mul_assoc]
   apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
   refine (measureReal_mono inter_subset_right).trans ?_
   unfold w key
   rw [factor h P (fun _ _ _ => rfl) ma]
   exact mul_le_mul_of_nonneg_right miss (tokens_nonneg l)
omit [IsGaussian μ] in
private lemma project (i p j c):
  cvs μ ((cue l).probe e d i p j) ((cue l).read e d c) =
   cvs μ ((cue l).probe e d i p j) (echo e d l):=by
 apply mul_left_cancel₀ (h.hr.T_pos s).ne'
 rw [P.probe_read,echo,map_smul,smul_eq_mul,mul_inv_cancel_left₀ (h.hr.T_pos s).ne',
  map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
 swap
 · intro i' _ ne
   rw [map_sum]
   apply Finset.sum_eq_zero
   intro j' _
   exact P.probe_pair (fun eq => ne (congrArg Sigma.fst eq).symm) _ _
 rw [map_sum]
 classical
 rw [if_congr (cue_active l i p j) rfl rfl]
 by_cases hp:p=last l i
 · subst p
   simp [P.probe_diag i _ (le_refl _),winRun]
 · rw [endAt,terminal_other _ hp,Drum.active_none,ite_eq_right (Finset.notMem_empty _)]
   refine (Finset.sum_eq_zero ?_).symm
   intro j' _
   exact P.probe_pair (fun eq => hp (by simpa using eq)) _ _
omit [IsGaussian μ] P in
private lemma beta_aux (Z:Form K)
  (cov : ∀ i j,j∈winRun l i →
   s.T*cvs μ ((cue l).probe e d i (last l i) j) Z =
    2*(drum u n i (last l i)).drift):
  cvs μ Z (echo e d l)=β l:=by
 have pt:=h.hr.T_pos s
 rw [β,eq_div_iff (by positivity:s.T^2≠0),echo,map_smul,smul_eq_mul]
 rw [mul_comm,sq, ← mul_assoc,mul_inv_cancel_right₀ pt.ne',
  map_sum,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [map_sum,Finset.mul_sum,cost,Drum.cost,
  mul_left_comm, ← nsmul_eq_mul, ← Finset.sum_const]
 refine Finset.sum_congr rfl fun j hj => ?_
 rw [cvs_comm]
 exact cov i j hj
section
omit P
private lemma limits {x} (hx:x∈action e d l) (i):
  |2*cost l i| ≤ (r.N:ℝ)^5 ∧
  |(∑ j∈winRun l i,(cue l).probe e d i (last l i) j x)-2*cost l i| ≤ (r.N:ℝ)^5:=by
 have hh:=h.drum_ready i (last l i)
 let d₀:=drum u n i (last l i)
 let y:=probes e d l i (last l i) x
 have he:y∈seatEvent l i (last l i):=mem_iInter.mp hx ⟨_,_⟩
 rw [seatEvent,ite_eq_left (by exact le_refl _)] at he
 have eq:endAt l i (last l i)=some ((cue l).won i).2:=terminal_last _
 rw [eq] at he
 have se:=Drum.selected _ he
 rw [← eq,← winRun] at se
 have cp:0≤cost l i:=mul_nonneg (by positivity) hh.drift_pos.le
 have cb:cost l i≤(r.N:ℝ)^4+1:=
  le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr se.1) hh.drift_pos.le) hh.quota_high
 have lo:(r.N:ℝ)^3≤d₀.gain (winRun l i) y:=se.2.1
 have hi:d₀.gain (winRun l i) y≤(r.N:ℝ)^3+r.ε^3:=se.2.2
 have obs:(∑ j∈winRun l i,(cue l).probe e d i (last l i) j x) =
   d₀.gain (winRun l i) y+cost l i:=by
  rw [Drum.gain_eq,cost]
  rw [sub_add_cancel,Drum.solo,sum_apply]
  rfl
 have hn:10≤(r.N:ℝ):=by linarith only [h.hr.cliff,h.hr.steps]
 have pn:1≤(r.N:ℝ)^3:=one_le_pow₀ (by linarith only [hn])
 have pn':(r.N:ℝ)^3≤(r.N:ℝ)^4:=
  pow_le_pow_right₀ (by linarith only [hn]) (by decide)
 have pn'':10*(r.N:ℝ)^4≤(r.N:ℝ)^5:=by
  rw [pow_succ' _ 4]
  gcongr
 have pe:r.ε^3≤1:=pow_le_one₀ r.ε_pos.le r.ε_lt.le
 rw [obs,abs_le,abs_le]
 refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [cp,cb,lo,hi,pn,pn',pn'',pe]
private lemma small {x} (hx:x∈action e d l):
  β l≤1/(r.N:ℝ)^5 ∧ |echo e d l x-s.T*β l| ≤ 1/(r.N:ℝ)^5:=by
 have axes:Fintype.card (WithBot ι)=r.D:=by
  change Fintype.card (Option ι)=_
  simp [Round.D,Nat.card_eq_fintype_card]
 have pt:=h.hr.T_pos s
 have bound (f:WithBot ι → ℝ) (hf : ∀ i, |f i| ≤ (r.N:ℝ)^5):
   |∑ i,f i| ≤ 1/(r.N:ℝ)^5*s.T:=calc
  _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs ..
  _ ≤ ∑ _i:WithBot ι,(r.N:ℝ)^5:=Finset.sum_le_sum fun i _ => hf i
  _≤r.L*(r.N:ℝ)^5:=by
   rw [Finset.sum_const,Finset.card_univ,axes,nsmul_eq_mul]
   gcongr
   linarith only [h.hr.D_up]
  _≤_:=by
   have:=h.hr.L_pos
   have:=h.hr.N_pos
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   linarith only [h.hr.steps,h.hr.climb s]
 constructor
 · rw [β,div_le_iff₀ (by positivity)]
   refine ((le_abs_self _).trans (bound _ (fun i => (limits h hx i).1))).trans ?_
   gcongr
   exact le_self_pow₀ (h.hr.T_one s) (by decide)
 · have ident:
     echo e d l x-s.T*β l =
      ((∑ i, ∑ j∈winRun l i,(cue l).probe e d i (last l i) j x)
       - ∑ i,2*cost l i)/s.T:=by
    simp only [echo,β,smul_apply,smul_eq_mul,sum_apply]
    field_simp
   rw [ident,abs_div,abs_of_pos pt,div_le_iff₀ pt,← Finset.sum_sub_distrib]
   exact bound _ (fun i => (limits h hx i).2)
end
private lemma joint {z:ℝ} (hz : |z| ≤ log r.L):
  exp (-z)*(r.discount*(s.ticket (cue l).cell-s.q*exp (-(2*r.N))))*tokens l ≤
   μ.real ((reads e d l ⁻¹' (s.hit z (cue l).cell∩wins (cue l).cell)) ∩
    action e d l):=by
 let S:=(cue l).read e d
 let Z:=(1/2:ℝ)•(S 0+S ⊤)
 let Y:=echo e d l
 have hzv (c):cvs μ (S c) Z=r.baseV:=by
  rw [cvs_comm]
  simp only [Z,S,map_smul,map_add,smul_apply,add_apply,P.across,smul_eq_mul]
  linarith only [r.corr_end c]
 have hv:cvs μ Z Z=r.baseV:=by
  nth_rw 1 [show Z=(1/2:ℝ)•(S 0+S ⊤) from rfl]
  simp only [map_smul,map_add,smul_apply,add_apply,hzv,smul_eq_mul]
  ring
 have runCov (c i j) (hj:j∈winRun l i):
   s.T*cvs μ ((cue l).probe e d i (last l i) j) (S c) =
    2*(drum u n i (last l i)).drift:=by
  unfold S
  rw [P.probe_read,ite_eq_left ((cue_active ..).mpr hj),mul_div_assoc]
  rfl
 have hyc (c):cvs μ (S c) Y=β l:=beta_aux h _ (runCov c)
 have hy:cvs μ Z Y=β l:=by
  simp only [Z,map_smul,map_add,smul_apply,add_apply,hyc,smul_eq_mul]
  ring
 have hb:cvs μ Y Y=β l:=by
  refine beta_aux h _ (fun i j hj => ?_)
  unfold Y
  rw [← project h P i _ j 0]
  exact runCov 0 i j hj
 let J:=Option (Pair u×Fin n)
 let U:J → Form K:=Option.rec Y (fun a => (cue l).probe e d a.1.1 a.1.2 a.2)
 have orth (k c):cvs μ (U k) (S c)=cvs μ (U k) Y:=by
  cases k with
  | none => exact ((cvs_comm ..).trans (hyc c)).trans hb.symm
  | some a => exact project h P ..
 let A:Set (J → ℝ):=
  ⋂ p:Pair u,(fun x j => x (some (p,j))) ⁻¹' seatEvent l p.1 p.2
 have ma:MeasurableSet A:=MeasurableSet.iInter fun _ =>
  (meas_seatEvent ..).preimage (by fun_prop)
 have act:listen U ⁻¹' A=action e d l:=by
  unfold A
  rw [preimage_iInter]
  rfl
 let c:=(cue l).cell
 have hn:(10:ℝ)≤r.N:=by linarith only [h.hr.steps,h.hr.cliff]
 have probe:=Conditioning.probe P.centered hzv hv (show U none=Y from rfl)
  orth hy hb r.base_range hn ((s.mhit z c).inter (measurable_wins c)) ma
  (T:=s.T) (fun x hx => small h (show x∈action e d l by rw [← act]; exact hx))
 have fw:(shift μ (s.T•Y)).real (action e d l)=tokens l:=by
  simpa using (factor h P (W:=Y) (fun i p j => project h P ..) MeasurableSet.univ)
 rw [act,fw] at probe
 refine le_trans ?_ probe
 apply mul_le_mul_of_nonneg_right _ (tokens_nonneg l)
 have law:r.CenterLaw (μ.map (listen S)):=
  ⟨inferInstance,fun _ => (avg_listen ..).trans (P.centered _),
   fun _ _ => (cvs_listen ..).trans (P.across _ _)⟩
 have hz':=(h.hr.window hz).trans
  (le_self_pow₀ (n:=5) (by linarith only [hn]) (by decide))
 have low:=law.ticket_shift h.hr s hz' c
 rw [map_measureReal_apply (by fun_prop) (s.mgood ..)] at low
 refine le_trans ?_ (mul_le_mul_of_nonneg_right low (exp_pos _).le)
 rw [← mul_assoc,Round.discount,mul_right_comm (exp (-z-1/r.N)),← exp_add,← exp_add,
  show -z-1/r.N + -(1/r.N) = -z + -(2/r.N) by ring]
lemma paid {z:ℝ} (hz : |z| ≤ log r.L):
  exp (-z)*(playlist u n).price l ≤
   μ.real (scene e d l∩{x | s.cut z≤(cue l).key e d x}):=by
 change exp (-z)*(s.net (cue l).cell*tokens l)≤_
 rw [← mul_assoc,Stage.net]
 split
 swap
 · simp
 rename_i safe
 rw [max_def]
 split
 swap
 · simp
 rw [mul_sub,sub_mul,sub_le_iff_le_add]
 refine (joint h P hz).trans ?_
 refine le_trans ?_ (add_le_add le_rfl (miss h P z safe))
 refine le_trans ?_ (measureReal_union_le ..)
 refine measureReal_mono (fun x hx => ?_)
 by_cases hg:pilot e d l x∈near u (cue l).bin (cue l).cell
 · exact Or.inl ⟨⟨⟨hg,hx.1.2⟩,hx.2⟩,hx.1.1⟩
 · exact Or.inr ⟨hx.1.1,hg,hx.2⟩
end Price
end
end CurveBSD.BSD.H.Restrict.Prob.Libretto
end
