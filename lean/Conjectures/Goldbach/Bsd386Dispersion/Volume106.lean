import Conjectures.Goldbach.Bsd386Dispersion.Volume105
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2.Recenter
open CAT CategoryTheory MonoidalCategory Filter Filter Topology
open P2.Count (Scale)
variable {P:Places} {G:Rig} {σ:Scale}
namespace Wind
variable {X:Raw G} [X.Geo] (W:Wind X) (B:Assignment G σ)
 {A D:Label σ}
lemma ride_label_act (a) (e:A ≅ D) (x:B.point X A):
  W.ride a (B.act e x)=B.act e (W.ride a x):=
 W.ride_act ..
lemma ride_label_ten (a) (x:B.point X A) (y:B.point X D):
  W.ride a (B.ten x y)=B.ten (W.ride a x) (W.ride a y):=by
 rw [Assignment.ten,Assignment.ten,W.ride_act,W.ride_ten]
lemma label_ten_rep {x:B.point W.coast A} {y:B.point W.coast D} {f g}
  (hx:W.Rep x f) (hy:W.Rep y g):
  W.Rep (B.ten x y) (fun t => B.ten (f t) (g t)):=
 (hx.ten hy).act _
lemma shear_lim {x:B.point W.coast A} {y:B.point W.coast D} {f g}
  (hx:W.Rep x f) (hy:W.Rep y g) (p:Label.Map A D):
  Tendsto (fun t => displacement (X:=B.dev X) (f t) p (g t))
   (transverseFilter:Filter ℝ)
   (𝓝 (displacement (X:=B.dev W.coast) x p y)):=
 let h:=W.label_ten_rep B hx hy
 (h.act (B.F.mapIso (Label.S p))).dist_lim h
def candle (t:ℝ) (A):B.point W.coast A:=W.ride t 0
lemma candle_zero (A):W.candle B 0 A=0:=W.pi_zero _
lemma candle_spin (A) (t):
  (W.tau _).shift t 0=W.candle B t A:=
 W.tau_zero ..
lemma candle_ray (A):Ray (fun t => W.candle B t A) ((W.dir (B.F.obj A)).speed):=by
 intro s t _ _
 dsimp only
 rw [← W.candle_spin, ← W.candle_spin,Splitter.line,W.tau_speed]
lemma candle_centered (t) (A):Centered (W.candle B t A):=
 W.ride_centered _ centered_zero
lemma candle_coherent (t):
  Device.Coherent (X:=B.dev W.coast) (W.candle B t) where
 act {a b} e:=by
  change B.act e (W.candle B t a)=W.candle B t b
  rw [candle,← W.ride_label_act,B.act_zero]; rfl
 tensor a b:=by
  change W.candle B t (a ⊗ b)=B.ten (W.candle B t a) (W.candle B t b)
  unfold candle
  rw [← W.ride_label_ten,B.ten_zero_zero]
lemma coil (c:ℝ → (B.dev X).Family) (h:Device.Coil (Set.Ici 0) c)
  (hc : ∀ t,0≤t → ∀ A,W.flow 0 t=(c t A:B.point X A)):
  Device.Coil (X:=B.dev W.coast) Set.univ (W.candle B):=by
 have rep (a) (A):W.Rep (W.candle B a A) (fun t => c (t+a) A):=by
  apply (W.rep_ride a (0:B.point X A)).congr
  apply transverse_le
  filter_upwards [eventually_ge_atTop (-a)] with t ht
  exact hc _ (by linarith) A
 refine ⟨fun t _ => W.candle_coherent B t,?_,?_⟩
 · intro s u _ _ e A D g
   have k:=W.label_ten_rep B (rep s A) (rep u D)
   refine ((k.act (B.F.mapIso (Label.control g))).congr ?_).unique k
   apply transverse_le
   filter_upwards [eventually_ge_atTop (-u)] with t ht
   exact h.control (show 0≤t+s by linarith) (show 0≤t+u by linarith)
    (by linarith) g
 · intro s _ A D E p q x
   obtain ⟨f,hf⟩:=W.exists_rep (x:B.point W.coast A)
   apply le_of_tendsto_of_tendsto (W.shear_lim B hf (rep s E) _)
    ((W.shear_lim B hf (rep s D) p).const_mul 4)
   apply transverse_le
   filter_upwards [eventually_ge_atTop (-s)] with t ht
   exact h.ea _ (show 0≤t+s by linarith) p q (f t)
end Wind
structure Tile (B:PRE P G σ) (j:Option P) (Y:Raw G) [Y.Geo] where
 c (t:ℝ) (A):B.point Y A
 spin (A):Splitter (B.point Y A)
 pi {A}:B.st j A → B.point Y A
 c_zero (A):c 0 A=0
 coil:Device.Coil (X:=B.dev Y) Set.univ c
 ray_c (A):Ray (fun t => c t A) (√A.rate)
 centered_c (t A):Centered (c t A)
 spin_zero (A t):(spin A).shift t 0=c t A
 obeys (L:Law):(B.site j).Obeys L → Y.Obeys L
 pi_zero (A):pi (0:B.st j A)=0
 dist_le {A} (x y:B.st j A):dist (pi x) (pi y)≤dist x y
 dist_limit {A} (x y:B.st j A):
  Tendsto (fun t => dist ((B.hot j A).flow x t) ((B.hot j A).flow y t))
   atTop (𝓝 (dist (pi x) (pi y)))
 centered {A} {x:B.st j A}:Centered x → Centered (pi x)
 pi_act {A D} (e:A ≅ D) (x:B.st j A):
  pi (B.act e x)=B.act e (pi x)
 pi_ten {A D} (x:B.st j A) (y:B.st j D):
  pi (B.ten x y)=B.ten (pi x) (pi y)
 pi_flow {A} (x:B.st j A) {t} (ht:0≤t):
  pi ((B.hot j A).flow x t)=(spin A).shift t (pi x)
variable {B:PRE P G σ}
def tile_at (j) (W:Wind (B.site j))
  (h : ∀ A,W.dir (B.F.obj A)=B.hot j A):
  Tile B j W.coast where
 c:=W.candle B.toAssignment
 spin A:=W.tau (B.F.obj A)
 pi:=W.ride 0
 c_zero:=W.candle_zero _
 coil:=W.coil B.toAssignment _ (B.coil j) (fun t ht A => by
  rw [Wind.flow,h,B.hot_flow _ ht])
 ray_c A:=by
  rw [← B.hot_speed j, ← h]
  exact W.candle_ray ..
 centered_c:=W.candle_centered _
 spin_zero:=W.candle_spin _
 obeys _:=W.obeys
 pi_zero _:=W.pi_zero _
 dist_le _ _:=W.dist_ride_le ..
 dist_limit x y:=by
  rw [← h]
  exact W.dist_pi x y
 centered:=W.ride_centered 0
 pi_act:=W.ride_label_act _ 0
 pi_ten:=W.ride_label_ten _ 0
 pi_flow x _ ht:=by
  rw [← h]
  exact W.pi_flow x ht
namespace Course
variable (b:Course B)
lemma here_heat (A):b.here.dir (B.F.obj A)=B.hot none A:=by
 refine Direction.ext _ _ 0 (fun t ht => ?_)
 rw [B.hot_flow _ ht,B.c_eq_scale ht, ← b.label]
 exact b.here_zero ..
lemma there_heat (v:P) (A):(b.there v).dir (B.F.obj A)=B.hot (some v) A:=by
 refine Direction.ext _ _ 0 (fun t ht => ?_)
 rw [B.hot_flow _ ht, ← B.R_c,B.c_eq_scale ht, ← b.label]
 exact b.there_zero ..
def tile:(j:Option P) → Tile B j (b.port.site j)
 | none => tile_at none b.here b.here_heat
 | some v => tile_at (some v) (b.there v) (b.there_heat v)
lemma h_c (t) (A):b.port.h ((b.tile none).c t A)=0:=
 le_antisymm ((b.h_ride t (0:B.st none A)).trans_eq (B.h_zero _)) (b.port.h_nonneg _)
lemma R_c (v:P) (t) (A):
  b.port.R v ((b.tile none).c t A)=(b.tile (some v)).c t A:=by
 rw [← Tile.spin_zero, ← Tile.spin_zero]
 exact (b.through_tau v t (0:b.here.coast.pt (B.F.obj A))).trans
  (congrArg ((b.tile (some v)).spin A |>.shift t) (b.port.R_zero v _))
abbrev result:Anchored P G σ where
 toHSystem:=b.port
 toAssignment:=B.toAssignment
 c j:=(b.tile j).c
 c_zero j:=(b.tile j).c_zero
 coil j:=(b.tile j).coil
 ray_c j:=(b.tile j).ray_c
 centered_c j _ _:=(b.tile j).centered_c _
 h_c _:=b.h_c _
 R_c:=b.R_c
 spin j:=(b.tile j).spin
 spin_zero j:=(b.tile j).spin_zero
def journey:Journey B b.result where
 obeys j:=(b.tile j).obeys
 outDense:=b.port_dense
 pi j:=(b.tile j).pi
 pi_zero j:=(b.tile j).pi_zero
 dist_le j:=(b.tile j).dist_le
 dist_limit j:=(b.tile j).dist_limit
 centered j:=(b.tile j).centered
 pi_act j:=(b.tile j).pi_act
 pi_ten j:=(b.tile j).pi_ten
 pi_flow j:=(b.tile j).pi_flow
 pi_scale s x:=(b.here.scale_pi s x).symm
 norm x:=b.here.norm_pi x
 height x:=b.h_ride 0 x
 pi_special x v:=b.agree v x
lemma travel:Travel b:=
 ⟨b.result,⟨b.journey⟩,fun f h => ⟨b.retain f h⟩⟩
end Course
end CurveBSD.BSD.H2.Recenter
end
namespace CurveBSD.BSD.H2
open P2.Count (Scale)
lemma recenter {P:Places} {G:Rig} {σ:Scale} (B:PRE P G σ)
  (hd : ∀ A:G,Dense {x:B.gen.pt A | B.h x≠⊤}):
  ∃ (H:Rig) (C:Anchored P H σ),Nonempty (Recenter B C):=by
 exact Recenter.Pin.reduce B hd (Recenter.Pin.course B hd).travel
end CurveBSD.BSD.H2
noncomputable section
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device
open CAT
variable {G:Rig} {X Y:Raw G} {A Z W:G}
structure Watch (Y:Raw G) (A:G) where
 cost {Z:G}:Y.pt (A ⊗ Z) → WithTop ℝ
 cost_act {Z W:G} (e:Z ≅ W) (x):cost ((Device.act _ (A ◁ᵢ e) x))=cost x
 cost_pad {Z:G} (W:G) (x:Y.pt (A ⊗ Z)):cost (pad W x)=cost x
 best (Z:G):Y.pt (A ⊗ Z)
 best_iff {Z:G} (x):cost x≤cost (best Z) ↔ x=best Z
namespace Watch
variable (F:Watch Y A) {S:Allows G} (g:Growth S X Y)
lemma min_le (x:Y.pt (A ⊗ Z)):F.cost (F.best Z)≤F.cost x:=by
 rcases le_total (F.cost x) _ with h | h
 · rw [(F.best_iff x).mp h]
 · exact h
lemma cost_eq (e:Z ⊗ W ≅ W ⊗ Z)
  (x:Y.pt (A ⊗ Z)) (y:Y.pt (A ⊗ W))
  (h:(Device.act _ (slots A e) (((Device.ten _ x 0))))=(Device.ten _ y 0)):
  F.cost x=F.cost y:=by
 rw [slots,act_trans,act_trans,act_eq_iff] at h
 rw [← F.cost_pad W x, ← F.cost_pad Z y, ← F.cost_act e]
 exact congrArg F.cost h
include g in
lemma represent (ok:S.ok Z) (u:Y.pt (A ⊗ Z)):
  ∃ W,S.ok W ∧ ∃ x:X.pt (A ⊗ W),F.cost (g.map x)=F.cost u:=by
 obtain ⟨W,hW,x,h⟩:=g.owns u
 exact ⟨_,S.ten ok hW,(Device.act _ (α_ A Z W) x),by rw [g.map_act, ← h]; exact F.cost_pad ..⟩
private lemma dense {α:Type} [Nonempty α] (f:α → WithTop ℝ):
  ∃ a:ℕ → α, ∀ c,(∀ n,c≤f (a n)) → ∀ x,c≤f x:=by
 obtain ⟨b,hb⟩:=TopologicalSpace.exists_dense_seq (Set.range f)
 choose a ha using fun n => (b n).property
 refine ⟨a,fun c h x => ?_⟩
 exact hb.induction_on (p:=fun y => c≤y.val) ⟨f x,x,rfl⟩
  (isClosed_le continuous_const continuous_subtype_val)
  (fun n => (h n).trans_eq (ha n))
include g in
lemma joint (ha:Ample S X):
  ∃ W,S.ok W ∧ ∃ x:X.pt (A ⊗ W),
   ∀ Z,S.ok Z → ∀ u:Y.pt (A ⊗ Z),F.cost (g.map x)≤F.cost u:=by
 have:Nonempty {Z // S.ok Z}:=⟨_,S.unit⟩
 obtain ⟨Z,hZ⟩:=dense (fun Z:{Z // S.ok Z} => F.cost (F.best Z))
 choose W hW x hx using fun n => F.represent g (Z n).property (F.best (Z n))
 obtain ⟨T,hT,h⟩:=ha W hW
 obtain ⟨U,hU,y,hy⟩:=F.represent g hT (F.best T)
 refine ⟨U,hU,y,fun B hB u => ?_⟩
 rw [hy]
 refine le_trans (hZ _ ?_ ⟨B,hB⟩) (F.min_le u)
 intro n
 obtain ⟨e,k⟩:=h n
 obtain ⟨z,hz⟩:=k A (x n)
 rw [← hx n,F.cost_eq e _ (g.map z) (by simpa using congrArg g.map hz)]
 exact F.min_le _
include g in
lemma stabilizes (ha:Ample S X):
  ∃ u:Y.pt A, ∀ Z,S.ok Z → (Device.ten _ u 0)=F.best Z:=by
 obtain ⟨W,hW,x,h⟩:=F.joint g ha
 have k:Agree (g.map x) (g.map x):=by
  rw [Agree,slots,act_trans,act_trans,act_eq_iff]
  change (Device.act _ _ (pad W (g.map x)))=pad W (g.map x)
  refine Eq.trans ((F.best_iff _).mp ?_) ((F.best_iff _).mp ?_).symm
  · rw [F.cost_act,F.cost_pad]
    exact h _ (S.ten hW hW) _
  · rw [F.cost_pad]
    exact h _ (S.ten hW hW) _
 obtain ⟨u,hu⟩:=g.descends hW ((g.agree_map ..).mp k)
 refine ⟨u,fun Z hZ => (F.best_iff _).mp ?_⟩
 rw [F.cost_eq (β_ Z W) _ _ (Agree.cyl u Z W),hu]
 exact h Z hZ _
end Watch
variable {P:Places} (V:HSystem P G)
variable (T:Finset P) {ι:Type} [Fintype ι]
variable (z : ∀ v,(V.loc v).pt A) (f:ι → V.gen.pt A)
def cyl (Z:G):V.gen.pt (A ⊗ Z) → WithTop ℝ:=
 expenses P.weight (V.solar (A ⊗ Z)) V.h T (fun v => (Device.ten _ (z v) 0)) (fun i => (Device.ten _ (f i) 0))
lemma cyl_on (Z:G) (x:V.gen.pt A):
  cyl V T z f Z ((Device.ten _ x 0))=expenses P.weight (V.solar A) V.h T z f x:=by
 rw [cyl,V.expenses_ten,((V.isAR _).isExpense_expenses ..).zero]
 simp [HSystem.expectedVol]
private lemma objective_cyl (Z:G) (x:V.gen.pt A):
  objective (cyl V T z f Z) ((Device.ten _ x 0)) =
   objective (expenses P.weight (V.solar A) V.h T z f) x:=by
 rw [objective,objective,cyl_on, ← V.gen.ten_zero_zero A Z,dist_ten_right]
private def bill:Watch V.gen A where
 cost {Z}:=objective (cyl V T z f Z)
 cost_act {Z W} e x:=by
  simpa [cyl] using V.objective_act T (A ◁ᵢ e) (fun v => (Device.ten _ (z v) 0))
   (fun i => (Device.ten _ (f i) 0)) x
 cost_pad {Z} W x:=by
  have h:=objective_cyl V T (fun v => (Device.ten _ (z v) 0)) (fun i => (Device.ten _ (f i) 0)) W x
  unfold cyl at h
  rw [← V.objective_act T (α_ A Z W)] at h
  simpa [cyl,pad] using h
 best Z:=prox (cyl V T z f Z)
 best_iff {Z} x:=by
  have h:=((V.isAR (A ⊗ Z)).isExpense_expenses T
   (fun v => (Device.ten _ (z v) 0)) (fun i => (Device.ten _ (f i) 0))).cone
  unfold cyl
  rw [h.prox_value,h.objective_le_min_iff]
variable {S:Allows G} (g:Growth S X V.gen) (ha:Ample S X)
variable (hs : ∀ Z,cnt Z=1 → S.ok Z)
include g ha hs in
private lemma stable_prox (B:G):
  prox (cyl V T z f B) =
   (Device.ten _ (prox (expenses P.weight (V.solar A) V.h T z f)) 0):=by
 obtain ⟨u,hu⟩:=(bill V T z f).stabilizes g ha
 change ∀ Z,S.ok Z → (Device.ten _ u 0)=prox (cyl V T z f Z) at hu
 have eu:prox (expenses P.weight (V.solar A) V.h T z f)=u:=by
  have h:=V.prox_expenses_act T (ρ_ A) (fun v => (Device.ten _ (z v) 0)) (fun i => (Device.ten _ (f i) 0))
  have k:=hu _ S.unit
  unfold cyl at k
  rw [← k] at h
  simpa using h
 rw [eu]
 induction B using Rig.induction with
 | bare Z h => exact (hu Z (hs Z h)).symm
 | @sum B C D s hb hc =>
   unfold cyl at *
   have h:=V.prox_expenses_blk T (s.left A) (fun v => (Device.ten _ (z v) 0))
    (fun v => (Device.ten _ (z v) 0)) (fun i => (Device.ten _ (f i) 0)) (fun i => (Device.ten _ (f i) 0))
   rw [hb,hc] at h
   simpa only [← Raw.ten_blk,Raw.blk_zero] using h
private lemma threshold_cyl (B:G) (t:ℝ) (x:V.gen.pt A):
  (threshold t ((Device.ten _ x (0:V.gen.pt B)))).val=(Device.ten _ ((threshold t x).val) 0):=by
 have eq (n:ℝ):ramp n t ((Device.ten _ x (0:V.gen.pt B)))=(Device.ten _ (ramp n t x) 0):=by
  have k:=Raw.ten_scale n (shift (-t) x) (0:V.gen.pt B)
  simp [Raw.shift_ten] at k
  simp only [ramp,Raw.sup_ten,Raw.inf_ten,Raw.shift_ten,Raw.ten_zero_zero,k]
 apply tendsto_nhds_unique (tendsto_ramp ..)
 simp only [eq]
 exact ((isometry_ten_right A (0:V.gen.pt B)).continuous.tendsto _).comp (tendsto_ramp t x)
include g ha hs in
lemma growth_stable:Stable V where
 prox_ten {_} B T z {_} _ f:=stable_prox V T z f g ha hs B
 indicator {A} B T z {ι} _ f t:=by
  refine ⟨(threshold t (prox (expenses P.weight (V.solar A) V.h T z f))).val,
   Inds.isInd _,fun x hx => ?_⟩
  have h:=((V.isAR (A ⊗ B)).isExpense_expenses T
   (fun v => (Device.ten _ (z v) 0)) (fun i => (Device.ten _ (f i) 0))).opt_ind t x hx
  change cyl V T z f B (threshold t (prox (cyl V T z f B))).val +
   ↑(t*vol (threshold t (prox (cyl V T z f B))).val)≤_ at h
  rwa [stable_prox V T z f g ha hs B,threshold_cyl,cyl_on,Raw.vol_ten,
   vol_zero,add_zero] at h
open Filter Filter
lemma stabilize_impl (U:HSystem P G):
  ∃ (H:Rig) (V:HSystem P H),Stable V ∧
   (∀ L,U.gen.Obeys L → V.gen.Obeys L)∧Nonempty (U.Embedding V 1):=by
 obtain ⟨l,hl⟩ : ∃ l:Ultrafilter ℕ,(l:Filter ℕ)≤atTop:=⟨_,Ultrafilter.of_le _⟩
 let B:=HSystem.ul l (fun _ => U)
 have hr:Room (Allows.pi (fun _ => .bare G)) B.toSystem:=
  room_ul hl (fun _ _ => id) _
 obtain ⟨V,⟨c⟩⟩:=crown hr
 refine ⟨_,V,growth_stable V c.gen hr.gen pi_bare,fun L h =>
  c.law L (HSystem.obeys_ul (.of_forall fun _ => h)),
  ⟨(HSystem.ulDiag l U).trans c.embed (one_mul _).symm⟩⟩
end Stab
end CurveBSD.BSD.H2
end
namespace CurveBSD.BSD.H2
open CAT
variable {P:Places} {G:Rig}
lemma stabilize (S:HSystem P G):
  ∃ (H:Rig) (T:HSystem P H),Stable T ∧
   (∀ L,S.gen.Obeys L → T.gen.Obeys L) ∧
   Nonempty (S.Embedding T 1):=by
 exact Stab.stabilize_impl S
end CurveBSD.BSD.H2
section
open CategoryTheory
open CurveBSD CategoryTheory Filter
namespace CurveBSD.BSD.H.Model
open CurveBSD
open CAT CategoryTheory CategoryTheory H2 P2 Count Filter Filter SharedCat Slot
variable {σ:Scale} {F:Level} {G:Rig}
 {A:Anchored (places F) G σ} {Q:Bouquet A} {v:FPlace F}
structure Showing (R:Realm Q (CC σ)) (v:FPlace F) where
 s:Sketch A.toBurner v
 sel:s.Selected Q
namespace Showing
variable {R:Realm Q (CC σ)} (S:Showing R v)
variable {D E:CountCat σ}
variable (f g:Trace v.p D)
lemma mark_high {h:ℝ} (hh:0≤h) (hf:f.Cap h):
  A.send (A.c (some v) h (tag D)) (S.s.mark f):=by
 rw [← S.s.full f.dies hh]
 exact S.s.emits_id hf.forces
lemma exists_lift : ∃ y,(R.loc v D).view y=S.s.mark f:=by
 obtain ⟨_,hh,hf⟩:=f.exists_cap
 exact (R.loc v D).onto (S.sel f) (S.s.emits_self f)
  (S.s.emits_zero f) (S.mark_high f hh hf)
def render:(R.body D).L v:=(S.exists_lift f).choose
def rep:A.st (some v) ((CC σ).obj D).label:=S.s.mark f
lemma view_render:(R.loc v D).view (S.render f)=S.rep f:=
 (S.exists_lift f).choose_spec
lemma low:0≤S.render f:=by
 rw [← (R.loc v D).send_zero,S.view_render]
 simpa using! S.s.emits_zero f
lemma high {h:ℝ} (hh:0≤h) (hf:f.Cap h):
  S.render f ≤ shift h 0 := by
 rw [← (R.loc v D).c_send,S.view_render]
 exact S.mark_high f hh hf
lemma dist_sq:dist (S.render f) (S.render g)^2=f.energy g:=by
 rw [← (R.loc v D).view_dist,S.view_render,S.view_render]
 exact S.s.dist_mark _ _
lemma render_shift {h} (hh:0≤h):
  S.render (f.shift h)=shift h (S.render f):=by
 rw [← (R.loc v D).view_inj,S.view_render,Portal.view_shift,S.view_render]
 exact S.s.mark_shift_spin _ hh
lemma volume:vol (S.render f)=f.cost:=by
 rw [← (R.loc v D).coord_view,S.view_render]
 exact S.s.coord _
lemma mono (h:f.Forces g):S.render g≤S.render f:=by
 rw [← (R.loc v D).view_send,S.view_render,S.view_render]
 exact S.s.emits_id h
lemma sup_le_concat:S.render f⊔S.render g≤S.render (f.concat g):=
 sup_le (S.mono _ _ (Eventually.of_forall fun _ _ _ => by
  rw [Trace.ker_concat]; exact inf_le_left))
  (S.mono _ _ (Eventually.of_forall fun _ _ _ => by rw [Trace.ker_concat]; exact inf_le_right))
lemma gap_le (t) (ht:0≤t):
  H2.gap (S.render f) (shift t (S.render g))≤f.gap g t:=by
 rw [← S.render_shift _ ht,H2.gap,S.volume,sup_comm,Trace.gap,Trace.damage]
 gcongr
 rw [← S.volume]
 exact vol_mono (S.sup_le_concat ..)
open MeasureTheory Set in
lemma gap_eq (t) (ht:0≤t):
  H2.gap (S.render f) (shift t (S.render g))=f.gap g t:=by
 let:=R.tight v D
 have hi (x y:(R.body D).L v):IntegrableOn (fun u => H2.gap x (shift u y)) (Ici 0):=by
  rw [IntegrableOn,← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact integrableOn_gap ..
 refine area_rigid (hi ..) (hi ..) (f.integrable g) (g.integrable f)
  ((continuous_const.h2Gap (continuous_const.h2Shift continuous_id')).continuousOn)
  (f.declines g).continuousOn (S.gap_le f g) (S.gap_le g f) ?_ (mem_Ici.mpr ht)
 change f.energy g≤_
 rw [← S.dist_sq,← (H2.Tight.near (S.render f) (S.render g)).area_sum]
 simp [area,H2.area,integral_Ici_eq_integral_Ioi,mul_add]
lemma render_concat:S.render (f.concat g)=S.render f⊔S.render g:=by
 let:=R.tight v D
 by_contra h
 have a:=vol_strictMono (lt_of_le_of_ne (S.sup_le_concat f g) (Ne.symm h))
 have b:=S.gap_eq g f 0 le_rfl
 rw [S.volume] at a
 rw [shift_zero,H2.gap,sup_comm,S.volume,Trace.gap_zero,Trace.damage,sub_left_inj] at b
 exact a.ne b
open Classical in
def film (h:ℝ):Film v.p (R.atlas.loc v h) where
 draw f:=
  if hh:0≤h∧f.Cap h then
   (R.exists_patch v hh.1 (S.low f) (S.high f hh.1 hh.2)).choose
  else ⊤
variable {f} {h:ℝ}
lemma patch_draw (hh:0≤h) (hf:f.Cap h):
  R.patch v hh ((S.film h).draw f)=S.render f:=by
 simp only [film,dite_eq_left (And.intro hh hf)]
 exact (R.exists_patch v hh (S.low f) (S.high f hh hf)).choose_spec
lemma stamp_draw (hh:0≤h) (hf:f.Cap h):
  R.stamp v hh ((S.film h).draw f)=S.rep f:=by
 rw [Realm.stamp,S.patch_draw hh hf,S.view_render]
lemma good (hh:0≤h):(S.film h).TrueTo h where
 nn:=hh
 length D:=by
  rw [R.loc_len v hh,← rate_tag]
  rfl
 fee hf:=by rw [← S.volume,← S.patch_draw hh hf,R.vol_patch]; rfl
 mono hf hg hfg:=by
  rw [← R.patch_le v hh,S.patch_draw hh hf,S.patch_draw hh hg]
  exact S.mono _ _ hfg
 on_pair hf hg:=by
  rw [← R.patch_inj v hh,R.patch_inf,S.patch_draw hh hf,S.patch_draw hh hg,
   S.patch_draw hh ((Trace.cap_concat ..).2 ⟨hf,hg⟩),S.render_concat]
 comp_le hf hE e:=by
  rw [← R.emits_stamp v hh (CC_rep (CountCat.rep_ofAdd e)),S.stamp_draw hh hf,
   S.stamp_draw hh (by exact hf)]
  exact S.s.emits _ _ e (Eventually.of_forall fun _ _ _ => by rw [Trace.ker_comp])
section
variable (a:E ⟶ D)
def pull (hh:0≤h) (f:Trace v.p D):(R.body E).L v:=
 R.patch v hh ((R.atlas.loc v h).pull a ((S.film h).draw f))
lemma pull_low (hh:0≤h) (f:Trace v.p D):0≤S.pull a hh f:=
 R.patch_low ..
lemma pull_high (hh : 0 ≤ h) (f : Trace v.p D) : S.pull a hh f ≤ shift h 0 :=
 R.patch_high ..
variable {g} {s t:ℝ}
lemma pull_concat (hh:0≤h) (hf:f.Cap h) (hg:g.Cap h):
  S.pull a hh (f.concat g)=S.pull a hh f⊔S.pull a hh g:=by
 simp only [pull,(S.good hh).on_pair hf hg,pull_inf,R.patch_inf]
lemma pull_test (hh:0≤h) (hf:f.Cap h)
  {b} (hb:Lab.Rep ((CC σ).map a) b) {x:(R.body E).L v} (hx:0≤x):
  S.pull a hh f≤x ↔
   A.emits ((R.loc v E).view x) b ((R.loc v D).view (S.render f)):=by
 rw [S.view_render,← S.stamp_draw hh hf,
  ← R.pull_stamp v hh hb ((R.loc v E).view_mem _) (((R.loc v E).send_zero _).2 hx),
  Realm.stamp,Portal.view_send]
 rfl
lemma window (hh:0≤h) (ht:0≤t) (hf:f.Cap h) (hf':f.Cap t):
  S.pull a hh f=S.pull a ht f:=by
 obtain ⟨_,hb⟩:=Lab.exists_rep ((CC σ).map a)
 have e (x) (hx:0≤x):S.pull a hh f≤x ↔ S.pull a ht f≤x:=by
  rw [S.pull_test _ hh hf hb hx,S.pull_test _ ht hf' hb hx]
 exact le_antisymm ((e _ (S.pull_low ..)).mpr le_rfl) ((e _ (S.pull_low ..)).mp le_rfl)
lemma pull_shift (hh:0≤h) (ht:0≤t) (hf:f.Cap h) (hg:g.Cap t)
  (eq : S.render f = shift s (S.render g)) (hs : 0 ≤ s) :
  S.pull a hh f⊔shift s 0=shift s (S.pull a ht g):=by
 obtain ⟨_,hb⟩:=Lab.exists_rep ((CC σ).map a)
 have e (x) (hx : 0 ≤ x) : S.pull a hh f ≤ shift s x ↔ S.pull a ht g ≤ x := by
  rw [S.pull_test _ hh hf hb (hx.trans (le_shift_self hs _)),S.pull_test _ ht hg hb hx,
   eq,Portal.view_shift,Portal.view_shift,A.emits_spin]
 refine le_antisymm (sup_le ((e _ (S.pull_low ..)).mpr le_rfl)
  (shift_mono le_rfl (S.pull_low ..))) ?_
 rw [shift_le_iff]
 rw [← e _ (by rw [← shift_le_iff]; exact le_sup_right)]
 simp
lemma pull_splice (hh:0≤h) (ht:0≤t) (hf:f.Cap h) (hg:g.Cap t)
  (hs : 0 ≤ s) (hs' : s ≤ h)
  (eq:(f.concat (Trace.full f.dies s)).Matches (g.shift s)):
  S.pull a hh f⊔shift s 0=shift s (S.pull a ht g):=by
 have hd:=Trace.cap_full f.dies s
 have hD:=hd.mono hs'
 rw [← S.pull_shift a hh ht ((Trace.cap_concat ..).2 ⟨hf,hD⟩) hg _ hs,
  S.pull_concat a hh hf hD,sup_assoc,S.window a hh hs hD hd,
  sup_of_le_right (S.pull_high a hs _)]
 rw [← S.render_shift g hs]
 exact le_antisymm (S.mono _ _ eq.symm.forces) (S.mono _ _ eq.forces)
end
variable {K:Type} [Field K] [NumberField K] {c:Coords σ}
 (M:Radix σ) {t s:ℝ}
def screen (hh:0≤h) (U:Job v.p K c):(R.body (spool K c M)).L v:=
 R.patch v hh ((S.film h).eval h M U)
lemma vol_screen (hh:0≤h) (U:Job v.p K c):
  vol (S.screen M hh U)=codim ((S.film h).eval h M U):=R.vol_patch ..
lemma screen_low (hh:0≤h) (U:Job v.p K c):0≤S.screen M hh U:=
 R.patch_low ..
lemma screen_high (hh : 0 ≤ h) (U : Job v.p K c) : S.screen M hh U ≤ shift h 0 :=
 R.patch_high ..
lemma screen_pull (hh:0≤h) {U:Job v.p K c} {x}
  {f:Trace v.p (digits K c v.p x)} (hf:f.Cap h) (hU:U.Presents f):
  S.screen M hh U=S.pull (digit _ _ M _ _) hh f:=by
 rw [screen,(S.good hh).eval_of M hf hU]; rfl
variable {U:ℝ → Job v.p K c} {τ L:ℝ} (hu:Job.Steep U τ L)
include hu
lemma screen_mono (hh : 0 ≤ h) (hs : 0 ≤ s) (hle : s ≤ h) :
  S.screen M hs (U s)≤S.screen M hh (U h):=by
 have he:=hu.finishes hs
 obtain ⟨_,_,hf,hf'⟩:=he
 rw [S.screen_pull M hs hf hf',S.window _ hs hh hf (hf.mono hle),
  ← S.screen_pull M hh (hf.mono hle) hf',screen,screen,R.patch_le]
 exact (S.good hh).eval_mono M (hu.finishes hh) ((hu.finishes hs).mono hle) (hu.anti hs hle)
lemma screen_splice (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 0 ≤ h) (hst : s + t = h) :
  S.screen M hh (U h)⊔shift s 0=shift s (S.screen M ht (U t)):=by
 subst h
 obtain ⟨_,⟨_,hf,hf'⟩,_,hg,hg'⟩:=
  ((hu.finishes hh).eventually.and (hu.finishes ht).eventually).exists
 rw [S.screen_pull M hh hf hf',S.screen_pull M ht hg hg']
 apply S.pull_splice _ hh ht hf hg hs (by linarith)
 exact (Job.splice_shift hf' hg' (hu.splice hs ht)).mono fun n hn r hr =>
  by rw [Trace.ker_concat]; exact hn r hr
lemma superadd (hs : 0 ≤ s) (ht : 0 ≤ t) :
   codim ((S.film s).eval s M (U s))+codim ((S.film t).eval t M (U t)) ≤
    codim ((S.film (s+t)).eval (s+t) M (U (s+t))):=by
 have hh:=add_nonneg hs ht
 rw [← S.vol_screen M hs,← S.vol_screen M ht,← S.vol_screen M hh]
 have a:=vol_modular (S.screen M hh (U (s+t))) (shift s 0)
 rw [S.screen_splice M hu hs ht hh rfl,vol_shift,vol_shift,vol_zero] at a
 linarith only [a,vol_mono (le_inf (S.screen_mono M hu hh hs (by linarith)) (S.screen_high ..))]
omit hu in
def cinema:Cinema v.p (R.atlas.loc v) where
 atTime:=S.film
 good:=S.good
 superadd M hU _ _ hs ht:=S.superadd M hU hs ht
open Set MeasureTheory in
lemma screen_norm (hh:0≤h) (ρ:ℝ)
  (he : ∀ t (ht:0≤t),vol (S.screen M ht (U t))=t*ρ):
  dist 0 (S.screen M hh (U h))^2=h^2*ρ:=by
 let:=R.tight v (spool K c M)
 have e:=(H2.Tight.near 0 (S.screen M hh (U h))).area_sup
 rw [sup_of_le_right (S.screen_low ..)] at e
 rw [← e,H2.area,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
   (show Ioc 0 h⊆_ from Ioc_subset_Ioi_self)]
 · rw [setIntegral_congr_fun (g:=fun t => (h-t)*ρ) measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hh,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable ..),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
   · ring
   · rintro t ⟨ht,ht'⟩
     change H2.gap (S.screen M hh (U h)) (shift t 0)=(h-t)*ρ
     rw [H2.gap,S.screen_splice M hu ht.le (sub_nonneg.mpr ht') hh (by ring),vol_shift,
      vol_shift,he,vol_zero]; ring
 · rintro t ⟨ht,hnt⟩
   exact gap_of_le ((S.screen_high ..).trans
    (shift_mono (le_of_not_gt fun g => hnt ⟨ht,g.le⟩) le_rfl))
end CurveBSD.BSD.H.Model.Showing
end
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD.BSD.H.Model
open CategoryTheory CategoryTheory H2 P2 Count SharedCat Slot Filter Filter Topology
open scoped ENNReal
variable {σ:Scale} {F:Level}
structure Venue (A:Plan σ F) (S:Set (FPlace F)) where
 cinema (v:FPlace F) (hv:v∈S):Cinema v.p (A.loc v)
variable {A:Plan σ F} {S:Set (FPlace F)}
namespace Venue
def shrink (V:Venue A S) (S':Set (FPlace F)) (h:S'⊆S):Venue A S':=
 ⟨fun v hv => V.cinema v (h hv)⟩
def eval (V:Venue A S) (r:Request σ F) (M:Radix σ)
  (v:FPlace F) (hv:v∈S) (h:ℝ):(A.loc v h).Cut (r.reel M):=
 (V.cinema v hv).eval h M ((r.wash v).job r.B r.c h)
structure Winner (V:Venue A S) (t:Tariff)
  (r:Request σ F) (M:Radix σ) (X:A.gen.Cut (r.reel M)):Prop where
 rank:codim X=r.rank
 price:A.ht X≤ENNReal.ofReal (r.price t M.width)
 red (v) (hv:v∈S) (h:ℝ) (hh:0≤h):A.red v h X≤V.eval r M v hv h
end Venue
def firstPrime:Nat.Primes:=⟨2,Nat.prime_two⟩
lemma fiber_one (F:Level) (q:Nat.Primes):
  ∃ s:Finset (FPlace F),(∀ v,v∈s ↔ v.p=q)∧(∑ v∈s,F.mass (.finite v))=1:=by
 let E:={v:FPlace F // v.below ℚ=ratPlace q}
 let:Fintype E:=Fintype.ofFinite _
 refine ⟨(Finset.univ:Finset E).map (Function.Embedding.subtype _) , ?_, ?_⟩
 · simp [E,FPlace.below_rat]
 rw [Finset.sum_map]
 change (∑ v:E,((v.1.localDegree:ℝ)/Module.finrank ℚ F))=1
 rw [← Finset.sum_div,← Nat.cast_sum,FPlace.sum_localDegree,
   FPlace.localDegree_rat,one_mul,div_self]
 exact_mod_cast Module.finrank_pos.ne'
lemma place_two (F:Level) : ∃ v:FPlace F,v.p=firstPrime:=by
 obtain ⟨s,hs,h⟩:=fiber_one F firstPrime
 have hn:s.Nonempty:=Finset.nonempty_iff_ne_empty.mpr (by rintro rfl; simp at h)
 obtain ⟨v,hv⟩:=hn
 exact ⟨v,(hs v).mp hv⟩
structure Roll (F:Level) where
 q:Nat.Primes
 big:2<q.val
 all:Finset (FPlace F)
 mem (v):v∈all ↔ v.p.val≤q.val
namespace Roll
variable (L:Roll F)
def core:Set (FPlace F):={v | v.p.val<L.q.val}
lemma core_subset:L.core⊆L.all:=fun v h => (L.mem v).mpr (le_of_lt h)
lemma mem_two {v:FPlace F} (h:v.p=firstPrime):v∈L.core:=by
 change v.p.val<_
 rw [h]
 exact L.big
lemma nonempty:L.all.Nonempty:=
 let ⟨v,h⟩:=place_two F; ⟨v,L.core_subset (L.mem_two h)⟩
private lemma far (F:Level) (n:ℕ) : ∃ L:Roll F,n<L.q.val:=by
 obtain ⟨p,hp,h⟩:=Nat.exists_infinite_primes (n+3)
 have hb:2<p:=by omega
 have qfin:({q:Nat.Primes | q.val≤p}:Set _).Finite:=
  (Set.finite_Iic _).preimage Subtype.val_injective.injOn
 have f (q:Nat.Primes):{v:FPlace F | v.p=q}.Finite:=
  let ⟨s,hs,_⟩:=fiber_one F q
  s.finite_toSet.subset fun v hv => (hs v).mpr hv
 have H:=qfin.biUnion (fun q _ => f q)
 refine ⟨⟨⟨p,h⟩,hb,H.toFinset,fun v => ?_⟩,by change n<p; omega⟩
 simp
lemma reaches (F:Level):
  ∃ f:ℕ → Roll F, ∀ v:FPlace F, ∀ᶠ n in atTop,v∈(f n).core:=by
 choose f hf using far F
 exact ⟨f,fun v => (eventually_ge_atTop v.p.val).mono fun n hn => hn.trans_lt (hf n)⟩
lemma active (B:FreqBox) (w:ℝ) (hw:B.h*logPeriod L.q≤w)
  (v:FPlace F) (hv:v∈L.all):B.Active v.p w:=by
 apply le_trans (mul_le_mul_of_nonneg_left _ B.pos.le) hw
 exact Real.log_le_log (by exact_mod_cast v.p.property.pos)
  (by exact_mod_cast (L.mem v).mp hv)
end Roll
lemma active_two (B:FreqBox) (w:ℝ) (hw:B.h*Real.log 2≤w)
  {v:FPlace F} (h:v.p=firstPrime):B.Active v.p w:=by
 rwa [h,FreqBox.Active,logPeriod,show firstPrime.val=2 from rfl,Nat.cast_ofNat]
namespace Venue
variable (V:Venue A S) {r:Request σ F} {M:Radix σ}
lemma eval_codim (v) (hv:v∈S) (ha:r.B.Active v.p M.width) (h) (hh:0≤h):
  codim (V.eval r M v hv h)=h*r.rank:=
 (V.cinema _ hv).codim_basic _ _ _ ha hh
lemma pull_other (v) (hv:v∈S) {q:Nat.Primes} (hq:q≠v.p)
  {N:Radix σ} {f:r.reel M ⟶ r.reel N} {e:ℕ → ℕ}
  (hf:Digitizes v.p (scal r.s.K r.c (fun n => q.val^e n)) f)
  (h) (hh:0≤h):
  (A.loc v h).pull f (V.eval r N v hv h)=V.eval r M v hv h:=by
 have hu:=((r.wash v).steep r.B r.c).finishes hh
 change _=((V.cinema v hv).atTime h).eval h M _
 exact (((V.cinema v hv).good hh).eval_pull hu hf).trans (by rw [Job.pull_other _ hq])
lemma pull_saving (v) (hv:v∈S) {N:Radix σ} {f:r.reel M ⟶ r.reel N}
  {e:ℕ → ℕ} {w}
  (hf:Digitizes v.p (pScale v.p r.s.K r.c e) f)
  (hw:Tendsto (fun n => e n*Real.log v.p.val/σ.k n) σ.f (𝓝 w)):
  ∀ᶠ h in atTop,codim ((A.loc v h).pull f (V.eval r N v hv h)) ≤
   h*r.rank-r.c.volume*r.B.ν*w:=by
 filter_upwards [Wash.cost_saving (r.s.branch v) r.B r.c hw,
  eventually_ge_atTop (0:ℝ)] with h he hh
 have hu:=((r.wash v).steep r.B r.c).finishes hh
 have hg:=(V.cinema v hv).good hh
 unfold eval Cinema.eval
 rw [hg.eval_pull hu hf]
 exact (hg.eval_le_cost _ (hu.pull _)).trans_eq he
variable {V} {t:Tariff}
lemma Winner.red_eq {X:A.gen.Cut (r.reel M)} (w:V.Winner t r M X)
  (v) (hv:v∈S) (ha:r.B.Active v.p M.width) (h) (hh:0≤h):
  A.red v h X=V.eval r M v hv h:=by
 refine eq_of_codim (w.red v hv h hh) ?_
 rw [A.codim_red _ hh,w.rank,V.eval_codim _ hv ha h hh]
private lemma pull_loss {D E:CountCat σ} (v:FPlace F)
  {h} (hh:0≤h) (f:D ⟶ E) (Y:A.gen.Cut E):
  A.loss v h f ⊤ Y =
   h*codim (A.gen.pull f Y)-codim ((A.loc v h).pull f (A.red v h Y)):=by
 simp [Atlas.loss,A.red_top _ hh,codim,A.len_loc _ hh]
 ring
private lemma pull_price {D E:CountCat σ} (f:D ⟶ E) (Y:A.gen.Cut E)
  (q:Nat.Primes) {a b w:ℝ} (hd:b=a+w) (hb:0≤b)
  (price:A.ht Y≤ENNReal.ofReal b)
  (h : ∀ v:FPlace F,v.p=q → ∀ᶠ h in atTop,w≤A.loss v h f ⊤ Y):
  A.ht (A.gen.pull f Y)≤ENNReal.ofReal a:=by
 obtain ⟨s,hs,he⟩:=fiber_one F q
 obtain ⟨u,hu,hl⟩:=((eventually_ge_atTop (0:ℝ)).and
  ((eventually_all_finset s).mpr fun v hv => h v ((hs v).mp hv))).exists
 have hc:w ≤ ∑ v∈s,F.mass (.finite v)*A.loss v u f ⊤ Y:=by
  nth_rw 1 [← one_mul w, ← he,Finset.sum_mul]
  exact Finset.sum_le_sum fun v hv =>
   mul_le_mul_of_nonneg_left (hl v hv) (A.wt_nonneg v)
 have hy:=(price.trans_lt ENNReal.ofReal_lt_top).ne
 have hx:=ne_top_of_le_ne_top hy (A.ht_pull_le f Y)
 have hm:=A.excess_real f (x:=⊤) (by rw [A.ht_top]; simp) hy s _ (fun _ => hu)
 rw [top_inf_eq,A.ht_top,ENNReal.toReal_zero,zero_add] at hm
 rw [← ENNReal.toReal_le_toReal hy ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hb] at price
 rw [← ENNReal.ofReal_toReal hx]
 apply ENNReal.ofReal_le_ofReal
 linarith only [hd,hc,price,hm,
  ENNReal.toReal_nonneg (a:=A.ht (A.gen.push f ⊤⊔Y))]
lemma adjust {L:Roll F} {V:Venue A L.all} {N:Radix σ}
  {Y:A.gen.Cut (r.reel N)} (w:V.Winner t r N Y)
  (hM:r.B.h*Real.log 2≤M.width)
  (hN:r.B.h*logPeriod L.q≤N.width)
  (hlt:M.width<N.width):
  ∃ X,(V.shrink L.core L.core_subset).Winner t r M X:=by
 obtain ⟨e,he,hm⟩:=exists_powers hlt L.q
 let f:r.reel M ⟶ r.reel N:=launch r.s.K r.c M N (fun n => L.q.val^e n)
 let X:=A.gen.pull f Y
 have hf (v:FPlace F):=digitizes_launch (p:=v.p) (A:=r.s.K) (c:=r.c) hm
 have red (v) (hv:v∈L.core) h (hh:0≤h):
   A.red v h X≤V.eval r M v (L.core_subset hv) h:=by
  have hq:L.q≠v.p:=fun g => (ne_of_gt hv) (congrArg Subtype.val g)
  refine (A.red_le_pull v hh f Y).trans ?_
  rw [← V.pull_other _ (L.core_subset hv) hq (hf v) h hh]
  exact Subobject.pull_mono _ (w.red _ (L.core_subset hv) h hh)
 have rank:codim X=r.rank:=by
  refine le_antisymm ((codim_pull_le ..).trans_eq w.rank) ?_
  obtain ⟨v,hv⟩:=place_two F
  have h:=codim_anti (red _ (L.mem_two hv) _ zero_le_one)
  rwa [V.eval_codim _ _ (active_two _ _ hM hv) _ zero_le_one,A.codim_red v zero_le_one,
   one_mul,one_mul] at h
 refine ⟨X,rank,?_,red⟩
 have hd:r.price t N.width=r.price t M.width +
   r.c.volume*r.B.ν*(N.width-M.width):=Tariff.price_diff ..
 refine pull_price f Y L.q hd (r.price_nonneg t N.nonneg) w.price ?_
 intro v hv
 have hall:v∈L.all:=(L.mem v).mpr (le_of_eq (congrArg _ hv))
 have hf':Digitizes v.p (pScale v.p r.s.K r.c e) f:=by
  unfold pScale
  exact (congrArg (fun q => Digitizes v.p (scal r.s.K r.c (fun n => q^e n)) f)
   (congrArg Subtype.val hv)).mpr (hf v)
 filter_upwards [V.pull_saving v hall hf' (w:=N.width-M.width) (by rwa [hv]),
   eventually_ge_atTop (0:ℝ)] with h h1 h2
 rw [pull_loss _ h2,rank,w.red_eq v hall (L.active _ _ hN v hall) h h2]
 exact le_sub_comm.mp h1
end CurveBSD.BSD.H.Model.Venue
end
end
namespace CurveBSD.BSD.H.Restrict.Round
open Prob P2 SharedCat
lemma search_of_cert {ι:Type} [LinearOrder ι] [Fintype ι] {r:Round ι}
  {X Y:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
  {G:Score X → Score Y} {P:Stage r → ℝ → Y}
  (hr:r.Ok) (hs:r.slack≤1/2)
  (hX:size (⊤:X)=r.W):
  (hY:size (⊤:Y)=1) → (hG:Broad G) → (hc:r.Certificate (r.Permit G P)) →
  r.Search G P:=fun _ hG hc => by
 exact search_of_playlist hr hs hX hG hc (Libretto.produce hr hs)
end CurveBSD.BSD.H.Restrict.Round
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
open Showcase (tiny)
def notch (N:ℕ):=1/(N:ℝ)^4
def aspect (W:ℝ) (N:ℕ):=W/(notch N)^2
lemma tinypos (ι:Type) (N:ℕ):0<tiny ι N:=exp_pos _
def Agenda.rough {p:Problem ι} (A:Agenda p) (N:ℕ) (X:Tuple p):=
 exp 2*((p.W + ∑ i,A.rate 1 X i)+(A.tag X).price A.k*aspect p.W N)
variable [LinearOrder ι] {p:Problem ι} {A:Agenda p} {N:ℕ}
namespace Stock
variable (s:Stock A N)
def fine:=min s.ε ((1/N^10)/4)
omit [LinearOrder ι] in
lemma fine_pos:0<s.fine:=lt_min s.εpos (by have:=s.Npos; positivity)
def page (i:ι):=s.low i∪A.tests i
omit [LinearOrder ι] in
lemma low_page (i):s.low i⊆s.page i:=subset_union_left
omit [LinearOrder ι] in
lemma test_page (i):A.tests i⊆s.page i:=subset_union_right
def First (F:Level):=
 ∀ j x,x∈s.page j → (p.P j).Based x F
omit [LinearOrder ι] in
lemma first : ∀ᶠ B in atTop,s.First B:=
 eventually_all.mpr fun i ↦ (s.page i).eventually_all.mpr
  (fun z _ ↦ (p.P i).eventually_based z)
def Pre (i:ι) (Y X:Tuple p):=
 ∀ j, X j ∈ s.page j ∨ j < i ∧ X j = Y j
structure Step (R:ℝ) (i:ι) (E:Level) (Y:Tuple p):Prop where
 le:A.L≤E
 pos:0<value p i (Y i)
 fresh : ∀ x∈s.page i,Y i≠x
 degree : ((p.P i).stamp (Y i)).degree ≤ s.M
 based:(p.P i).Based (Y i) E
 tall:R≤(p.P i).ht (Y i)
 emit : ∀ x∈s.page i,Nonempty ((p.P i).Broadcast x (Y i) Set.univ s.fine E)
 old (X) (hx:s.Pre i Y X):
  A.rough N X≤value p i (Y i)*tiny ι N ∧
  total p X ≤ s.ε * value p i (Y i) ∧
  ∀ j,(p.P j).Based (X j) E
variable {s} {i:ι} {Y Y' X:Tuple p} {R:ℝ} {E F:Level}
lemma Pre.own (h:s.Pre i Y X):X i∈s.page i:=
 (h i).resolve_right (fun c ↦ lt_irrefl i c.1)
lemma Pre.sub (h : s.Pre i Y X) (a : ∀ j, j < i → Y j = Y' j) : s.Pre i Y' X :=
 fun j ↦ (h j).imp_right (fun ⟨lt,e⟩ ↦ ⟨lt,e.trans (a j lt)⟩)
lemma Step.sub (h : s.Step R i E Y) (a : ∀ j, j ≤ i → Y' j = Y j) : s.Step R i E Y' := by
 have e:=a i le_rfl
 refine ⟨h.le,e.symm ▸ h.pos,e.symm ▸ h.fresh,
  e.symm ▸ h.degree,e.symm ▸ h.based,e.symm ▸ h.tall,e.symm ▸ h.emit,fun X hx ↦ ?_⟩
 rw [e]
 exact h.old X (hx.sub (fun j lt ↦ a j lt.le))
variable (s)
def Uses (Y X:Tuple p) := ∀ i,X i∈s.page i∨X i=Y i
omit [LinearOrder ι] in
lemma uses_finite (Y):Set.Finite {X | s.Uses Y X}:=
 Set.Finite.pi' (fun i ↦ (s.page i).finite_toSet.union (Set.finite_singleton (Y i)))
lemma Pre.uses {s:Stock A N} (h:s.Pre i Y X):s.Uses Y X:=
 fun j ↦ (h j).imp_right And.right
def At (F:Level) (Y:Tuple p):=
 ∀ j x,(x∈s.page j∨x=Y j) → (p.P j).Based x F
lemma next (i) (R:ℝ) (le:A.L≤F) (a:s.At F Y):
  ∃ E:Level, ∃ Y':Tuple p,F≤E ∧
   (∀ j, j < i → Y' j = Y j) ∧ s.At E Y' ∧ s.Step R i E Y' := by
 have fast:Tendsto (fun t:ℝ ↦ p.a i*t) atTop atTop:=
  tendsto_id.const_mul_atTop (aper p i)
 have huge : ∀ᶠ t:ℝ in atTop, ∀ X,s.Uses Y X →
   A.rough N X ≤ p.a i * t * tiny ι N ∧ total p X ≤ s.ε * (p.a i * t) :=
  (s.uses_finite Y).eventually_all.mpr fun _ _ ↦
   ((fast.atTop_mul_const (tinypos ι N)).eventually (eventually_ge_atTop _)).and
    ((fast.const_mul_atTop s.εpos).eventually (eventually_ge_atTop _))
 have fresh : ∀ᶠ t:ℝ in atTop, ∀ x∈s.page i,(p.P i).ht x<t:=
  (s.page i).eventually_all.mpr fun _ _ ↦ eventually_gt_atTop _
 obtain ⟨H,hH⟩:=eventually_atTop.mp (huge.and (fresh.and (fast.eventually (eventually_gt_atTop 0))))
 have b x (hx:x∈s.page i):=(a i x (.inl hx))
 obtain ⟨y,h,deg,f⟩:=s.high i F (s.page i) b _ univ_mem s.fine s.fine_pos (max H R)
 let E:=((p.P i).stamp y).hull F
 have fe:F≤E:=Sticker.le_hull ..
 have based:(p.P i).Based y E:=(p.P i).based_stamp ..
 obtain ⟨ht,tall⟩:=max_le_iff.mp h
 obtain ⟨g,lt,pos⟩:=hH _ ht
 let Y':=Function.update Y i y
 have same:Y' i=y:=Function.update_self ..
 have prev : ∀ j, j < i → Y' j = Y j := fun j hj ↦ Function.update_of_ne hj.ne ..
 refine ⟨E,Y',fe,prev,?_,?_⟩
 · intro j x hx
   rcases hx with hx|rfl
   · exact (a j x (.inl hx)).mono fe
   by_cases h:j=i
   · subst j; rwa [same]
   exact (a j _ (.inr (Function.update_of_ne h ..))).mono fe
 refine ⟨le.trans fe,by rw [same]; exact pos,fun x hx ↦ ?_,by rwa [same],
  by rwa [same],by rwa [same],by rwa [same],fun X hx ↦ ?_⟩
 · rw [same]; exact ne_of_apply_ne _ (lt x hx).ne'
 · have u:=(hx.sub prev).uses
   rw [same]
   exact ⟨(g X u).1,(g X u).2,fun j ↦ (a j _ (u j)).mono fe⟩
lemma climb {B} (le:A.L≤B) (first':s.First B) (R:ℝ):
  ∃ (F:Level) (E:ι → Level) (Y:Tuple p),B≤F∧s.At F Y ∧
   (∀ i,E i≤F) ∧ ∀ i,s.Step R i (E i) Y:=by
 choose X x using A.tester
 have start:s.At B X:=fun i _ h =>
  first' i _ (h.elim id (fun e => e.symm ▸ s.test_page i (x i)))
 have build (t:Finset ι) : ∃ (F:Level) (Y:Tuple p),B≤F ∧
   s.At F Y ∧ ∀ i∈t, ∃ E,E≤F∧s.Step R i E Y:=by
  induction t using Finset.induction_on_max with
  | empty => exact ⟨B,X,le_rfl,start,by simp⟩
  | insert i t top ih =>
    obtain ⟨F,Y,l,a,h⟩:=ih
    obtain ⟨E,Y',fe,prev,a',step⟩:=s.next i R (le.trans l) a
    refine ⟨E,Y',l.trans fe,a',fun j hj ↦ ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨E,le_rfl,step⟩
    obtain ⟨G,gf,old⟩:=h j hj
    exact ⟨G,gf.trans fe,old.sub (fun k hk ↦ prev k (hk.trans_lt (top j hj)))⟩
 obtain ⟨F,Y,l,a,h⟩:=build univ
 choose E ef step using fun i ↦ h i (mem_univ i)
 exact ⟨F,E,Y,l,a,ef,step⟩
def Post (i:ι) (Y X:Tuple p):=
 ∀ j, X j ∈ s.low j ∨ j ≤ i ∧ X j = Y j
variable {s}
lemma Post.uses (h:s.Post i Y X):s.Uses Y X:=
 fun j ↦ (h j).imp (fun l ↦ s.low_page _ l) And.right
lemma Step.total (g:s.Step R i E Y) (h:s.Post i Y X):
  total p X≤(1+s.ε)*value p i (Y i):=by
 have pre j (hj : j ≠ i) : X j ∈ s.page j ∨ j < i ∧ X j = Y j :=
  (h j).imp (fun l ↦ s.low_page _ l) (fun c ↦ ⟨c.1.lt_of_ne hj,c.2⟩)
 rcases h i with l|⟨_,eq⟩
 · have u:s.Pre i Y X:=fun j ↦ by
    by_cases e:j=i
    · subst j; exact .inl (s.low_page _ l)
    exact pre j e
   linarith only [g.pos,(g.old X u).2.1]
 · obtain ⟨x,hx⟩:=A.tester i
   have u:s.Pre i Y (Function.update X i x):=by
    intro j
    by_cases e:j=i
    · subst j; rw [Function.update_self]; exact .inl (s.test_page _ hx)
    rw [Function.update_of_ne e]; exact pre j e
   refine (total_le p (Y:=Function.update X i x) i
    (fun j hj ↦ (Function.update_of_ne hj ..).symm)).trans ?_
   rw [eq]
   linarith only [(g.old _ u).2.1]
end Stock
end CurveBSD.BSD.P2.Primary.Prepare
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
open Showcase
def Agenda.risk {p:Problem ι} (A:Agenda p) (N:ℕ):=
 (4/tiny ι N^2)*(2*(p.W+A.r none*aspect p.W N))
def floorWind (N:ℕ) (L:Level):=
 notch N*(1/(Fintype.card L.G:ℝ))*(exp (-1)*notch N)
variable [LinearOrder ι] {p:Problem ι} {A:Agenda p} {N:ℕ}
structure Stage (s:Stock A N) where
 F:Level
 B:Level
 lb:A.L≤B
 bf:B≤F
 base:s.First B
 R:ℝ
 point : A.risk N ≤ s.fine * (notch N * R)
 Y:Tuple p
 based:s.At F Y
 E:ι → Level
 ef (i):E i≤F
 step (i):s.Step R i (E i) Y
 S:Finset Nat.Primes
 zone:ℝ
 late:3≤zone
 launch (X) (hx : ∀ i,X i∈s.page i):
  exp (Showcase.range ι N)*A.rough N X≤exp zone*p.W*tiny ι N
 band : exp (Showcase.range ι N) * A.risk N ≤ s.fine * (exp zone * floorWind N B)
 wind:Wind B Set.univ s.fine (notch N) (Showcase.range ι N) zone S
 echo (i x) (hx:x∈s.page i):
  ∃ b:(p.P i).Broadcast x (Y i) Set.univ s.fine (E i), ∀ v∈b.T,v.p∈S
 μ:Mux p A.C F S
omit [LinearOrder ι] in
lemma Agenda.risk_nn (A:Agenda p) (N:ℕ):0≤A.risk N:=by
 have r:0≤A.r none:=A.tariff _
 have w:=p.W_pos
 unfold risk aspect
 positivity
lemma Stock.stage (s:Stock A N):Nonempty (Stage s):=by
 have un:0<notch N:=s.unit_pos
 obtain ⟨B,lb,start⟩:=((eventually_ge_atTop A.L).and s.first).exists
 have floor_pos:0<floorWind N B:=by unfold floorWind; positivity
 have band : ∀ᶠ Z in atTop,
   exp (Showcase.range ι N) * A.risk N ≤ s.fine * (exp Z * floorWind N B) :=
  ((tendsto_exp_atTop.atTop_mul_const floor_pos).const_mul_atTop s.fine_pos).eventually
   (eventually_ge_atTop _)
 have launch : ∀ᶠ Z in atTop, ∀ X,(∀ i,X i∈s.page i) →
   exp (Showcase.range ι N)*A.rough N X≤exp Z*p.W*tiny ι N:=
  (Set.Finite.pi' (fun i ↦ (s.page i).finite_toSet)).eventually_all.mpr fun _ _ ↦
   ((tendsto_exp_atTop.atTop_mul_const p.W_pos).atTop_mul_const (tinypos ι N)).eventually
    (eventually_ge_atTop _)
 obtain ⟨Z,l,band',go,J,w⟩:=Eventually.exists ((eventually_ge_atTop 3).and (band.and
  (launch.and (windy B univ_mem s.fine_pos un (Showcase.range ι N)))))
 obtain ⟨R,point⟩:=Eventually.exists <|
  ((tendsto_id.const_mul_atTop un).const_mul_atTop s.fine_pos).eventually
   (eventually_ge_atTop (A.risk N))
 obtain ⟨F,E,Y,bf,based,ef,step⟩:=s.climb lb start R
 have caught : ∀ᶠ S:Finset Nat.Primes in atTop, ∀ i, ∀ x∈s.page i,
   ∃ b:(p.P i).Broadcast x (Y i) Set.univ s.fine (E i), ∀ v∈b.T,v.p∈S:=by
  refine eventually_all.mpr fun i ↦ (s.page i).eventually_all.mpr fun x hx ↦ ?_
  obtain ⟨b⟩:=(step i).emit x hx
  filter_upwards [eventually_ge_atTop (b.T.image FPlace.p)] with S hS
  exact ⟨b,fun v hv ↦ hS (mem_image_of_mem _ hv)⟩
 obtain ⟨S,bs,echo⟩:=((eventually_ge_atTop J).and caught).exists
 obtain ⟨μ⟩:=A.mux F (lb.trans bf) S
 refine ⟨⟨F,B,lb,bf,start,R,point,Y,based,E,ef,step,S,Z,l,go,band',?_,echo,μ⟩⟩
 intro x a b hx ha hb hab C target
 obtain ⟨T,g,h⟩:=w x a b hx ha hb hab C
 exact ⟨T,fun v hv ↦ ⟨bs (g v hv).1,(g v hv).2⟩,h⟩
namespace Stage
variable {s:Stock A N} (D:Stage s)
lemma le:A.L≤D.F:=D.lb.trans D.bf
abbrev ink:=D.μ.loom.ink D.F
lemma wide_ratio {a:Blob D.ink} (h:a.Wide p.W N):
  a.B.h/a.B.len≤aspect p.W N:=by
 have m:=a.B.len_pos
 have n:0<notch N:=s.unit_pos
 have eq:a.B.h/a.B.len=a.B.μ/a.B.len^2:=by unfold FreqBox.μ; field_simp
 rw [eq]
 have w:=p.W_pos
 refine div_le_div₀ w.le h.usable (pow_pos n _) ?_
 exact pow_le_pow_left₀ n.le h.length _
end Stage
end CurveBSD.BSD.P2.Primary.Prepare
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
namespace Stage
variable [LinearOrder ι] {p:Problem ι} {A:Agenda p} {N:ℕ}
variable {s:Stock A N} (D:Stage s)
def star:=(Tint.single A.L 1).fiber D.F
lemma mem_star (c):c∈D.star ↔ Level.restr D.le c=1:=
 Tint.mem_fiber_single D.le _ c
lemma res_star (g:GQ):D.F.res g∈D.star ↔ A.L.res g=1:=by
 rw [D.mem_star,Level.restr_res]
def hue (c:D.F.G):GQ:=
 if c∈D.star then (D.F.surjective_res c).choose else 1
lemma restrict_hue {c} (hc:c∈D.star):D.F.res (D.hue c)=c:=by
 rw [hue,ite_eq_left hc]; exact (D.F.surjective_res c).choose_spec
lemma unity_hue (c):A.L.res (D.hue c)=1:=by
 by_cases hc:c∈D.star
 · rwa [← D.res_star,D.restrict_hue hc]
 · rw [hue,ite_eq_right hc,map_one]
def brush (i) (x:(p.P i).Point):D.ink.Paint i:=fun c ↦
 if h:(p.P i).Based x D.F then
  (⟨_,((A.full i).moves (A.table i) (D.unity_hue c) x).based h⟩:
   Adapt.Label (p.P i) D.F)
 else Classical.ofNonempty
variable {i:ι} {x y:(p.P i).Point}
lemma val_brush (hx:(p.P i).Based x D.F) (c):
  (D.brush i x c).val=(p.P i).swing (D.hue c) x:=by
 erw [brush,dif_pos hx]
lemma moves_brush (hx:(p.P i).Based x D.F) (c):
  (p.P i).Moves (D.hue c) x (D.brush i x c).val:=by
 rw [D.val_brush hx]
 exact (A.full i).moves (A.table i) (D.unity_hue c) x
lemma inj_brush (hx:(p.P i).Based x D.F) (hy:(p.P i).Based y D.F) (c)
  (e:D.brush i x c=D.brush i y c):x=y:=by
 apply (A.full i).swing_inj (A.table i) (D.unity_hue c)
 rw [← D.val_brush hx, ← D.val_brush hy,e]
lemma base_brush (hx:(p.P i).Based x A.L) (c):
  (D.brush i x c).val=x:=
 (D.moves_brush (hx.mono D.le) c).id (A.full i) hx (D.unity_hue c)
lemma moves_res (hx:(p.P i).Based x D.F) {g:GQ} (hg:A.L.res g=1):
  (p.P i).Moves g x (D.brush i x (D.F.res g)).val:=by
 have a:=(A.full i).moves (A.table i) hg x
 rwa [(D.moves_brush hx _).res a (A.full i) hx (D.restrict_hue ((D.res_star g).mpr hg))]
omit [LinearOrder ι] in
lemma good {E:Level} (le:A.L≤E) {t} (ht:t∈A.tints):t.Good E:=by
 cases t with
 | all => trivial
 | single K g => exact (show K≤A.L from A.good _ ht).trans le
lemma tint_mem {t} (ht:t∈A.tints) (c:D.F.G):
  c∈t.fiber D.F ↔ Level.restr D.le c∈t.fiber A.L:=by
 obtain ⟨g,rfl⟩:=D.F.surjective_res c
 rw [Level.restr_res,Tint.res_mem_fiber (good D.le ht),Tint.res_mem_fiber (A.good t ht)]
structure Dyed (a:Blob D.ink) (X:Tuple p):Prop where
 tint : ∃ t∈A.tints,a.tint=t.fiber D.F
 based (i:ι):(p.P i).Based (X i) D.F
 paint (i:ι):a.paint i=D.brush i (X i)
namespace Dyed
variable {D} {a:Blob D.ink} {X:Tuple p}
lemma valid (h:D.Dyed a X):(A.tag X).Valid D.F:=
 A.valid X D.le h.based
lemma settles (h:D.Dyed a X):D.μ.loom.Settles (A.tag X) a:=by
 intro g f e
 have eq:=A.L.spark_res g f (e _ (A.spark_mem X))
 constructor
 · obtain ⟨t,ht,b⟩:=h.tint
   rw [b,D.tint_mem ht,D.tint_mem ht (D.F.res f),Level.restr_res,Level.restr_res,eq]
 intro _
 funext i
 change a.paint i _=a.paint i _
 rw [h.paint i]
 apply Subtype.ext
 by_cases hg:A.L.res g=1
 · exact (D.moves_res (h.based i) hg).of_stamp (D.moves_res (h.based i) (eq.symm.trans hg))
    (A.full i) (fun z hz ↦ e z (A.stamp_le X i hz))
 · have hf:A.L.res f≠1:=ne_of_eq_of_ne eq.symm hg
   simp [D.val_brush (h.based i),hue,D.res_star,hg,hf]
lemma resolved (h:D.Dyed a X) {E} (ef:E≤D.F) (le:A.L≤E)
  (b : ∀ i,(p.P i).Based (X i) E):
  D.μ.loom.Resolved ef a:=by
 intro c d eq
 obtain ⟨g,rfl⟩:=D.F.surjective_res c
 obtain ⟨f,rfl⟩:=D.F.surjective_res d
 rw [Level.restr_res,Level.restr_res] at eq
 apply h.settles
 intro z hz
 let x:E:=⟨z,(A.valid X le b).1 z hz⟩
 change g x=f x
 rw [← E.coe_res, ← E.coe_res,eq]
lemma rate_eq (h:D.Dyed a X) (u i c):
  A.rate u X i=Adapt.rate (a.paint i c).val (p.a i) (A.C i) u:=by
 rw [h.paint,Agenda.rate,Adapt.rate,Adapt.rate,
  (D.moves_brush (h.based i) c).ht]
lemma wide (h:D.Dyed a X):D.μ.loom.Costs a (A.rate 1 X):=by
 refine ⟨A.rate_nn zero_le_one X,fun c _ i ↦ ?_⟩
 rw [h.rate_eq _ i c]
 exact (D.μ.d i).costs_all ..
lemma sharp (h:D.Dyed a X) (hw:a.TinyBox p.W N):
  D.μ.loom.Costs a (A.rate s.τ X):=by
 refine ⟨A.rate_nn s.τpos.le X,fun c _ i ↦ ?_⟩
 rw [h.rate_eq _ i c]
 refine (D.μ.d i).costs _ _ ⟨s.τpos,s.τle⟩ (.inl ?_)
 rw [← s.τsq]
 have:=s.Npos
 exact one_div_le_one_div_of_le (by positivity) ((hw.steep i).trans (le_max_right ..))
end Dyed
def booth:Showcase D.ink where
 low i:=(s.low i).image (D.brush i)
 high i:=D.brush i (D.Y i)
 tests i:=D.brush i '' A.tests i
 star:=D.star
 tints:={u | ∃ t∈A.tints,u=t.fiber D.F}
 zone:=D.zone
 bandM:=exp D.zone*p.W
 M i:=exp D.zone*value p i (D.Y i)
lemma prep (ready:
  ∀ (w:World (p.scale D.F) D.F) {e:w.Display (p.coords D.F) p.W},
   w.Displays A.r A.k e → ∀ {g},D.μ.loom.Thread A.r A.k w p.W e g →
    D.booth.Good g e p.W N (save ι A.k)):
  A.Works N:=by
 refine ⟨⟨D.F,D.S,D.μ,D.booth⟩,ready,D.le,fun i x hx ↦ ?_,fun t ht ↦ ⟨t,ht,rfl⟩⟩
 refine ⟨⟨x,(A.based i x hx).mono D.le⟩,rfl,x,hx,?_⟩
 exact funext fun c ↦ Subtype.ext (D.base_brush (A.based i x hx) c)
lemma tests (i):(D.booth.tests i).Nonempty:=
 (A.tester i).to_set.image _
lemma all:univ∈D.booth.tints:=by
 refine ⟨.all,A.all,?_⟩
 change univ=Tint.all.fiber D.F
 ext; simp
lemma frac:1/log N≤D.ink.frac D.booth.star:=
 s.star.trans (tint_frac (t := .single A.L 1) D.le).ge
lemma mem_low {l}:l∈D.booth.low i ↔ ∃ x∈s.low i,D.brush i x=l:=mem_image
lemma low_based (hx:x∈s.low i):(p.P i).Based x D.F:=
 D.based i x (.inl (s.low_page i hx))
lemma qty (i):(D.booth.low i).card=(s.low i).card:=
 card_image_iff.mpr fun _ hx _ hy e ↦
  D.inj_brush (D.low_based hx) (D.low_based hy) 1 (congrFun e 1)
lemma inj_low (c i):Set.InjOn (fun l ↦ l c) (D.booth.low i:Set (D.ink.Paint i)):=by
 intro l hl b hb e
 obtain ⟨x,hx,rfl⟩:=D.mem_low.mp hl
 obtain ⟨y,hy,rfl⟩:=D.mem_low.mp hb
 rw [D.inj_brush (D.low_based hx) (D.low_based hy) c e]
lemma high_low (c i) : ∀ l∈D.booth.low i,D.booth.high i c≠l c:=by
 intro l hl e
 obtain ⟨x,hx,rfl⟩:=D.mem_low.mp hl
 exact (D.step i).fresh x (s.low_page i hx)
  (D.inj_brush (D.based i _ (.inr rfl)) (D.low_based hx) c e)
variable {a:Blob D.ink}
lemma low (h:D.booth.Low a) : ∃ X,D.Dyed a X ∧ ∀ j,X j∈s.low j:=by
 choose X hx e using fun j ↦ D.mem_low.mp (h.labels j)
 exact ⟨X,⟨⟨_,A.star,h.tint⟩,fun j ↦ D.low_based (hx j),fun j ↦ (e j).symm⟩,hx⟩
lemma test (h:D.booth.Test a) : ∃ X,D.Dyed a X ∧ ∀ j,X j∈A.tests j:=by
 choose X hx e using fun j ↦ show ∃ x∈A.tests j,_ from h.labels j
 exact ⟨X,⟨h.tint,fun j ↦ (A.based j _ (hx j)).mono D.le,fun j ↦ (e j).symm⟩,hx⟩
lemma old (h:D.booth.Old i a) : ∃ X,D.Dyed a X∧s.Pre i D.Y X:=by
 have one j : ∃ x, (x ∈ s.page j ∨ j < i ∧ x = D.Y j) ∧ a.paint j = D.brush j x := by
  rcases h.labels j with l|⟨x,hx,e⟩|⟨lt,e⟩
  · obtain ⟨x,hx,e⟩:=D.mem_low.mp l
    exact ⟨x,.inl (s.low_page j hx),e.symm⟩
  · exact ⟨x,.inl (s.test_page j hx),e.symm⟩
  · exact ⟨_,.inr ⟨lt,rfl⟩,e⟩
 choose X hx e using one
 exact ⟨X,⟨⟨_,A.star,h.tint⟩,fun j ↦ D.based j _ ((hx j).imp_right And.right),e⟩,hx⟩
lemma new (h:D.booth.New i a) : ∃ X,D.Dyed a X∧s.Post i D.Y X:=by
 have one j : ∃ x, (x ∈ s.low j ∨ j ≤ i ∧ x = D.Y j) ∧ a.paint j = D.brush j x := by
  rcases h.labels j with l|⟨le,e⟩
  · obtain ⟨x,hx,e⟩:=D.mem_low.mp l
    exact ⟨x,.inl hx,e.symm⟩
  · exact ⟨_,.inr ⟨le,rfl⟩,e⟩
 choose X hx e using one
 have u:s.Post i D.Y X:=hx
 exact ⟨X,⟨⟨_,A.star,h.tint⟩,fun j ↦ D.based j _ (u.uses j),e⟩,u⟩
end Stage
end CurveBSD.BSD.P2.Primary.Prepare
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
open Showcase
variable [LinearOrder ι] {p:Problem ι} {A:Agenda p} {N:ℕ}
variable {s:Stock A N} {D:Stage s}
structure Equipped (D:Stage s) where
 w:World (p.scale D.F) D.F
 e:w.Display (p.coords D.F) p.W
 g:Layout D.ink (CategoryTheory.Subobject (w.tape (p.coords D.F) p.W))ᵒᵈ
 disp:w.Displays A.r A.k e
 thread:D.μ.loom.Thread A.r A.k w p.W e g
namespace Equipped
variable (q:Equipped D) {a:Blob D.ink} {X:Tuple p}
def Cheap (a:Blob D.ink) (z:ℝ):=q.e.cheap (q.g.simplex a) z
lemma mono {x y} (h:q.Cheap a x) (le:x≤y):q.Cheap a y:=
 q.e.cheap_mono (q.g.simplex_nonneg a) le h
lemma rough (dy:D.Dyed a X) (h:a.Wide p.W N)
  {u:ℝ} (hu:a.B.x≤u+1):q.Cheap a (exp u*A.rough N X):=by
 have e:exp a.B.y≤exp u*exp 2:=by
  rw [← exp_add,exp_le_exp]
  linarith only [hu,a.B.len_le]
 refine q.mono (q.thread.cheap h.toOK dy.valid dy.settles dy.wide) ?_
 rw [Agenda.rough, ← mul_assoc,Loom.bill,mul_div_assoc]
 have pr:=price_nn (A.tag X) A.k
 have w:=p.W_pos
 have c:0 ≤ ∑ i,A.rate 1 X i:=sum_nonneg fun i _ ↦ A.rate_nn zero_le_one X i
 have hp:=a.B.pos
 have len:=a.B.len_pos
 gcongr
 exact D.wide_ratio h
lemma fine (dy:D.Dyed a X) (h:a.TinyBox p.W N)
  (deg : ∀ i, ((p.P i).stamp (X i)).degree ≤ s.M)
  {V} (v:total p X≤(1+s.ε)*V):
  q.Cheap a (exp a.B.y*((1+s.ε)^2*V)):=by
 refine q.mono (q.thread.cheap h.toOK dy.valid dy.settles (dy.sharp h)) ?_
 rw [Loom.bill]
 apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
 have pr:=price_nn (A.tag X) A.k
 refine le_trans ?_ ((s.sharp X deg).trans ?_)
 · apply add_le_add le_rfl
   rw [div_le_iff₀ a.B.len_pos,div_mul_eq_mul_div,mul_div_assoc]
   exact mul_le_mul_of_nonneg_left h.thin pr
 · rw [sq,mul_assoc]
   exact mul_le_mul_of_nonneg_left v (add_nonneg zero_le_one s.εpos.le)
lemma low_cost (h:a.TinyBox p.W N) (lo:D.booth.Low a):
  q.Cheap a (exp a.B.y*((1+s.ε)^2*p.W)):=by
 obtain ⟨X,dy,hx⟩:=D.low lo
 exact q.fine dy h (fun i ↦ s.degree i _ (hx i)) (s.small X hx)
lemma at_zone (h:a.TinyBox p.W N) (hx:D.booth.AtZone N a)
  {V} (v:0<V) (cheap:q.Cheap a (exp a.B.y*((1+s.ε)^2*V))):
  q.Cheap a ((exp D.zone*V)*(1+rel N (save ι A.k))):=by
 refine q.mono cheap ?_
 have ub:a.B.x-D.zone≤1/N:=(abs_le.mp hx).2
 have ub':a.B.y-a.B.x≤1/N:=h.short
 have e:exp a.B.y≤exp D.zone*(1+s.ε):=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s.near (exp_pos D.zone).le)
  rw [← exp_add,exp_le_exp]
  rw [show 2/(N:ℝ)=1/N+1/N by ring]
  linarith only [ub,ub']
 calc
  _≤exp D.zone*(1+s.ε)*((1+s.ε)^2*V):=
   mul_le_mul_of_nonneg_right e (by positivity)
  _=(exp D.zone*V)*(1+s.ε)^3:=by ring
  _≤_:=mul_le_mul_of_nonneg_left s.triple (by positivity)
lemma fresh (h:a.TinyBox p.W N) (hx:D.booth.AtZone N a) (lo:D.booth.Low a):
  q.Cheap a (D.booth.bandM*(1+rel N (save ι A.k))):=
 q.at_zone h hx p.W_pos (q.low_cost h lo)
lemma midnight (h:a.TinyBox p.W N) (hx:a.B.x ≤ -(Showcase.range ι N/2))
  (lo:D.booth.Low a):q.Cheap a (tiny ι N):=by
 refine q.mono (q.low_cost h lo) (le_trans ?_ s.dark)
 have w:=p.W_pos
 have ep:=s.εpos
 calc
  _≤2*exp a.B.x*((1+1)^2*p.W):=by
   gcongr
   · exact a.B.exp_lt.le
   · exact s.εle
  _=exp a.B.x*(8*p.W):=by ring
  _≤_:=by gcongr
lemma launch (h:a.Wide p.W N) (hx:Launch N a) (hl:D.booth.Low a∨D.booth.Test a):
  q.Cheap a (D.booth.bandM*tiny ι N):=by
 obtain ⟨X,dy,u⟩ : ∃ X,D.Dyed a X ∧ ∀ i,X i∈s.page i:=by
  rcases hl with l|t
  · obtain ⟨X,dy,b⟩:=D.low l
    exact ⟨X,dy,fun i ↦ s.low_page i (b i)⟩
  · obtain ⟨X,dy,b⟩:=D.test t
    exact ⟨X,dy,fun i ↦ s.test_page i (b i)⟩
 exact q.mono (q.rough dy h ((abs_le.mp hx).2.trans (le_add_of_nonneg_right zero_le_one)))
  (D.launch X u)
lemma old (i) (h:a.Wide p.W N) (hx:D.booth.AtZone N a) (o:D.booth.Old i a):
  q.Cheap a (D.booth.M i*tiny ι N):=by
 obtain ⟨X,dy,pre⟩:=D.old o
 have ub:a.B.x≤D.zone+1:=
  sub_le_iff_le_add'.mp ((abs_le.mp hx).2.trans ((div_le_one s.Npos).mpr s.large.le))
 refine q.mono (q.rough dy h ub) ?_
 exact (mul_le_mul_of_nonneg_left ((D.step i).old X pre).1 (exp_pos D.zone).le).trans_eq
  (mul_assoc ..).symm
lemma new (i) (h:a.TinyBox p.W N) (hx:D.booth.AtZone N a) (t:D.booth.New i a):
  q.Cheap a (D.booth.M i*(1+rel N (save ι A.k))):=by
 obtain ⟨X,dy,post⟩:=D.new t
 refine q.at_zone h hx (D.step i).pos (q.fine dy h (fun j ↦ ?_) ((D.step i).total post))
 rcases post j with l|⟨_,e⟩
 · exact s.degree j _ l
 · rw [e]; exact (D.step j).degree
end Equipped
end CurveBSD.BSD.P2.Primary.Prepare
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real Showcase
open scoped Classical Topology
private lemma liftList {E F:Level} (le:E≤F) (T:Finset (FPlace E))
  (c:FPlace E → ℝ) (hn : ∀ w∈T,0≤c w):
  ∃ (U:Finset (FPlace F)) (d:FPlace F → ℝ),0≤d ∧
   (∀ v∈U, ∃ w∈T,Level.below le (.finite v) = .finite w∧v.p=w.p∧d v=c w) ∧
   ∑ v∈U,F.mass (.finite v)*d v = ∑ w∈T,E.mass (.finite w)*c w:=by
 let:Algebra E F:=(Level.incl le).toAlgebra
 letI:Module.Free (E:Type) (F:Type):=Module.Free.of_divisionRing _ _
 let aboveData (w:FPlace E):=
  univ.map (Function.Embedding.subtype (fun v:FPlace F ↦ v.below E=w))
 have below (w:FPlace E) v (h:v∈aboveData w):v.below E=w:=by
  obtain ⟨v,_,rfl⟩:=mem_map.mp h
  exact v.2
 let d (v:FPlace F):=max (c (v.below E)) 0
 have eq (w) (hw:w∈T) v (h:v∈aboveData w):d v=c w:=by
  unfold d; rw [below _ _ h,max_eq_left (hn w hw)]
 refine ⟨T.biUnion aboveData,d,fun _ ↦ le_max_right .., ?_, ?_⟩
 · intro v hv
   obtain ⟨w,hw,h⟩:=mem_biUnion.mp hv
   cases below w v h
   exact ⟨_,hw,rfl,(v.p_below E).symm,eq _ hw _ h⟩
 · rw [sum_biUnion (fun _ _ _ _ ne => disjoint_left.mpr (fun v h h' =>
    ne ((below _ v h).symm.trans (below _ v h'))))]
   refine sum_congr rfl (fun w hw => ?_)
   rw [sum_congr (g:=fun v => F.mass (.finite v)*c w) rfl
    (fun v h => by rw [eq _ hw v h]), ← sum_mul,sum_map]
   apply congrArg (· * c w)
   change ∑ v:{v:FPlace F // v.below E=w},
    (v.1.localDegree:ℝ)/Module.finrank ℚ F =
    (w.localDegree:ℝ)/Module.finrank ℚ E
   rw [← sum_div, ← Nat.cast_sum,FPlace.sum_localDegree,
    ← Module.finrank_mul_finrank ℚ E F,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
variable {ι:Type} [Fintype ι] [LinearOrder ι] {p:Problem ι} {A:Agenda p} {N:ℕ}
variable {s:Stock A N} {D:Stage s}
namespace Equipped
variable (q:Equipped D) {a:Blob D.ink}
private lemma risk_bound (hw:a.Wide p.W N):
  (4/tiny ι N^2)*(a.B.bound .all A.r p.W/p.W)≤exp a.B.x*A.risk N:=by
 have w:=p.W_pos
 have hn:a.B.ν/p.W≤2*exp a.B.x:=by
  rw [div_le_iff₀ w,mul_comm _ p.W]
  exact a.B.ν_le_μ_mul_exp.trans
   (mul_le_mul hw.usable a.B.exp_lt.le (exp_pos _).le w.le)
 have hp:=a.B.pos
 have hl:=a.B.len_pos
 have hr:0≤A.r none:=A.tariff _
 rw [Agenda.risk,mul_left_comm (exp _)]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 change ((a.B.ν/((1:ℕ):ℝ))*(p.W+A.r none*a.B.h*a.B.len⁻¹))/p.W≤_
 rw [Nat.cast_one,div_one,mul_div_right_comm,mul_assoc (A.r none), ← div_eq_mul_inv,
  ← mul_assoc (exp _),mul_comm (exp _) 2]
 exact mul_le_mul hn
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.wide_ratio hw) hr))
  (by positivity) (by positivity)
omit [LinearOrder ι] in
private lemma tolerate {x y lost m M:ℝ} (s:Stock A N)
  (hx : |x-m| ≤ s.fine*m) (hM : |m-M| ≤ s.ε*M)
  (nn : 0 ≤ lost) (bd : lost ≤ s.fine * m) (eq : y + lost = x) :
  |y-M| ≤ rel N (save ι A.k)*M:=by
 have Mm:0≤M:=(mul_nonneg_iff_of_pos_left s.εpos).mp ((abs_nonneg _).trans hM)
 have mn : 0 ≤ m := (mul_nonneg_iff_of_pos_left s.fine_pos).mp (nn.trans bd)
 have m2:m≤2*M:=by
  linarith only [(abs_le.mp hM).2,mul_le_mul_of_nonneg_right s.εle Mm]
 have sm : s.fine * m ≤ s.ε * (2*M) := mul_le_mul (min_le_left ..) m2 mn s.εpos.le
 have r:5*s.ε≤rel N (save ι A.k):=by linarith only [s.absorb,s.εpos]
 rw [abs_le] at hx hM ⊢
 constructor <;>
  linarith only [hx,hM,nn,bd,eq,sm,mul_le_mul_of_nonneg_right r Mm]
lemma prune (hw:a.Wide p.W N)
  {E} (le:E≤D.F) (resolved:D.μ.loom.Resolved le a)
  (T:Finset (FPlace E)) (c:FPlace E → ℝ)
  {scale amount target} (hs:0<scale)
  (total : |∑ w∈T,E.mass (.finite w)*c w-amount| ≤ s.fine*amount)
  (est : |scale*amount-target| ≤ s.ε*target)
  (risk : exp a.B.x * A.risk N ≤ s.fine * (scale * amount))
  {P:FPlace D.F → Blob D.ink → Prop}
  (moves : ∀ w∈T,0<c w∧E.Unram w.p∧w.p∈D.S ∧
   ∃ b:Blob D.ink,b.OK p.W∧b.k=a.k∧D.μ.loom.Resolved le b ∧
    D.μ.loom.Jump le w a b (scale*c w) ∧ ∀ v:FPlace D.F,v.p=w.p → P v b):
  Echo q.g q.e N (save ι A.k) a target P:=by
 obtain ⟨U,d,nn,info,sum⟩:=liftList le T (fun w ↦ scale*c w)
  (fun w h ↦ (mul_pos hs (moves w h).1).le)
 obtain ⟨r⟩:=q.thread.kernel hw.usable
 let keep v:=4*r.κ v (d v)≤d v*tiny ι N^2
 refine ⟨U.filter keep,d,?_,?_⟩
 · intro v hv
   obtain ⟨hu,hk⟩:=mem_filter.mp hv
   obtain ⟨w,h,below,pv,de⟩:=info v hu
   obtain ⟨pos,u,inS,b,hb,k,rb,jump,last⟩:=moves w h
   rw [← pv] at u inS
   rw [← de] at jump
   exact ⟨by rw [de]; exact mul_pos hs pos,b,last v pv,
    r.similar le v w below u (fun i ↦ (D.μ.d i).unimodular inS)
     hw.toOK hb k resolved rb jump rfl (tinypos ι N).le hk⟩
 simp_rw [q.disp.weight]
 refine tolerate s ?_ est ?_ ?_ (U.sum_filter_add_sum_filter_not keep _)
 · rw [sum]
   simp_rw [mul_left_comm (E.mass _) scale]
   rw [← mul_sum,← mul_sub,abs_mul,abs_of_pos hs,mul_left_comm s.fine]
   exact mul_le_mul_of_nonneg_left total hs.le
 · exact sum_nonneg (fun v _ ↦ mul_nonneg (D.F.mass_pos _).le (nn v))
 · refine le_trans ?_ ((risk_bound hw).trans risk)
   refine le_trans ?_ (mul_le_mul_of_nonneg_left (r.total (U.filter (¬ keep ·)) d nn)
    (by positivity))
   rw [mul_sum]
   refine sum_le_sum fun v hv ↦ ?_
   rw [mul_left_comm (4/_),div_mul_eq_mul_div]
   apply mul_le_mul_of_nonneg_left _ (D.F.mass_pos _).le
   rw [le_div_iff₀ (pow_pos (tinypos _ _) 2)]
   exact le_of_not_ge (mem_filter.mp hv).2
end Equipped
end CurveBSD.BSD.P2.Primary.Prepare
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
open Showcase
variable [LinearOrder ι] {p:Problem ι} {A:Agenda p} {N:ℕ}
variable {s:Stock A N} {D:Stage s}
namespace Equipped
variable (q:Equipped D) {a:Blob D.ink}
lemma band {X} (dy:D.Dyed a X) (page : ∀ i,X i∈s.page i)
  (hw:a.Wide p.W N) (hx:Launch N a)
  {P:Blob D.ink → Prop}
  (turn : ∀ g∈a.tint, ∀ B, ∃ b:Blob D.ink,b.B=B∧b.k=a.k∧P b ∧
   ∀ c,D.μ.loom.Match a b (c*g) c):
  D.booth.BandEcho q.g q.e p.W N (save ι A.k) a P:=by
 intro l r hl hr hab
 have ra:=dy.resolved D.bf D.lb (fun i => D.base i _ (page i))
 obtain ⟨t,ht,tint⟩:=dy.tint
 have hf:=Stage.good D.le ht
 have hb:=Stage.good D.lb ht
 let C:=(t.fiber D.B).image (fun c:D.B.G => c⁻¹)
 have frac:D.ink.frac a.tint=C.card/(Fintype.card D.B.G:ℝ):=by
  unfold C
  rw [tint,card_image_of_injective _ inv_injective,tint_frac hb]
  exact tint_frac hf
 let f:=C.card/(Fintype.card D.B.G:ℝ)
 let aim:=exp D.zone*(a.B.h*f*(exp r-exp l))
 let pay:=f*(exp r-exp l)*exp (D.zone-a.B.x)
 have eq:exp a.B.x*a.B.h*pay=aim:=by
  unfold pay aim
  rw [exp_sub]
  field_simp
 have n:0<notch N:=s.unit_pos
 have big:exp D.zone*floorWind N D.B≤aim:=by
  have cn:1≤(C.card:ℝ):=by exact_mod_cast ((t.fiber_nonempty D.B).image _).card_pos
  have gap:exp (-1)*notch N≤exp r-exp l:=calc
   _≤exp l*(exp (r-l)-1):=
    mul_le_mul (exp_le_exp.mpr hl)
     (hab.trans (le_sub_iff_add_le.mpr (add_one_le_exp _))) n.le (exp_pos l).le
   _=_:=by rw [mul_sub,← exp_add,add_sub_cancel,mul_one]
  unfold aim f floorWind
  have hp:=a.B.pos
  gcongr
  exact hw.height
 rw [show D.booth.bandM*(a.B.h/p.W*D.ink.frac a.tint*(exp r-exp l))=aim by
  rw [frac,show D.booth.bandM=exp D.zone*p.W from rfl]
  unfold aim f
  have w:=p.W_pos
  field_simp]
 obtain ⟨T,ok,sum⟩:=D.wind a.B.x l r hx hl hr hab C
 refine q.prune hw D.bf ra T (fun w => logPeriod w.p)
  (mul_pos (exp_pos a.B.x) a.B.pos) (amount:=pay) sum ?_ ?_ ?_
 · rw [eq,sub_self,abs_zero]
   exact mul_nonneg s.εpos.le ((by unfold floorWind; positivity:0≤exp D.zone *
    floorWind N D.B).trans big)
 · rw [eq]
   exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp hx).2)
    (A.risk_nn N)) <| D.band.trans (mul_le_mul_of_nonneg_left big s.fine_pos.le)
 intro w hw'
 obtain ⟨prime,_,un,c,jump⟩:=ok w hw'
 obtain ⟨h,hh,fr⟩:=mem_image.mp c
 obtain ⟨h,rfl⟩:=D.B.surjective_res h
 have mem:D.F.res h∈a.tint:=by
  rwa [tint,Tint.res_mem_fiber hf, ← Tint.res_mem_fiber hb]
 obtain ⟨b,box,k,pb,m⟩:=turn _ mem (a.B.trans (logPeriod w.p))
 have hb:b.OK p.W:=
  ⟨by rw [box,FreqBox.trans_μ]; exact hw.usable,by rw [k]; exact hw.nn⟩
 refine ⟨logPeriod_pos _,un,prime,b,hb,k,?_,.translate box ?_,fun v pv =>
  ⟨by rw [q.disp.jump,pv,box],by rw [box]; exact jump,k,pb⟩⟩
 · intro g g' e
   obtain ⟨i,l⟩:=ra (g*D.F.res h) (g'*D.F.res h) (by rw [map_mul,map_mul,e])
   refine ⟨(m g).1.symm.trans (i.trans (m g').1),fun h' => ?_⟩
   have hm:=(m g).1.mpr h'
   exact ((m g).2 hm).symm.trans ((l hm).trans ((m g').2 (i.mp hm)))
 · intro g g' e
   obtain ⟨i,l⟩:=ra g (g'*D.F.res h)
    (by rw [map_mul,Level.restr_res,e,←fr,inv_mul_cancel_right])
   exact ⟨i.trans (m g').1,fun h' => (l h').trans ((m g').2 (i.mp h'))⟩
lemma echo_low (hw:a.Wide p.W N) (hx:Launch N a) (lo:D.booth.Low a):
  D.booth.BandEcho q.g q.e p.W N (save ι A.k) a D.booth.Low:=by
 obtain ⟨X,dy,hX⟩:=D.low lo
 have star:a.tint=D.star:=lo.tint
 refine q.band dy (fun i => s.low_page i (hX i)) hw hx (fun g hg B ↦ ?_)
 obtain ⟨f,rfl⟩:=D.F.surjective_res g
 rw [star] at hg
 have unity:=(D.res_star f).mp hg
 let Y i:=(p.P i).swing f (X i)
 have hY i:Y i∈s.low i:=s.swing i _ (hX i) _ unity
 let b:Blob D.ink:=⟨B,D.star,fun i ↦ D.brush i (Y i),a.k⟩
 refine ⟨b,rfl,rfl,⟨rfl,fun i ↦ D.mem_low.mpr ⟨_,hY i,rfl⟩⟩,fun c ↦ ?_⟩
 obtain ⟨u,rfl⟩:=D.F.surjective_res c
 rw [← map_mul]
 constructor
 · rw [star,show b.tint=D.star from rfl,D.res_star,D.res_star,map_mul,unity,mul_one]
 intro hc
 rw [star,D.res_star] at hc
 funext i
 change a.paint i _=D.brush i (Y i) _
 rw [dy.paint]
 apply Subtype.ext
 refine (D.moves_res (dy.based i) hc).unique (A.full i) ?_
 rw [map_mul,unity,mul_one] at hc
 exact ((A.full i).moves (A.table i) unity (X i)).trans
  (D.moves_res (D.low_based (hY i)) hc)
lemma echo_test (hw:a.Wide p.W N) (hx:Launch N a) (ht:D.booth.Test a):
  D.booth.BandEcho q.g q.e p.W N (save ι A.k) a
   (fun b ↦ b.paint=a.paint∧D.booth.star⊆b.tint):=by
 obtain ⟨X,dy,hX⟩:=D.test ht
 obtain ⟨t,tmem,tint⟩:=dy.tint
 refine q.band dy (fun i => s.test_page i (hX i)) hw hx (fun h hh B => ?_)
 let b:Blob D.ink:=⟨B,univ.filter (fun c:D.F.G ↦ c*h∈a.tint),a.paint,a.k⟩
 have iff (c):c∈b.tint ↔ c*h∈a.tint:=
  mem_filter.trans (and_iff_right (mem_univ c))
 refine ⟨b,rfl,rfl,⟨rfl,fun c hc ↦ ?_⟩,fun c ↦ ?_⟩
 · rw [iff,tint,D.tint_mem tmem,map_mul,(D.mem_star _).mp hc,one_mul]
   rwa [tint,D.tint_mem tmem] at hh
 · refine ⟨(iff c).symm,fun _ ↦ ?_⟩
   funext i
   change a.paint i _=a.paint i _
   apply Subtype.ext
   rw [dy.paint,D.base_brush (A.based i _ (hX i)),D.base_brush (A.based i _ (hX i))]
end Equipped
end CurveBSD.BSD.P2.Primary.Prepare
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
open Showcase
variable [LinearOrder ι] {p:Problem ι} {A:Agenda p} {N:ℕ}
variable {s:Stock A N} {D:Stage s}
namespace Equipped
variable (q:Equipped D) {a:Blob D.ink}
variable {i:ι} {X:Tuple p}
private lemma swapped (i:ι) (dy:D.Dyed a X):
  D.Dyed (D.booth.swap i a) (Function.update X i (D.Y i)):=by
 refine ⟨dy.tint,fun j ↦ ?_,fun j ↦ ?_⟩
 · by_cases h:j=i
   · subst j; rw [Function.update_self]; exact D.based i _ (.inr rfl)
   rw [Function.update_of_ne h]
   exact dy.based j
 · by_cases h:j=i
   · subst j
     simp only [Showcase.swap,Function.update_self]
     rfl
   simp only [Showcase.swap,Function.update_of_ne h,dy.paint]
private lemma contact (o:D.booth.Old i a) (dy:D.Dyed a X)
  {w:FPlace (D.E i)} {j} (prime:w.p∈D.S) (sig:(p.P i).Signal (X i) (D.Y i) w j)
  (c) (hc:c∈a.tint):
  (D.μ.loom.reel i).Contact (p.scale D.F) (Level.restr (D.ef i) c•w) j
   (a.paint i c) ((D.booth.swap i a).paint i c):=by
 obtain ⟨g,rfl⟩:=D.F.surjective_res c
 rw [o.tint] at hc
 have unity:=(D.res_star g).mp hc
 rw [dy.paint,(swapped i dy).paint,Function.update_self,Level.restr_res]
 have t:=sig.turn (A.full i) (D.moves_res (dy.based i) unity)
  (D.moves_res (D.based i _ (.inr rfl)) unity)
 refine (D.μ.d i).contact _ ?_ j _ _ (fun v hv ↦
  ⟨t.all v (Pencil.origin_of_res hv),t.contact v hv⟩)
 rwa [FPlace.p_smul]
private lemma jump (o:D.booth.Old i a) (dy:D.Dyed a X)
  {w:FPlace (D.E i)} {j} (prime:w.p∈D.S) (sig:(p.P i).Signal (X i) (D.Y i) w j)
  (pos:0<j) (hk:0<a.k i) (sm:a.k i*a.B.h≤p.a i):
  D.μ.loom.Jump (D.ef i) w a (D.booth.swap i a)
   (exp a.B.x*(p.a i/a.k i)*(j*logPeriod w.p)):=
 Loom.Jump.change i j pos hk sm rfl rfl (fun _ ne ↦ (Function.update_of_ne ne ..).symm)
  (contact o dy prime sig)
private lemma time_bound (hx:D.booth.AtZone N a):
  |exp a.B.x-exp D.zone| ≤ s.ε*exp D.zone:=by
 have r : |a.B.x-D.zone| ≤ 2/N:=
  le_trans hx (div_le_div_of_nonneg_right (by norm_num) s.Npos.le)
 have f:exp a.B.x≤(1+s.ε)*exp D.zone:=by
  rw [← div_le_iff₀ (exp_pos _), ← exp_sub]
  exact (exp_le_exp.mpr (abs_le.mp r).2).trans s.near
 have b:exp D.zone≤(1+s.ε)*exp a.B.x:=by
  rw [← div_le_iff₀ (exp_pos _), ← exp_sub]
  rw [abs_sub_comm] at r
  exact (exp_le_exp.mpr (abs_le.mp r).2).trans s.near
 rw [abs_le]
 refine ⟨?_,by linarith only [f]⟩
 rcases le_total (exp D.zone) (exp a.B.x) with le|le
 · exact le_trans (neg_nonpos.mpr (mul_nonneg s.εpos.le (exp_pos _).le)) (sub_nonneg.mpr le)
 · linarith only [b,mul_le_mul_of_nonneg_left le s.εpos.le]
lemma echo_swap (hw:a.Wide p.W N) (hx:D.booth.AtZone N a) (o:D.booth.Old i a)
  (hk:0<a.k i) (sm:a.k i*a.B.h≤1 / √N):
  Echo q.g q.e N (save ι A.k) a (D.booth.M i/a.k i)
   (fun _ b ↦ b=D.booth.swap i a):=by
 obtain ⟨X,dy,pre⟩:=D.old o
 have step:=D.step i
 have base:=(step.old X pre).2.2
 have ra:=dy.resolved (D.ef i) step.le base
 have rb:D.μ.loom.Resolved (D.ef i) (D.booth.swap i a):=by
  refine (swapped i dy).resolved (D.ef i) step.le fun j ↦ ?_
  by_cases h:j=i
  · subst j; rw [Function.update_self]; exact step.based
  rw [Function.update_of_ne h]
  exact base j
 obtain ⟨b,inS⟩:=D.echo i (X i) pre.own
 let k:=p.a i/a.k i
 have kp:0<k:=div_pos (aper p i) hk
 have sm':=sm.trans (s.slope i)
 have h:=(p.P i).ht_nonneg' (D.Y i)
 refine q.prune hw (D.ef i) ra b.T (fun w ↦ b.j w*logPeriod w.p)
  (mul_pos (exp_pos a.B.x) kp) b.total ?_ ?_ ?_
 · have t:D.booth.M i/a.k i=exp D.zone*k*(p.P i).ht (D.Y i):=by
    change exp D.zone*value p i (D.Y i)/_=_
    unfold value k; ring
   rw [t, ← sub_mul, ← sub_mul,abs_mul,abs_of_nonneg h,abs_mul,abs_of_pos kp,
    ← mul_assoc, ← mul_assoc s.ε]
   exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (time_bound hx) kp.le) h
 · have kn:notch N≤k:=hw.height.trans ((le_div_iff₀' hk).mpr sm')
   rw [mul_assoc (exp _) k,mul_left_comm s.fine]
   refine mul_le_mul_of_nonneg_left (D.point.trans ?_) (exp_pos _).le
   exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step.tall s.unit_pos.le |>.trans
    (mul_le_mul_of_nonneg_right kn h)) s.fine_pos.le
 · intro w hw'
   obtain ⟨pos,_,un,sig⟩:=b.info w hw'
   exact ⟨mul_pos (Nat.cast_pos.mpr pos) (logPeriod_pos _),un,inS w hw',D.booth.swap i a,
    ⟨hw.usable,hw.nn⟩,rfl,rb,jump o dy (inS w hw') sig pos hk sm',fun _ _ ↦ rfl⟩
end Equipped
end CurveBSD.BSD.P2.Primary.Prepare
end
section
open Filter
namespace CurveBSD
open Filter
open scoped Classical
namespace BSD.P2.Primary.Problem
open CurveBSD.BSD.P2.Count SharedCat
variable {ι:Type} [Fintype ι]
def Kickoff [DecidableEq ι] (p:Problem ι) (a:Addenda) (r:Option Level → ℝ):Prop:=
 ∃ (reg:ℕ → Register p),
  Tendsto (fun n ↦ (reg n).F) atTop atTop ∧
  (∀ n,a.tests r (reg n).world (reg n).coords p.W) ∧
  ∃ (u:Ultrafilter ℕ),(u:Filter ℕ)≤atTop ∧
  ∃ (Y:Type) (_:CompleteLattice Y) (_:MetricSpace Y) (_:LengthLattice Y)
   (_:CompleteSpace Y) (tr:Transport u (fun n ↦ (reg n).L) Y),
   a.support (fun n ↦ (reg n).world) (fun n ↦ (reg n).coords) p.W u Y tr ∧
   (∀ i x,tr.Rec (fun n ↦ (reg n).jet i x)) ∧
   (∀ {d:Pole},d.IsAnchor → 0<d → tr.Rec (fun n ↦ (reg n).depth d))
private lemma cap_ok [DecidableEq ι] (p:Problem ι) (F:Level):cap F (p.coords F)=1:=by
 have h:p.a⁺ = p.a:=posPart_of_nonneg (show 0≤p.a from fun i ↦ (p.a_pos i).le)
 rw [cap,coords,Canvas.volume_coords,h]
 change Canvas.volume p.a/(F.degree*Canvas.volume p.a)*_=_
 rw [mul_comm (F.degree:ℝ), ← div_div,div_self p.vol_pos.ne',
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr F.degree_pos.ne')]
variable [Nonempty ι]
private lemma fitted (p:Problem ι) (F:Level):Fitted (p.scale F):=by
 refine ⟨p.u,Nat.card ι,F.degree * ∏ i,p.a i,Nat.card_pos,?_,?_⟩
 · exact mul_pos (by exact_mod_cast F.degree_pos) (Finset.prod_pos (fun i _ ↦ p.a_pos i))
 · have eq:((F.degree * ∏ i,p.a i:ℚ):ℝ)=F.degree*Canvas.volume p.a:=by
    simp [Canvas.volume,finprod_eq_prod_of_fintype]
   rw [eq]
   rfl
omit [Nonempty ι] in
private lemma prepared [LinearOrder ι] (p:Problem ι) (hp : ∀ i,(p.P i).IsGeom)
  (r:Option Level → ℝ) (hr:0≤r) (k:ℕ):Preparation p r k:=by
 have : ∀ i,(p.P i).IsArith:=fun i ↦ (hp i).radical.isArith
 refine Prepare.sufficient (fun i ↦ (hp i).isFull) (fun A ↦ ?_) r hr k
 filter_upwards [A.stocked] with N h
 obtain ⟨s⟩:=h
 obtain ⟨D⟩:=s.stage
 apply D.prep
 intro w e de g th
 let q:Prepare.Equipped D:=⟨w,e,g,de,th⟩
 exact
  { zone:=D.late
    bandM_pos:=mul_pos (Real.exp_pos _) p.W_pos
    M_pos i:=mul_pos (Real.exp_pos _) (D.step i).pos
    tests:=D.tests
    all:=D.all
    star:=D.frac
    qty_lo i:=(s.qty_lo i).trans_eq (D.qty i).symm
    qty_hi i:=(D.qty i).trans_le (s.qty_hi i)
    inj_low _:=D.inj_low _
    high_low _:=D.high_low _
    midnight:=q.midnight
    launch:=q.launch
    fresh:=q.fresh
    echo_low:=q.echo_low
    echo_test:=q.echo_test
    old i:=q.old i
    new i:=q.new i
    echo_swap _:=q.echo_swap }
private lemma kickoff_sorted [LinearOrder ι] (p:Problem ι) (hp : ∀ i,(p.P i).IsGeom)
    (a:Addenda) (r:Option Level → ℝ) (hr:0≤r) (ha:a.At r p.W):
    Kickoff p a r:=by
  have : ∀ i,(p.P i).IsArith:=fun i ↦ (hp i).radical.isArith
  obtain ⟨k,hk⟩:=ha
  obtain ⟨C,D,δ,hD,hδ,ready⟩:=prepared p hp r hr k
  obtain ⟨w,e,hw,crit⟩:=hk (fun n ↦ (D n).scale) (fun n ↦ (D n).F)
    (fun n ↦ (D n).coords) (fun n ↦ p.fitted _) hD.grows (fun _ ↦ p.cap_ok _)
  choose g thread using fun n ↦ (hw n).2.1.stencil (D n).μ.good
  let E (n):Scene p C:={ toPrep:=D n,world:=w n,good:=(hw n).1,
                              r:=r,num:=k,e:=e n,g:=g n,thread:=thread n }
  have good : ∀ᶠ n in atTop,(g n).Good p.W∧(D n).s.Good (g n) (e n) p.W n δ:=by
    filter_upwards [ready] with n hn
    exact ⟨(thread n).good,hn _ (hw n).2.1 (thread n)⟩
  obtain ⟨u,le,Y,lat,met,ll,cp,tr,supp,reaches⟩:=
    crit g (fun n ↦ (D n).s) δ hδ (fun n ↦ (E n).reg.size_top) good
  have y:Yields E tr:=⟨hD,le,reaches⟩
  exact ⟨fun n ↦ (E n).reg,hD.grows,fun n ↦ (hw n).2.2,u,le,Y,lat,met,ll,cp,tr,
    supp,fun i x ↦ y.jet i x,y.anchor⟩
lemma kickoff [dec:DecidableEq ι] (p:Problem ι) (hp : ∀ i,(p.P i).Fit)
  (a:Addenda) (r:Option Level → ℝ) (hr:0≤r) (ha:a.At r p.W):
  Kickoff p a r:=by
 let ord:LinearOrder ι:=linearOrderOfSTO WellOrderingRel
 have eq:dec=ord.toDecidableEq:=Subsingleton.elim ..
 rw [eq]
 exact kickoff_sorted p (fun i ↦ (hp i).toGeom) a r hr ha
end BSD.P2.Primary.Problem
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.P2.Assembly.Lab
open Primary SharedCat
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι}
  {r:Option Level → ℝ}
  (l:Lab p r)
variable {A P:Pole}
private def Expressed (A:Pole) (z : ∀ n,Score (l.reg n).L):=
 l.tr.Rec z ∧ ∃ e:Term (Marker p.P), ∀ᶠ n in l.u,
  (z n).restrict ((l.reg n).cut A)=e.eval ((l.reg n).score A)
namespace Expressed
variable {l} {z z' : ∀ n,Score (l.reg n).L}
private lemma zero:l.Expressed A 0:=by
 exact ⟨.zero _,.const 0,.of_forall fun n => Score.map_zero ..⟩
private lemma inf (hz:l.Expressed A z) (hz':l.Expressed A z'):
  l.Expressed A (z⊓z'):=by
 obtain ⟨h,e,he⟩:=hz
 obtain ⟨h',e',he'⟩:=hz'
 refine ⟨h.inf h',e.inf e',?_⟩
 filter_upwards [he,he'] with n hn hn'
 rw [Term.eval, ← hn, ← hn']
 apply Score.ext; intro t
 exact Subtype.ext (by
  let a:=(l.reg n).cut A
  let x:=(z n).level t
  let y:=(z' n).level t
  change x⊓y⊓a=x⊓a⊓(y⊓a)
  rw [inf_inf_inf_comm,inf_idem])
private lemma shift (hz:l.Expressed A z) (u):
  l.Expressed A (fun n => (z n).shift u):=by
 obtain ⟨h,e,he⟩:=hz
 refine ⟨h.shift u,e.shift u,?_⟩
 filter_upwards [he] with n hn
 rw [Term.eval, ← hn]
 exact Score.map_shift ..
private lemma scale (hz:l.Expressed A z) (v):
  l.Expressed A (fun n => (z n).scale v):=by
 obtain ⟨h,e,he⟩:=hz
 refine ⟨h.scale v,e.scale v,?_⟩
 filter_upwards [he] with n hn
 rw [Term.eval, ← hn]
 exact Score.map_scale ..
end Expressed
variable [∀ i,(p.P i).IsArith]
private lemma expressed_pin (ha:0≤A) (anch:A.IsAnchor)
  (hp:0<P) (pin:P.IsPin):
  l.Expressed A (fun n => (l.reg n).depth P):=by
 refine ⟨l.ember hp, .atom (.pin P), ?_⟩
 filter_upwards [l.growsPole A,l.growsPole P] with n hn hn'
 rw [Term.eval,Register.score,ite_eq_left ⟨pin,hp⟩]
 apply Score.ext; intro t
 refine Subtype.ext ?_
 change ((l.reg n).depth P).level t⊓_=_
 rw [Register.depth_level _ hp hn',Register.slice_level _ ha hn hp hn', add_comm,splitCut _ (pin.smul _) anch]

private lemma split_expressed (ha:0≤A) {M:Type}
  {z:M → ∀ n,Score (l.reg n).L}
  (hz : ∀ i,l.Expressed A (z i))
  (e:Term M) : ∀ᶠ n in l.u,
   (e.eval (fun i => (z i n).restrict ((l.reg n).cut A))).Split:=by
 choose s hs using fun i => (hz i).2
 filter_upwards [l.growsPole A,
  eventually_all.mpr (fun m:(e.bind s).vars => l.growsMarker m),
  eventually_all.mpr (fun i:e.vars => hs i)] with n hl hn hn'
 rw [e.eval_congr (w:=fun i => (s i).eval _) (fun i hi => hn' ⟨i,hi⟩), ← Term.eval_bind]
 exact Register.eval_split _ ha hl (fun m hm => hn ⟨m,hm⟩)
private lemma lift_marker (ha:0≤A) (m:Marker p.P):
  ∃ z,l.Expressed A.anchor z ∧ ∀ᶠ n in l.u,
   (z n).restrict ((l.reg n).cut A)=(l.reg n).score A m:=by
 cases m with
 | jet i x =>
    exact ⟨_,⟨l.jet i x,.atom (.jet i x),.of_forall fun n => rfl⟩,
     .of_forall fun n => rfl⟩
 | pin d =>
    by_cases h:d.IsPin∧0<d
    · have pin (c:Cell) (hc:0<d c.center):c.pole.IsPin:=by
       cases c with
       | place => exact Cell.isPin_place _ _
       | time x => exact False.elim (hc.ne' (h.1 _))
      obtain ⟨z,hz,eq⟩:=l.stencil ha h.2 (l.Expressed A.anchor)
       (fun _ hf _ hg => hf.inf hg)
       (fun c hc u v => ((l.expressed_pin (Pole.anchor_nonneg ha) (by simp)
        c.pole_pos (pin c hc)).shift u).scale v)
      refine ⟨z,hz, ?_⟩
      filter_upwards [eq,l.growsPole A,l.growsPole d] with n he hn hn'
      rw [Register.score,ite_eq_left h]
      apply Score.ext; intro t
      exact Subtype.ext ((he t).trans (Register.slice_level _ ha hn h.2 hn' _).symm)
    exact ⟨_, .zero, .of_forall fun n => by simp [Register.score,h,Score.restrict]⟩
private lemma gate_pin (ha:0≤A):
  ∃ z,l.Expressed A.anchor z ∧
   (l.tr.bar z).level 0=l.tr.cut (fun n => (l.reg n).cut A.pin):=by
 rcases (Pole.pin_nonneg ha).eq_or_lt with e|hp
 · refine ⟨_, .zero, ?_⟩
   change (l.tr.bar (fun _ => 0)).level 0=_
   simp [← e,Register.cut_zero,l.tr.cut_top]
 refine ⟨_,(l.expressed_pin (Pole.anchor_nonneg ha) (by simp) hp (by simp)).shift (-1), ?_⟩
 rw [l.tr.bar_shift (l.uniform_depth hp),Score.level_shift,zero_sub,neg_neg]
 refine (l.tr.level_bar_stable (l.uniform_depth hp)
  (fun t => (p.W-(t⁺ • A.pin).width)⁺) ?_ 1).1.symm.trans (l.tr.cut_congr ?_)
 · filter_upwards [l.growsPole A.pin] with n hl t
   rw [Register.depth_level _ hp hl]
   exact Register.size_cut _ (smul_nonneg (posPart_nonneg _) hp.le) (hl.smul _)
 · filter_upwards [l.growsPole A.pin] with n hl
   simpa using (l.reg n).depth_level hp hl 1
private lemma sheet_law (ha:0≤A):
  Law (reference p.u p.P p.a (p.W-A.width)) (l.sheet.cut A) (l.sheet.raw A):=by
 obtain ⟨Z,hZ,gate⟩:=l.gate_pin ha
 choose z hz hl using l.lift_marker ha
 let f (m):=Option.elim m Z z
 have hf (m):l.Expressed A.anchor (f m):=by
  cases m
  · exact hZ
  · exact hz _
 have hn:=Pole.anchor_nonneg ha
 refine (l.cut_lever hn).law f (fun m => (hf m).1) (l.split_expressed hn hf)
  ?_ (l.cut_pair ha) (fun n => (l.reg n).score A) ?_ hl ?_
 · change (l.tr.bar Z).level 0⊓_=_
   rw [gate, ← l.tr.cut_inf]
   apply l.tr.cut_congr
   refine .of_forall fun n => ?_
   rw [← splitCut _ (by simp) (by simp),Pole.pin_add_anchor]
 · intro e
   filter_upwards [l.growsPole A,eventually_all.mpr
    (fun m:e.vars => l.growsMarker m)] with n ha' he
   exact Register.size_eval _ ha ha' (fun m hm => he ⟨m,hm⟩)
 · intro m t
   have hp:l.tr.Pair (fun n => (l.reg n).table.raw A m t) (l.sheet.raw A m t):=by
    cases m with
    | jet i x => exact (l.jet_pair i x t).inf (l.cut_pair ha)
    | pin d =>
      simp only [Table.raw]
      split_ifs with h
      · exact l.cut_pair (add_nonneg ha (smul_nonneg (posPart_nonneg _) h.2.le))
      · exact l.cut_pair ha
      · exact .bot _
   apply hp.congr
   filter_upwards [l.growsPole A,l.growsMarker m] with n ha' hm
   exact (Register.score_level _ ha ha' hm t).symm
lemma sheet_model:l.sheet.Models (reference p.u p.P p.a) p.W where
 sup {A B} ha hb:=by
  refine (l.cut_pair (ha.trans le_sup_left)).eq ((l.cut_pair ha).inf (l.cut_pair hb)) ?_
  filter_upwards [l.growsPole A,l.growsPole B] with n hl hl'
  exact Register.cut_sup _ ha hl hb hl'
 size_eq {A} ha:=
  (l.cut_pair ha).size_eq ((l.growsPole A).mono fun _ => Register.size_cut _ ha)
 jet_le _ _ _:=l.sheet_zero ▸ le_top
 law ha:=l.sheet_law ha
end BSD.P2.Assembly.Lab
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual
open scoped Classical
namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff}
 {ι:Type} {c:Coords σ} {l:Loom ι c}
structure Solid (a:l.Pattern F) (s:Shade F) (p:l.Labels):Prop where
 subset:s.colors⊆a.tint
 labels : ∀ g∈s.colors,a.labels g=p
lemma Solid.example {a:l.Pattern F} {s:Shade F} {p:l.Labels} (h:Solid a s p):
  ∃ g∈a.tint,a.labels g=p:=by
 obtain ⟨g,hg⟩:=s.colors_nonempty
 exact ⟨g,h.subset hg,h.labels _ hg⟩
section
variable [Fintype ι]
structure Step (a:l.Pattern F) (z:ℝ) where
 u:ℝ
 y:ι → ℝ
 pos:0<u
 cube:Cube y
 lt:z<a.value u y
namespace Step
variable {a:l.Pattern F} {z W:ℝ} (q:Step a z)
abbrev B:=a.B.resize q.u q.pos
lemma u_le (ha:a.OK W) (hz:0≤z):q.u≤a.B.h:=by
 rw [← div_le_one a.B.pos]
 have hn:0 ≤ ∑ i,a.k i*q.y i:=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha.nn i) (q.cube.1 i)
 have:=q.lt
 unfold Blob.value at this
 linarith
lemma le (ha:a.OK W) (hz:0≤z):q.B≤a.B:=
 ⟨le_rfl,q.u_le ha hz⟩
lemma usable (ha:a.OK W) (hz:0≤z):q.B.μ≤W:=
 (FreqBox.μ_mono (q.le ha hz)).trans ha.usable
lemma reach (ha:a.OK W) (hz:0≤z) (i:ι):
  q.y i≤Loom.reach (a.k i):=by
 rw [Loom.reach,le_div_iff₀ (zero_lt_one.trans_le (le_max_left ..)),mul_comm,
  max_mul_of_nonneg _ _ (q.cube.1 i),one_mul]
 refine max_le (q.cube.2 i) ?_
 have:=q.lt
 unfold Blob.value at this
 have h:a.k i*q.y i ≤ ∑ j,a.k j*q.y j:=
  Finset.single_le_sum (fun j _ => mul_nonneg (ha.nn j) (q.cube.1 j)) (Finset.mem_univ i)
 linarith [div_pos q.pos a.B.pos]
end Step
end
namespace Fleet
variable (S:Fleet A t)
lemma world_good:S.world.Good:=S.good
noncomputable local instance projection2707L87p1:BsdAux.TypeOf (@world_good) := @world_good
variable {W V z:ℝ}
abbrev base (c:Coords σ) (W:ℝ) (B:FreqBox) (s:Shade F):A.Emit (wire F c W):=
 toDual (S.ker c W B s)
lemma base_eq (c:Coords σ) (hw:0≤W) (B:FreqBox) (s:Shade F):
  S.base c W B s=S.world.parcel c W B s.colors:=by
 rw [base,S.ker_eq c hw]
 rfl
lemma size_base (c:Coords σ) {B:FreqBox} (h:B.μ≤W) (s:Shade F):
  size (S.base c W B s)=s.units c*B.μ:=
 (size_eq_codim _).trans (S.codim_ker c B h s)
lemma free_base (c:Coords σ) {B:FreqBox} (h:B.μ≤W)
  {k:Type} [Fintype k] (s:k → Shade F)
  (hd:Pairwise (Function.onFun Disjoint fun i => (s i).colors)):
  Free (fun i => S.base c W B (s i)):=by
 let t:=fun i => (s i).colors
 have e:(⨆ i,S.world.parcel c W B (t i)) =
   S.world.parcel c W B (Finset.univ.biUnion t):=by
  simp only [World.parcel]
  refine le_antisymm
   (iSup_le fun i => iSup₂_le fun g hg =>
    le_iSup₂_of_le g (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hg⟩) le_rfl)
   (iSup₂_le fun g hg => ?_)
  obtain ⟨i,-,hi⟩:=Finset.mem_biUnion.mp hg
  exact le_iSup_of_le i (le_iSup₂_of_le g hi le_rfl)
 simp only [Free,S.base_eq _ (B.μ_pos.le.trans h)]
 rw [e,S.world.size_parcel _ h,Finset.card_biUnion (fun _ _ _ _ hne => hd hne)]
 simp only [S.world.size_parcel _ h,Nat.cast_sum,Finset.mul_sum]
abbrev block (W:ℝ) (B:FreqBox) (s:Shade F) (J:Mat c c) (m:P2.Primary.Mask c):
  A.Emit (wire F c W):=
 S.world.probe W J m B s.colors
section
variable {B:FreqBox} {J:Mat c c}
lemma block_eq (hw:0≤W) (hv:W≤V) (B:FreqBox) (s:Shade F)
  {m:P2.Primary.Mask c} (hm:Allowed σ F (V-W) (m.take J)):
  S.block W B s J m=A.carry (feed F W V (m.take J)) (S.base m.coords V B s):=by
 rw [S.base_eq _ (hw.trans hv)]
 exact S.world.send_eq hw hv hm _ _
lemma block_le (hw:0≤W) (s:Shade F) (m:P2.Primary.Mask c)
  {B':FreqBox} (h:B≤B'):
  S.block W B s J m≤S.base c W B' s:=by
 rw [S.base_eq _ hw]
 exact (S.world.send_le hw (m.take J) _ _).trans (S.world.parcel_mono _ hw h le_rfl)
lemma block_mono (hw:0≤W) (hj:Moderate σ F J) (s:Shade F)
  {m n:P2.Primary.Mask c} (hm:m≤n) {B':FreqBox} (h:B≤B'):
  S.block W B s J m≤S.block W B' s J n:=
 S.world.probe_mono hw hj hm h le_rfl
lemma block_sup (hw:0≤W) (hj:Moderate σ F J) (s:Shade F) (m n:P2.Primary.Mask c):
  S.block W B s J (m⊔n)=S.block W B s J m⊔S.block W B s J n:=
 S.world.probe_sup hw hj m n B _
lemma block_compl (hw:0≤W) (hj:Moderate σ F J) (hi:Inj σ J) (s:Shade F) (m:P2.Primary.Mask c):
  S.block W B s J m⊔S.block W B s J mᶜ=S.base c W B s:=by
 rw [block,block, ← S.world.probe_sup hw hj,sup_compl_eq_top,S.world.probe_top hw hj hi,
  S.base_eq _ hw]
lemma block_disjoint (h:B.μ≤W) (hj:Moderate σ F J) (hi:Inj σ J)
  (s:Shade F) (m:P2.Primary.Mask c):
  Disjoint (S.block W B s J m) (S.block W B s J mᶜ):=
 S.world.disjoint_probe hj hi disjoint_compl_right h _
lemma size_block (h:B.μ≤W) (hj:Moderate σ F J) (hi:Inj σ J)
  (s:Shade F) (m:P2.Primary.Mask c):
  size (S.block W B s J m)=s.units m.coords*B.μ:=
 calc
  _=size (S.base m.coords W B s):=by
   rw [block,S.world.size_probe hj hi _ h,S.base_eq _ (B.μ_pos.le.trans h),
    S.world.size_parcel _ h]
  _=_:=S.size_base _ h _
end
variable [Fintype ι]
abbrev score (W:ℝ) (a:l.Pattern F):Score (A.Emit (wire F c W)):=
 (l.weave S.world W).simplex a
include S in
lemma tape_size (hc:cap F c=1) (hw:0≤W):
  size (⊤:A.Emit (wire F c W))=W:=
 (Loom.Good.tape_size S.world hw).trans (by rw [hc,one_mul])
variable {a:l.Pattern F}
lemma strict_le_base (ha:a.OK W) (hz:0≤z) (s:Shade F) (hs:a.tint⊆s.colors):
  (S.score W a).strict z≤S.base c W a.B s:=by
 have hw:=a.B.μ_pos.le.trans ha.usable
 rw [score,Layout.simplex_strict _ ha hz,S.base_eq _ hw]
 refine iSup₂_le fun q _ => ?_
 unfold Layout.piece
 exact (S.world.send_le hw _ _ _).trans
  (S.world.parcel_mono _ hw q.sub (Finset.singleton_subset_iff.mpr (hs q.mem)))
lemma strict_widen (hl:l.Good F) (ha:a.OK W) (hz:0≤z) (hv:W≤V):
  A.carry (widen F c W V) ((S.score V a).strict z)=(S.score W a).strict z:=by
 have ha':a.OK V:=⟨ha.usable.trans hv,ha.nn⟩
 change conduct (S.world.through W V 1) ((S.score V a).strict z)=_
 rw [score,Layout.simplex_strict _ ha' hz,score,Layout.simplex_strict _ ha hz]
 simp only [conduct_iSup]
 refine iSup_congr fun p => iSup_congr fun _ => ?_
 unfold Layout.piece Loom.weave
 dsimp only
 rw [World.probe,S.world.pass_send (a.B.μ_pos.le.trans ha.usable) hv (.one (by linarith))
  ((hl.moderate _).take _)]
 simp [World.probe]
variable {s:Shade F} {p:l.Labels}
lemma step_le (hl:l.Good F) (ha:a.OK W) (hz:0≤z) (hs:Solid a s p)
  (q:Step a z) {m:P2.Primary.Mask c} (hm:m≤l.pick q.y):
  S.block W q.B s (l.basis p) m≤(S.score W a).strict z:=by
 have hw:=a.B.μ_pos.le.trans ha.usable
 rw [score,Layout.simplex_strict _ ha hz,block,World.probe,S.world.send_colors]
 refine iSup₂_le fun g hg => le_iSup₂_of_le
  (⟨g,q.B,q.y,hs.subset hg,q.le ha hz,q.cube⟩:a.Piece)
  q.lt ?_
 unfold Layout.piece
 dsimp only
 rw [hs.labels g hg]
 exact S.world.probe_mono hw (hl.moderate p) hm le_rfl le_rfl
lemma piece_above (hl:l.Good F) (hw:0≤W) (B:FreqBox) (u:a.Piece)
  (h:u.B≤B) (hs:Solid a s p) (hc:u.c∈s.colors):
  (l.weave S.world W).piece u≤S.block W B s (l.basis p) (l.pick u.y):=by
 rewrite [Layout.piece,hs.labels _ hc]
 exact S.world.probe_mono hw (hl.moderate _) le_rfl h
  (Finset.singleton_subset_iff.mpr hc)
section
variable {k:Type} (s:k → Shade F) (p:k → l.Labels)
lemma strict_eq (hl:l.Good F) (ha:a.OK W) (hz:0≤z)
  (solid : ∀ i,Solid a (s i) (p i))
  (cover : ∀ g∈a.tint, ∃ i,g∈(s i).colors):
  (S.score W a).strict z =
   ⨆ i, ⨆ q:Step a z,S.block W q.B (s i) (l.basis (p i)) (l.pick q.y):=by
 refine le_antisymm ?_ <| iSup₂_le fun i q => S.step_le hl ha hz (solid i) q le_rfl
 rewrite [score,Layout.simplex_strict _ ha hz]
 refine iSup₂_le fun u hu => ?_
 obtain ⟨i,hi⟩:=cover _ u.mem
 let q:Step a z:=⟨u.B.h,u.y,u.B.pos,u.cube,hu⟩
 refine le_iSup₂_of_le i q ?_
 exact S.piece_above hl (a.B.μ_pos.le.trans ha.usable) q.B u
  ⟨u.sub.1,le_rfl⟩ (solid i) hi
lemma strict_assembly [Fintype k] {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
  {measure:A.Emit (wire F c W) → Y} {P:A.Emit (wire F c W) → Prop}
  (h:Assembly measure P) (hl:l.Good F) (ha:a.OK W) (hz:0≤z)
  (solid : ∀ i,Solid a (s i) (p i))
  (cover : ∀ g∈a.tint, ∃ i,g∈(s i).colors)
  (free:Free fun i => measure (S.base c W a.B (s i)))
  (disj : ∀ i m,Disjoint
   (measure (S.block W a.B (s i) (l.basis (p i)) m))
   (measure (S.block W a.B (s i) (l.basis (p i)) mᶜ)))
  (gen : ∀ i (q:Step a z), ∀ m≤l.pick q.y,P (S.block W q.B (s i) (l.basis (p i)) m)):
  P ((S.score W a).strict z):=by
 have hw:=a.B.μ_pos.le.trans ha.usable
 refine Eq.mpr (congrArg P (S.strict_eq s p hl ha hz solid cover)) <|
  h.join _ _ (fun i => iSup_le fun q => S.block_le hw _ _ (q.le ha hz)) free ?_
 intro i
 have hj:=hl.moderate (p i)
 exact h.masks Step.u (fun q => l.pick q.y)
  (fun q => S.block W q.B (s i) (l.basis (p i))) _
  (fun q _ _ le => S.block_mono hw hj _ le (q.le ha hz))
  (fun _ _ _ _ age le => S.block_mono hw hj _ le ⟨le_rfl,age⟩)
  (fun _ _ _ => S.block_sup hw hj ..) (disj i) (gen i)
end
end Fleet
end BSD.H.Slot
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual
open scoped Classical
namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff}
 {ι:Type} {c:Coords σ} {l:Loom ι c}
open Filter
variable {p:Nat.Primes}
def coeffs (F:Level) (p:Nat.Primes):Subring Qbar :=
 { carrier:={x | x∈F.toIntermediateField ∧ ∀ w:AbsPlace,w.base = .finite (ratPlace p) →
    w.abs x≤1}
 , zero_mem':=⟨zero_mem _,by simp⟩
 , one_mem':=⟨one_mem _,by simp⟩
 , neg_mem' hx:=⟨neg_mem hx.1,fun w h => (w.abs.map_neg _).le.trans (hx.2 w h)⟩
 , mul_mem' hx hy:=⟨mul_mem hx.1 hy.1,fun w h => by
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left (w.abs.nonneg _) (hx.2 w h)) (hy.2 w h)⟩
 , add_mem' hx hy:=⟨add_mem hx.1 hy.1,fun w h =>
    (AbsPlace.nonarch (x:=w) (by rw [AbsPlace.IsArch,h]; exact nofun) ..).trans
     (max_le (hx.2 w h) (hy.2 w h))⟩ }
lemma coeffs_inv {I:Type} [Fintype I] [DecidableEq I] (M:Matrix I I Qbar)
  (h : ∀ i j,M i j∈coeffs F p)
  (hd : ∀ w:AbsPlace,w.base = .finite (ratPlace p) → w.abs M.det=1) (i j):
  M⁻¹ i j∈coeffs F p:=by
 let N:Matrix I I (coeffs F p) := .of fun i j => ⟨_,h i j⟩
 have e:(coeffs F p).subtype.mapMatrix N=M:=by ext; rfl
 have hM:M.det∈coeffs F p:=by
  rw [← e, ← RingHom.map_det]
  exact N.det.property
 rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
 refine mul_mem ⟨inv_mem hM.1,fun w hw => ?_⟩ ?_
 · rw [map_inv₀,hd w hw,inv_one]
 · rw [← e, ← RingHom.map_adjugate]
   exact (N.adjugate i j).property
lemma coeffs_mod {I J:ℕ → Type} {M:Mx I J} (h:Moderate σ F M) (p:Nat.Primes):
  ∀ᶠ n in σ.f, ∀ i j,M n i j∈coeffs F p:=by
 obtain ⟨_,h⟩:=h
 filter_upwards [h.bound.mem,h.entire] with n h i' i j
 exact ⟨h (i,j),fun _ he =>
  AbsPlace.abs_le_one (by rw [AbsPlace.IsArch,he]; exact nofun) (i' i j)⟩
lemma belongs_target {w:AbsPlace} {a:Route} (hw:Belongs w a.target):
  w.base = .finite (ratPlace a.prime):=by
 cases a with
 | whole => exact hw
 | single E v g =>
   rw [← w.below E,show w.res E=_ from hw]
   refine congrArg Place.finite ?_
   change (g•v).below ℚ=ratPlace v.p
   rw [FPlace.below_rat,FPlace.p_smul]
lemma part_prime {E:Level} {he:E≤F} {v:FPlace F} {u:FPlace E}
  (h:Level.below he (.finite v) = .finite u):u.p=v.p:=by
 have h':=Level.below_base he (.finite v)
 rw [h] at h'
 have e:u.below ℚ=v.below ℚ:=Place.finite.inj h'
 rw [FPlace.below_rat,FPlace.below_rat] at e
 exact e
structure Robust (F:Level) (p:Nat.Primes) (J:Mat c c):Prop where
 moderate:Moderate σ F J
 inj:Inj σ J
 back : ∀ᶠ n in σ.f, ∃ M:Matrix (c n) (c n) Qbar,M*J n=1 ∧ ∀ u z,M u z∈coeffs F p
variable [Fintype ι]
structure ReadyLoom (l:Loom ι c) (F:Level) (p:Nat.Primes):Prop where
 good:l.Good F
 unit : ∀ i,(l.reel i).Unimodular σ p
def anti (l:Loom ι c) (x:l.Labels):Mat c c:=
 l.tensor (fun i n => ((l.reel i).J (x i) n)⁻¹)
def changeBasis (l:Loom ι c) (x y:l.Labels):Mat c c:=l.basis x*anti l y
namespace ReadyLoom
variable (h:ReadyLoom l F p)
include h
lemma anti_mul (x:l.Labels):
  ∀ᶠ n in σ.f,anti l x n*l.basis x n=1:=by
 filter_upwards [eventually_all.mpr (fun i => (h.good i).unit (x i))] with n hn
 change (anti l x*l.basis x) n=(1:Mat c c) n
 rw [anti,Loom.basis, ← l.tensor_mul, ← l.tensor_one]
 exact l.tensor_congr fun i => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn i))
lemma coeffs_anti (x:l.Labels):
  ∀ᶠ n in σ.f, ∀ u z,anti l x n u z∈coeffs F p:=by
 filter_upwards [eventually_all.mpr (fun i => h.unit i (x i)),
  eventually_all.mpr (fun i => coeffs_mod ((h.good i).moderate (x i)) p)]
  with n hu hj u z
 exact prod_mem fun i _ => coeffs_inv _ (hj i) (hu i) _ _
lemma robust (x:l.Labels):Robust F p (l.basis x) where
 moderate:=h.good.moderate _
 inj:=h.good.inj _
 back:=by
  filter_upwards [h.anti_mul x,h.coeffs_anti x] with n h₁ h₂
  exact ⟨_,h₁,h₂⟩
lemma change_ok (x y:l.Labels):
  ∀ᶠ n in σ.f,changeBasis l x y n*l.basis y n=l.basis x n ∧
   ∀ u z,changeBasis l x y n u z∈coeffs F p:=by
 filter_upwards [coeffs_mod (h.good.moderate x) p,h.coeffs_anti y,h.anti_mul y]
  with n hj ha hm
 rw [changeBasis,Pi.mul_apply]
 constructor
 · rw [Matrix.mul_assoc,hm,Matrix.mul_one]
 · intro u z
   rw [Matrix.mul_apply]
   exact sum_mem fun _ _ => mul_mem (hj ..) (ha ..)
lemma change_solo (x y:l.Labels) (i:ι) (eq : ∀ j,j≠i → x j=y j):
  ∀ᶠ n in σ.f, ∀ u z,changeBasis l x y n u z =
   if (∀ j,j≠i → l.e n z j=l.e n u j)
   then ((l.reel i).J (x i) n*((l.reel i).J (y i) n)⁻¹) (l.e n u i) (l.e n z i)
   else 0:=by
 filter_upwards [eventually_all.mpr (fun j => (h.good j).unit (y j))] with n h u z
 have e:changeBasis l x y n =
   l.solo i (fun m => (l.reel i).J (x i) m*((l.reel i).J (y i) m)⁻¹) n:=by
  rw [changeBasis,Loom.basis,anti, ← l.tensor_mul]
  refine l.tensor_congr fun j => ?_
  by_cases he:j=i
  · subst j; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne he]
    simp only [Pi.mul_apply,Pi.one_apply,eq j he]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h j))
 rw [e,l.solo_apply]
end ReadyLoom
open Real
def page (V:ℝ) (J:Mat c c) (m:P2.Primary.Mask c) (h:ℝ):Sheet c:=
 ⟨c,V,m.keep J,h⟩
lemma page_allowed {V:ℝ} {J:Mat c c} (hj:Allowed σ F V J) (m:P2.Primary.Mask c):
  Allowed σ F V (m.keep J):=
 (hj.take m).subrow (m.keep_take J)
lemma page_ok {W V h:ℝ} (hv:W≤V) {J:Mat c c} (hj:Allowed σ F (V-W) J)
  (m:P2.Primary.Mask c) (hh:0≤h):(page V J m h).OK F W:=⟨hv,page_allowed hj m,hh⟩
variable {a:Route} {B:FreqBox} {D V V':ℝ} {J J':Mat c c}
lemma page_derive {x:P2.Primary.Mask c} {u:ℝ} {h:ι → ℝ} {m:ι → P2.Primary.Mask c}
  {ε:ℝ} (hε:0<ε)
  [Nonempty ι]
  (cover : ∀ᶠ n in σ.f, ∃ Z:Matrix (c n) (c n) Qbar,
   Z*J' n=J n∧(∀ row r,Z row r∈coeffs F a.prime) ∧
   ∀ row∈x n, ∀ r,Z row r≠0 → ∃ i,r∈m i n ∧
    ∀ w:AbsPlace,Belongs w a.target → h i<u →
     w.abs (Z row r)≤exp (-(σ.k n:ℝ) *
      (D/exp B.x+(u-h i)*logPeriod a.prime+ε))):
  Derive F a D B (fun i => page V' J' (m i) (h i)) (page V J x u):=by
 refine ⟨ε,hε,?_⟩
 simp only [page]
 filter_upwards [cover] with n ⟨Z,hm,hz,hc⟩ row
 by_cases hx:row∈x n
 · choose! pick hp using hc row hx
   let entry:=fun i r => if i=pick r then Z row r else 0
   refine ⟨entry,fun k => ?_,fun i r => ?_⟩
   · suffices x.keep J n row k = ∑ i, ∑ r:c n,entry i r*(m i).keep J' n r k from this
     rw [show x.keep J n row k=J n row k from ite_eq_left hx, ← hm,Matrix.mul_apply,
      Finset.sum_comm]
     refine Finset.sum_congr rfl fun r _ => ?_
     rw [Finset.sum_eq_single_of_mem (pick r) (Finset.mem_univ _)]
     · by_cases h0:Z row r=0
       · simp [entry,h0]
       · simp [entry,Mask.keep,(hp r h0).1]
     · intro _ _ hi
       simp [entry,hi]
   · dsimp only [entry]
     split
     · subst i
       refine ⟨(hz _ _).1,fun w hw => ⟨(hz _ _).2 _ (belongs_target hw), ?_⟩⟩
       by_cases h0:Z row r=0
       · simp [h0,exp_nonneg]
       · exact (hp r h0).2 w hw
     · simp [exp_nonneg]
 · refine ⟨fun _ _ => 0, ?_⟩
   simp [Mask.keep,hx,exp_nonneg]
lemma Robust.derive_full (hj:Robust F a.prime J) (m:P2.Primary.Mask c) (u:ℝ):
  Derive F a D B (fun b:Bool => page V J (cond b m mᶜ) u) (page V' 1 ⊤ u):=by
 apply page_derive zero_lt_one
 filter_upwards [hj.back] with n ⟨M,hm,hc⟩
 refine ⟨M,hm,hc,fun row _ r _ => ?_⟩
 by_cases h:r∈m n
 · exact ⟨true,h,by simp⟩
 · exact ⟨false,h,by simp⟩
namespace Fleet
noncomputable local instance projection2708L236p1:BsdAux.TypeOf (@world_good) := @world_good
variable (S:Fleet A t) (v:FPlace F) {W:ℝ}
abbrev rawBase (D:ℝ) (c:Coords σ) (W:ℝ) (B:FreqBox) (s:Shade F):
  A.LocalEmit v D (wire F c W):=toDual (S.eval v D c W B s)
lemma reduce_base (hd:0≤D) (c:Coords σ) (act:B.Active v.p W) (s:Shade F):
  A.reduce v D (S.base c W B s)=S.rawBase v D c W B s:=
 congrArg toDual (S.red_eq v hd c B act s)
abbrev raw (D W:ℝ) (B:FreqBox) (s:Shade F) (T:Sheet c):
  A.LocalEmit v D (wire F c W):=toDual (S.toLens.row v D W B s T)
lemma raw_zero (s:Shade F) {T:Sheet c} (h:T.h=0):
  S.raw v D W B s T=⊥:=by
 simp [raw,Lens.row,h]
lemma raw_page (s:Shade F) (m:P2.Primary.Mask c) {u:ℝ} (hu:0<u):
  S.raw v D W B s (page V J m u)=A.travel v D (feed F W V (m.keep J))
   (S.rawBase v D c V (B.resize u hu) s):=by
 simp only [raw,Lens.row,page]
 erw [dif_pos hu] <;> rfl
lemma raw_one (hd:0≤D) (hw:0≤W) (s:Shade F):
  S.raw v D W B s (page W (1:Mat c c) ⊤ B.h)=S.rawBase v D c W B s:=by
 have e:(⊤:P2.Primary.Mask c).keep (1:Mat c c)=1:=by ext; simp [Mask.keep]
 rw [S.raw_page _ _ _ B.pos,e]
 exact congrArg toDual (S.through_widen v hd c hw le_rfl B s)
lemma raw_le (hd:0≤D) (hw:0≤W) (ok:a.tint.Good F) (hit:InPart v a.sec)
  (T:ι → Sheet c) (U:Sheet c)
  (hT : ∀ i,(T i).OK F W) (hU:U.OK F W) (h:Derive F a D B T U):
  S.raw v D W B (.ofTint a.tint ok) U ≤ ⨆ i,S.raw v D W B (.ofTint a.tint ok) (T i):=
 S.row_le v hd a ok _ (lands_tint a ok) hit hw B T U hT hU h
lemma usable (act:B.Active p W):B.μ≤W:=
 (mul_le_mul_of_nonneg_left (B.len_le'.trans (lt_logPeriod p).le) B.pos.le).trans act
lemma block_eq_keep (hw:0≤W) (hv:W≤V) (hj:Allowed σ F (V-W) J)
  (s:Shade F) (m:P2.Primary.Mask c):
  S.block W B s J m=A.carry (feed F W V (m.keep J)) (S.base c V B s):=by
 rw [S.base_eq _ (hw.trans hv),block,S.world.probe_keep hw hj.moderate]
 exact S.world.send_eq hw hv (page_allowed hj m) _ _
lemma raw_le_reduce (hd:0≤D) (hw:0≤W) (hv:W≤V) (hj:Allowed σ F (V-W) J)
  (s:Shade F) (m:P2.Primary.Mask c):
  S.raw v D W B s (page V J m B.h)≤A.reduce v D (S.block W B s J m):=by
 rw [S.raw_page _ _ _ B.pos,S.block_eq_keep hw hv hj]
 let f:=feed F W V (m.keep J)
 apply le_trans (b:=A.travel v D f (A.reduce v D (S.base c V B s)))
 · exact Subobject.pull_mono _ (S.red_le v hd c (hw.trans hv) B s)
 · exact A.red_pull v hd f le_rfl
section
variable (hd:0≤D) (ok:a.tint.Good F) (hit:InPart v a.sec)
 (hj:Robust F a.prime J)
include hd ok hit hj
lemma raw_cover (hw:0≤W) (hv:W≤V) (allow:Allowed σ F (V-W) J) (m:P2.Primary.Mask c):
  S.rawBase v D c W B (.ofTint a.tint ok) ≤
   S.raw v D W B (.ofTint a.tint ok) (page V J m B.h) ⊔
   S.raw v D W B (.ofTint a.tint ok) (page V J mᶜ B.h):=by
 rw [← S.raw_one v hd hw]
 have h:=S.raw_le v hd hw ok hit (B:=B)
  (fun b:Bool => page V J (cond b m mᶜ) B.h)
  (page W 1 ⊤ B.h)
  (fun _ => page_ok hv allow _ B.pos.le)
  (page_ok le_rfl (.one (by linarith)) _ B.pos.le)
  (hj.derive_full ..)
 rwa [iSup_bool_eq] at h
lemma raw_exact (act:B.Active v.p W)
  (hv:W≤V) (allow:Allowed σ F (V-W) J) (m:P2.Primary.Mask c):
  let s:=Shade.ofTint a.tint ok
  A.reduce v D (S.block W B s J m)=S.raw v D W B s (page V J m B.h) ∧
   Disjoint (A.reduce v D (S.block W B s J m)) (A.reduce v D (S.block W B s J mᶜ)):=by
 intro s
 have hw:=B.μ_pos.le.trans (usable act)
 have h:=A.reduce_split v hd
  (S.block_disjoint (usable act) hj.moderate hj.inj s m)
  (S.raw_le_reduce v hd hw hv allow s m)
  (S.raw_le_reduce v hd hw hv allow s mᶜ) (by
   rw [S.block_compl hw hj.moderate hj.inj,S.reduce_base v hd _ act]
   exact S.raw_cover v hd ok hit hj hw hv allow m)
 exact ⟨h.1.symm,h.2.2⟩
end
lemma free_reduce_base (hd:0≤D) (act:B.Active v.p W)
  (s:ι → Shade F) (sep:Pairwise (Function.onFun (Separate v.p) s)):
  Free (fun i => A.reduce v D (S.base c W B (s i))):=by
 simp only [S.reduce_base v hd _ act,free_iff]
 exact S.toPane.joint_univ v hd c (active_width_nonneg act)
  (fun _ => B) s ⟨⟨_,fun _ _ => band_within B _⟩,fun _ _ _ _ ne => Or.inr (sep ne)⟩
  (fun _ => act)
end Fleet
variable {f:l.Pattern F} {z:ℝ} {E:Level}
abbrev chip (he:E≤F) (g:F.G):Shade F:=
 Shade.ofTint (.single E (Level.restr he g)) he
lemma chip_mem (he:E≤F) (g x:F.G):
  x∈(chip he g).colors ↔ Level.restr he x=Level.restr he g:=by
 erw [chip,Shade.colors_ofTint,Tint.mem_fiber_single he]
omit [Fintype ι] in
lemma solid_chip {he:E≤F} (hr:l.Resolved he f) {g} (hg:g∈f.tint):
  Solid f (chip he g) (f.labels g) where
 subset x hx:=(hr x g ((chip_mem ..).mp hx)).1.mpr hg
 labels x hx:=((hr g x ((chip_mem ..).mp hx).symm).2 hg).symm
namespace Fleet
variable (S:Fleet A t) (v:FPlace F) {W:ℝ}
lemma raw_step_le (hd:0≤D) (hl:l.Good F)
  (ha:f.OK W) (hz:0≤z) (hv:W≤V)
  {s:Shade F} {x:l.Labels} (hs:Solid f s x)
  (allow:Allowed σ F (V-W) (l.basis x))
  (q:Step f z):
  S.raw v D W f.B s (page V (l.basis x) (l.pick q.y) q.u) ≤
   A.reduce v D ((S.score W f).strict z):=
 le_trans
  (S.raw_le_reduce v hd (f.B.μ_pos.le.trans ha.usable) hv allow (B:=q.B) s _)
  (A.reduce_mono v hd (S.step_le hl ha hz hs q le_rfl))
lemma strict_reduce_le {he:E≤F} (w:FPlace E)
  (hd:0≤D) (hv:Level.below he (.finite v) = .finite w)
  (hu:E.Unram v.p)
  (hl:ReadyLoom l F w.p) (ha:f.OK W) (hr:l.Resolved he f)
  (hz:0≤z) (act:f.B.Active v.p W)
  {b:A.LocalEmit v D (wire F c W)}
  (h : ∀ g∈f.tint, ∀ q:Step f z, ∀ V≥W,
   Allowed σ F (V-W) (l.basis (f.labels g)) →
   S.raw v D W f.B (chip he g)
    (page V (l.basis (f.labels g)) (l.pick q.y) q.u)≤b):
  A.reduce v D ((S.score W f).strict z)≤b:=by
 let k:={i:E.G // ∃ g∈f.tint,Level.restr he g=i}
 choose g hg hi using fun i:k => i.prop
 let s:=fun i => chip he (g i)
 let x:=fun i => f.labels (g i)
 choose V hV allowed using fun i => (hl.robust (x i)).moderate.up W
 let a:=fun i => Route.single E w (Level.restr he (g i))
 have hit (i):InPart v (a i).sec:=⟨he,hv⟩
 refine S.strict_assembly s x (A.assembly_reduce v hd b) hl.good ha hz
  (fun i => solid_chip hr (hg i)) ?_ (S.free_reduce_base v hd act s ?_) ?_ ?_
 · intro p hp
   let i:k:=⟨_,p,hp,rfl⟩
   exact ⟨i,(chip_mem ..).mpr (hi i).symm⟩
 · intro i j ne
   refine ⟨E,he,hu,_,_,?_,rfl,rfl⟩
   rw [hi,hi]
   exact Subtype.coe_injective.ne ne
 · intro i m
   exact (S.raw_exact v hd (a:=a i) he (hit i) (hl.robust (x i)) act (hV i)
    (allowed i) m).2
 · intro i q m hm
   have aq:q.B.Active v.p W:=
    (mul_le_mul_of_nonneg_right (q.u_le ha hz) (logPeriod_pos _).le).trans act
   exact (A.reduce_mono v hd (S.block_mono (active_width_nonneg act)
    (hl.robust (x i)).moderate (s i) hm le_rfl)).trans <|
    (S.raw_exact v hd (a:=a i) he (hit i) (hl.robust (x i)) aq (hV i)
     (allowed i) _).1.le.trans
      (h _ (hg i) q _ (hV i) (allowed i))
end Fleet
end BSD.H.Slot
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual
open scoped Classical
namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff}
 {ι:Type} {c:Coords σ} {l:Loom ι c}
open Real
def Priced (t:Tariff) (s:Shade F) (r:ℝ):=
 ∃ H:ℝ,Generators s.K H∧t.C*(s.deg:ℝ)^t.A*H≤r
variable {r:ℝ} {a:l.Pattern F} {s:Shade F}
lemma Priced.nonneg (hr:Priced t s r):0≤r:=by
 obtain ⟨H,hH,h⟩:=hr
 exact le_trans (mul_nonneg (mul_nonneg t.pos.le (by positivity)) hH.pos.le) h
def rateCard (B:FreqBox) (u r:ℝ):=
 exp B.y*(u+r*B.h/B.len)
lemma rateCard_nonneg (B:FreqBox) {u:ℝ} (hu:0≤u) (hr:0≤r):
  0≤rateCard B u r:=
 mul_nonneg (exp_pos _).le
  (add_nonneg hu (div_nonneg (mul_nonneg hr B.pos.le) B.len_pos.le))
lemma price_le_rateCard {u H ρ:ℝ} (hu:0≤u) (hρ:0≤ρ) (B:FreqBox)
  (hH:Generators s.K H) (hr:t.C*(s.deg:ℝ)^t.A*H≤r):
  t.price s H B ρ u≤ρ*B.μ*rateCard B u r:=by
 unfold rateCard
 rw [← mul_assoc,mul_assoc ρ]
 refine mul_le_mul (mul_le_mul_of_nonneg_left B.ν_le_μ_mul_exp hρ)
  (add_le_add le_rfl ?_) (add_nonneg hu (mul_nonneg B.pos.le (t.error_pos B hH).le))
  (mul_nonneg hρ (mul_nonneg B.μ_pos.le (exp_pos _).le))
 rw [Tariff.error, ← mul_div_assoc,mul_comm B.h]
 exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr B.pos.le) B.len_pos.le
namespace Fleet
noncomputable local instance projection2710L66p1:BsdAux.TypeOf (@world_good) := @world_good
variable (S:Fleet A t)
variable {W V:ℝ}
lemma base_cost (c:Coords σ) (B:FreqBox) (h:B.μ≤W) (hr:Priced t s r):
  A.ht (S.base c W B s).ofDual≤ENNReal.ofReal (s.units c*B.μ*rateCard B W r):=by
 have hw:=B.μ_pos.le.trans h
 obtain ⟨H,hH,hp⟩:=hr
 exact (ENNReal.ofReal_toReal (S.finite c hw B s)).ge.trans (ENNReal.ofReal_le_ofReal <|
  (S.cost c B h s hH).trans (price_le_rateCard hw (s.units_nonneg c) B hH hp))
lemma block_cost {B:FreqBox} {J:Mat c c} (h:B.μ≤W) (hv:W≤V)
  (hj:Moderate σ F J) (hi:Inj σ J) (hr:Priced t s r)
  {m:P2.Primary.Mask c} (hm:Allowed σ F (V-W) (m.take J)):
  A.ht (S.block W B s J m).ofDual ≤
   ENNReal.ofReal (size (S.block W B s J m)*rateCard B V r):=by
 rw [S.size_block h hj hi,S.block_eq (B.μ_pos.le.trans h) hv _ _ hm]
 exact (A.ht_pull_le _ _).trans (S.base_cost _ B (h.trans hv) hr)
section
variable [Fintype ι] {fee:ι → ℝ}
lemma step_allow (hl:l.Good F) (ha:a.OK W) {p:l.Labels} (hs:Solid a s p)
  (hc:l.Costs a fee) {z:ℝ} (hz:0≤z) (q:Step a z)
  {m:P2.Primary.Mask c} (hm:m≤l.pick q.y):
  Allowed σ F (∑ i,fee i) (m.take (l.basis p)):=by
 obtain ⟨g,hg,rfl⟩:=hs.example
 exact (l.allowed_take (a.labels g) _ _ (hc.2 g hg)).subrow
  (Mask.subrow_of_le (hm.trans (hl.pick_mono (q.reach ha hz))) _)
lemma step_cost (hl:l.Good F) (ha:a.OK W) {p:l.Labels} (hs:Solid a s p)
  (hc:l.Costs a fee) (hr:Priced t s r)
  {z:ℝ} (hz:0≤z) (q:Step a z) {m:P2.Primary.Mask c} (hm:m≤l.pick q.y):
  A.ht (S.block W q.B s (l.basis p) m).ofDual ≤
   ENNReal.ofReal (size (S.block W q.B s (l.basis p) m)*l.bill a W r fee):=by
 have hv:W≤W + ∑ i,fee i:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hc.1 i))
 refine (S.block_cost (q.usable ha hz) hv (hl.moderate p) (hl.inj p) hr
  (by simpa using step_allow hl ha hs hc hz q hm)).trans ?_
 refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (size_nonneg _))
 exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (q.u_le ha hz) hr.nonneg)
   a.B.len_pos.le)) (exp_pos _).le
lemma rate (hl:l.Good F) (ha:a.OK W) (hr:0≤r) (X:Chips a t r) (hc:l.Costs a fee):
  A.Rate (S.score W a) (l.bill a W r fee):=by
 have nn:0≤l.bill a W r fee:=rateCard_nonneg a.B
  (add_nonneg (a.B.μ_pos.le.trans ha.usable) (Finset.sum_nonneg (fun i _ => hc.1 i)))
  hr
 let:=Fintype.ofFinite X.ι
 choose g hg using fun i => (X.σ i).colors_nonempty
 let p:=fun i => a.labels (g i)
 have solid i:Solid a (X.σ i) (p i):=
  ⟨X.sub _,fun _ h => X.label_eq h (hg i)⟩
 exact {
  nn:=nn
  nonneg:=Layout.simplex_nonneg _ _
  le:=Layout.simplex_le_one _ _
  bound _ hz:=S.strict_assembly X.σ p (A.assembly_ht nn) hl ha hz solid
   (fun _ => X.cover)
   (S.free_base c ha.usable _ (fun _ _ h => X.disj h))
   (fun _ _ => S.block_disjoint ha.usable (hl.moderate _) (hl.inj _) _ _)
   (fun i q _ => S.step_cost hl ha (solid i) hc (X.cheap i) hz q)
 }
end
end Fleet
lemma exists_chips (a:l.Pattern F) (t:Tariff) : ∃ r≥0,Nonempty (Chips a t r):=by
 have h:=Tariff.gens_spec F.toIntermediateField
 exact ⟨t.r (some F),(t.r_pos _).le,⟨{
  ι:=a.tint
  σ g := .single F g
  sub g:=by simp [g.prop]
  label_eq:=by
   intro _ _ _ h₁ h₂
   simp at h₁ h₂
   rw [h₁,h₂]
  cover {g} hg:=⟨⟨g,hg⟩,by simp⟩
  disj:=fun {i j} hij => by
   simpa using Subtype.coe_injective.ne hij
  cheap _:=⟨Tariff.gens F.toIntermediateField,h,le_rfl⟩
 }⟩⟩
lemma exists_fee (hl:l.Good F) (a:l.Pattern F) : ∃ fee,l.Costs a fee:=by
 choose f hf using fun i g => (hl i).hm (a.paint i g) (Loom.reach (a.k i))
 choose r hr using fun i => Finite.exists_le (f i)
 exact ⟨fun i => max 0 (r i),fun _ => le_max_left ..,
  fun _ _ i => (hf _ _).mono ((hr i _).trans (le_max_right ..))⟩
lemma Fleet.exists_rate [Fintype ι] (S:Fleet A t)
  {W:ℝ} (hl:l.Good F) (ha:a.OK W):
  ∃ R,A.Rate (S.score W a) R:=by
 obtain ⟨_,hr,⟨X⟩⟩:=exists_chips a t
 obtain ⟨_,hc⟩:=exists_fee hl a
 exact ⟨_,S.rate hl ha hr X hc⟩
end BSD.H.Slot
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory OrderDual
open scoped Classical
namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff}
 {ι:Type} {c:Coords σ} {l:Loom ι c}
open Filter Real
namespace Comparison
lemma mesh {η:ℝ} (hη:0<η):
  ∃ S:Finset ℝ,(∀ y∈S,0≤y∧y≤1) ∧
   ∀ x:ℝ,0≤x → ∃ y∈S,(y=1∨x≤y)∧y-η≤x:=by
 obtain ⟨N,hN⟩:=exists_nat_gt (1/η)
 refine ⟨(Finset.range (N+1)).image (fun n:ℕ => min 1 (n*η)), ?_, ?_⟩
 · intro y hy
   obtain ⟨n,_,rfl⟩:=Finset.mem_image.mp hy
   exact ⟨by positivity,min_le_left ..⟩
 intro x hx
 have mem (n:ℕ) (hn:n≤N):=
  Finset.mem_image_of_mem (fun n:ℕ => min 1 (n*η)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
 obtain hlo | hlo:=le_total 1 x
 · refine ⟨_,mem N le_rfl,Or.inl (min_eq_left ((div_lt_iff₀ hη).mp hN).le), ?_⟩
   exact (sub_le_self _ hη.le).trans ((min_le_left ..).trans hlo)
 let n := ⌈x/η⌉₊
 refine ⟨_,mem n (Nat.ceil_le.mpr
  ((div_le_div_of_nonneg_right hlo hη.le).trans hN.le)),
  Or.inr (le_min hlo ((div_le_iff₀ hη).mp (Nat.le_ceil _))), ?_⟩
 rw [sub_le_iff_le_add]
 refine (min_le_right ..).trans ?_
 rw [← le_div_iff₀ hη,add_div,div_self hη.ne']
 exact (Nat.ceil_lt_add_one (by positivity)).le
lemma row_mesh (σ:Scale) (r:P2.Primary.Reel) (ha:0<r.a) {η:ℝ} (hη:0<η):
  ∃ S:Finset ℝ,S.Nonempty∧(∀ y∈S,0≤y∧y≤1) ∧
   ∀ n (z:r.A n), ∃ y∈S,r.Pick σ y z ∧
    (σ.k n:ℝ)*(r.a*(y-η))≤(r.num z:ℝ)+1:=by
 obtain ⟨S,hS,h⟩:=mesh hη
 obtain ⟨x,hx,_⟩:=h 0 le_rfl
 refine ⟨S,⟨x,hx⟩,hS, ?_⟩
 intro n z
 have hp:=mul_pos (show (0:ℝ)<σ.k n from Nat.cast_pos.mpr (σ.k_pos n)) ha
 obtain ⟨y,hy,hpick,hlo⟩:=h (((r.num z:ℝ)+1)/(σ.k n*r.a)) (by positivity)
 refine ⟨y,hy, ?_, ?_⟩
 · refine hpick.imp Eq.ge (fun hhi => Nat.le_floor ?_)
   push_cast
   rw [← mul_assoc]
   exact (div_le_iff₀' hp).mp hhi
 · rw [← mul_assoc]
   exact (le_div_iff₀' hp).mp hlo
lemma picked {r:P2.Primary.Reel} {n:ℕ} {z:r.A n} {y:ℝ} (ha:0<r.a)
  (h:r.Pick σ y z) (hy:0≤y) (hlt:y<1):
  (r.num z:ℝ)+1≤(σ.k n:ℝ)*(r.a*y):=by
 rw [← Nat.cast_add_one]
 exact (Nat.cast_le.mpr (h.resolve_left hlt.not_ge)).trans (Nat.floor_le (by positivity))
def depth (u H d δ k y z:ℝ):=
 max 0 (u+H*(d+2*δ-k*(z-y)))
lemma depth_lt {u H d δ k y z:ℝ} (hd:0<d) (hδ:0<δ) (hk:0<k)
  (hH:0<H) (hlt:depth u H d δ k y z<u):
  y<z:=by
 by_contra! h
 have le:k*(z-y)≤0:=mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)
 have:u≤depth u H d δ k y z:=
  le_max_of_le_right (le_add_of_nonneg_right (mul_nonneg hH.le (by linarith)))
 exact hlt.not_ge this
lemma contact_bound {u H d δ k y z η P a j N r s x A D ε:ℝ}
  (hk:0<k) (hH:0<H) (hp:0<P)
  (hj:1≤j) (ha:k*H≤a) (hn:0≤N)
  (hη:k*η≤δ) (hlt:depth u H d δ k y z<u)
  (hA:A=a/k*(j*P))
  (hD:D/exp x=A*d)
  (hε:ε=A*δ/2)
  (hr : r + 1 ≤ N * (a*y)) (hs : N * (a*(z-η)) ≤ s + 1) :
  exp (N*ε)*exp (-j*P*(s-r)) ≤
   exp (-N*(D/exp x+(u-depth u H d δ k y z)*P+ε)):=by
 let b:=k*(z-y-η)-(d+δ)
 have hb : -(d+2*δ-k*(z-y))≤b:=by unfold b; linarith only [hη]
 have hdiff:u-depth u H d δ k y z≤H*b:=calc
  _≤H * -(d+2*δ-k*(z-y)):=by
   rw [sub_le_iff_le_add',mul_neg, ← sub_eq_add_neg,le_sub_iff_add_le]
   exact le_max_right ..
  _≤_:=mul_le_mul_of_nonneg_left hb hH.le
 have hb':0<b:=
  pos_of_mul_pos_right ((sub_pos.mpr hlt).trans_le hdiff) hH.le
 have hj':0<j:=zero_lt_one.trans_le hj
 have hA':H*P≤A:=
  hA.symm ▸ mul_le_mul ((le_div_iff₀' hk).mpr ha)
   (le_mul_of_one_le_left hp.le hj) hp.le
   (div_nonneg ((mul_pos hk hH).le.trans ha) hk.le)
 rw [← exp_add,exp_le_exp,hD,hε]
 suffices N*((u-depth u H d δ k y z)*P+A*(d+δ))≤j*P*(s-r)
  by linarith only [this]
 have hpay:(u-depth u H d δ k y z)*P≤A*b:=
  (mul_le_mul_of_nonneg_right hdiff hp.le).trans <| by
   rw [mul_right_comm]
   exact mul_le_mul_of_nonneg_right hA' hb'.le
 calc
  _≤N*(A*b+A*(d+δ)):=by gcongr
  _=N*(A*(k*(z-y-η))):=by rw [← mul_add,show b+_=_ from sub_add_cancel ..]
  _=j*P*(N*a*(z-y-η)):=by rw [hA]; field_simp
  _≤_:=mul_le_mul_of_nonneg_left (by linarith only [hr,hs]) (mul_pos hj' hp).le
variable [Fintype ι]
variable {E:Level} {w:FPlace E} {k d D:ℝ} {j:ℕ}
lemma blocks (hl:ReadyLoom l F w.p) (g:E.G) (B:FreqBox)
  (x x':l.Labels) (i:ι) (eq : ∀ i',i'≠i → x i'=x' i')
  (hk:0<k) (ha:k*B.h≤(l.reel i).a) (hj:0<j)
  (hc:(l.reel i).Contact σ (g•w) j (x i) (x' i))
  (hd:0<d) (hD:D=exp B.x*((l.reel i).a/k)*(j*logPeriod w.p)*d)
  (V V' u:ℝ) (y:ι → ℝ) (hy:Cube y) {δ:ℝ} (hδ:0<δ):
  ∃ T:Finset ℝ,(∀ z∈T,0≤z∧z≤1) ∧
   Derive F (.single E w g) D B
    (fun z:T => page V' (l.basis x') (l.pick (Function.update y i z))
     (depth u B.h d δ k (y i) z))
    (page V (l.basis x) (l.pick y) u):=by
 have hp:=(hl.good i).pos
 obtain ⟨T,ne,hT,cover⟩:=row_mesh σ (l.reel i) hp (div_pos hδ hk)
 let ε:=((l.reel i).a/k*(j*logPeriod w.p))*δ/2
 have hε:0<ε:=by have:=logPeriod_pos w.p; unfold ε; positivity
 have:Nonempty T:=ne.to_subtype
 refine ⟨T,hT,page_derive hε ?_⟩
 filter_upwards [hl.change_ok x x',hl.change_solo x x' i eq,hc ε hε]
  with n ⟨hm,hz⟩ solo hc
 refine ⟨_,hm,hz,fun row hrow r hne => ?_⟩
 have he : ∀ i',i'≠i → l.e n r i'=l.e n row i':=by
  by_contra hh
  exact hne ((solo row r).trans (ite_eq_right hh))
 obtain ⟨z,hzt,hpick,hnum⟩:=cover n (l.e n r i)
 refine ⟨⟨z,hzt⟩,fun i' => ?_,fun v hv hlt => ?_⟩
 · obtain rfl | ho:=eq_or_ne i' i
   · rwa [Function.update_self]
   · rw [Function.update_of_ne ho,he _ ho]
     exact hrow _
 have hyi:=(depth_lt hd hδ hk B.pos hlt).trans_le (hT z hzt).2
 rw [solo,ite_eq_left he]
 refine (hc v hv _ _).trans ?_
 rw [FPlace.p_smul]
 exact contact_bound hk B.pos (logPeriod_pos w.p) (by exact_mod_cast hj)
  ha (by positivity) (mul_div_cancel₀ δ hk.ne').le hlt rfl
  (by rw [hD,div_eq_iff (exp_pos B.x).ne']; ring)
  rfl (picked hp (hrow i) (hy.1 i) hyi) hnum
omit [Fintype ι] in
lemma cube_update (y:ι → ℝ) (hy:Cube y) (i:ι) (z:ℝ) (hz:0≤z∧z≤1):
  Cube (Function.update y i z):=by
 refine ⟨fun j => ?_,fun j => ?_⟩
 · rcases eq_or_ne j i with rfl|hne
   · rw [Function.update_self]; exact hz.1
   · rw [Function.update_of_ne hne]; exact hy.1 _
 · rcases eq_or_ne j i with rfl|hne
   · rw [Function.update_self]; exact hz.2
   · rw [Function.update_of_ne hne]; exact hy.2 _
lemma new_value (f f':l.Pattern F) (hB:f'.B=f.B) (hk:f'.k=f.k)
  (y:ι → ℝ) (u:ℝ) (i:ι) (z:ℝ) {δ:ℝ}
  (pos:0<depth u f.B.h d δ (f.k i) (y i) z):
  f'.value (depth u f.B.h d δ (f.k i) (y i) z) (Function.update y i z)
   = f.value u y-d-2*δ:=by
 have e:
   ∑ a,f.k a*Function.update y i z a - ∑ a,f.k a*y a
   = f.k i*(z-y i):=by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Function.update_self,mul_sub]
  · intro a _ hne
    rw [Function.update_of_ne hne,sub_self]
 rw [Blob.value,Blob.value,hB,hk,depth,
  max_eq_right (((lt_max_iff.mp pos).resolve_left (lt_irrefl _)).le), add_div,mul_div_cancel_left₀ _ f.B.pos.ne']

 linarith only [e]
end Comparison
variable [Fintype ι]
variable {E:Level} {w:FPlace E}
variable {W V D r s:ℝ} {f f':l.Pattern F}
namespace Fleet
open Comparison
variable (S:Fleet A t) (v:FPlace F)
lemma raw_positive (hd:0≤D) (hl:l.Good F) (ha:f.OK W) (hr:0≤r)
  (hv:W≤V) {b:Shade F} {x:l.Labels} (hs:Solid f b x)
  (allow:Allowed σ F (V-W) (l.basis x))
  {y:ι → ℝ} {h:ℝ} (hy:Cube y) (hh:0≤h) (val:0<h → r<f.value h y):
  S.raw v D W f.B b (page V (l.basis x) (l.pick y) h) ≤
   A.reduce v D ((S.score W f).strict r):=by
 obtain hz|hp:=hh.eq_or_lt
 · rw [S.raw_zero v _ (show (page ..).h=0 from hz.symm)]
   exact bot_le
 exact S.raw_step_le v hd hl ha hr hv hs allow ⟨h,y,hp,hy,val hp⟩
variable {he:E≤F}
 (hd:0≤D)
 (hit:Level.below he (.finite v) = .finite w)
 (hl:ReadyLoom l F w.p)
 (hf':f'.OK W)
 (keq:f'.k=f.k)
 (hr:0≤r) (hrs:r<s)
include hd hit hl hf' keq hr hrs
lemma raw_change (hv:W≤V)
  {g:F.G} {x x':l.Labels}
  (hs:Solid f' (chip he g) x')
  (allow:Allowed σ F (V-W) (l.basis x))
  (i:ι) {j:ℕ} (hj:0<j) (hk:0<f.k i) (ha:f.k i*f.B.h≤(l.reel i).a)
  (eq : ∀ i',i'≠i → x i'=x' i')
  (hc:(l.reel i).Contact σ (Level.restr he g•w) j (x i) (x' i))
  (hB:f'.B=f.B)
  (hD:D=exp f.B.x*((l.reel i).a/f.k i)*(j*logPeriod w.p)*(s-r))
  (q:Step f s):
  S.raw v D W f.B (chip he g) (page V (l.basis x) (l.pick q.y) q.u) ≤
   A.reduce v D ((S.score W f').strict r):=by
 obtain ⟨δ,hδ,hlt⟩:=exists_between (half_pos (sub_pos.mpr q.lt))
 obtain ⟨V',hv',allow'⟩:=(hl.good.moderate x').up W
 obtain ⟨T,hT,der⟩:=blocks hl _ f.B x x' i eq hk ha hj hc (sub_pos.mpr hrs)
  hD V V' q.u q.y q.cube hδ
 have hw:=f'.B.μ_pos.le.trans hf'.usable
 refine (S.raw_le (a := .single E w (Level.restr he g)) v hd hw he ⟨he,hit⟩ _ _
  (fun _ => page_ok hv' allow' _ (le_max_left ..)) (page_ok hv allow _ q.pos.le) der).trans
  (iSup_le fun z => ?_)
 have value : ∀ z:ℝ,0<depth q.u f.B.h (s-r) δ (f.k i) (q.y i) z →
   r<f'.value (depth q.u f.B.h (s-r) δ (f.k i) (q.y i) z) (Function.update q.y i z):=by
  intro z hp
  rw [new_value f f' hB keq _ _ _ _ hp]
  linarith only [hlt]
 exact (congrArg (fun B => S.raw v D W B (chip he g) _) hB).ge.trans <|
  S.raw_positive v hd hl.good hf' hr hv' hs allow'
   (cube_update _ q.cube _ z (hT z z.prop)) (le_max_left ..) (value z)
lemma raw_translate (hu:E.Unram w.p) (hv:W≤V)
  {g:F.G} (hg:g∈f.tint) (allow:Allowed σ F (V-W) (l.basis (f.labels g)))
  (hB:f'.B=f.B.trans (logPeriod w.p))
  (agree : ∀ g',Level.restr he g'=Level.restr he g*w.frobOver ℚ → l.Match f f' g g')
  (hD:D=exp f.B.x*f.B.h*logPeriod w.p*(s-r))
  (q:Step f s):
  S.raw v D W f.B (chip he g) (page V (l.basis (f.labels g)) (l.pick q.y) q.u) ≤
   A.reduce v D ((S.score W f').strict r):=by
 let a:=Route.single E w (Level.restr he g)
 have ok:a.tint.Good F:=he
 let b:=Shade.ofTint (a.turn 1) (a.turn_allowed ok 1)
 have match' : ∀ g'∈b.colors,l.Match f f' g g':=by
  intro g' hg'
  rw [Shade.colors_ofTint] at hg'
  simp only [a,Route.turn,zpow_one,Tint.mem_fiber_single he] at hg'
  exact agree _ hg'
 have hs:Solid f' b (f.labels g):=
  ⟨fun _ hx => (match' _ hx).1.mp hg,fun _ hx => ((match' _ hx).2 hg).symm⟩
 let u:=q.u+f.B.h*(s-r)
 have gt:q.u<u:=lt_add_of_pos_right _ (mul_pos f.B.pos (sub_pos.mpr hrs))
 have up:=q.pos.trans gt
 have val:r<f'.value u q.y:=by
  have:=q.lt
  unfold Blob.value at *
  rw [hB,FreqBox.trans_h,keq]
  unfold u
  rw [add_div,mul_div_cancel_left₀ _ f.B.pos.ne']
  linarith only [this]
 refine le_trans ?_ (S.raw_positive v hd hl.good hf' hr hv hs allow q.cube up.le (fun _ => val))
 rw [S.raw_page _ _ _ q.pos,S.raw_page _ _ _ up]
 have cross:S.eval v D c V (f'.B.resize u up) b≤S.eval v D c V q.B (chip he g):=by
  refine S.cross v hd a ok ⟨he,hit⟩ hu c
   (f'.B.μ_pos.le.trans (hf'.usable.trans hv)) 1 _ _ ?_ gt ?_
  · rw [Int.cast_one,one_mul,FreqBox.resize_band,hB]; rfl
  · have e:exp f.B.x≤exp f'.B.x:=
     exp_le_exp.mpr (by rw [hB,FreqBox.trans_x]; exact le_add_of_nonneg_right (logPeriod_pos _).le)
    change D ≤ min (exp f.B.x) (exp f'.B.x) * logPeriod w.p * (u-q.u)
    rw [min_eq_left e,hD]
    unfold u
    exact le_of_eq (by ring)
 exact Subobject.pull_mono _ cross
lemma compare (hu:E.Unram v.p) (hf:f.OK W) (act:f.B.Active v.p W)
  (res:l.Resolved he f) (res':l.Resolved he f')
  {α:ℝ} (jump:l.Jump he w f f' α) (hD:D=α*(s-r)):
  A.reduce v D ((S.score W f).strict s) ≤
   A.reduce v D ((S.score W f').strict r):=by
 refine S.strict_reduce_le v w hd hit hu hl hf res (hr.trans hrs.le) act ?_
 intro g hg q V hv allow
 cases jump with
 | translate box agree =>
   exact S.raw_translate v hd hit hl hf' keq hr hrs
    (by rw [part_prime hit]; exact hu) hv hg allow box (agree g) hD q
 | change i j hj hk ha box tint agree contact =>
   exact S.raw_change v hd hit hl hf' keq hr hrs hv (solid_chip res' (by rwa [tint])) allow i
    hj hk ha (fun i' ne => congrFun (agree i' ne) g) (contact g hg) box hD q
end Fleet
end BSD.H.Slot
open CategoryTheory OrderDual
open scoped Classical
namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model
variable {σ:Scale} {F:Level} {A:Plan σ F} {t:Tariff}
 {ι:Type} {c:Coords σ} {l:Loom ι c}
open Real
variable {E:Level} {w:FPlace E} {he:E≤F} {α:ℝ}
 {f g:l.Pattern F}
lemma jump_info (hl:l.Good F) (hj:l.Jump he w f g α):
  0<α∧f.B.μ=g.B.μ∧f.tint.card=g.tint.card:=by
 have hp:=logPeriod_pos w.p
 cases hj with
 | translate box agree =>
   refine ⟨mul_pos (mul_pos (exp_pos _) f.B.pos) hp,by rw [box,FreqBox.trans_μ], ?_⟩
   obtain ⟨u,hu⟩:=Level.surjective_restr he (w.frobOver ℚ)
   have hm (x:F.G):x∈f.tint ↔ x*u∈g.tint:=
    (agree x _ (by rw [map_mul,hu])).1
   exact Finset.card_equiv (Equiv.mulRight u) hm
 | change i j hj hk _ box tint _ _ =>
   exact ⟨mul_pos (mul_pos (exp_pos _) (div_pos (hl i).pos hk))
    (mul_pos (Nat.cast_pos.mpr hj) hp),by rw [box],by rw [tint]⟩
namespace Fleet
noncomputable local instance projection2711L377p1:BsdAux.TypeOf (@world_good) := @world_good
variable (S:Fleet A t) (hc:cap F c=1)
 {v:FPlace F} {W V:ℝ}
private abbrev full:Shade F := .ofTint .all trivial
private def deficitRate (c:Coords σ) (W:ℝ) (B:FreqBox) (v:FPlace F) (D:ℝ):ℝ:=
 (D*((full (F:=F)).units c*B.μ)-codim (S.eval v D c W B full))/W
private lemma carrier_loss {D:ℝ} (hd:0≤D)
  {B:FreqBox} (hb:B.μ≤W)
  (act:B.Active v.p V) (hv:W≤V):
  D*size (S.base c V B full) -
   size (A.travel v D (widen F c W V) (A.reduce v D (S.base c V B full))) =
   W*S.deficitRate c W B v D:=by
 have hw:=B.μ_pos.trans_le hb
 have eq:A.travel v D (widen F c W V) (S.rawBase v D c V B full) =
   S.rawBase v D c W B full:=
  congrArg toDual (S.through_widen v hd c hw.le hv B full)
 rw [S.reduce_base v hd c act,eq,S.size_base _ (hb.trans hv),size_eq_codim,deficitRate,
  mul_div_cancel₀ _ hw.ne']
 rfl
include hc
variable [Fintype ι] (hl:l.Good F)
include hl
lemma same_size (hf:f.OK W) (hg:g.OK V)
  (b:f.B.μ=g.B.μ) (col:f.tint.card=g.tint.card) (k:f.k=g.k)
  {z:ℝ} (hz:0≤z):
  size ((S.score W f).strict z)=size ((S.score V g).strict z):=by
 have hw:=f.B.μ_pos.trans_le hf.usable
 have hv:=g.B.μ_pos.trans_le hg.usable
 have cap':0<cap F c:=hc.symm ▸ zero_lt_one
 have gw:=hl.weave_good S.world cap' hw
 have gv:=hl.weave_good S.world cap' hv
 rw [score,score,gw.simplex_strict_size hf hz,gv.simplex_strict_size hg hz,
  gw.pad_size _ hf.usable,gv.pad_size _ hg.usable,S.tape_size hc hw.le,
  S.tape_size hc hv.le,div_self hw.ne',div_self hv.ne',Ink.frac,Ink.frac,b,col,k]
lemma over_widen (hv:W≤V) (hf:f.OK W):
  A.Over (widen F c W V) (S.score W f) (S.score V f):=by
 have hf':f.OK V:=⟨hf.usable.trans hv,hf.nn⟩
 exact ⟨S.exists_rate hl hf,S.exists_rate hl hf',
  fun _ hz => (S.strict_widen hl hf hz hv).le,
  fun _ => S.same_size hc hl hf hf' rfl rfl rfl⟩
private lemma similar
  {ep:Effects (A.Emit (wire F c W)) (FPlace F)} {j}
  (panel:A.Panel j ep)
  (hit:Level.below he (.finite v) = .finite w)
  (hu:E.Unram v.p)
  (hm : ∀ i,(l.reel i).Unimodular σ v.p)
  (hf:f.OK W) (hg:g.OK W) (hk:g.k=f.k)
  (rf:l.Resolved he f) (rg:l.Resolved he g)
  (jump:l.Jump he w f g α)
  {η:ℝ} (nn:0≤η) (hη:4*S.deficitRate c W f.B v α≤α*η^2):
  ep.similar (S.score W f) (S.score W g) v α η:=by
 obtain ⟨hα,b,col⟩:=jump_info hl jump
 let V:=max W (f.B.h*logPeriod v.p)
 have hv:W≤V:=le_max_left ..
 have act:f.B.Active v.p V:=le_max_right ..
 have hw:=f.B.μ_pos.trans_le hf.usable
 have hf':f.OK V:=⟨hf.usable.trans hv,hf.nn⟩
 have hg':g.OK V:=⟨hg.usable.trans hv,hg.nn⟩
 have ready:ReadyLoom l F w.p:=by rw [part_prime hit]; exact ⟨hl,hm⟩
 have relay:A.Relay v α η (widen F c W V) (S.score W f) (S.score W g)
   (S.score V f) (S.score V g) (S.base c V f.B full):={
  left:=S.over_widen hc hl hv hf
  right:=S.over_widen hc hl hv hg
  pos:=by rw [S.tape_size hc hw.le]; exact hw
  dur:=hα
  nn:=nn
  equal _:=S.same_size hc hl hf' hg' b col hk.symm
  compare _ _ hr hrs _:=S.compare v (mul_nonneg hα.le (sub_nonneg.mpr hrs.le)) hit ready
   hg' hk hr hrs hu hf' act rf rg jump rfl
  carrier:=S.strict_le_base hf' le_rfl _ (by
   intro g _
   erw [Shade.colors_ofTint]
   simp)
  deficit:=by
   rw [S.tape_size hc hw.le,mul_assoc W,S.carrier_loss hα.le hf.usable act hv,
    mul_left_comm]
   exact mul_le_mul_of_nonneg_left hη hw.le
 }
 exact panel.similar relay
lemma thread {ep:Effects (A.Emit (wire F c W)) (FPlace F)} {j}
  (panel:A.Panel j ep) (hw:0<W):
  l.Thread t.r t.key S.world W ep (l.weave S.world W) where
 good:=hl.weave_good S.world (by rw [hc]; positivity) hw
 col x _ _:=congrArg ofDual (hl.col S.world hw.le x _)
 single x _ _ p i _ _ hy' _ hv hs:=hl.single S.world hw.le x _ p i hy' hv hs
 cheap ha _ ht hd _ hs:=panel.cheap (S.rate hl ha (by
  unfold Sticker.price
  exact mul_nonneg (by positivity)
   (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => hgt_nonneg _)))
  (t.chips ht hd).some hs)
 kernel {B} h:=⟨{
  κ:=S.deficitRate c W B
  nn v _ hd:=by
   rw [deficitRate]
   refine div_nonneg (sub_nonneg.mpr ?_) hw.le
   exact (codim_anti (S.red_le v hd c hw.le B full)).trans_eq (by
    rw [A.codim_red v hd,S.codim_ker c B h])
  total T d hd:=by
   simp only [deficitRate, ← mul_div_assoc, ← Finset.sum_div]
   refine div_le_div_of_nonneg_right ?_ hw.le
   exact (S.deficit c B h full (Tariff.gens_spec _) T d hd).trans_eq (by
    erw [Tariff.price_ofTint,hc,one_mul])
  similar he _ _ hit hu hm _ _ hf hg hk rf rg _ jump box:=by
   cases box
   exact S.similar hc hl panel hit hu hm hf hg hk rf rg jump
 }⟩
end Fleet
end BSD.H.Slot
end CurveBSD
end
end
namespace CurveBSD.BSD.H.Slot
open P2 P2.Count P2.Primary Model
lemma displays (t:Tariff):
  ∃ k:ℕ, ∀ {σ:Scale} {F:Level} {A:Plan σ F} (S:Fleet A t)
   {c:Coords σ},cap F c=1 → ∀ {W:ℝ},0<W →
   ∀ (e:S.world.Display c W),
    A.Panel (X:=wire F c W) (fun v ↦ logPeriod v.p) e →
    S.world.Displays t.r k e:=by
 exact ⟨t.key,fun {_ _ _} S {_} hc {_} hw _ panel =>
  ⟨panel.weight,panel.jump,fun {_} [_] {_} hl => ⟨_,S.thread hc hl panel hw⟩⟩⟩
end CurveBSD.BSD.H.Slot
