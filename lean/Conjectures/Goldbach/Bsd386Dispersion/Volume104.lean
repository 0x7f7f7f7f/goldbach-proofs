import Conjectures.Goldbach.Bsd386Dispersion.Volume101
import Conjectures.Goldbach.Bsd386Dispersion.Volume103
import Mathlib.Tactic.Linarith
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
namespace CurveBSD.BSD.H.Restrict.Twin
open H2 CAT SharedCat P2 ProbabilityTheory
open H2.IsExpense
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V:Type} {wt:V → ℝ}
variable {A:Body X wt} {B:Body Y wt} (T:Twin A B)
private lemma mini_reply (A:Body X wt) (c z):A.mini ∅ c z=reply A.h c:=by
 unfold Body.mini reply
 congr 1; funext
 rw [expense,bid,aug_empty]
lemma reply_lift {c} (hc:Bound 0 c):
  reply B.h (T.lift c)=T.lift (reply A.h c):=by
 simpa only [mini_reply] using T.prox ∅ hc (Bound.refl _)
variable [CompleteSpace X] [CompleteSpace Y] {f:Score X}
omit [CompleteSpace Y] in
lemma price {σ:ℝ} (hf:f.Bounded) (hσ:0<σ) (he:f.inner f=σ^2) (t):
  B.cost ((T.G f).level t)=(gaussianPDFReal 0 1 (t/σ)/σ).toNNReal •
   B.h (T.lift (A.point f)):=by
 have hx:dist 0 (A.point f)=σ:=
  (sq_eq_sq₀ dist_nonneg hσ.le).mp ((A.norm_sq_point hf.l2).trans he)
 rw [G,Body.cost,B.χ_level]
 apply B.ar.isExpense.gaussian_threshold (T.lift _) σ hσ
 · rw [T.norm_lift,hx]
 · rw [T.gaussian,hx]
 · intro a _
   rw [← T.lift_scale, ← A.point_scale hf.l2,T.reply_lift (A.bound_point (hf.scale _))]
   simp only [T.gaussian,T.norm_lift]
lemma gaussian_degree {σ:ℝ} (hf:f.Bounded) (hσ:0<σ) (he:f.inner f=σ^2) (t):
  (T.G f).deg ((T.G f).level t)=σ*gaussianPDFReal 0 1 (t/σ):=by
 have hx:dist 0 (A.point f)=σ:=
  (sq_eq_sq₀ dist_nonneg hσ.le).mp ((A.norm_sq_point hf.l2).trans he)
 rw [G,B.deg_score,B.χ_level,pair_comm]
 have h:=pair_threshold (scale σ⁻¹ (T.lift (A.point f))) (t/σ)
 rw [gaussian_normalize hσ (by rw [T.gaussian,hx]),gaussian_tail_first,
  threshold_scale _ (by positivity),pair_scale_right (by positivity)] at h
 rw [show t/σ/σ⁻¹=t by field_simp] at h
 rwa [inv_mul_eq_iff_eq_mul₀ hσ.ne'] at h
lemma cost_high {M:ℝ} (hf:f.Bounded) (hc:A.Cheap f M)
  (hp:0<f.inner f) (t:ℝ):
  B.cost ((T.G f).level t) ≤
   ↑((T.G f).deg ((T.G f).level t)/f.inner f*f.trace*M):=by
 obtain ⟨σ,hσ,he⟩ : ∃ σ:ℝ,0<σ∧f.inner f=σ^2:=
  ⟨_,Real.sqrt_pos.mpr hp,(Real.sq_sqrt hp.le).symm⟩
 rw [T.price hf hσ he,T.gaussian_degree hf hσ he,he]
 refine (Cost.smul_le ((T.height _).trans hc) _).trans ?_
 have hr:=div_nonneg (gaussianPDFReal_pos 0 1 (t/σ) one_ne_zero).le hσ.le
 rw [Cost.nn_smul_coe hr]
 exact le_of_eq (congrArg WithTop.some (by field_simp))
omit [CompleteSpace Y] in
lemma cost_high_crude {M:ℝ} (hf:f.Bounded) (hc:A.Cheap f M)
  (hM:0≤M) (t:ℝ):
  B.cost ((T.G f).level t) ≤ ↑(√(size (⊤:X))*M):=by
 by_cases hz:A.point f=0
 · have h:B.cost ((T.G f).level t)=0:=by
    simp [G,hz]
    split <;> simp [Body.cost,B.ar.map_shift,B.ar.zero]
   rw [h, ← WithTop.coe_zero,WithTop.coe_le_coe]; positivity
 obtain ⟨σ,hσ,he⟩ : ∃ σ:ℝ,0<σ∧dist 0 (A.point f)=σ:=
  ⟨_,dist_pos.mpr (Ne.symm hz),rfl⟩
 have htr:f.trace ≤ √(size (⊤:X))*σ:=by
  have h:=(abs_le.mp (abs_vol_sub_le (A.point f) 0)).2
  rwa [vol_zero,sub_zero,A.vol_point hf.l2,A.mass_eq,dist_comm,he] at h
 rw [T.price hf hσ (by rw [← he,A.norm_sq_point hf.l2])]
 refine (Cost.smul_le ((T.height _).trans hc) _).trans ?_
 have hr:=div_nonneg (gaussianPDFReal_pos 0 1 (t/σ) one_ne_zero).le hσ.le
 rw [Cost.nn_smul_coe hr,WithTop.coe_le_coe, ←mul_assoc]
 gcongr
 calc
  _≤(gaussianPDFReal 0 1 (t/σ)/σ)*(√(size (⊤:X))*σ):=
   mul_le_mul_of_nonneg_left htr hr
  _=gaussianPDFReal 0 1 (t/σ) * √(size (⊤:X)):=by field_simp
  _≤_:=by
   apply mul_le_of_le_one_left (by positivity)
   simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
   refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans ?_
   · apply inv_le_one_of_one_le₀
     apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
     linarith [Real.two_le_pi]
   · rw [Real.exp_le_one_iff]
     exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
end CurveBSD.BSD.H.Restrict.Twin
noncomputable section
section
namespace CurveBSD.BSD.H.Restrict.Twin
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {A:Body X wt} {B:Body Y wt} (T:Twin A B)
variable {f g:Score X} {α Δ l r err:ℝ} {v:V}
omit [CompleteSpace Y] in
private lemma spec_zoom (hΔ:0<Δ) (ha:0<α) (v:V) (f:Score X):
  B.spec v (((T.G f).scale Δ⁻¹).scale (α*Δ)) =
   B.R v (T.lift (scale α (A.point f))):=by
 rw [G, ← B.score_scale, ← B.score_scale,B.spec_score,T.lift_scale]
 rw [scale_scale (by positivity) (by positivity),mul_inv_cancel_right₀ hΔ.ne']
end Twin
section
open CurveBSD.BSD.H.Restrict.Twin
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {A:Body X wt} {B:Body Y wt} (T:Twin A B)
variable {f g:Score X} {α Δ l r err:ℝ} {v:V}
lemma Body.Similar.symm (hs:A.Similar f g v α err):
  A.Similar g f v α err:=by
 unfold Body.Similar
 rwa [dist_comm]
end
namespace Twin
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {A:Body X wt} {B:Body Y wt} (T:Twin A B)
variable {f g:Score X} {α Δ l r err:ℝ} {v:V}
lemma bonus_similar (hΔ:0<Δ) (ha:0<α) (hl:l≤r)
  (hs:A.Similar f g v α err) (x y):
  α*Δ*((∫ t in l..r,size (((T.G g).scale Δ⁻¹).level t⊓y)) -
   (r-l)*(size (x⊓y)+dirDist (((T.G f).scale Δ⁻¹).level l) x)) -
   α*err*Real.sqrt (size (⊤:X)) ≤
   B.bonus v (α*Δ*(r-l)) x y:=by
 apply le_trans _ (B.bonus_window v (mul_pos ha hΔ) hl
  ((T.G_l2 f).scale Δ⁻¹) ((T.G_l2 g).scale Δ⁻¹) x y)
 refine sub_le_sub le_rfl ((gap_le_dist ..).trans ?_)
 rw [T.spec_zoom hΔ ha,T.spec_zoom hΔ ha,T.loc,
  B.mass_L,T.size_target,Real.sqrt_one,one_mul]
 exact hs.symm
end CurveBSD.BSD.H.Restrict.Twin
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter
namespace BSD.P2.Assembly
open CurveBSD.BSD.P2.H SharedCat
variable {ι:Type} {P:ι → Pencil} {g:Goal P} {t:Tariff} {w:ℝ}
private lemma le_zero {A:Arith.{0}} [Shifts A] {X:A.C} (v s) (K U:Cut X):
  (cutTests X).le v s K U ↔ (A.sector v s).miss K U U=0:=by
 rw [Depth.miss_zero,sup_idem]
 rfl
section Mono
variable {A:Arith.{0}} [Shifts A] {Y:A.C} {S:Table P (Cut Y)}
lemma Deal.rat (h:Deal g t w (cutTests Y) S) {Q:Pole} (hq:0≤Q):
  Rational (S.cut Q):=
 (h.price (.fee hq)).1
lemma Deal.pull [Neutral Y] (h:Deal g t w (cutTests Y) S)
  {X:A.C} [Neutral X] (f:X ⟶ Y) [Mono f] (h0:S.cut 0≤pushCut f ⊤):
  Deal g t w (cutTests X) (S.map (pullCut f)):=by
 have cut {Q:Pole} (hq:0≤Q):
   pushCut f (pullCut f (S.cut Q))=S.cut Q:=by
  rw [pushCut_pullCut]
  exact inf_eq_right.mpr ((h.models.cut_anti le_rfl hq).trans h0)
 have hm:RoomMap (pushCut f):=
  ⟨pushCut_inf _,pushCut_sup _,size_pushCut_mono _⟩
 have cheap {U:Cut Y} {c} (hu:(cutTests Y).costLe U c):
   (cutTests X).costLe (pullCut f U) c:=
  ⟨hu.1.pull _,(neg_le_neg (hu.1.cutDeg_le_pull _)).trans hu.2⟩
 refine {
  models:=(Table.models_map_iff hm).mp (h.models.congr ⟨cut,?_⟩)
  price:=fun hq => cheap (h.price hq)
  jet:=fun _ _ _ => cheap (h.jet ..)
  span := ?_
  direct := ?_
 }
 · funext i x a
   dsimp [Table.map]
   rw [pushCut_pullCut]
   exact inf_eq_right.mpr ((h.models.jet_le ..).trans h0)
 · intro v a b hab d
   obtain ⟨ha,hb⟩:=hab.nn
   rw [← Depth.miss_zero]
   dsimp [Table.map]
   rw [← Depth.miss_push _ f ((h.rat le_rfl).pull f)
      ((h.rat ha).pull f) ((h.rat hb).pull f),
     cut le_rfl,cut ha,cut hb,Depth.miss_zero]
   exact h.span hab d
 · intro v d a b hab
   obtain ⟨ha,hb⟩:=hab.nn
   dsimp [Table.map]
   rw [le_zero, ← Depth.miss_push _ f ((h.rat ha).pull f)
      ((h.rat hb).pull f) ((h.rat hb).pull f),
     cut ha,cut hb, ← le_zero]
   exact h.direct hab
end Mono
section Merge
variable {I:Type} {B:Arith.{0}} [Shifts B] {A:I → Arith.{0}} [∀ i,Shifts (A i)]
  {X : ∀ i,(A i).C} {Y:B.C}
private def Paid (u:Filter I) (f:(∀ i,Cut (X i)) → Cut Y)
  (x : ∀ i,Cut (X i)):=
 (∀ᶠ i in u,Rational (x i))∧Rational (f x)
private lemma Deal.merge {u:Filter I} [u.NeBot]
  {S : ∀ i,Table P (Cut (X i))}
  (h : ∀ᶠ i in u,Deal g t w (cutTests (X i)) (S i))
  {f:(∀ i,Cut (X i)) → Cut Y} (hm:RoomMerge u f)
  (cheap : ∀ {x c},(∀ᶠ i in u,(cutTests (X i)).costLe (x i) c) →
    (cutTests Y).costLe (f x) c)
  (zero : ∀ {x y z} (v d),Paid u f x → Paid u f y → Paid u f z →
    (∀ᶠ i in u,((A i).sector v d).miss (x i) (y i) (z i)=0) →
    (B.sector v d).miss (f x) (f y) (f z)=0):
  Deal g t w (cutTests Y) (Table.merge f S):=by
 have price {a c} (hp:Price t w a c):
   (cutTests Y).costLe ((Table.merge f S).cut a) c:=
  cheap (h.mono fun _ hi => hi.price hp)
 have pd {a} (ha:0≤a):Paid u f (fun i => (S i).cut a):=
  ⟨h.mono fun _ hi => hi.rat ha,(price (.fee ha)).1⟩
 refine {
  models:=hm.models (h.mono fun _ hi => hi.models)
  price:=price
  jet:=fun i x a => cheap (h.mono fun _ hi => hi.jet i x a)
  span := ?_
  direct := ?_
 }
 · intro v a b hab d
   obtain ⟨ha,hb⟩:=hab.nn
   rw [← Depth.miss_zero]
   exact zero v d (pd le_rfl) (pd ha) (pd hb)
    (h.mono fun _ hi => (Depth.miss_zero ..).mpr (hi.span hab d))
 · intro v d a b hab
   obtain ⟨ha,hb⟩:=hab.nn
   rw [le_zero]
   exact zero v d (pd ha) (pd hb) (pd hb)
    (h.mono fun _ hi => (le_zero ..).mp (hi.direct hab))
end Merge
lemma pack_deal {I:Type} [Fintype I] [Nonempty I] {A:Arith.{0}} [Shifts A]
  {X:I → A.C} [∀ i,Neutral (X i)]
  (W:I → A.C) [∀ i,Neutral (W i)] (hw : ∑ i,P2.H.mass (W i)=1)
  {S : ∀ i,Table P (Cut (X i))}
  (h : ∀ i,Deal g t w (cutTests (X i)) (S i)):
  Deal g t w (cutTests _) (Table.merge (pack W) S):=by
 have hm:RoomMerge ⊤ (pack (X:=X) W):=
  ⟨pack_inf W,pack_sup W,fun x r hr => by
    simp_rw [size_pack,Filter.eventually_top.mp hr, ← Finset.mul_sum,hw,mul_one],
   fun h => congrArg _ (funext (Filter.eventually_top.mp h))⟩
 refine Deal.merge (.of_forall h) hm ?_ ?_
 · intro x c hx
   have p i:=(Filter.eventually_top.mp hx i).1
   refine ⟨rational_pack W p,neg_le.mp (le_trans ?_ (le_cutDeg_pack W p))⟩
   calc -c = ∑ i, -c*P2.H.mass (W i):=by rw [← Finset.mul_sum,hw,mul_one]
      _≤_:=Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                   (neg_le.mp (Filter.eventually_top.mp hx i).2) (mass_nonneg _)
 · intro x y z v d hx hy hz he
   rw [Depth.miss_pack W _ (Filter.eventually_top.mp hx.1) (Filter.eventually_top.mp hy.1)
    (Filter.eventually_top.mp hz.1)]
   simp [Filter.eventually_top.mp he]
open BSD.H.Bundles.ALimit
lemma limit_deal {I:Type} {A:I → Arith.{0}} {u:Ultrafilter I}
  [CountablyIncomplete u] [∀ i,FrameCompat (A i)] [∀ i,Shifts (A i)]
  (r:Receipt A u) [Shifts r.arith]
  (hr : ∀ v d,r.arith.sector v d=r.depth (fun i => (A i).sector v d))
  (X:Fam A u)
  {S : ∀ i,Table P (Cut (X.rep i))}
  (h : ∀ᶠ i in u,Deal g t w (cutTests (X.rep i)) (S i)):
  Deal g t w (cutTests _) (Table.merge (r.cut X) S):=by
 have hm:RoomMerge u (r.cut X):=
  ⟨r.cut_inf X,r.cut_sup X,fun x a ha =>
   tendsto_nhds_unique (r.tendsto_size X x)
    (tendsto_const_nhds.congr' (ha.mono fun _ => Eq.symm)),r.cut_congr X⟩
 refine Deal.merge h hm ?_ ?_
 · intro x c hx
   obtain ⟨p,d⟩:=r.le_cut X x tendsto_const_nhds
    (hx.mono fun _ hi => ⟨hi.1,neg_le.mp hi.2⟩)
   exact ⟨p,neg_le.mp d⟩
 · intro x y z v d hx hy hz he
   exact tendsto_nhds_unique
    (Receipt.tendsto_miss (X:=X) hx hy hz (sector_cost v d) (hr v d))
    (tendsto_const_nhds.congr' (he.mono fun _ => Eq.symm))
structure Seat where
 prior:Pole
 big:0≤prior
 pin:prior.IsPin
namespace Station
variable {W:ℝ} (s:Station g t W)
def room (x:Seat):Cut s.T:=s.S.cut x.prior
lemma serve_seat (x:Seat):
  Deal g t (W-x.prior.width) (cutTests s.T) (s.S.prior x.prior):=
 s.serve x.big x.pin
lemma room_clear (x:Seat):Clear (s.room x):=by
 have h:=(s.serve_seat x).price (.pin le_rfl (fun _ => rfl))
 simp only [Table.prior,add_zero] at h
 exact clear_of_nonneg h.1 (neg_nonpos.mp h.2)
def obj (x:Seat):s.A.C:=sat (s.room x)
def emb (x:Seat):s.obj x ⟶ s.T:=(sat (s.room x)).arrow
instance (x):Neutral (s.obj x):=(s.room_clear x).neutral
instance (x):Mono (s.emb x):=inferInstanceAs (Mono (sat ..).arrow)
def lot (x:Seat):Table P (Cut (s.obj x)):=
 (s.S.prior x.prior).map (pullCut (s.emb x))
lemma image (x:Seat):pushCut (s.emb x) ⊤=s.room x:=by
 exact (pushCut_arrow_top _).trans (s.room_clear x).rational.liftCut_sat
lemma deal_lot (x):Deal g t (W-x.prior.width) (cutTests _) (s.lot x):=
 (s.serve_seat x).pull _ (by simp [s.image,Table.prior,room])
lemma image_cut (x) {Q} (hq:0≤Q):
  pushCut (s.emb x) ((s.lot x).cut Q)=s.S.cut (x.prior+Q):=by
 dsimp [lot,Table.prior,Table.map]
 rw [pushCut_pullCut,s.image,inf_eq_right]
 simpa [Table.prior,room] using (s.serve_seat x).models.cut_anti le_rfl hq
lemma image_jet (x i z a):
  pushCut (s.emb x) ((s.lot x).jet i z a)=s.S.jet i z a⊓s.room x:=by
 dsimp [lot,Table.prior,Table.map]
 rw [pushCut_pullCut,s.image]
 exact inf_eq_right.mpr inf_le_right
lemma zero_lot (x):(s.lot x).cut 0=⊤:=by
 apply pushCut_injective (s.emb x)
 rw [s.image_cut x le_rfl,s.image,add_zero]
 rfl
lemma mass_obj (x):P2.H.mass (s.obj x)=(W-x.prior.width)⁺ := by
 have h:=(s.deal_lot x).models.size_eq le_rfl
 rw [s.zero_lot,Pole.width_zero,sub_zero,size_top] at h
 exact h
lemma room_anti {x y : Seat} (h : y.prior ≤ x.prior) : s.room x ≤ s.room y := by
 simpa [Table.prior,room,add_sub_cancel] using
  (s.serve_seat y).models.cut_anti le_rfl (sub_nonneg.mpr h)
open scoped Classical in
def lane (x y:Seat):s.obj x ⟶ s.obj y:=
 if h:y.prior≤x.prior then
  Subobject.ofLE _ _ ((s.room_clear x).rational.sat_mono
   (s.room_clear y).rational (s.room_anti h))
 else 0
lemma lane_emb {x y:Seat} (h:y.prior≤x.prior):
  s.lane x y ≫ s.emb y=s.emb x:=by
 have hl:s.lane x y=Subobject.ofLE _ _ ((s.room_clear x).rational.sat_mono
   (s.room_clear y).rational (s.room_anti h)):=by unfold lane; exact dif_pos h
 rw [hl]
 exact Subobject.ofLE_arrow _
lemma lane_id (x):s.lane x x=𝟙 _:=
 (cancel_mono (s.emb x)).mp ((s.lane_emb le_rfl).trans (Category.id_comp _).symm)
lemma lane_add {x y z:Seat} (h:y.prior≤x.prior) (k:z.prior≤y.prior):
  s.lane x y ≫ s.lane y z=s.lane x z:=by
 rw [← cancel_mono (s.emb z),Category.assoc,
  s.lane_emb k,s.lane_emb h,s.lane_emb (k.trans h)]
lemma lane_cut {x y:Seat} {Q} (hq:0≤Q) (h:x.prior=y.prior+Q)
  {D} (hd:0≤D):
  pushCut (s.lane x y) ((s.lot x).cut D)=(s.lot y).cut (Q+D):=by
 have k:y.prior≤x.prior:=h.ge.trans' (le_add_of_nonneg_right hq)
 apply pushCut_injective (s.emb y)
 rw [← pushCut_comp,s.lane_emb k,s.image_cut _ hd,
  s.image_cut _ (add_nonneg hq hd),h,add_assoc]
lemma lane_jet {x y:Seat} {Q} (hq:0≤Q) (h:x.prior=y.prior+Q)
  (i z a):
  pushCut (s.lane x y) ((s.lot x).jet i z a) =
   (s.lot y).jet i z a⊓(s.lot y).cut Q:=by
 have k:y.prior≤x.prior:=h.ge.trans' (le_add_of_nonneg_right hq)
 apply pushCut_injective (s.emb y)
 rw [← pushCut_comp,s.lane_emb k,s.image_jet,
   pushCut_inf,s.image_jet,s.image_cut _ hq,← h]
 change _=_⊓s.room x
 rw [inf_assoc,inf_eq_right.mpr (s.room_anti k)]
end Station
end BSD.P2.Assembly
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory Filter
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD
namespace H2.Pred
variable {C:Type} [SmallCategory C] [Preadditive C]
 {X Y Z:C} {V:C → Type} [∀ A,PartialOrder (V A)] {P:Pred V}
lemma Split.shear {s:SumFrame X Y Z} {x y z} (h:P.Split s x y z)
  {f:X ⟶ Y} (k:P.carry x f y):
  P.Trans z (s.shearIso f) z:=
 ⟨P.add (P.id z) (P.comp h.fst (P.comp k h.inr)),
  P.sub (P.id z) (P.comp h.fst (P.comp k h.inr))⟩
private lemma shear_lub {s:SumFrame X X Z} {x y a b a'} (le:y≤x)
  (h:P.Split s x y a) (t:P.Trans a (s.shearIso (𝟙 X)) a')
  (k:P.Split s x x b) (u:V Z):
  b≤u ↔ a≤u∧a'≤u:=by
 rw [← P.carry_id, ← P.carry_id, ← P.carry_id,t.carry_from,
  k.carry_from,h.carry_from,h.carry_from]
 simp only [Category.comp_id,SumFrame.inl_shearIso_hom,
  SumFrame.inr_shearIso_hom,Category.id_comp]
 constructor
 · rintro ⟨l,r⟩
   exact ⟨⟨l,P.left le r⟩,P.add l r,P.left le r⟩
 · rintro ⟨⟨l,_⟩,p,_⟩
   exact ⟨l,by simpa using P.sub p l⟩
private lemma shear_glb {s:SumFrame X X Z} {x y a b a'} (le:y≤x)
  (h:P.Split s x y a) (t:P.Trans a (s.shearIso (𝟙 X)) a')
  (k:P.Split s y y b) (u:V Z):
  u≤b ↔ u≤a∧u≤a':=by
 rw [← P.carry_id, ← P.carry_id, ← P.carry_id,t.carry_into,
  k.carry_into,h.carry_into,h.carry_into]
 simp only [Category.id_comp,SumFrame.shearIso_inv_fst,
  SumFrame.shearIso_inv_snd,Category.comp_id]
 constructor
 · rintro ⟨l,r⟩
   exact ⟨⟨P.right l le,r⟩,P.right l le,P.sub r l⟩
 · rintro ⟨⟨_,r⟩,_,p⟩
   exact ⟨by simpa using P.sub r p,r⟩
end H2.Pred
namespace H.Bundles.Joint
open H2 SharedCat Opposite
variable {P:H2.Places} {R:Rig} {S:HSystem P R} {p:Seed S}
 (g:Display p) {X Y Z:p.C} {A B:Rᵒᵖ}
namespace Display
lemma increment_mono {x y:p.Mark X} (h:x≤y) {a b} (le:a≤b)
  (ha:(g.deg x).Rat a) (hb:(g.deg x).Rat b):
  (g.deg x).val b-(g.deg x).val a≤(g.deg y).val b-(g.deg y).val a:=by
 let s:=(BinSum.std X X).fixed
 obtain ⟨z,hz⟩:=p.flex.split s x y
 have u:=hz.shear (p.m.carry_id.mpr h)
 obtain ⟨aa,haa⟩:=g.taut.exists_split s a a
 obtain ⟨ba,hba⟩:=g.taut.exists_split s b a
 obtain ⟨bb,hbb⟩:=g.taut.exists_split s b b
 obtain ⟨t,q⟩ : ∃ t,g.Pcut.Trans ba (s.shearIso (𝟙 X)) t:=⟨_,g.taut.trans_iff.mpr rfl⟩
 have hinf:ba⊓t=aa:=eq_of_forall_le_iff (fun c =>
  le_inf_iff.trans (Pred.shear_glb (P:=g.Pcut) le hba q haa c).symm)
 have hsup:ba⊔t=bb:=eq_of_forall_ge_iff (fun c =>
  sup_le_iff.trans (Pred.shear_lub (P:=g.Pcut) le hba q hbb c).symm)
 have d:=(g.deg z).supermodular ba t
 rw [hinf,hsup,g.deg_trans u q,g.deg_split hz hba,g.deg_split hz haa,g.deg_split hz hbb,
  ← ha.coe,← hb.coe,← ((g.rat_iff x y a).mp ha).coe,
  ← ((g.rat_iff x y b).mp hb).coe] at d
 simp only [← WithBot.coe_add,WithBot.coe_le_coe] at d
 linarith
end Display
namespace Seed
open Functor.Monoidal Filter Filter
variable (p)
private lemma eventually_shift (X:p.C) (x y:p.Mark X):
  ∀ᶠ v:M S (𝟙_ Rᵒᵖ) in atBot, ∀ u,
   p.m.carry u (εIso p.J).hom (p.mark.app v) →
   p.m.carry (p.mt.mul x u) (ρ_ X).hom y:=by
 revert X
 refine p.induct _ ?_ ?_
 · intro A x y
   obtain ⟨z,rfl⟩:=p.mark.app.surjective x
   obtain ⟨w,rfl⟩:=p.mark.app.surjective y
   obtain ⟨v,h⟩:=Refs.exists_le_ten z w
   have c:(Mpred S).carry ((Mtensor S).mul z v) (ρ_ A).hom w:=
    (Refs.pred S).left h (Refs.trans (ρ_ A.unop) _).inv
   filter_upwards [eventually_le_atBot (α:=M S (𝟙_ Rᵒᵖ)) v] with r hr
   intro u hu
   rw [Functor.LaxMonoidal.right_unitality]
   exact p.m.comp (p.mt.carry_left _
    (p.m.right hu (p.mark.app.monotone hr)))
    (p.m.comp (p.mt_spec.mul z v).hom ((p.mark.carry ..).mpr c))
 · intro _ _ _ s m _ l r x y
   obtain ⟨a,b,hx⟩:=m x
   obtain ⟨c,d,hy⟩:=m y
   filter_upwards [l a c,r b d] with v hl hr
   intro u hu
   rw [(p.mt.right hx u).carry_from,SumFrame.right_inl,SumFrame.right_inr,
    rightUnitor_naturality,rightUnitor_naturality]
   exact ⟨p.m.comp (hl u hu) hy.inl,p.m.comp (hr u hu) hy.inr⟩
lemma exists_shift {X:p.C} (x y:p.Mark X):
  ∃ u,p.m.carry (p.mt.mul x u) (ρ_ X).hom y:=by
 obtain ⟨v,h⟩:=(p.eventually_shift _ x y).exists
 obtain ⟨u,hu⟩:=p.flex.trans (εIso p.J).symm (p.mark.app v)
 exact ⟨u,h u hu.inv⟩
lemma pref_shift {H X:p.C} (z:p.Mark H) {x y:p.Mark X} {u}
  (h:p.m.carry (p.mt.mul x u) (ρ_ X).hom y):
  p.m.carry (p.mt.mul (p.mt.mul z x) u) (ρ_ _).hom (p.mt.mul z y):=by
 have k:=p.m.comp (p.mt.assoc z x u).hom (p.mt.carry_left z h)
 rwa [whiskerLeft_rightUnitor,Iso.hom_inv_id_assoc] at k
end Seed
namespace Display
private lemma val_shift {x t:p.Mark X} {u:p.Mark (𝟙_ _)}
  (h:p.m.Trans (p.mt.mul x u) (ρ_ _) t) {a} (ha:(g.deg x).Rat a):
  (g.deg t).val a=(g.deg x).val a+size a*(g.deg u).val ⊤:=by
 have cell:=((g.pair ..).cell ha (g.deg u).rat_top).rect
 have top:g.right X (Y:=𝟙_ _) ⊤=⊤:=(g.pair ..).top
 have e:g.Pcut.Trans (g.left (𝟙_ _) a) (ρ_ _) a:=by
  simpa only [tensor_one,left] using g.tensor.unit a
 rw [top,inf_top_eq,size_top,g.len_unit,mul_one,← g.deg_trans h e] at cell
 rw [Degree.val,cell]
 rfl
lemma increment_le {x y:p.Mark X} {u}
  (h:p.m.carry (p.mt.mul x u) (ρ_ X).hom y)
  {a b} (le:a≤b) (ha:(g.deg x).Rat a) (hb:(g.deg x).Rat b):
  (g.deg x).val b-(g.deg x).val a-((g.deg y).val b-(g.deg y).val a)
   ≤ -(g.deg u).val ⊤*(size b-size a):=by
 obtain ⟨t,k⟩:=p.flex.trans (ρ_ _) (p.mt.mul x u)
 have m:t≤y:=by simpa using p.m.comp k.inv h
 have i:=g.increment_mono m le ((g.rat_iff x t _).mp ha) ((g.rat_iff x t _).mp hb)
 rw [g.val_shift k ha,g.val_shift k hb] at i
 linarith
lemma variation (x y:p.Mark X):
  ∃ c:ℝ,0≤c ∧ ∀ H (z:p.Mark H),
   (g.deg (p.mt.mul z x)).CostLe (g.deg (p.mt.mul z y)) c:=by
 obtain ⟨u,h⟩:=p.exists_shift x y
 obtain ⟨v,k⟩:=p.exists_shift y x
 refine ⟨max 0 (max (-(g.deg u).val ⊤) (-(g.deg v).val ⊤)),le_max_left ..,
  fun H z => ⟨g.rat_iff _ _,?_⟩⟩
 intro a b le ha hb
 have dn:=sub_nonneg.mpr (size_mono le)
 rw [abs_le',neg_sub]
 constructor
 · exact (g.increment_le (p.pref_shift z h) le ha hb).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) dn)
 · exact (g.increment_le (p.pref_shift z k) le ((g.rat_iff ..).mp ha) ((g.rat_iff ..).mp hb)).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) dn)
end Display
namespace Seed
noncomputable local instance projection2541L200p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
variable (p)
def plus {X Y:p.C} (x:p.Mark X) (y:p.Mark Y):p.Mark (X ⊞ Y):=
 (p.flex.split (BinSum.std X Y).fixed x y).choose
variable {X Y Z:p.C}
lemma sp (x:p.Mark X) (y:p.Mark Y):
  p.m.Split (BinSum.std X Y).fixed x y (p.plus x y):=
 (p.flex.split _ _ _).choose_spec
lemma lift (x:p.Mark X) {y:p.Mark Y} {z:p.Mark Z} {i}
  (h:p.m.Trans y i z):
  p.m.Trans (p.plus x y) (biprod.mapIso (Iso.refl _) i) (p.plus x z):=by
 have e:=(p.sp _ _).trans (p.sp _ _) (p.m.trans_refl x) h
 rw [SumFrame.mapIso_eq (g:=biprod.mapIso (Iso.refl _) i)] at e
 · exact e
 · simp [BinSum.std,BinSum.fixed]
 · simp [BinSum.std,BinSum.fixed]
lemma comm (x:p.Mark X) (y:p.Mark Y):
  p.m.Trans (p.plus x y) (biprod.braiding _ _) (p.plus y x):=by
 have e:=(p.sp x y).trans (p.sp y x).swap (p.m.trans_refl x) (p.m.trans_refl y)
 rw [SumFrame.mapIso_eq (g:=biprod.braiding _ _)] at e
 · exact e
 · ext <;> simp [BinSum.std,BinSum.fixed,SumFrame.swap]
 · ext <;> simp [BinSum.std,BinSum.fixed,SumFrame.swap]
lemma assoc (x:p.Mark X) (y:p.Mark Y) (z:p.Mark Z):
  p.m.Trans (p.plus (p.plus x y) z) (biprod.associator _ _ _) (p.plus x (p.plus y z)):=by
 constructor <;>
  simp only [(p.sp _ _).carry_from,(p.sp _ _).carry_into] <;>
  simp [BinSum.std,BinSum.fixed]
lemma lower {x:p.Mark X} {y:p.Mark Y} {f} (h:p.m.carry y f x):
  p.m.Trans (p.plus x y) (Biprod.unipotentLower f) (p.plus x y):=by
 constructor <;>
  simp only [(p.sp _ _).carry_from,(p.sp _ _).carry_into] <;>
  simp [BinSum.std,BinSum.fixed,h]
lemma upper {x:p.Mark X} {y:p.Mark Y} {f} (h:p.m.carry x f y):
  p.m.Trans (p.plus x y) (Biprod.unipotentUpper f) (p.plus x y):=by
 constructor <;>
  simp only [(p.sp _ _).carry_from,(p.sp _ _).carry_into] <;>
  simp [BinSum.std,BinSum.fixed,h]
lemma distrib (x:p.Mark X) (y:p.Mark Y) (z:p.Mark Z):
  p.m.Trans (p.mt.mul (p.plus x y) z) ((tensorRight Z).mapBiprod X Y)
   (p.plus (p.mt.mul x z) (p.mt.mul y z)):=by
 have e:=(p.mt.right (p.sp x y) z).trans (p.sp _ _) (p.m.trans_refl _) (p.m.trans_refl _)
 erw [SumFrame.mapIso_eq (g:=(tensorRight Z).mapBiprod X Y)] at e
 · exact e
 · erw [← Iso.eq_comp_inv,Iso.refl_hom,Category.id_comp,Functor.mapBiprod_inv]
   symm; exact biprod.inl_desc ..
 · erw [← Iso.eq_comp_inv,Iso.refl_hom,Category.id_comp,Functor.mapBiprod_inv]
   symm; exact biprod.inr_desc ..
lemma distrib_left (z:p.Mark Z) (x:p.Mark X) (y:p.Mark Y):
  p.m.Trans (p.mt.mul z (p.plus x y)) ((tensorLeft Z).mapBiprod X Y)
   (p.plus (p.mt.mul z x) (p.mt.mul z y)):=by
 have e:=(p.mt.left z (p.sp x y)).trans (p.sp _ _) (p.m.trans_refl _) (p.m.trans_refl _)
 erw [SumFrame.mapIso_eq (g:=(tensorLeft Z).mapBiprod X Y)] at e
 · exact e
 · erw [← Iso.eq_comp_inv,Iso.refl_hom,Category.id_comp,Functor.mapBiprod_inv]
   symm; exact biprod.inl_desc ..
 · erw [← Iso.eq_comp_inv,Iso.refl_hom,Category.id_comp,Functor.mapBiprod_inv]
   symm; exact biprod.inr_desc ..
def decor:Decoration p.C where
 Mark:=p.Mark
 add:=p.plus
 mul:=p.mt.mul
 one:=p.mt.one
 Structural x y i:=p.m.Trans x i y
 refl:=p.m.trans_refl
 lift:=p.lift
 comm:=p.comm
 assoc:=p.assoc
 shear x:=p.upper (p.m.id x)
 left:=p.mt.unit'
 right:=p.mt.unit
 braid:=p.mt.braid
 alpha:=p.mt.assoc
 distrib:=p.distrib
end Seed
namespace Display
def scheme:Scheme p.decor g.F where
 degree:=g.deg
 sum x y _ _:=
  g.deg_split (p.sp x y) (g.taut.split_iff.mpr rfl)
 invariant h _:=g.deg_trans h (g.taut.trans_iff.mpr rfl)
lemma graph (f:X ⟶ Y):
  (g.deg (p.zero _)).Rat (graphCut g.F (g.F.map f)):=by
 let s:SumFrame X Y (X ⊞ Y):=(BinSum.std X Y).fixed
 let t:=s.changePt (s.shearIso f)
 have k:g.Pcut.Split t ⊤ ⊥ (graphCut g.F (g.F.map f)):=by
  apply g.taut.split_iff.mpr
  change graphCut .. = (⊤:Subobject _).push (g.F.map t.inl) ⊔
   (⊥:Subobject _).push (g.F.map t.inr)
  rw [Subobject.push_bot,sup_bot_eq,Subobject.push_top]
  rw [show t.inl=s.inl ≫ (s.shearIso f).hom from rfl,SumFrame.inl_shearIso_hom,g.F.map_add,g.F.map_comp]
  rfl
 exact (g.rat_split (p.split_zero t) k).mpr ⟨Degree.rat_top _,Degree.rat_bot _⟩
end Display
end H.Bundles.Joint
end BSD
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
private lemma cell_stencil (ha:0≤A) (hp:0<P):
  ∃ (s:Finset Cell) (hs:s.Nonempty),
   (∀ c∈s,0<P c.center) ∧
   ∀ t:ℝ,A+t⁺ • P =
    A⊔s.sup' hs (fun c => (A c.center+t*P c.center)⁺ • c.pole):=by
 obtain ⟨_,S,-,hA,hP⟩:=A.exists_adapted₂ P
 let s:=S.filter (fun c => 0<P c.center)
 have hs:s.Nonempty:=by
  by_contra! h
  apply hp.not_ge
  exact (hP.le_iff (.zero _)).mpr fun c hc => le_of_not_gt fun bad =>
   Finset.notMem_empty c (h ▸ (show c∈s from Finset.mem_filter.mpr ⟨hc,bad⟩))
 refine ⟨_,hs,fun _ h => (Finset.mem_filter.mp h).2,
  fun t => le_antisymm ?_ ?_⟩
 · rcases le_or_gt t 0 with h|h
   · simp [posPart_eq_zero.mpr h]
   intro x
   rcases (hp.le x).eq_or_lt with e|hx
   · simp [← e]
   obtain ⟨c,hc,hxc⟩:=hP.cover hx.ne'
   have hs':c∈s:=
    Finset.mem_filter.mpr ⟨hc,(hP.constant _ hc _ hxc) ▸ hx⟩
   refine le_trans ?_ ((le_sup_of_le_right (Finset.le_sup'
    (fun c => (A c.center+t*P c.center)⁺ • c.pole) hs')) x)
   rw [Pole.add_apply,Pole.smul_apply,posPart_of_nonneg h.le,
    hA.constant _ hc _ hxc,hP.constant _ hc _ hxc,
    Pole.smul_apply,c.pole_apply_mem hxc,mul_one]
   exact le_posPart _
 · have he:A≤A+t⁺ • P:=
    le_add_of_nonneg_right (smul_nonneg (posPart_nonneg _) hp.le)
   refine sup_le he (Finset.sup'_le _ _ fun c hc x => ?_)
   have hc':=(Finset.mem_filter.mp hc).1
   have hx:=(ha.trans he) x
   rw [Pole.smul_apply]
   by_cases h:x∈c.set
   · rw [c.pole_apply_mem h,mul_one,← hA.constant _ hc' _ h,← hP.constant _ hc' _ h]
     exact sup_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_posPart _) (hp.le x))) hx
   rwa [c.pole_apply_notMem h,mul_zero]
lemma stencil (ha:0≤A) (hp:0<P)
  (G:(∀ n,Score (l.reg n).L) → Prop)
  (meet : ∀ z,G z → ∀ z',G z' → G (z⊓z'))
  (cell : ∀ (c:Cell),0<P c.center → ∀ u v,
   G (fun n => (((l.reg n).depth c.pole).shift u).scale v)):
  ∃ z,G z ∧ ∀ᶠ n in l.u, ∀ t:ℝ,
   (z n).level t⊓(l.reg n).cut A=(l.reg n).cut (A+t⁺ • P):=by
 obtain ⟨s,hs,hp',h⟩:=cell_stencil ha hp
 refine ⟨_,Finset.inf'_induction hs
  (fun c n => (((l.reg n).depth c.pole).shift (-A c.center)).scale (P c.center)⁻¹)
  meet (fun c hc => cell c (hp' c hc) _ _), ?_⟩
 filter_upwards [l.growsPole A,eventually_all.mpr
  (fun c:s => l.growsPole c.1.pole)] with n hl hcl t
 let R:=l.reg n
 let lev:InfHom (Score R.L) R.L:=⟨fun f => f.level t,fun _ _ => rfl⟩
 obtain ⟨⟨nn,ll⟩,inf⟩:=inf_sup' (fun p => 0≤p∧p.AtLevel R.F) R.cut
  (fun hx hy => ⟨⟨hx.1.trans le_sup_left,hx.2.sup hy.2⟩,R.cut_sup hx.1 hx.2 hy.1 hy.2⟩)
  hs (fun c => (A c.center+t*P c.center)⁺ • c.pole)
  (fun c hc => ⟨smul_nonneg (posPart_nonneg _) c.pole_nonneg,(hcl ⟨c,hc⟩).smul _⟩)
 rw [h,R.cut_sup ha hl nn ll,inf,inf_comm,Finset.inf'_apply]
 congr 1
 change lev _=_
 rw [map_finset_inf']
 refine Finset.inf'_congr _ rfl fun c hc => ?_
 change ((((l.reg n).depth c.pole).shift (-A c.center)).scale (P c.center)⁻¹).level t=_
 simp [R,Score.level_scale _ (inv_pos.mpr (hp' c hc)), add_comm,(l.reg n).depth_level c.pole_pos (hcl ⟨c,hc⟩)]

end BSD.P2.Assembly.Lab
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open H2 Filter Filter CategoryTheory MonoidalCategory
open BSD.P2 (Level)
open Mat
variable {R:Rig} {F:Level}
open Raw
abbrev Marked (vs:Set (FPlace F)) (X:HSystem (places F) R):Prop:=
 Markable vs X.toSystem X.h
namespace Marked
section
variable {vs:Set (FPlace F)} {X:HSystem (places F) R}
lemma embed {R':Rig} {Y:HSystem (places F) R'} {c:ℝ}
  (f:X.Embedding Y c) (h:Marked vs X):Marked vs Y:=by
 refine Markable.map f.toEmbedding ?_ h
 intro A x r hr
 calc
  Y.h (f.gen.map x)≤_:=f.h_le x
  _≤(c^2).toNNReal•(r:WithTop ℝ):=by gcongr
  _=_:=by rw [Cost.nn_smul_coe (sq_nonneg c)]
lemma dense (h:Marked vs X):Marked vs X.dense:=by
 refine Markable.reflect X.denseEmb.gen X.denseEmb.loc (fun _ => X.denseEmb.map_R _)
  (fun _ => le_rfl) ?_ h
 exact fun y hy => ⟨⟨y,X.mem_denseRegion y hy.ne⟩,rfl⟩
end
variable {I:Type} [Nonempty I] {G:I → Rig}
section
variable (s : ∀ i,Spine (G i))
abbrev weave:Spine (piRig G) where
 A r:=piObj _ 1 (fun i => (s i).bare r)
 B r:=piObj _ 2 (fun i => (s i).cnt_b r)
 C r:=piObj _ 3 (fun i => (s i).cnt_c r)
 bare _:=cnt_piObj ..
 double r:=piFrame (fun i => (s i).double r)
 triple r:=piFrame (fun i => (s i).triple r)
 unit:=piIso (fun i => (s i).unit)
end
variable {l:Ultrafilter I} {b:ℝ}
section
variable {X : ∀ i,Raw (G i)}
 {P:(piAmbient l X).Region} {A B C:piRig G} {s:SumFrame A B C}
lemma carry {f:A ⟶ B} {x:P.raw.pt A} {y:P.raw.pt B} {a d}
  (hx:Sits x a) (hy:Sits y d)
  (h : ∀ᶠ i in l.toFilter,Carry (a i) ((piEval G i).map f) (d i)):
  Carry x f y:=by
 intro T t
 exact ((hx.blk hy t).act _).eq (hx.blk hy t) (h.mono fun i hi => by
  rw [t.map_shearIso]; apply hi)
lemma aboveData {x:P.raw.pt C} {a} (hx:Sits x a)
  (h : ∀ᶠ i in l.toFilter,Over (s.image (piEval G i)) b (a i)):
  Over s b x where
 inter:=(hx.inf ((sits_zero.shift b).blk sits_zero s)).eq sits_zero (h.mono fun _ => Over.inter)
 union:=(hx.sup ((sits_zero.shift b).blk sits_zero s)).eq (sits_zero.shift b)
  (h.mono fun _ => Over.union)
 moment:=tendsto_nhds_unique_of_eventuallyEq ((sits_zero.dist_lim hx).pow 2)
  (tendsto_const_nhds.mul hx.vol_lim) (h.mono fun _ => Over.moment)
lemma sits_over {a : ∀ i,(X i).pt (C i)} (hb:0≤b)
  (h : ∀ᶠ i in l.toFilter,Over (s.image (piEval G i)) b (a i)):
  Sits (pack (piAmbient l X).tightRegion a) a:=by
 have bd:CAT.UL.Bd l 0 a:=⟨b,h.mono fun i hi => by
  simpa [dist_comm] using dist_le_shift hb hi.nonneg hi.le⟩
 have hx:=seat_piMk (X:=X) (A:=C) bd
 exact sits_pack bd <| (Near.refl 0).of_between ((Near.refl 0).shift_right b)
  (seat_zero.le hx (h.mono fun _ => Over.nonneg))
  (hx.le (seat_zero.shift b) (h.mono fun _ => Over.le))
end
variable {vs:I → Set (FPlace F)} {ws:Set (FPlace F)}
 {X : ∀ i,HSystem (places F) (G i)}
lemma ul (l:Ultrafilter I) (h : ∀ i,Marked (vs i) (X i))
  (hw : ∀ v∈ws, ∀ᶠ i in l.toFilter,v∈vs i):
  Marked ws (HSystem.ul l X):=by
 intro b hb
 let m:=fun i => (h i hb).some
 let s:=weave (fun i => (m i).toSpine)
 let a:=Speed.limit l (fun i => (m i).speed)
 let U:=HSystem.ul l X
 let g {r} (M:Family F r):U.gen.pt (s.B r):=pack _ fun i => (m i).graph M
 let p {r} (M N:Family F r):U.gen.pt (s.C r):=pack _ fun i => (m i).pair M N
 have og {r} {M:Family F r} (hM:Eligible a M):
   ∀ᶠ i in l.toFilter,Over ((s.double r).image (piEval G i)) b ((m i).graph M):=
  hM.eventually_of_limit.mono fun i => (m i).over_graph
 have op {r} {M N:Family F r} (hM:Eligible a M) (hN:Eligible a N):
   ∀ᶠ i in l.toFilter,Over ((s.triple r).image (piEval G i)) b ((m i).pair M N):=by
  filter_upwards [hM.eventually_of_limit,hN.eventually_of_limit] with i
  exact (m i).over_pair
 have sg {r} {M:Family F r} (hM:Eligible a M):
   Sits (g M) (fun i => (m i).graph M):=sits_over hb.le (og hM)
 have sp {r} {M N:Family F r} (hM:Eligible a M) (hN:Eligible a N):
   Sits (p M N) (fun i => (m i).pair M N):=sits_over hb.le (op hM hN)
 refine ⟨{
  toSpine:=s
  speed:=a
  graph:=g
  pair:=p
  over_graph hM:=aboveData (sg hM) (og hM)
  over_pair hM hN:=aboveData (sp hM hN) (op hM hN)
  carry := ?_
  scalar := ?_
  calibration := ?_
  price_graph := ?_
  price_pair := ?_
 }⟩
 · intro r M N L u v hM hN hL ent
   apply carry (sp hM hN) (sg hL)
   change ∀ᶠ i in l.toFilter,Entails (m i).speed M N u v L at ent
   filter_upwards [hM.eventually_of_limit,hN.eventually_of_limit,
    hL.eventually_of_limit,ent] with i hM hN hL he
   exact (m i).carry hM hN hL he
 · intro r d hd
   refine (sg (hd.times r)).eq ((sits_zero.ten (sg hd)).act _) ?_
   exact hd.eventually_of_limit.mono fun i => (m i).scalar r
 · intro v hv d t w hd D hp ht
   refine (((sg hd).scale t).R v).eq (sits_zero.blk (sits_zero.shift _) _) ?_
   filter_upwards [hd.eventually_of_limit,Deep.limit_iff.mp D,hw v hv] with i hd D v
   exact (m i).calibration v hd D hp ht
 · intro r M d w hM hw lead
   refine (sg hM).h_le ?_
   filter_upwards [hM.eventually_of_limit,Lead.limit_iff.mp lead] with i hM lead
   exact (m i).price_graph hM hw lead
 · intro r M N d w hM hN hw lead lead'
   refine (sp hM hN).h_le ?_
   filter_upwards [hM.eventually_of_limit,hN.eventually_of_limit,
    Lead.limit_iff.mp lead,Lead.limit_iff.mp lead'] with i hM hN lead lead'
   exact (m i).price_pair hM hN hw lead lead'
end Marked
def border (T:Set Law) (vs:Set (FPlace F)):Ornament (places F) where
 mark:=Marked vs
 embed:=Marked.embed
 persists:=Ornament.persists_iff.mpr {
  dense:=Marked.dense
  ul:=fun l h => Marked.ul l h (fun _ hv => .of_forall fun _ => hv)
 }
 theory:=T
lemma border_ul {I:Type} [Nonempty I] {G:I → Rig}
  {T:Set Law} {vs:I → Set (FPlace F)} {ws:Set (FPlace F)}
  {X : ∀ i,HSystem (places F) (G i)} (l:Ultrafilter I)
  (h : ∀ i,(border T (vs i)).On (X i))
  (hw : ∀ v∈ws, ∀ᶠ i in l.toFilter,v∈vs i):
  (border T ws).On (HSystem.ul l X):=
 ⟨Marked.ul l (fun i => (h i).1) hw,
  fun L hL => HSystem.obeys_ul (.of_forall fun i => (h i).2 L hL)⟩
end CurveBSD.BSD.H.Sync
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Mat Flat
open scoped Classical ENNReal
variable {P I J K:Type} [Fintype I] [Field K] {A B C D:Shape J}
namespace Stereo
variable {m:Hub J K} (g:Stereo m P)
variable (r:Pulse m) (S:Format P I)
variable {α β:Type} [Fintype α] [Fintype β]
def board (s:I → Matrix α β ℤ) (y:I×β×α):=s y.1 y.2.2 y.2.1
lemma live_cloth (s:I → Matrix α β ℤ):
    g.play r S (fun i => cloth (s i)) =
      weight m.u r.d 0 (fun j => (g.p j).on
        (S.prod ((Format.leg (g.inc r.remote) β).prod (Format.leg (g.inc 0) α)))
        (fun y => ↑(board s y))):=by
  rw [Pinboard.play_sample]
  congr 1
  funext j
  apply (g.p j).iso
  refine { toFun:=fun z => (z.1.2,z.2,z.1.1)
           invFun:=fun z => ((z.2.2,z.1),z.2.1)
           agrees_iff := ?_
           val_eq := ?_ }
  · exact ⟨fun h => ⟨⟨h.2.2,h.1⟩,h.2.1⟩,fun h => ⟨h.1.2,h.2,h.1.1⟩⟩
  · intro z
    rfl
open Filter Filter Topology Pulse
structure Control (w:ℝ):Prop where
 pos:0<w
 add {A B:Shape J} (x y:I → Mat A B K):
  g.play r S (x+y)^w⁻¹≤g.play r S x^w⁻¹+g.play r S y^w⁻¹
lemma control {w:ℝ} (hw:0<w)
  (T:Finset P) (hs:S.On T) (ha:g.inc 0∈T) (hb:g.inc r.remote∈T)
  (h:Tendsto (fun j => (g.p j).width T) m.u (𝓝 (r.d*w))):
  g.Control r S w where
 pos:=hw
 add {A B} x y:=by
  have k:g.market.Band ((Deck.leg (g.inc 0) A).prod (shelf S))
    (.leg (g.inc r.remote) B) (r.d*w):=
   ⟨fun _ => T,Eventually.of_forall fun _ =>
    ⟨(Deck.on_leg ha _ _).prod (show (shelf S).On _ T from hs),Deck.on_leg hb _ _⟩,h⟩
  have hd:=r.pos
  have he:=mul_pos hd hw
  rw [show w⁻¹=r.d/(r.d*w) by field_simp]
  simp only [play_eq,Market.taste,g.market.w_rpow _ _ hd he]
  exact k.add_le he (tray x) (tray y)
lemma play_mono {a:Mat C A K} {b:Mat B D K} (ha:m.OK a) (hb:m.OK b)
  (x:I → Mat A B K):g.play r S (fun i => (Mat.mm a ((Mat.mm (x i) b))))≤g.play r S x:=
 g.mono r S x ha.free hb.free
variable {g r S} {w:ℝ}
lemma Control.bidi (h:g.Control r S w)
  (x:I → Mat A B K) (z:I → Mat C D K):
  g.play r S (fun i => Mat.bidi (x i) (z i))^w⁻¹ ≤
   g.play r S x^w⁻¹+g.play r S z^w⁻¹:=by
 have he:(fun i => Mat.bidi (x i) (z i)) =
   (fun i => (Mat.mm (inl A C K) ((Mat.mm (x i) (fst B D K)))))+(fun i => (Mat.mm (inr A C K) ((Mat.mm (z i) (snd B D K))))):=by
  funext i; apply ext_rows <;> simp
 have hp:=(inv_pos.mpr h.pos).le
 rw [he]
 exact (h.add _ _).trans (add_le_add
  (ENNReal.rpow_le_rpow (g.play_mono r S (m.ok_inl ..) (m.ok_fst ..) _) hp)
  (ENNReal.rpow_le_rpow (g.play_mono r S (m.ok_inr ..) (m.ok_snd ..) _) hp))
end Stereo
namespace Pulse
open Pinboard
variable {m:Hub J K} (g:Stereo m P) (r:Pulse m) (S:Format P I)
lemma play_key (i:I):g.play r S (key i)=1:=by
 rw [play_sample]; convert weight_zero using 2
 funext j
 let t:=sample g r S (key i) j
 let e:(Box.unit P).Emb t.toBox:=
  ⟨fun _ => (((),i),()),⟨fun _ => trivial,fun _ => t.fmt.refl ..⟩⟩
 have he:t.val=e.extend (fun _ => 1):=by
  funext x
  obtain ⟨⟨⟨⟩,k⟩,⟨⟩⟩:=x
  change key i k j () ()=_
  by_cases h:i=k
  · subst k
    exact (by simp [key]:_=(1:K)).trans (e.extend_apply (fun _ => (1:K)) ()).symm
  · rw [e.extend_of_not_mem]
    · simp [key,h]
    · exact fun ⟨_,hk⟩ => h (congrArg (fun z => z.1.2) hk)
 change g.p j (t.toBox.tensor t.val)=0
 rw [he,TF.apply_extend]
 exact ((g.p j).scalar 1).trans (by simp)
private lemma here_sum (m:Hub J K) (A B:Shape J):
  ((m.here A).sum (m.here B)).Free (m.here (A+B)) 1:=by
 rw [← sum_proj]
 exact (((m.here A).free_inl _).mm (m.ok_fst ..).free).add
  (((m.here A).free_inr _).mm (m.ok_snd ..).free)
variable {r g S} {w:ℝ}
abbrev Tune.eval (t:r.Tune I) (x:I → Mat A B K):=
 t.price (m.here A) (m.here B) x
omit [Fintype I] in
private lemma moveHere {F:Col m A} {G:Col m B}
  (hf:F.Free (m.here A) 1) (hg:G.Free (m.here B) 1)
  {x:I → Mat A B K} (hx:r.Sound F G x):
  r.Sound (m.here A) (m.here B) x ∧
   ∀ t:r.Tune I,t.eval x=t.price F G x:=by
 have hy:=(hx.left hf.tr).right hg; simp only [tr_one,one_mm,mm_one] at hy
 exact ⟨hy,fun t =>
  (t.budget hx hf.tr hg (by simp)).antisymm (t.budget hy hf hg.tr (by simp))⟩
private def CanRead (m:Hub J K) (x:I → Mat A B K) (i:I):=
 ∃ u v t,(root m).Free (m.here A) u∧(m.here B).Free (root m) v ∧
  ∀ j,(Mat.mm u ((Mat.mm (x j) v)))=if j=i then m.cash t•1 else 0
variable {x:I → Mat A B K} {y:I → Mat C D K} {i:I}
omit [Fintype I] in
private lemma canRead_bidi (h:CanRead m x i∨CanRead m y i):
  CanRead m (fun j => bidi (x j) (y j)) i:=by
 rcases h with ⟨_,_,t,f,g,e⟩|⟨_,_,t,f,g,e⟩
 · exact ⟨_,_,t,f.mm (m.ok_fst ..).free,(m.ok_inl ..).free.mm g,by simpa⟩
 · exact ⟨_,_,t,f.mm (m.ok_snd ..).free,(m.ok_inr ..).free.mm g,by simpa⟩
variable {b:ℕ}
private lemma keyBlock (r:Pulse m) (g:Stereo m P) (S:Format P I) (i:I)
  (hb:0<b) (c:ℝ):
  ∃ D, ∃ y:I → Mat D D K,
   r.Sound (m.here D) (m.here D) y∧CanRead m y i ∧
   g.play r S y=ENNReal.ofReal (Real.exp (c/r.d)*b) ∧
   ∀ t:r.Tune I,t.eval y=Real.exp (c/r.d)*b*t.note i:=by
 let a:Mat (gray (Fin b):Shape J) (gray (Fin b)) K:=m.cash c•1
 have va:r.bid (m.here _) (m.here _) a=ENNReal.ofReal (Real.exp (c/r.d)*b):=by
  rw [r.bid_smul _ _ (m.pays_cash c),bid_identity,Fintype.card_fin,
   ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_natCast]
 have ha:r.FiniteBid (m.here _) (m.here _) a:=⟨by rw [va]; simp⟩
 have hx:r.Sound (m.here 1) (m.here 1) (key i):=r.sound (ok_key m i)
 have f:=m.free_prod_here (gray (Fin b)) 1
 obtain ⟨s,e⟩:=moveHere f f (ha.cross hx)
 refine ⟨_,_,s,?_,?_,fun t => ?_⟩
 · have h:=(m.ok_stem ((⟨0,hb⟩,()):Fin b×Unit)).free
   refine ⟨_,_,c,h.tr,h,fun j => ?_⟩
   by_cases k:j=i <;> simp [k,key,a,eq_comm (a:=i)]
 · unfold Stereo.play
   refine (le_antisymm (by simpa using g.mono r S _ f.tr f) (by simpa using g.mono r S _ f f.tr)).trans ?_
   have k:=play_key g r S i; unfold Stereo.play at k
   rw [g.cross r S ha (by rw [k]; simp),va,k,mul_one]
 · rw [e,t.cross ha hx,val,va,ENNReal.toReal_ofReal (by positivity)]
   rfl
private lemma guardKeys (h:g.Control r S w) (hx:r.Sound (m.here A) (m.here B) x)
  (hb:0<b) (c:ℝ) (s:Finset I):
  ∃ C D, ∃ y:I → Mat C D K,
   r.Sound (m.here C) (m.here D) y∧(∀ i∈s,CanRead m y i) ∧
   g.play r S x≤g.play r S y ∧
   g.play r S y^w⁻¹≤g.play r S x^w⁻¹ +
    s.card*ENNReal.ofReal (Real.exp (c/r.d)*b)^w⁻¹ ∧
   ∀ t:r.Tune I,t.eval y=t.eval x + ∑ i∈s,Real.exp (c/r.d)*b*t.note i:=by
 induction s using Finset.induction_on with
 | empty => exact ⟨_,_,_,hx,by simp⟩
 | @insert i s hi ih =>
   obtain ⟨C,D,y,hy,ry,ly,py,ey⟩:=ih
   obtain ⟨E,z,hz,rz,pz,ez⟩:=keyBlock r g S i hb c
   obtain ⟨hw,e⟩:=moveHere (here_sum m _ _) (here_sum m _ _) (hy.bidi hz)
   refine ⟨_,_,_,hw,fun j hj => canRead_bidi ?_,ly.trans ?_,(h.bidi ..).trans ?_,fun t => ?_⟩
   · rcases Finset.mem_insert.mp hj with rfl|k
     · exact Or.inr rz
     · exact Or.inl (ry _ k)
   · simpa using g.play_mono r S (m.ok_fst ..) (m.ok_inl ..) (fun j => bidi (y j) (z j))
   · rw [pz,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
     exact add_le_add py le_rfl
   · rw [e,t.bidi hy hz,← Tune.eval,← Tune.eval,ey,ez,Finset.sum_insert hi]
     abel
lemma play_pin (h:g.Control r S w) (hx:r.Sound (m.here A) (m.here B) x)
  (hy:r.Sound (m.here C) (m.here D) y) {a s:ℝ}
  (ha:0<a) (hs:0<s)
  (px:g.play r S x=ENNReal.ofReal s) (py:g.play r S y=ENNReal.ofReal a)
  (hb:0<b) (c:ℝ):
  ∃ v:ℝ,0<v ∧
   v≤(s^w⁻¹+Fintype.card I*(Real.exp (c/r.d)*b)^w⁻¹)^w ∧
   ∃ t:r.Tune I,a/v≤t.eval y ∧
    t.eval x + ∑ i,Real.exp (c/r.d)*b*t.note i≤1:=by
 obtain ⟨E,F,z,hz,rz,lz,pz,ez⟩:=guardKeys h hx hb c Finset.univ
 rw [px] at lz pz
 have hw:=h.pos
 have k:g.play r S z≤ENNReal.ofReal
   ((s^w⁻¹+Fintype.card I*(Real.exp (c/r.d)*b)^w⁻¹)^w):=by
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hw.le,ENNReal.ofReal_add
   (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
   ← ENNReal.ofReal_rpow_of_nonneg hs.le (by positivity),
   ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
   ENNReal.ofReal_natCast, ← ENNReal.rpow_inv_rpow (x:=g.play r S z) hw.ne']
  exact ENNReal.rpow_le_rpow pz hw.le
 have hfin:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top k
 have hv:=ENNReal.toReal_pos
  ((ENNReal.ofReal_pos.mpr hs).trans_le lz).ne' hfin
 obtain ⟨t,d,e⟩:=tuner g S hy hz (fun i => rz _ (Finset.mem_univ i))
  ha.le hv py (by rw [ENNReal.ofReal_toReal hfin])
 refine ⟨_,hv,?_,t,d,by rw [← ez]; exact e⟩
 exact ENNReal.toReal_le_of_le_ofReal (by positivity) k
end Pulse
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Row
open Mat Filter Filter Topology
open scoped Classical
section
variable {J K I α β:Type} [Field K] {m:Hub J K}
 {A B C D A' B':Shape J}
namespace Pulse
variable {r:Pulse m}
open scoped ENNReal
def box (f:I → ℤ) (i:I):Matrix Unit Unit ℤ:=Matrix.of fun _ _ => f i
lemma box_apply (f:I → ℤ) (i:I):
  cloth (K:=K) (J:=J) (box f i)=(↑(f i):J → K)•1:=by
 apply Mat.ext; rintro _ ⟨⟩ ⟨⟩; simp [cloth,box]
def solo (r:Pulse m) (f:I → ℤ):r.Mono I where
 ink i := ↑(f i)
 ok i:=by rw [← box_apply]; exact ok_cloth ..
end Pulse
end
namespace Venue
open H2 CategoryTheory
variable {O J K R:Type} [Nonempty O] [Field K] {G:Menu O} [CommRing R] [CharZero R]
 {X A B C:G.rig R}
variable {v:Venue J K G R} {a b:ℕ}
open Pulse
abbrev mode (v:Venue J K G R) {d:ℝ} (hd:0<d):Pulse v.hub:=⟨v.axis,d,hd⟩
variable {L:Law}
 {p:Copies X L.a A} {q:Copies X L.b B} {x u y}
 {h:ℝ} (win:v.Test L h p q x u y)
include win
lemma Test.perform
  (T:Fin L.m → ℤ) (s:Fin L.m → Matrix (Fin L.b) (Fin L.a) ℤ)
  (eq : ∀ i k j,s i k j=L.M i k j+T i*L.W k j)
  {d:ℝ} {hd:0<d} (t:(v.mode hd).Tune (Fin L.m)):
  earnings v.axis (v.lot B) d u (v.pen p q L.W) (raise h y) *
    t.price (root v.hub) (root v.hub) ((v.mode hd).solo T).scalar ≤
   wt X*(t.price (v.hub.here _) (v.hub.here _) (fun i => cloth (s i)) +
    ∑ i,Real.exp (-h/d)*L.b*t.note i):=by
 have k i:
   catchMat (slot _) (slot _) (v.relay p q) (cloth (s i)) =
    v.pen p q (L.M i)+((v.mode hd).solo T).ink i•v.pen p q L.W:=by
  rw [relay_pen]
  exact v.pen_ratio _ _ _ _ _ _ (eq i)
 apply (contraction t _ win.hu (win.hy.raise h) (v.limited_pen ..)
  (fun _ => v.limited_pen ..) (v.limited_relay ..) (fun _ => ok_cloth ..) k).trans
 rw [mul_add]
 refine add_le_add (mul_le_mul_of_nonneg_right (win.relay hd) (t.nonneg ..)) ?_
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun i _ => ?_
 rw [← mul_assoc]
 exact mul_le_mul_of_nonneg_right (win.cheap i hd) (t.nonneg ..)
omit win
lemma concert
  (T:Fin L.m → ℤ) (s:Fin L.m → Matrix (Fin L.b) (Fin L.a) ℤ)
  (eq : ∀ i k j,s i k j=L.M i k j+T i*L.W k j)
  {w a b M:ℝ} (ha:0<a) (hb:0<b)
  (music : ∀ d (hd:0<d), ∃ (P:Type) (g:Stereo v.hub P) (S:Format P (Fin L.m)),
   g.Control (v.mode hd) S w ∧
   g.play (v.mode hd) S (fun i => cloth (box T i))=ENNReal.ofReal a ∧
   g.play (v.mode hd) S (fun i => cloth (s i))=ENNReal.ofReal b)
  (hm:1≤M) (hk:L.k=1-M⁻¹)
  (hc:L.c=((b^w⁻¹+L.m*(Real.exp (-M)*L.b)^w⁻¹)^w/a +
   Real.exp (-M)*L.b)*(1-L.k)):
  v.raw.Obeys L:=by
 have hm':0<M:=by linarith
 refine obeys_test L (by rw [hk]; exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hm))
  (fun {h X A B p q x u y} win => ?_)
 let d:=h/M
 have hd:0<d:=div_pos win.pos hm'
 have e : -h/d = -M:=by
  apply (div_eq_iff hd.ne').mpr; unfold d; field_simp
 obtain ⟨P,g,S,wg,pe,be⟩:=music d hd
 simp_rw [box_apply] at pe
 obtain ⟨c,hc',k,t,l,r⟩:=play_pin wg ((v.mode hd).sound (fun i => ok_cloth _ (s i)))
  (((v.mode hd).solo T).sound) ha hb be pe q.pos (-h)
 change c≤(b^w⁻¹+_*(Real.exp (-h/d)*L.b)^w⁻¹)^w at k
 rw [e,Fintype.card_fin] at k
 have wx:=wt_pos X
 have bound:earnings v.axis (v.lot B) d u (v.pen p q L.W) (raise h y)≤wt X*(c/a):=by
  apply le_of_mul_le_mul_right _ ((div_pos ha hc').trans_le l)
  rw [mul_assoc (wt X)]
  refine (win.perform T s eq t).trans (mul_le_mul_of_nonneg_left (r.trans ?_) wx.le)
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left l (by positivity))
 rw [show -L.k*h=d-h by rw [hk]; unfold d; ring]
 apply (ramp win.hy win.hu (v.limited_pen ..) hd (div_le_self win.pos.le hm)).trans
 rw [hc,hk,e,q.wt_eq]
 refine (mul_le_mul_of_nonneg_left (add_le_add
  (bound.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right k ha.le) wx.le))
  le_rfl) hd.le).trans_eq ?_
 unfold d; ring
lemma division (i:Fin L.m) (n:ℕ) (a:J → K) (ha:v.hub.Small a)
  (han:a*n=1) (eq : ∀ k j,L.M i k j=n*L.W k j) (hk:L.k=0) (hc:L.c=0):
  v.raw.Obeys L:=by
 refine obeys_test L hk.ge (fun {h X A B p q x u y} win => ?_)
 rw [hc,hk,neg_zero,zero_mul,zero_mul,curve,win.hu.raise_zero,gain.vanishes]
 · have h:=(Band.push_mono (a•1) (win.sub i)).trans (win.hy.small ha)
   rwa [Band.push_push,smul_mm,one_mm,v.pen_multiple p q _ _ _ eq,← mul_smul,han,one_smul] at h
end Venue
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory CategoryTheory MonoidalCategory
open Filter Filter Topology Set
variable {P:Places} {G:Rig} {σ:Scale} {A C:Label σ}
 {B:Anchored P G σ} (Q:Bouquet B) {j:Option P}
namespace Bouquet
open Nest Bath
section
variable (S:Finset P)
def aim (z : ∀ j,(Q.nest j).pt A):(Q.nest none).pt A:=
 ⟨B.optimum S (fun j => Q.reveal (z j)),Q.opt S (fun j => Q.reveal_mem (z j))⟩
lemma aim_act (e:A ≅ C) (z : ∀ j,(Q.nest j).pt A):
  Q.aim S (fun j => (Device.act _ e (z j)))=(Device.act _ e (Q.aim S z)):=by
 apply Subtype.ext
 exact B.prox_expense_act S (B.F.mapIso e) (fun v => Q.reveal (z (some v)))
  (Q.reveal (z none))
lemma reveal_aim (z : ∀ j,(Q.nest j).pt A):
  Q.reveal (Q.aim S z)=B.optimum S (fun j => Q.reveal (z j)):=rfl
lemma aim_tensor (z : ∀ j,(Q.nest j).pt A) (w : ∀ j,(Q.nest j).pt C):
  Q.aim S (fun j => (Device.ten _ (z j) (w j)))=(Device.ten _ (Q.aim S z) (Q.aim S w)):=by
 rw [← reveal_inj,reveal_tensor,reveal_aim,reveal_aim,reveal_aim]
 simp only [reveal_tensor]
 exact Q.opt_split S (fun j => Q.reveal_mem (z j)) (fun j => Q.reveal_mem (w j))
lemma aim_emit {z : ∀ j,(Q.nest j).pt A} {w : ∀ j,(Q.nest j).pt C} {f}
  (h : ∀ j,Emit (z j) f (w j)):Emit (Q.aim S z) f (Q.aim S w):=by
 rw [Emit, ← aim_tensor, ← aim_act]
 exact congrArg (Q.aim S) (funext h)
private lemma prox_same (T:HSystem P G) (I:G) {y:T.gen.pt I} (hy:T.h y=0):
  prox (expense P.weight (T.solar I) T.h S (fun v => T.solar I v y) y) =
   CAT.scale ((∑ v∈S,P.weight v)+1) y:=by
 let s := ∑ v∈S,P.weight v
 have hs : 0 ≤ s := Finset.sum_nonneg fun v _ => (P.pos v).le
 have hr : 0 ≤ s + 1 := by positivity
 apply Eq.symm
 apply ((T.isAR I).isExpense_expense S _ _).cone.eq_prox_of_le
 intro x
 have h:=((T.isAR I).isExpense_aug S (fun v => T.solar I v y)).cone.support x
 rw [(T.isAR I).prox_geom S hy,pair_scale_right hs] at h
 rw [objective,((T.isAR I).isExpense_expense ..).map_scale hr,objective,
  expense,expense]
 refine le_trans ?_ (add_le_add (add_le_add h le_rfl) le_rfl)
 rw [aug,hy,zero_add]
 simp only [Jsum,Solar.J_self, ← Finset.sum_mul,pair_self, ← WithTop.coe_add,
  Cost.nn_smul_coe hr,WithTop.coe_le_coe]
 have d:=sq_nonneg (dist x (CAT.scale (s+1) y))
 rw [dist_sq_pair,pair_scale_right hr,dist_zero_scale hr] at d
 rw [dist_zero_scale hr]
 dsimp [s] at *
 linarith only [d]
lemma aim_c (A) (t):
  Q.aim S (fun j => (Q.nest j).c t A) =
   (Q.nest none).c (((∑ v∈S,P.weight v)+1)*t) A:=by
 rw [← reveal_inj,reveal_aim]
 simp only [reveal_c]
 have e:=prox_same S B.toHSystem _ (B.h_c (t:=t) trivial A)
 have hs:0≤(∑ v∈S,P.weight v)+1:= add_nonneg (Finset.sum_nonneg fun v _ => (P.pos v).le) zero_le_one

 simp only [HeightSystem.solar_apply,Burner.R_c,B.scale_c hs] at e
 exact e
lemma aim_bounds {z : ∀ j,(Q.nest j).pt A} {a b}
  (h : ∀ j,(Q.nest j).Bounds a b (z j)):
  (Q.nest none).Bounds (((∑ v∈S,P.weight v)+1)*a) (((∑ v∈S,P.weight v)+1)*b)
   (Q.aim S z):=by
 constructor
 · rw [Therm.Low, ← aim_c]
   exact Q.aim_emit S (fun j => (h j).low)
 · rw [Therm.High, ← aim_c]
   exact Q.aim_emit S (fun j => (h j).high)
lemma exists_optimum (z : ∀ j,(Q.nest j).Bath A) {a b}
  (h : ∀ j,(Q.nest j).Bounds a b (z j).val):
  ∃ x:Q.Core A,Q.view x=B.optimum S (fun j => Q.view (z j)):=
 have hx:(Q.nest none).Emitter (Q.aim S (fun j => (z j).val)):=
  ⟨(Q.aim_bounds S h).capped,Q.aim_emit S (fun j => (z j).self)⟩
 ⟨ofEmitter hx,Q.reveal_aim S _⟩
lemma objective_view (x:Q.Core A) (z : ∀ v,Q.Local v A) (y:Q.Core A):
  objective
   (expense P.weight (B.solar _) B.h S (fun v => Q.view (z v)) (Q.view x)) (Q.view y) =
  objective (expense P.weight (Q.sun A) Q.height S z x) y:=by
 rw [objective,expense,aug_view,pair_view]; rfl
lemma view_prox (z : ∀ j,(Q.nest j).Bath A) {a b}
  (h : ∀ j,(Q.nest j).Bounds a b (z j).val):
  Q.view (prox (expense P.weight (Q.sun A) Q.height S (fun v => z (some v)) (z none))) =
   B.optimum S (fun j => Q.view (z j)):=by
 obtain ⟨x,hx⟩:=Q.exists_optimum S z h
 rw [← hx]
 symm
 apply congrArg Q.view
 apply ((Q.ar A).isExpense_expense ..).cone.eq_prox_of_le
 intro y
 rw [← objective_view, ← objective_view,hx]
 exact ((B.isAR _).isExpense_expense ..).cone.prox_le _
lemma view_sector {x y:Q.Core A} (hx:Bound 0 x) (hy:Bound 0 y):
  Q.view (prox (expense P.weight (Q.sun A) Q.height S (fun v => Q.sun A v y) x)) =
   prox (expense P.weight (B.solar _) B.h S (fun v => B.R v (Q.view y)) (Q.view x)):=by
 let z : ∀ j,(Q.nest j).Bath A:=Option.rec x (fun v => Q.sun A v y)
 obtain ⟨a,b,ha,hb⟩:=(Q.nest none).joint_bounds ((emitter_iff x).mpr hx).capped
  ((emitter_iff y).mpr hy).capped
 exact Q.view_prox S z (Option.rec ha (fun v => Q.reduce_bounds v hb))
def land (v:P) (t:ℝ) (x:Q.Core A):Q.Local v A:=
 Q.sun A v (CAT.scale t x)
variable (v:P) {t:ℝ}
lemma land_vol (ht:0≤t) (x:Q.Core A):
  vol (Q.land v t x)=t*vol x:=by
 rw [land,Solar.vol_map,vol_scale ht]
lemma land_emit {x:Q.Core A} {y:Q.Core C} {f} (h:Emit x.val f y.val) (t):
  Emit (Q.land v t x).val f (Q.land v t y).val:=by
 apply Q.reduce_emit
 rw [val_scale,val_scale]
 exact Nest.emit_scale _ h t
lemma land_bounds (ht:0≤t) {x:Q.Core A} (hx:IsInd x):
  (Q.nest (some v)).Bounds 0 t (Q.land v t x).val:=by
 apply Q.reduce_bounds
 rw [val_scale]
 simpa using Nest.bounds_scale _ ((box x 1).mpr ⟨hx.nonneg,hx.le⟩) ht
@[simp] theorem land_zero (A t):Q.land v t (0:Q.Core A)=0:=by simp [land]
lemma land_pairUp (t) (x:Q.Core A) (y:Q.Core C):
  Q.land v t (pairUp x y)=pairUp (Q.land v t x) (Q.land v t y):=by
 rw [land,land,land, ← sun_pairUp]
 apply congrArg
 rw [← val_inj,val_scale,val_pairUp,val_pairUp,val_scale,val_scale,Nest.tensor_scale]
lemma land_swirl (t) {X Y:Lab σ} {u:X ⟶ Y} {f} (hf:Lab.Rep u f)
  (x:Q.Core X.label) (y:Q.Core Y.label):
  Q.land v t (swirl hf x y)=swirl hf (Q.land v t x) (Q.land v t y):=by
 rw [swirl,swirl, ← land_pairUp,land,land, ← sun_turn Q v (.shearLeft hf.almostAdd)]
 apply congrArg
 rw [← val_inj,val_scale,val_turn,val_turn,val_scale,Nest.act_scale]
def slack (t:ℝ) (x:Q.Core (A ⊗ C)):ℝ:=
 t*vol (sndGrade x)-vol (sndGrade (Q.land v t x))
lemma slack_nonneg (ht:0≤t) (x:Q.Core (A ⊗ C)):
  0≤Q.slack v t x:=by
 rw [slack,sub_nonneg, ← Q.land_vol v ht]
 apply vol_mono
 exact ((Q.land v t x).emit_inr _ C.identity).mp (Q.land_emit v (inr x) t)
lemma J_meter (ht:0≤t) {x:Q.Core (A ⊗ C)} (hx:IsInd x):
  (Q.sun _ v).J x (pairUp (shift t 0) 0) =
   t*vol (fstGrade x)+Q.slack v t x:=by
 have b (D) : 0 ≤ shift t (0 : Q.Local v D) := by simpa using shift_mono ht le_rfl
 have hb:=(box_pairUp ..).mpr ⟨⟨b A,le_rfl⟩,⟨le_rfl,b C⟩⟩
 have e:=inf_axis (Q.land_bounds v ht hx)
 rw [shift_zero] at e
 rw [Solar.J_ind _ hx ht hb.1 hb.2]
 change vol (Q.land v t x⊓_)=_
 rw [e,vol_pairUp,vol_zero,slack]
 have l:=Q.land_vol v ht x
 rw [vol_grade (Q.land v t x),vol_grade x] at l
 linarith only [l]
lemma excess (d:P → ℝ) (hd : ∀ v,0≤d v)
  {x:Q.Core (A ⊗ C)} (hx:IsInd x):
  Q.height (fstGrade x)+Q.height (sndGrade x) +
   ↑(∑ v∈S,P.weight v*Q.slack v (d v) x)≤Q.height x:=by
 have h:=Q.fuel_grade S (fun v => shift (d v) 0) (fun v => 0) x
 simp only [fuel,aug,Jsum,Solar.J_shift_right,Solar.J_zero,
  Q.J_meter _ (hd _) hx,zero_add,mul_zero,mul_add,Finset.sum_add_distrib,
  Finset.sum_const_zero,neg_zero,WithTop.coe_zero,add_zero] at h
 exact cancel h
where
 cancel {i k h:WithTop ℝ} {a b:ℝ} (e:i + ↑(-a)+k≤h + ↑(-(a+b))):
   i+k + ↑b≤h:=by
  rw [add_right_comm] at e
  apply (WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := -(a+b)))).mp
  rw [add_assoc, ← WithTop.coe_add,show b+ -(a+b) = -a by ring]
  exact e
open scoped ENNReal
def price (x:Q.Core A):ℝ≥0∞ := Cost.enn (Q.height x)
lemma lsc_price (A):LowerSemicontinuous (Q.price (A:=A)):=
 Cost.lsc_enn (Q.lsc_height A)
@[simp] theorem price_zero:Q.price (0:Q.Core A)=0:=by simp [price]
@[simp] theorem price_shift (x:Q.Core A) (t):
  Q.price (shift t x)=Q.price x:=by simp [price]
lemma ofENN_price (x:Q.Core A):Cost.ofENN (Q.price x)=Q.height x:=
 Cost.ofENN_enn ((Q.ar A).nonneg x)
lemma price_grade (d:P → ℝ) (hd : ∀ v,0≤d v)
  {x:Q.Core (A ⊗ C)} (hx:IsInd x):
  Q.price (sndGrade x)+Q.price (fstGrade x) +
   ∑ v∈S,ENNReal.ofReal (P.weight v*Q.slack v (d v) x)≤Q.price x:=by
 have hn v:0≤P.weight v*Q.slack v (d v) x:=
  mul_nonneg (P.pos v).le (Q.slack_nonneg v (hd v) x)
 rw [add_comm (Q.price _) (Q.price _), ← Cost.ofENN_le_ofENN]
 simp only [Cost.ofENN_add,Cost.ofENN_sum,ofENN_price,Cost.ofENN_ofReal (hn _)]
 simpa only [WithTop.coe_sum] using Q.excess S d hd hx
lemma price_swirl {X Y:Lab σ} {u:X ⟶ Y} {f} (hf:Lab.Rep u f)
  (x:Q.Core X.label) (y:Q.Core Y.label):
  Q.price (swirl hf x y)=Q.price x+Q.price y:=by
 rw [← Cost.ofENN_inj,Cost.ofENN_add,ofENN_price,ofENN_price,ofENN_price,
  swirl,height_turn,height_pairUp,add_comm]
end
open H.Restrict SharedCat
variable {X Y:Lab σ}
abbrev lamp:=(Q.nest none).spark
abbrev lantern (v:P) (t:ℝ):=(Q.nest (some v)).all t
@[simp] theorem lamp_t:Q.lamp.t=1:=rfl
lemma mark_ind (x:Q.lamp.cab.Cut X):IsInd (Q.lamp.mark x):=Q.lamp.mem x
lemma mark_swirl {u:X ⟶ Y} {f} (hf:Lab.Rep u f)
  (x:Q.lamp.cab.Cut X) (y:Q.lamp.cab.Cut Y):
  IsInd (swirl hf (Q.lamp.mark x) (Q.lamp.mark y)):=
 Q.lamp.turn_mem (.shearLeft hf.almostAdd)
  ((Q.lamp.pair_mem ..).mpr ⟨Q.lamp.mem y,Q.lamp.mem x⟩)
section
variable (v:P) {t:ℝ} (ht:0≤t)
lemma lantern_amt (ht:0≤t):(Q.lantern v t).t=t:=max_eq_left ht
lemma lantern_set (ht:0≤t) (A):
  (Q.lantern v t).set A=Icc 0 (shift t 0):=by
 change Icc 0 (shift (Q.lantern v t).t 0)=_
 rw [lantern_amt _ _ ht]
def red (t:ℝ) (x:Q.lamp.cab.Cut X):(Q.lantern v t).cab.Cut X:=
 (Q.lantern v t).write ((box ..).mp
  (Q.land_bounds v (le_max_right t 0) (Q.mark_ind x)))
include ht
lemma red_eq (x:Q.lamp.cab.Cut X):
  (Q.lantern v t).mark (Q.red v t x)=Q.land v t (Q.lamp.mark x):=by
 erw [red,Window.mark_write]
 rw [max_eq_left ht]
lemma size_red (x:Q.lamp.cab.Cut X):
  size (Q.red v t x)=t*size x:=by
 rw [Window.size_eq,red_eq Q v ht,lantern_amt Q v ht,Q.land_vol v ht,
  Window.size_eq,lamp_t]
 ring
lemma red_pull (u:X ⟶ Y) (x:Q.lamp.cab.Cut X) (y:Q.lamp.cab.Cut Y)
  (h:x≤Q.lamp.cab.pull u y):
  Q.red v t x≤(Q.lantern v t).cab.pull u (Q.red v t y):=by
 obtain ⟨f,hf⟩:=Lab.exists_rep u
 rw [Q.lamp.le_pull hf] at h
 rw [(Q.lantern v t).le_pull hf,red_eq Q v ht,red_eq Q v ht]
 exact Q.land_emit v h t
lemma slack_swirl {u:X ⟶ Y} {f} (hf:Lab.Rep u f)
  (x:Q.lamp.cab.Cut X) (y:Q.lamp.cab.Cut Y):
  size (Q.red v t x⊓(Q.lantern v t).cab.pull u (Q.red v t y)) -
   t*size (x⊓Q.lamp.cab.pull u y) =
   Q.slack v t (swirl hf (Q.lamp.mark x) (Q.lamp.mark y)):=by
 rw [Window.size_eq,Window.size_eq,(Window.sort _ hf _ _).1,(Window.sort _ hf x y).1,
  red_eq Q v ht,red_eq Q v ht, ← land_swirl,lantern_amt Q v ht,lamp_t,slack]
 ring
end
def atlas:Atlas.{0} (Lab σ) P.weight where
 gen:=Q.lamp.cab
 loc v t:=(Q.lantern v t).cab
 ht x:=Q.price (Q.lamp.mark x)
 red v t:=Q.red v t
 ht_lsc _:=(Q.lsc_price _).comp (Q.lamp.continuous_mark _)
 ht_top _:=by simp
 ht_bot _:=by simp
 red_top v _ ht _:=by rw [← Window.mark_inj,red_eq Q v ht]; simp
 size_red v _ ht:=Q.size_red v ht
 red_pull v _ ht _ _ u x y:=Q.red_pull v ht u x y
 wt_nonneg v:=(P.pos v).le
 excess u x y S d hd:=by
  obtain ⟨f,hf⟩:=Lab.exists_rep u
  rw [(Q.lamp.sort hf x y).1,(Q.lamp.sort hf x y).2, ← Q.price_swirl hf (Q.lamp.mark x)]
  simp only [slack_swirl Q _ (hd _) hf x y]
  exact Q.price_grade S d hd (Q.mark_swirl hf x y)
def body (X:Lab σ):Body (Q.atlas.Emit X) P.weight where
 C:=Q.Core X.label
 L v:=Q.Local v X.label
 R:=Q.sun X.label
 h:=Q.height
 ar:=Q.ar X.label
 χ x:=Q.lamp.mark x.ofDual
 χ_ind _:=Q.mark_ind _
 χ_le:=Q.lamp.mark_le
 χ_onto {_} hx:=⟨OrderDual.toDual (Q.lamp.write hx),Q.lamp.mark_write _⟩
 χ_vol x:=Q.lamp.vol_mark_dual x
def link:Q.atlas.Link Q.body where
 ht _:=rfl
 loc v _ _ _ x:=(Q.lantern v _).mark x.ofDual
 loc_mem v _ ht _ x:=by
  have h:=(Q.lantern v _).mem x.ofDual
  rwa [Q.lantern_set v ht] at h
 loc_le v _ _:=(Q.lantern v _).mark_le
 onto v t ht X x hx:=by
  have h:x∈(Q.lantern v t).set X.label:=by rwa [Q.lantern_set v ht]
  exact ⟨OrderDual.toDual ((Q.lantern v t).write h),(Q.lantern v t).mark_write _⟩
 vol_loc v _ _ _ x:=(Q.lantern v _).vol_mark_dual x
 loc_reduce v _ ht _ x:=Q.red_eq v ht x.ofDual
 scalar v t _ _ _ u _ hd _:=(Q.lantern v t).scalar u hd.1 _
lemma test (w:(Q.nest j).Window) {u:X ⟶ Y} {f} (hf:Lab.Rep u f)
  {x} (hx:x∈Q.set j X.label) (hl:B.send x 0) (y:w.cab.Cut Y):
  B.send x (Q.view (w.mark (w.cab.pull u y))) ↔ B.emits x f (Q.view (w.mark y)):=by
 obtain ⟨x,rfl⟩:=Q.exists_reveal hx
 rw [Assignment.send,view,view,reveal_emits,reveal_emits]
 rw [← Q.reveal_zero j X.label,Assignment.send,reveal_emits] at hl
 exact w.pull_test hf x hl y
def portal (j:Option P) (A):Portal Q j A ((Q.nest j).Bath A) where
 view:=Q.view
 view_mem x:=Q.reveal_mem x.val
 view_dist:=Q.view_dist
 view_zero:=Q.view_zero
 view_shift:=Q.view_shift
 view_send x y:=Q.reveal_emits x.val _ y.val
 onto hx h s t l u:=by
  obtain ⟨x,rfl⟩:=Q.exists_reveal hx
  rw [← Q.reveal_c] at l u
  rw [Assignment.send,reveal_emits] at h l u
  exact ⟨ofEmitter ⟨⟨⟨s,l⟩,⟨t,u⟩⟩,h⟩,rfl⟩
 norm_test hx y hy _ _ h:=by
  obtain ⟨x,rfl⟩:=Q.exists_reveal hx
  rw [Assignment.send,view,reveal_emits] at h
  exact norm_test hy h
def realm:Realm Q (𝟭 (Lab σ)) where
 atlas:=Q.atlas
 body:=Q.body
 link:=Q.link
 gen X:=Q.portal none X.label
 loc v X:=Q.portal (some v) X.label
 tight v X:=inferInstanceAs (Tight (Q.Local v X.label))
 loc_R v _:=Q.view_sun v
 height _ _:=rfl
 mini _ S _ _ hx hy:=Q.view_sector S hx hy
 pull hf _ hx hl y:=Q.test Q.lamp hf hx hl y.ofDual
 local_pull v t _ _ _ _ _ hf _ hx hl y:=Q.test (Q.lantern v t) hf hx hl y.ofDual
lemma exists_realm_aux {L:Type*} [Category* L] [Preadditive L]
  (F:L ⥤ Lab σ) [F.Additive]:Nonempty (Realm Q F):=
 ⟨Q.realm.precomp F⟩
end Bouquet
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
namespace BSD.H2.Atlas
open CategoryTheory CategoryTheory SharedCat H.Restrict P2 OrderDual
variable {L:Type*} [Category* L] [Preadditive L] {V:Type} {wt:V → ℝ}
variable {A:Atlas.{0} L wt} {B : ∀ X,Body (A.Emit X) wt}
variable {X Y:L} {v:V} {D:ℝ}
lemma Rate.bdd {f:Score (A.Emit X)} {C:ℝ} (hf:A.Rate f C):f.Bounded:=
 ⟨0,1,hf.nonneg,hf.le⟩
private lemma trace_eq {f:Score (A.Emit X)} {g:Score (A.Emit Y)}
  (hf : ∃ C,A.Rate f C) (hg : ∃ C,A.Rate g C)
  (e : ∀ s, 0 ≤ s → size (f.strict s) = size (g.strict s)) :
  f.trace=g.trace:=by
 obtain ⟨_,hf⟩:=hf
 obtain ⟨_,hg⟩:=hg
 rw [Score.trace_layer hf.bdd.l1,Score.trace_layer hg.bdd.l1]
 congr 1
 ext t
 rcases le_or_gt t 0 with ht | ht
 · rw [ite_eq_left ht,ite_eq_left ht,Score.level_top_of_le hf.nonneg ht,
    Score.level_top_of_le hg.nonneg ht,sub_self,sub_self]
 · rw [ite_eq_right ht.not_ge,ite_eq_right ht.not_ge,sub_zero,sub_zero]
   refine tendsto_nhds_unique_of_eventuallyEq
    ((continuous_size.tendsto _).comp (f.tendsto_strict_left t))
    ((continuous_size.tendsto _).comp (g.tendsto_strict_left t)) ?_
   exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht)).mono fun _ hs => e _ hs.le
private lemma size_reduce' (hd:0≤D) (x:A.Emit X):
  size (A.reduce v D x)=D*size x:=by
 rw [reduce,size_toDual, ← A.red_top v hd X,
  A.size_red v hd,A.size_red v hd, ← mul_sub, ← size_dual x]
lemma travel_mono (a:X ⟶ Y):Monotone (A.travel v D a):=
 fun _ _ h => Subobject.pull_mono _ h
lemma travel_le_iff (a:X ⟶ Y) (x:A.LocalEmit v D X) (y:A.LocalEmit v D Y):
  A.travel v D a y≤x ↔ y≤toDual ((A.loc v D).push a x.ofDual):=
 Subobject.push_le_iff_le_pull.symm
private lemma loss_mono (a:X ⟶ Y):
  Monotone fun y => size y-size (A.travel v D a y):=by
 intro y z h
 have:dist (A.travel v D a z) (A.travel v D a y)≤dist z y:=
  dist_pull_le _ z.ofDual y.ofDual
 rw [dist_eq_size_sub h,dist_eq_size_sub (travel_mono a h)] at this
 linarith only [this]
structure Caption (f:Score (A.Emit X)) (D:ℝ) (x:(B X).L v):Prop where
 solid:Solid D (fun s => (B X).red v D (f.strict s)) x
 value:vol x=D*f.trace
namespace Link
variable (l:A.Link B) {a:X ⟶ Y}
lemma carries {f:Score (A.Emit X)} {g:Score (A.Emit Y)}
  (h:A.Over a f g) (hd:0≤D)
  {x:A.LocalEmit v D X} {y:A.LocalEmit v D Y}
  (hx:Caption f D (l.loc v hd x)) (hy:Caption g D (l.loc v hd y)):
  A.travel v D a y≤x:=by
 rw [travel_le_iff, ← l.loc_le v hd,hy.solid.le_iff]
 intro s hs
 have hsd:D*s∈Set.Icc 0 D:=
  ⟨mul_nonneg hd hs.1,mul_le_of_le_one_right hd hs.2⟩
 obtain ⟨z,hz⟩:=l.onto v hd
  ⟨le_inf (hy.solid.nonneg s) (le_shift_self hsd.1 _),
   (hy.solid.under s hs).trans hy.solid.mem.2⟩
 rw [← hz,l.loc_le, ← travel_le_iff, ← l.loc_le v hd]
 refine le_trans (le_inf ?_ ?_) (hx.solid.under s hs)
 · rw [← l.loc_reduce v hd,l.loc_le]
   apply le_trans (b:=A.travel v D a (A.reduce v D (g.strict s)))
   · refine travel_mono _ ((l.loc_le v hd).mp ?_)
     rw [l.loc_reduce,hz]
     exact inf_le_left
   · exact A.red_pull v hd a (h.carries s hs.1)
 · exact l.scalar v hd a hsd (hz.le.trans inf_le_right)
lemma le_carrier {f:Score (A.Emit Y)} {c:A.Emit Y} (hc:f.strict 0≤c)
  (hd:0≤D) {y:A.LocalEmit v D Y}
  (hy:Caption f D (l.loc v hd y)):y≤A.reduce v D c:=by
 have h:=hy.solid.over 0 (Set.left_mem_Icc.mpr zero_le_one)
 rw [mul_zero,shift_zero,sup_eq_left.mpr (hy.solid.nonneg 0),
  ← l.loc_reduce v hd,l.loc_le] at h
 exact h.trans (A.red_mono v hd hc)
private lemma dist_common {M η:ℝ} {x y z:(B X).L v}
  (hm:0≤M) (hd:0≤D) (hn:0≤η)
  (hx : x ≤ shift D 0) (hy : y ≤ shift D 0)
  (hz:0≤z) (hzx:z≤x) (hzy:z≤y)
  (e:vol x=vol y) (loss:4*(vol x-vol z)≤M*D*η^2):
  dist x y ≤ √M*D*η:=by
 have hz':=monotone_shift D hz
 have h1:=dist_sq_le_vol hzx (hx.trans hz')
 have h2:=dist_sq_le_vol hzy (hy.trans hz')
 rw [← e] at h2
 apply le_trans (dist_triangle x z y)
 rw [dist_comm x]
 apply le_of_sq_le_sq _ (by positivity)
 rw [mul_pow,mul_pow,Real.sq_sqrt hm]
 linarith only [h1,h2,sq_nonneg (dist z x-dist z y),mul_le_mul_of_nonneg_left loss hd]
include l in
lemma dist_le {f g:Score (A.Emit X)} {f' g':Score (A.Emit Y)}
  {c:A.Emit Y} {η:ℝ}
  (h:A.Relay v D η a f g f' g' c)
  {x y:(B X).L v} {x' y':(B Y).L v}
  (hx:Caption f D x) (hy:Caption g D y)
  (hx':Caption f' D x') (hy':Caption g' D y')
  (hxy:x'≤y'):
  dist x y ≤ √(size (⊤:A.Emit X))*D*η:=by
 have hd:=h.dur.le
 obtain ⟨p,rfl⟩:=l.onto v hd hx.solid.mem
 obtain ⟨q,rfl⟩:=l.onto v hd hy.solid.mem
 obtain ⟨r,rfl⟩:=l.onto v hd hx'.solid.mem
 obtain ⟨s,rfl⟩:=l.onto v hd hy'.solid.mem
 refine dist_common h.pos.le hd h.nn hx.solid.mem.2 hy.solid.mem.2
  (l.loc_mem v hd (A.travel v D a r)).1 ?_ ?_ ?_ ?_
 · exact (l.loc_le v hd).mpr (l.carries h.left hd hx hx')
 · exact (l.loc_le v hd).mpr <|
    (travel_mono a ((l.loc_le v hd).mp hxy)).trans (l.carries h.right hd hy hy')
 · rw [hx.value,hy.value,trace_eq h.left.small h.left.large h.left.equal,
    trace_eq h.left.large h.right.large h.equal,
    trace_eq h.right.small h.right.large h.right.equal]
 · rw [hx.value,trace_eq h.left.small h.left.large h.left.equal, ← hx'.value,
    l.vol_loc,l.vol_loc]
   refine le_trans (mul_le_mul_of_nonneg_left
    (loss_mono a (l.le_carrier h.carrier hd hx')) (by norm_num)) ?_
   beta_reduce
   rw [size_reduce' hd]
   exact h.deficit
end Link
end BSD.H2.Atlas
namespace BSD.H.Restrict.Body
open H2 CAT SharedCat P2 Set
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {V:Type} {wt:V → ℝ} (A:Body X wt)
private lemma clipχ {t:ℝ} (ht:t∈Icc (0:ℝ) 1) (x:X):
  A.χ x⊓shift t 0=scale t (A.χ x):=by
 rcases ht with ⟨ht,ht1⟩
 apply A.score_injective
 rw [A.score_inf,A.score_const,A.score_scale,A.score_χ]
 apply Score.ext; intro a
 rw [Score.level_inf,Score.level_ind,Score.level_const,Score.scale_ind_level ht]
 split_ifs <;> simp <;> linarith
lemma solid_point {f:Score X} (hn:0≤f) (hu:f≤Score.const 1):
  Solid 1 (fun s => A.χ (f.strict s)) (A.point f):=by
 have e:=A.score_point (Score.Bounded.l2 ⟨0,1,hn,hu⟩)
 refine ⟨zero_le_one,fun _ _ h => A.χ_le.mpr (f.antitone_strict h),
  fun s => (A.χ_ind _).nonneg,⟨A.score_nonneg.mp (by rwa [e]),
  A.score_le_const.mp (by rwa [e])⟩,fun s hs => ?_,fun s hs => ?_⟩
 · rw [one_mul,clipχ A hs, ← A.score_le,A.score_scale,A.score_χ,e,
    Score.scale_ind_le_iff hs.1]
   exact ⟨hn,f.strict_le_level _⟩
 · rw [one_mul, ← A.score_le,A.score_sup,A.score_χ,A.score_const,e]
   intro a
   rw [Score.level_sup,Score.level_ind,Score.level_const]
   by_cases has : a ≤ s
   · simp [has]
   have ha:0<a:=hs.1.trans_lt (not_le.mp has)
   rw [ite_eq_right has,ite_eq_right ha.not_ge,sup_bot_eq]
   by_cases ha1:a≤1
   · rw [ite_eq_left ha1]
     exact f.level_le_strict (not_le.mp has)
   · rw [Score.level_bot_of_lt hu (not_le.mp ha1)]
     exact bot_le
lemma cheap_of_levels {f:Score X} (hn:0≤f) (hu:f≤Score.const 1)
  {C:ℝ} (hs : ∀ s∈Icc (0:ℝ) 1,A.cost (f.strict s) ≤ ↑(size (f.strict s)*C)):
  A.Cheap f C:=by
 rw [Cheap, ← A.vol_point (Score.Bounded.l2 ⟨0,1,hn,hu⟩)]
 exact (A.solid_point hn hu).cost_le (fun _ _ ht => clipχ A ht _) A.ar.isExpense
  (fun s h => by rw [A.χ_vol]; exact hs s h)
lemma pad_red (v:V) {d D:ℝ} (hd:0≤d) (h:d≤D) (x:X):
  A.red v D x⊔shift d 0=shift d (A.red v (D-d) x):=by
 rw [← A.spec_scale_ind, ← A.spec_scale_ind,
  ← A.spec_sup_const v ((Score.ind_L2 _).scale _),
  ← A.spec_shift v ((Score.ind_L2 _).scale _)]
 congr 1
 apply Score.ext; intro a
 rw [Score.level_sup,Score.scale_ind_level (hd.trans h),Score.level_const,
  Score.level_shift,Score.scale_ind_level (sub_nonneg.mpr h)]
 simp only [sub_nonpos,sub_le_sub_iff_right]
 rcases le_or_gt a d with ha|ha
 · simp [ha]
 · simp [ha.not_ge,(hd.trans_lt ha).not_ge]
lemma clip_le_pad (v:V) {D s t:ℝ}
  (hd : 0 ≤ D) (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ 1)
  {x y:X} (h:A.red v (D*(s-t)) x≤A.red v (D*(s-t)) y):
  A.red v D x⊓shift (D*s) 0≤A.red v D y⊔shift (D*t) 0:=by
 have h0:=mul_nonneg hd ht
 have h1:=mul_le_mul_of_nonneg_left hts hd
 have h2:=mul_le_of_le_one_right hd hs
 rw [A.red_crop v (h0.trans h1) h2]
 refine le_trans (le_sup_left (b:=shift (D*t) 0)) ?_
 rw [A.pad_red v h0 h1,A.pad_red v h0 (h1.trans h2),shift_le_shift_iff]
 rw [mul_sub] at h
 exact h.trans (A.red_duration v (sub_le_sub h2 le_rfl) _)
end BSD.H.Restrict.Body
namespace BSD.H2.Atlas
open CategoryTheory CategoryTheory SharedCat H.Restrict P2 CAT
variable {L:Type*} [Category* L] [Preadditive L] {V:Type} {wt:V → ℝ}
variable {A:Atlas.{0} L wt} (B : ∀ X,Body (A.Emit X) wt)
variable {X Y:L} {v:V} {D:ℝ}
lemma caption {f:Score (A.Emit X)} (h : ∃ C,A.Rate f C) (hd:0≤D):
  Caption f D ((B X).R v (scale D ((B X).point f))):=by
 obtain ⟨_,h⟩:=h
 exact ⟨((B X).solid_point h.nonneg h.le).spec _ hd,by
  rw [Solar.vol_map,vol_scale hd,(B X).vol_point h.bdd.l2]⟩
variable {B}
lemma Link.similar (l:A.Link B)
  {a:X ⟶ Y} {f g:Score (A.Emit X)} {f' g':Score (A.Emit Y)}
  {c:A.Emit Y} {η:ℝ}
  (h:A.Relay v D η a f g f' g' c):
  (B X).Similar f g v D η:=by
 have hd:=h.dur.le
 rw [Body.Similar,mul_comm (D*η), ← mul_assoc]
 refine l.dist_le h (caption B h.left.small hd) (caption B h.right.small hd)
  (caption B h.left.large hd) (caption B h.right.large hd)
  ((caption B h.left.large hd).solid.compare (caption B h.right.large hd).solid ?_)
 intro s t ht hts hs
 apply (B Y).clip_le_pad v hd ht hts.le hs
 have h0:=mul_nonneg hd (sub_nonneg.mpr hts.le)
 rw [← l.loc_reduce v h0, ← l.loc_reduce v h0,l.loc_le]
 exact h.compare s t ht hts hs
lemma Link.panel (l:A.Link B) (jump:V → ℝ):
  A.Panel jump ((B X).effects jump) where
 weight _:=rfl
 jump _:=rfl
 similar h:=l.similar h
 cheap hf:=by
  refine (B X).cheap_of_levels hf.nonneg hf.le (fun s hs => ?_)
  rw [← Cost.enn_le_ofReal (mul_nonneg (size_nonneg _) hf.nn), ← l.ht]
  exact hf.bound s hs.1
end BSD.H2.Atlas
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open CAT
open CategoryTheory MonoidalCategory
open P2.Count (Scale)
namespace Sat
variable {P:Places} {G H K:Rig} {σ:Scale}
variable {A B:Label σ} {j:Option P}
variable {X:Anchored P G σ} {Y:Anchored P H σ} {Z:Anchored P K σ}
private lemma factor_zoom:Zoom.factor factor=factor:=
 ite_eq_left factor_pos
section
variable (X:Anchored P G σ)
private def zoomShrink:Shrink X (X.zoom factor) where
 forward
  | none => X.gen.zoomEmb factor_zoom
  | some v => (X.loc v).zoomEmb factor_zoom
 backward
  | none => X.gen.valEmb factor_zoom
  | some v => (X.loc v).valEmb factor_zoom
 left j:=by cases j <;> intros <;> rfl
 map_R _:=by intros; rfl
 h_map x:=(X.zoomEmb factor_zoom).h_map _
lemma double (o:Ornament P) (h:o.On X.toHSystem):
  ∃ Y:Anchored P G σ,o.On Y.toHSystem∧Nonempty (Doubler X Y):=
 ⟨(zoomShrink X).target,
  ⟨o.embed (X.zoomEmb factor_zoom) h.1,
   fun _ l => (X.gen.valEmb factor_zoom).obeys (h.2 _ l)⟩,
  ⟨(zoomShrink X).doubler⟩⟩
end
structure Flight (P:Places) (G:Rig) (σ:Scale) where
 stop:ℕ → Anchored P G σ
 next (n):Doubler (stop n) (stop (n+1))
lemma flight (o:Ornament P) (h:o.On X.toHSystem):
  ∃ F:Flight P G σ,F.stop 0=X ∧ ∀ n,o.On (F.stop n).toHSystem:=by
 let M:={ X:Anchored P G σ // o.On X.toHSystem }
 have (x:M) : ∃ y:M,Nonempty (Doubler x.1 y.1):=by
  obtain ⟨y,hy,k⟩:=double x.1 o x.2
  exact ⟨⟨y,hy⟩,k⟩
 choose d k using this
 let xs (n:ℕ):=Nat.rec (motive:=fun _ => M) ⟨X,h⟩ (fun _ => d) n
 exact ⟨⟨fun n => (xs n).1,fun n => (k (xs n)).some⟩,rfl,fun n => (xs n).2⟩
namespace Flight
variable (F:Flight P G σ)
def step:(n:ℕ) → Step (F.stop 0) (F.stop n)
 | 0 => .id _
 | n+1 => (step n).trans (F.next n).toStep
lemma step_succ (x:(F.stop 0).st j A) (n):
  (F.step (n+1)).map j x=(F.next n).map j ((F.step n).map j x):=rfl
open Filter Filter Topology Raw MeasureTheory
structure Coasts (F:Flight P G σ) (k:ℕ) (y : ∀ n,(F.stop n).st none A):Prop where
 center:Centered (y k)
 next (n:ℕ):k≤n → y (n+1)=(F.next n).map none (y n)
variable {F} {k:ℕ} {x y : ∀ n,(F.stop n).st none A}
lemma Coasts.centered (hx:F.Coasts k x) {n} (hn:k≤n):Centered (x n):=by
 induction n,hn using Nat.le_induction with
 | base => exact hx.center
 | succ n hn ih => rw [hx.next n hn]; exact (F.next n).centered ih
lemma Coasts.distance (hx:F.Coasts k x) (hy:F.Coasts k y)
  {n} (hn:k≤n):dist (x n) (y n)=dist (x k) (y k):=by
 induction n,hn using Nat.le_induction with
 | base => rfl
 | succ n hn ih =>
   rw [hx.next n hn,hy.next n hn,(F.next n).dist_map (hx.centered hn) (hy.centered hn),ih]
lemma Coasts.norm (hx:F.Coasts k x) {n} (hn:k≤n):
  dist 0 (x n)=dist 0 (x k):=
 Coasts.distance (x:=fun _ => 0)
  ⟨by rw [centered_iff,vol_zero],fun i _ => ((F.next i).map_zero ..).symm⟩ hx hn
lemma Coasts.limits (hx:F.Coasts k x):
  ∃ r:ℝ,Tendsto (fun n => dist 0 (x n)) atTop (𝓝 r) ∧
   Tendsto (fun n => stateLaw (x n)) atTop (𝓝 (Fog.mist r)):=by
 refine ⟨dist 0 (x k),tendsto_const_nhds.congr'
  ((eventually_ge_atTop k).mono fun n hn => (hx.norm hn).symm), ?_⟩
 suffices Tendsto (fun n => stateLaw (x (k+n))) atTop (𝓝 (Fog.mist (dist 0 (x k)))) from
  (tendsto_add_atTop_iff_nat k).mp (this.congr fun n => by rw [Nat.add_comm k n])
 refine Fog.tendsto_doubling _ ?_ (disp_integrable_sq 0 (x k)) ?_ ?_
 · exact (disp_mean 0 (x k)).trans (by rw [(centered_iff _).mp hx.center,vol_zero,sub_self])
 · exact near_iff_disp_sq.mp (near 0 (x k))
 · intro n t
   change charFun (stateLaw (x ((k+n)+1))) t=_
   rw [hx.next _ (Nat.le_add_right k n)]
   exact (F.next _).char_rule (x _) t
lemma coasts_map (k:ℕ) {u:(F.stop 0).st none A} (hu:Centered u):
  F.Coasts k (fun n => (F.step n).map none u):=
 ⟨(F.step k).centered hu,fun _ _ => rfl⟩
variable (F)
def sail (k:ℕ) (u:(F.stop k).st none A) (n:ℕ):(F.stop n).st none A:=
 if h:k≤n then Nat.leRec (motive:=fun i _ => (F.stop i).st none A)
  u (fun {i} _ => (F.next i).map none) h else 0
@[simp] lemma sail_self (k:ℕ) (u:(F.stop k).st none A):F.sail k u k=u:=by
 rw [sail,dite_eq_left le_rfl,Nat.leRec_self]
lemma coasts_sail (k:ℕ) {u:(F.stop k).st none A} (hu:Centered u):
  F.Coasts k (F.sail k u):=
 ⟨by rwa [sail_self],fun n hn => by
  rw [sail,dite_eq_left (Nat.le_succ_of_le hn),sail,dite_eq_left hn,Nat.leRec_succ _ _ hn]⟩
abbrev Bits (k:ℕ):=Fin (2^k)
def joinBits (k:ℕ):Fin 2×Bits k ≃ Bits (k+1):=
 Fintype.equivOfCardEq (by simp [Bits,pow_succ,mul_comm])
open scoped BigOperators
lemma halves (f:Bits (k+1) → ℝ):
  𝔼 i,f i =
   ((𝔼 i,f (joinBits k (0,i)))+𝔼 i,f (joinBits k (1,i)))/2:=by
 rw [← Fintype.expect_equiv (joinBits k) (fun i => f (joinBits k i)) f (fun _ => rfl),
  ← Finset.univ_product_univ,Finset.expect_product]
 suffices ∀ g:Fin 2 → ℝ,𝔼 j,g j=(g 0+g 1)/2 from
  this (fun j => 𝔼 i,f (joinBits k (j,i)))
 intro g
 simp [Finset.expect_eq_sum_div_card,Fin.sum_univ_two]
def gather:(n:ℕ) → (Bits n → (F.stop 0).st none A) → (F.stop n).st none A
 | 0,u => u 0
 | n+1,u => (F.next n).combine
    (gather n (fun i => u (joinBits n (0,i))))
    (gather n (fun i => u (joinBits n (1,i))))
variable {u v:Bits k → (F.stop 0).st none A}
lemma center_gather (hu : ∀ i,Centered (u i)):
  Centered (F.gather k u):=by
 induction k with
 | zero => exact hu 0
 | succ k ih => exact (F.next k).center (ih (fun _ => hu _)) (ih (fun _ => hu _))
lemma gather_self (k:ℕ) (x:(F.stop 0).st none A):
  F.gather k (fun _ => x)=(F.step k).map none x:=by
 induction k with
 | zero => rfl
 | succ k ih => rw [gather,(F.next k).combine_self,ih,step_succ]
lemma dist_gather (hu : ∀ i,Centered (u i)) (hv : ∀ i,Centered (v i)):
  dist (F.gather k u) (F.gather k v)^2=𝔼 i,dist (u i) (v i)^2:=by
 induction k with
 | zero =>
   simp [gather,Bits,Finset.expect_eq_sum_div_card]
 | succ k ih =>
   rw [gather,gather,(F.next k).square
    (F.center_gather (fun _ => hu _)) (F.center_gather (fun _ => hv _)),halves]
   rw [ih (fun _ => hu _) (fun _ => hv _),ih (fun _ => hu _) (fun _ => hv _)]
lemma hasDyadic (f:Step (F.stop 0) Y)
  (L:(∀ n,(F.stop n).st none A) → Y.st none A)
  (lm : ∀ x,Centered x → L (fun n => (F.step n).map none x)=f.map none x)
  (ld : ∀ k x y,F.Coasts k x → F.Coasts k y →
   dist (L x) (L y)=dist (x k) (y k))
  (lf : ∀ k x,F.Coasts k x → Fog (L x)):
  HasDyadic { y:Y.st none A | ∃ x,Centered x∧f.map none x=y }:=by
 classical
 intro k
 let s:={ y:Y.st none A | ∃ x,Centered x∧f.map none x=y }
 have (y:Y.st none A) : ∃ x,y∈s → Centered x∧f.map none x=y:=by
  by_cases h:y∈s
  · obtain ⟨x,hx⟩:=h
    exact ⟨x,fun _ => hx⟩
  · exact ⟨0,fun hy => (h hy).elim⟩
 choose pre hp using this
 let state (u:Bits k → Y.st none A):=F.sail k (F.gather k (fun i => pre (u i)))
 have coast (u:Bits k → Y.st none A) (hu : ∀ i,u i∈s):F.Coasts k (state u):=
  F.coasts_sail k (F.center_gather fun i => (hp _ (hu i)).1)
 exact ⟨{
  map u:=L (state u)
  diagonal {x} hx:=by
   have hc:=(hp x hx).1
   have h:=ld k _ _ (coast (fun _ => x) (fun _ => hx)) (coasts_map k hc)
   rw [lm _ hc,(hp x hx).2] at h
   apply dist_eq_zero.mp
   rw [h]
   dsimp only [state]
   rw [sail_self,gather_self,dist_self]
  dist_sq {u v} hu hv:=by
   have xu:=fun i => (hp _ (hu i)).1
   have xv:=fun i => (hp _ (hv i)).1
   rw [ld k _ _ (coast u hu) (coast v hv)]
   dsimp only [state]
   rw [sail_self,sail_self,F.dist_gather xu xv]
   refine Finset.expect_congr rfl fun i _ => ?_
   rw [← f.dist_map (xu i) (xv i),(hp _ (hu i)).2,(hp _ (hv i)).2]
  gaussian hu:=lf k _ (coast _ hu) }⟩
end Flight
def Turns (f:Step X Y):Prop:=
 ∀ A,HasDyadic { y:Y.st none A | ∃ x,Centered x∧f.map none x=y }
lemma Turns.fog {f:Step X Y} (h:Turns f)
  {x:X.st none A} (hx:Centered x):Fog (f.map none x):=
 (h A).fog ⟨x,hx,rfl⟩
end Sat
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open CategoryTheory MonoidalCategory
open P2.Count (Scale)
namespace Sat
variable {P:Places} {G H K:Rig} {σ:Scale}
variable {A B:Label σ} {j:Option P}
variable {X:Anchored P G σ} {Y:Anchored P H σ} {Z:Anchored P K σ}
abbrev Site (P:Places) (σ:Scale):=Option P×Label σ
abbrev Point (X:Anchored P G σ) (s:Site P σ):=
 { x:X.st s.1 s.2 // Centered x }
structure Model (o:Ornament P) (X:Anchored P G σ) where
 rig:Rig
 world:Anchored P rig σ
 mark:o.On world.toHSystem
 first:Step X world
variable {o:Ornament P}
abbrev Model.more (M:Model o X) (f:Step M.world Y) (h:o.On Y.toHSystem):
  Model o X:=
 ⟨_,_,h,M.first.trans f⟩
inductive Build (X:Anchored P G σ)
 | copy (s:Site P σ) (x:Point X s)
 | move (j:Option P) {A B:Label σ} (e:A ≅ B)
 | tensor (j:Option P) (A B:Label σ)
 | specialize (v:P) (A:Label σ)
 | blend (s:Site P σ) (t:ℝ)
 | dilate (A:Label σ) (t:ℝ)
namespace Shape
variable {S:Type}
abbrev one (s:S):Shape S:=⟨Unit,fun _ => s⟩
abbrev two (s t:S):Shape S:=⟨Bool,Bool.rec s t⟩
end Shape
abbrev Packet (X:Anchored P G σ) (a:Shape (Site P σ)):=
 ∀ i,Point X (a.sort i)
def send (f:Step X Y) {s:Site P σ} (x:Point X s):Point Y s:=
 ⟨f.map _ x.1,f.centered x.2⟩
namespace Build
abbrev args:Build X → Shape (Site P σ)
 | .copy _ _ => ⟨Empty,Empty.elim⟩
 | @move _ _ _ _ j A _ _ => .one (j,A)
 | .tensor j A B => .two (j,A) (j,B)
 | .specialize _ A => .one (none,A)
 | .blend s _ => .two s s
 | .dilate A _ => .one (none,A)
abbrev dest:Build X → Site P σ
 | .copy s _ => s
 | @move _ _ _ _ j _ B _ => (j,B)
 | .tensor j A B => (j,A ⊗ B)
 | .specialize v A => (some v,A)
 | .blend s _ => s
 | .dilate A _ => (none,A)
def run (M:Model o X):
  (t:Build X) → Packet M.world t.args → Point M.world t.dest
 | .copy _ x,_ => send M.first x
 | .move _ e,a => ⟨_,(a ()).2.as_act e⟩
 | .tensor .., a => ⟨_,(a false).2.as_ten (a true).2⟩
 | .specialize v _,a => ⟨_,(M.world.centered_R v _).mpr (a ()).2⟩
 | .blend _ t,a => ⟨_,(a false).2.mix (a true).2 t⟩
 | .dilate _ t,a => ⟨_,(a ()).2.scale t⟩
lemma run_send (M:Model o X) (f:Step M.world Y) (h:o.On Y.toHSystem)
  (t:Build X) (a:Packet M.world t.args):
  t.run (M.more f h) (fun i => send f (a i))=send f (t.run M a):=by
 apply Subtype.ext
 symm
 cases t with
 | copy => rfl
 | move _ e => exact f.map_act e (a ()).2
 | tensor => exact f.map_ten (a false).2 (a true).2
 | specialize v => exact f.map_R v (a ()).2
 | blend _ r => exact f.map_mix r (a false).2 (a true).2
 | dilate _ r => exact f.map_scale r (a ()).2
end Build
inductive Request (X:Anchored P G σ)
 | build (t:Build X)
 | close (s:Site P σ) (r:ℕ → ℝ)
 | split (j:Option P) (A B:Label σ)
 | opt (A:Label σ) (t:Finset P)
namespace Request
abbrev args:Request X → Shape (Site P σ)
 | .build t => t.args
 | .close s _ => ⟨ℕ,fun _ => s⟩
 | .split j A B => .one (j,A ⊗ B)
 | .opt A _ => ⟨Option P,fun j => (j,A)⟩
abbrev outs:Request X → Shape (Site P σ)
 | .build t => .one t.dest
 | .close s _ => .one s
 | .split j A B => .two (j,A) (j,B)
 | .opt A _ => .one (none,A)
end Request
def ext (c:WithTop ℝ):EReal:=WithBot.some c
@[simp] lemma ext_le_ext (c d:WithTop ℝ):ext c≤ext d ↔ c≤d:=
 WithBot.coe_le_coe
lemma continuous_ext:Continuous ext:=WithBot.continuous_coe
def score (M:Model o X):
  (t:Request X) → Packet M.world t.args → Packet M.world t.outs → EReal
 | .build t,a,b => dist (b ()).1 (t.run M a).1
 | .close _ r,a,b => ⨆ n,((dist (b ()).1 (a n).1-r n:ℝ):EReal)
 | .split .., a,b => dist (a ()).1 (M.world.ten (b false).1 (b true).1)
 | .opt _ t,a,b => ext (phi M.world t (fun j => (a j).1) (b ()).1)
lemma score_send (M:Model o X) (f:Step M.world Y) (h:o.On Y.toHSystem)
  (t:Request X) (a:Packet M.world t.args) (b:Packet M.world t.outs):
  score (M.more f h) t (fun i => send f (a i)) (fun i => send f (b i)) ≤ score M t a b := by
 cases t <;> rw [score,score]
 case build t =>
  rw [Build.run_send]
  exact EReal.coe_le_coe (f.dist_map (b ()).2 (t.run M a).2).le
 case close =>
  exact iSup_mono fun i => EReal.coe_le_coe (sub_le_sub_right
   (f.dist_map (b ()).2 (a i).2).le _)
 case split =>
  have hd:=f.dist_map (a ()).2 ((b false).2.as_ten (b true).2)
  rw [f.map_ten (b false).2 (b true).2] at hd
  exact EReal.coe_le_coe hd.le
 case opt =>
  exact (ext_le_ext ..).mpr (f.phi_le _ (fun j => (a j).2) (b ()).2)
abbrev profile (X:Anchored P G σ):Profile:=
 ⟨_,Request X,Request.args,Request.outs⟩
abbrev tableau (o:Ornament P) (X:Anchored P G σ):
  Game (profile X) (Model o X) where
 X M:=Point M.world
 small x n:=dist 0 x.1≤n
 seed _ _ _:=⟨⟨0,centered_zero⟩,(dist_self _).trans_le (Nat.cast_nonneg _)⟩
 cost {M}:=score M
def advance (M:Model o X) (f:Step M.world Y) (h:o.On Y.toHSystem):
  (tableau o X).Map M (M.more f h) where
 send:=send f
 small {_ _ x} hx:=(f.norm_map x.2).trans_le hx
 cost_le:=score_send M f h
structure Harvest (M:Model o X) where
 pick (s:Site P σ):Set (Point M.world s)
 good:(tableau o X).Robust (m:=M) pick
namespace Harvest
variable {M:Model o X} (D:Harvest M)
def field (j:Option P) (A:Label σ):Set (M.world.st j A):=
 Subtype.val '' D.pick (j,A)
lemma centered {x:M.world.st j A} (hx:x∈D.field j A):Centered x:=by
 obtain ⟨x,-,rfl⟩:=hx
 exact x.2
lemma beats (t:Request X) (a:Packet M.world t.args)
  (ha : ∀ i,a i∈D.pick _)
  (N:Model o X) (g:(tableau o X).Map M N) (b:Packet N.world t.outs):
  ∃ w:Packet M.world t.outs,(∀ i,w i∈D.pick _) ∧
   score M t a w ≤ score N t (fun i => g.send (a i)) b := by
 have:Finite t.outs.I:=by cases t <;> infer_instance
 obtain ⟨r,hr⟩:=(Set.finite_range fun i => dist 0 (b i).1).bddAbove
 obtain ⟨n,hn⟩:=exists_nat_ge r
 obtain ⟨w,hw,k⟩:=D.good t a ha n
 exact ⟨w,fun i => (hw i).1,k N g b (fun i => (hr ⟨i,rfl⟩).trans hn)⟩
lemma competes (t:Request X) (a:Packet M.world t.args)
  (ha : ∀ i,a i∈D.pick _) (b:Packet M.world t.outs):
  ∃ w : Packet M.world t.outs, (∀ i, w i ∈ D.pick _) ∧ score M t a w ≤ score M t a b :=
 D.beats t a ha M (Game.Map.id _ _) b
lemma build (t:Build X) (a:Packet M.world t.args) (ha : ∀ i,a i∈D.pick _):
  (t.run M a).1∈D.field _ _:=by
 obtain ⟨w,hw,k⟩:=D.competes (.build t) a ha (fun _ => t.run M a)
 refine ⟨w (),hw (),?_⟩
 rw [score,score,dist_self,EReal.coe_le_coe_iff] at k
 exact dist_eq_zero.mp (le_antisymm k dist_nonneg)
lemma first {x:X.st j A} (hx:Centered x):M.first.map j x∈D.field j A:=
 D.build (.copy (j,A) ⟨x,hx⟩) (fun i => i.elim) (fun i => i.elim)
lemma anchor (j) (t:ℝ) (A:Label σ):M.world.c j t A∈D.field j A:=by
 rw [← M.first.map_c]
 exact D.first (X.centered_c j (Set.mem_univ t) A)
lemma act (e:A ≅ B) {x:M.world.st j A} (hx:x∈D.field j A):
  M.world.act e x∈D.field j B:=by
 obtain ⟨x,hx,rfl⟩:=hx
 exact D.build (.move j e) (fun _ => x) (fun _ => hx)
lemma tensor {x:M.world.st j A} {y:M.world.st j B}
  (hx:x∈D.field j A) (hy:y∈D.field j B):
  M.world.ten x y∈D.field j _:=by
 obtain ⟨x,hx,rfl⟩:=hx
 obtain ⟨y,hy,rfl⟩:=hy
 exact D.build (.tensor j A B) (Bool.rec x y) (Bool.rec hx hy)
lemma spec (v:P) {x} (hx:x∈D.field none A):
  M.world.R v x∈D.field (some v) A:=by
 obtain ⟨x,hx,rfl⟩:=hx
 exact D.build (.specialize v A) (fun _ => x) (fun _ => hx)
lemma blend (t:ℝ) {x y} (hx:x∈D.field j A) (hy:y∈D.field j A):
  mix t x y∈D.field j A:=by
 obtain ⟨x,hx,rfl⟩:=hx
 obtain ⟨y,hy,rfl⟩:=hy
 exact D.build (.blend (j,A) t) (Bool.rec x y) (Bool.rec hx hy)
lemma dilate (t:ℝ) {x} (hx:x∈D.field none A):
  scale t x∈D.field none A:=by
 obtain ⟨x,hx,rfl⟩:=hx
 exact D.build (.dilate A t) (fun _ => x) (fun _ => hx)
lemma closed (j) (A:Label σ):IsClosed (D.field j A):=by
 apply IsSeqClosed.isClosed
 intro u x hu hl
 choose a ha e using hu
 obtain rfl:u=fun n => (a n).1:=(funext e).symm
 have hx:Centered x:=
  (isClosed_centered ..).mem_of_tendsto hl (.of_forall fun n => (a n).2)
 obtain ⟨w,hw,k⟩:=D.competes (.close (j,A) (fun n => dist x (a n).1)) a ha
  (fun _ => ⟨x,hx⟩)
 rw [score,score] at k
 simp only [sub_self,ciSup_const] at k
 have:dist (w ()).1 x≤dist x x:=
  le_of_tendsto_of_tendsto' (Filter.Tendsto.dist tendsto_const_nhds hl)
   (Filter.Tendsto.dist tendsto_const_nhds hl)
   (fun n => sub_nonpos.mp (EReal.coe_le_coe_iff.mp ((le_iSup _ n).trans k)))
 rw [dist_self] at this
 exact ⟨w (),hw (),dist_eq_zero.mp (le_antisymm this dist_nonneg)⟩
lemma descend_split (f:Step M.world Y) (h:o.On Y.toHSystem)
  {x} (hx:x∈D.field j (A ⊗ B)) {u:Y.st j A} {v:Y.st j B}
  (hu:Centered u) (hv:Centered v)
  (he:f.map j x=Y.ten u v):
  ∃ a∈D.field j A, ∃ b∈D.field j B,x=M.world.ten a b:=by
 obtain ⟨x,hx,rfl⟩:=hx
 obtain ⟨w,hw,k⟩:=D.beats (.split j A B) (fun _ => x) (fun _ => hx)
  (M.more f h) (advance M f h) (Bool.rec ⟨u,hu⟩ ⟨v,hv⟩)
 rw [score,score,EReal.coe_le_coe_iff] at k
 change _≤dist (f.map j x.1) (Y.ten u v) at k
 rw [he,dist_self] at k
 exact ⟨_,⟨w false,hw false,rfl⟩,_,⟨w true,hw true,rfl⟩,
  dist_eq_zero.mp (le_antisymm k dist_nonneg)⟩
def further (f:Step M.world Y) (h:o.On Y.toHSystem):Harvest (M.more f h) where
 pick s:=send f '' D.pick s
 good:=D.good.image (advance M f h)
lemma further_subset (f:Step M.world Y) (h:o.On Y.toHSystem):
  (D.further f h).field j A ⊆
   {y | ∃ x,Centered x∧f.map j x=y}:=by
 rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
 exact ⟨x.1,x.2,rfl⟩
end Harvest
section
variable (X:Anchored P G σ) (t:Finset P)
variable (z : ∀ j,X.st j A)
lemma opt_le (x:X.st none A):
  phi X t z (X.optimum t z)≤phi X t z x:=
 ((X.isAR _).isExpense_expense ..).cone.prox_le _
lemma eq_opt {x:X.st none A}
  (h:phi X t z x≤phi X t z (X.optimum t z)):x=X.optimum t z:=
 ((X.isAR _).isExpense_expense ..).cone.eq_prox_of_le (fun y => h.trans (opt_le X t z y))
lemma centered_opt (hz : ∀ j,Centered (z j)):Centered (X.optimum t z):=by
 rw [centered_iff]
 refine (((X.isAR _).isExpense_expense t (fun v => z (some v)) (z none)).vol_prox).trans ?_
 simp only [fun j => (hz j).vol_eq_zero,mul_zero,Finset.sum_const_zero,
  neg_zero,sub_self]
variable (w : ∀ j,X.st j B)
lemma phi_ten {x:X.st none A} {y:X.st none B}
  (hx:Centered x) (hy:Centered y):
  phi X t (fun j => X.ten (z j) (w j)) (X.ten x y) =
   phi X t z x+phi X t w y:=by
 have h:=X.objective_act t (Functor.Monoidal.μIso X.F A B)
  (fun v => (Device.ten _ (z (some v)) (w (some v))))
  (fun _:Unit => (Device.ten _ (z none) (w none))) ((Device.ten _ x y))
 replace h:=h.trans (X.objective_ten t _ _ (fun _:Unit => z none)
  (fun _ => w none) _ _)
 rw [hx.vol_eq_zero,hy.vol_eq_zero,zero_sub,zero_sub,neg_mul_neg,
  sub_self,WithTop.coe_zero,add_zero,expenses_single,expenses_single,
  expenses_single] at h
 exact h
lemma opt_split (hz : ∀ j,Centered (z j)) (hw : ∀ j,Centered (w j))
  {x:X.st none A} {y:X.st none B}
  (hx:Centered x) (hy:Centered y)
  (he:X.optimum t (fun j => X.ten (z j) (w j))=X.ten x y):
  X.optimum t (fun j => X.ten (z j) (w j))=X.ten (X.optimum t z) (X.optimum t w):=by
 symm
 apply eq_opt
 rw [he,phi_ten X t z w (centered_opt X t _ hz) (centered_opt X t _ hw),
  phi_ten X t z w hx hy]
 exact add_le_add (opt_le ..) (opt_le ..)
end
namespace Harvest
variable {M:Model o X} (D:Harvest M) (t:Finset P)
variable {z : ∀ j,M.world.st j A}
lemma opt (hz : ∀ j,z j∈D.field j A):
  M.world.optimum t z∈D.field none A:=by
 choose a ha e using hz
 obtain rfl:z=fun j => (a j).1:=(funext e).symm
 obtain ⟨w,hw,k⟩:=D.competes (.opt A t) a ha
  (fun _ => ⟨_,centered_opt M.world t _ (fun j => (a j).2)⟩)
 rw [score,score,ext_le_ext] at k
 exact ⟨w (),hw (),eq_opt _ _ _ k⟩
lemma opt_persists (f:Step M.world Y) (h:o.On Y.toHSystem)
  (hz : ∀ j,z j∈D.field j A):
  Y.optimum t (fun j => f.map j (z j))=f.map none (M.world.optimum t z):=by
 choose a ha e using hz
 obtain rfl:z=fun j => (a j).1:=(funext e).symm
 obtain ⟨w,_,k⟩:=D.beats (.opt A t) a ha (M.more f h) (advance M f h)
  (fun _ => ⟨_,centered_opt Y t _ (fun j => f.centered (a j).2)⟩)
 rw [score,score,ext_le_ext] at k
 symm
 apply eq_opt
 exact (f.phi_le t (fun j => (a j).2) (centered_opt _ _ _ (fun j => (a j).2))).trans
  ((opt_le ..).trans k)
end Harvest
def HasSplits (o:Ornament P) (σ:Scale):Prop:=
 ∀ {G} (X:Anchored P G σ),o.On X.toHSystem →
  ∀ (j:Option P) (A B:Label σ) (x:X.st j (A ⊗ B)),Centered x →
  X.act (flipSnd A B) (X.ten x x)=X.ten x x →
  ∃ (H:Rig) (Y:Anchored P H σ),o.On Y.toHSystem ∧
   ∃ (f:Step X Y) (a:Y.st j A) (b:Y.st j B),
    Centered a∧Centered b∧f.map j x=Y.ten a b
def HasTurns (o:Ornament P) (σ:Scale):Prop:=
 ∀ {G} (X:Anchored P G σ),o.On X.toHSystem →
  ∃ (H:Rig) (Y:Anchored P H σ),o.On Y.toHSystem ∧
   ∃ f:Step X Y,Turns f
namespace Harvest
variable {M:Model o X} (D:Harvest M) (sp:HasSplits o σ)
include sp
lemma split {x:M.world.st j (A ⊗ B)} (hx:x∈D.field j _)
  (k:M.world.act (flipSnd A B) (M.world.ten x x)=M.world.ten x x):
  ∃ a∈D.field j A, ∃ b∈D.field j B,x=M.world.ten a b:=by
 obtain ⟨_,_,h,f,_,_,ha,hb,e⟩:=sp M.world M.mark j A B x (D.centered hx) k
 exact D.descend_split f h hx ha hb e
lemma pair_opt (t:Finset P)
  {z : ∀ j,M.world.st j A} {w : ∀ j,M.world.st j B}
  (hz : ∀ j,z j∈D.field j A) (hw : ∀ j,w j∈D.field j B):
  M.world.optimum t (fun j => M.world.ten (z j) (w j)) =
   M.world.ten (M.world.optimum t z) (M.world.optimum t w):=by
 obtain ⟨Y,h,⟨d⟩⟩:=double M.world o M.mark
 have hr:=fun j => D.tensor (hz j) (hw j)
 obtain ⟨x,hx,y,hy,e⟩:=D.split sp (D.opt t hr)
  (d.swap z w _ t (D.opt_persists t d.toStep h hr))
 exact opt_split M.world t z w (fun j => D.centered (hz j)) (fun j => D.centered (hw j))
  (D.centered hx) (D.centered hy) e
def bouquet:Bouquet M.world where
 set:=D.field
 closed:=D.closed
 centered:=D.centered
 anchor:=D.anchor
 mix t:=D.blend t
 act e:=D.act e
 ten:=D.tensor
 scale t:=D.dilate t
 spec v:=D.spec v
 swap:=D.split sp
 opt t:=D.opt t
 opt_split t:=D.pair_opt sp t
end Harvest
def Compact (o:Ornament P) (X:Anchored P G σ):Prop:=
 ∀ (I:Type) [Nonempty I] (l:Ultrafilter I) (ms:I → Model o X),
  Nonempty ((tableau o X).Limit l ms)
lemma dispatch (h:o.On X.toHSystem) (sp:HasSplits o σ)
  (turn:HasTurns o σ) (c:Compact o X):
  ∃ (H:Rig) (Y:Anchored P H σ),o.On Y.toHSystem ∧
   ∃ q:Bouquet Y,(∀ A,HasDyadic (q.set none A)) ∧
   ∃ f:Step X Y, ∀ j A (x:X.st j A),Centered x → f.map j x∈q.set j A:=by
 have:Nonempty (Model o X):=⟨⟨G,X,h,.id _⟩⟩
 obtain ⟨M,sets,k⟩:=(tableau o X).exists_robust (fun I l _ ms => by
  have:Nonempty I:=l.toFilter.nonempty_of_neBot
  exact c I l ms)
 let D:Harvest M:=⟨sets,k⟩
 obtain ⟨L,U,hu,f,hf⟩:=turn M.world M.mark
 exact ⟨L,U,hu,(D.further f hu).bouquet sp,
  (fun A => (hf A).restrict (D.further_subset f hu)),
  (M.more f hu).first,fun _ _ _ => (D.further f hu).first⟩
end Sat
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles.Assembly
open CurveBSD
open CategoryTheory CategoryTheory Limits Opposite MonoidalCategory
open H2 P2.Gauss Approx SharedCat
variable {P:H2.Places} {R:Rig} {S:HSystem P R} (a:Assembly S) {l:Set Law}
 (h:Warm l) (g : ∀ L∈l,S.gen.Obeys L)
namespace HeatProof
variable {A B C D:R}
open MeasureTheory
private lemma ind_gap (x y:Inds (S.gen.pt A)) {k:ℝ} (hk:0≤k):
  (1-k)*gap x.val y.val≤gap (shift (-k) x.val) y.val:=by
 have hle:=le_shift_self hk y.val
 rw [gap_shift_left,neg_neg]
 let u:=x.val⊔y.val
 have hu:=x.isInd.sup y.isInd
 have hy:y.val≤u:=le_sup_right
 have hd:dist y.val u^2=vol u-vol y.val:=by
  rw [y.isInd.dist_sq_eq hu,inf_eq_left.mpr hy,sup_eq_right.mpr hy]
 have hub : u ≤ shift 1 y.val :=
  hu.le.trans (shift_mono le_rfl y.nonneg)
 have e:gap x.val (shift k y.val)=gap u (shift k y.val):=by
  simp [gap,u,sup_assoc,hle]
 change (1-k)*(vol u-vol y.val)≤_
 rw [e,sub_mul,one_mul]
 nth_rw 1 [← hd]
 rw [← (H2.near _ _).disp_sq, ← disp_mean, ← disp_call,
   ← integral_const_mul, ← integral_sub (disp_integrable_sq ..)
    ((disp_integrable ..).const_mul _)]
 refine integral_mono_ae ((disp_integrable_sq ..).sub ((disp_integrable ..).const_mul _))
  (P2.integrable_call (disp_integrable ..) k) ?_
 filter_upwards [disp_ae_nonneg hy,disp_ae_upper hub] with z hz h1
 change z^2-k*z≤(z-k)⁺
 nlinarith [le_posPart (z-k),posPart_nonneg (z-k)]
abbrev F:=a.E.rightOp
private def cut:Inds (S.gen.pt A) ≃o Subobject ((F a).obj A) where
 toFun x:=(a.cut x).opp
 invFun u:=a.cut.symm u.unopp
 left_inv x:=by change a.cut.symm (a.cut x).opp.unopp=x; simp
 right_inv u:=by
  change Subobject (op (a.F.obj (a.ι.obj (op A)))) at u
  change (a.cut (a.cut.symm u.unopp)).opp=u
  simp
 map_rel_iff':=by
  intro x y
  exact Subobject.opp_le_opp.trans (a.cut_le_cut ..)
private lemma size (x:Inds (S.gen.pt A)):
  SharedCat.size (cut a x)=wt A*vol x.val:=by
 have k:=size_add_size_opp (a.cut x)
 rw [a.size_cut,a.len_F] at k
 change SharedCat.size (a.cut x).opp=_
 linarith only [k]
private lemma carry (x:Inds (S.gen.pt A)) (y:Inds (S.gen.pt B)) (f:A ⟶ B):
  S.gen.pred.carry x.val f y.val ↔ (cut a x).push ((F a).map f)≤cut a y:=by
 change Raw.Carry .. ↔ ((a.cut x).opp.push (a.F.map (a.ι.map f.op)).op≤(a.cut y).opp)
 rw [a.carry_iff, ← Subobject.opp_pull,Subobject.opp_le_opp,
  ← Subobject.push_le_iff_le_pull]; rfl
section
variable {m n:ℕ} (p:Copies A m B) (q:Copies A n C) (s:SumFrame B C D)
 (x:Inds (S.gen.pt B)) (M:Matrix (Fin n) (Fin m) ℤ)
private def push:Inds (S.gen.pt C):=
 ⟨Law.img p q s 0 x.val M,by
  rw [Law.img,q.rep_zero]
  apply (Raw.isInd_grade s.swap _).1
  simp [x.isInd,isInd_zero]⟩
private lemma cut_push:
  cut a (push p q s x M) =
   (cut a x).push ((p.image (F a)).mat (q.image (F a)) M):=by
 refine eq_of_forall_ge_iff (fun v => ?_)
 obtain ⟨y,rfl⟩:=(cut a).surjective v
 rw [OrderIso.le_iff_le, ← Copies.map_mat, ← carry]
 change Law.img .. ≤ y.val ↔ _
 rw [Law.img,q.rep_zero,(Raw.shear_sorts s x.val (p.mat q M) 0).im_le,
  and_iff_right y.nonneg]
end
include g in
private lemma gap_bound (L:Law) (hl:L∈l) (hk:0≤L.k)
  (p:Copies A L.a B) (q:Copies A L.b C) (s:SumFrame B C D)
  (x:Inds (S.gen.pt B)) (y:Inds (S.gen.pt C))
  (M : ∀ j,push p q s x (L.M j)≤y):
  (1-L.k)*gap (push p q s x L.W).val y.val*L.b≤L.c:=by
 have dy:=(L.den_le p q s 0 x.val y.val).mpr
  ⟨by rw [q.rep_zero]; exact y.nonneg,M⟩
 have c:=g L hl p q s 0 x.val zero_lt_one (by rw [p.rep_zero]; exact x.nonneg)
  (by rw [p.rep_zero]; exact x.le)
 rw [mul_one,Law.num,mul_one,sup_comm, ← gap] at c
 exact le_trans (mul_le_mul_of_nonneg_right ((ind_gap _ _ hk).trans (gap_mono le_rfl dy))
  (Nat.cast_nonneg ..)) c
private lemma dir (x y:Inds (S.gen.pt C)):
  dirDist (cut a x) (cut a y)=wt C*gap x.val y.val:=by
 rw [dirDist_eq_size_sup_sub, ← map_sup,size,size,gap,mul_sub]; rfl
include g
lemma temperate (A:R):Temperate l ((F a).obj A):=by
 apply Temperate.of_cuts
 intro L hl ha hb hk
 obtain ⟨B,⟨p⟩⟩:=Copies.exists_of_pos A ha
 obtain ⟨C,⟨q⟩⟩:=Copies.exists_of_pos A hb
 obtain ⟨D,⟨s⟩⟩:=(p.gd.symm.trans q.gd).sum
 refine ⟨_,_,p.image (F a),q.image (F a),fun u v h => ?_⟩
 obtain ⟨x,rfl⟩:=(cut a).surjective u
 obtain ⟨y,rfl⟩:=(cut a).surjective v
 have z:=gap_bound g L hl hk.1 p q s x y
  (fun j => by rw [← (cut a).le_iff_le,cut_push]; exact h j)
 rw [← cut_push a p q s,dir,q.wt_eq,
  show len ((F a).obj A)=wt A from (len_op _).trans (a.len_F A)]
 convert! mul_le_mul_of_nonneg_right z (wt_pos A).le using 1
 ring
include h
lemma charZero (n:ℕ) (hn:0<n) (X:a.G):IsIso (n•𝟙 X):=by
 have k:IsIso (n•𝟙 (a.E.obj (𝟙_ _))):=by
  have v:=(temperate a g (𝟙_ R)).division h hn
  have:IsIso (n•𝟙 ((F a).obj (𝟙_ R))).unop:=by infer_instance
  simpa using! this
 let f:=Functor.Monoidal.εIso a.E
 have e:IsIso (n•𝟙 (𝟙_ a.G)):=by
  simpa using (inferInstance:IsIso (f.hom ≫ (n•𝟙 _) ≫ f.inv))
 have e':IsIso (n•𝟙 (𝟙_ a.G ⊗ X)):=by
  simpa [Functor.map_nsmul] using!
   (inferInstance:IsIso ((tensorRight X).map (n•𝟙 (𝟙_ _))))
 simpa using (inferInstance:IsIso ((λ_ X).inv ≫ (n•𝟙 _) ≫ (λ_ X).hom))
lemma hasLinear:Nonempty (Linear ℚ a.G):=
 ⟨ratLinear (fun n hn X => charZero a h g n (Nat.pos_of_ne_zero hn) X)⟩
lemma gaussian [Linear ℚ a.G]:Gaussian a.G:=by
 intro d _ _
 obtain ⟨p,hp,hr,hl⟩:=h.choice d
 refine ⟨reversed p,hr,by rw [reversed_involutive]; exact hp, ?_⟩
 intro X
 apply Hereditary.safe
 refine a.generates _ ?_ (Hereditary.sum hr.toScalar)
  (fun i q _ _ hx => hx.subquot i q) X
 intro A T U i q _ _
 refine Safe.safe_subquot hr.toScalar i q (fun k hk => ?_)
 clear hk
 have j:Nonempty (stroke (a.E.obj (op A)) k ≅ a.E.obj (stroke (op A) k)):=by
  induction k with
  | zero => exact ⟨Functor.Monoidal.εIso a.E⟩
  | succ k ih =>
    exact ⟨(ih.some ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso a.E _ (op A)⟩
 have v:=(temperate a g (stroke (op A) k).unop).safe hp.toScalar hl
 exact Safe.iso (v.unop hp.toScalar) j.some.symm
end HeatProof
end CurveBSD.BSD.H.Bundles.Assembly
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles.Assembly
open CategoryTheory CategoryTheory Limits Opposite MonoidalCategory
open H2 P2.Gauss Approx SharedCat
variable {P:H2.Places} {R:Rig} {S:HSystem P R} (a:Assembly S) {l:Set Law}
 (h:Warm l) (g : ∀ L∈l,S.gen.Obeys L)
include h g
lemma hasLinear:Nonempty (Linear ℚ a.G):=by
 exact HeatProof.hasLinear a h g
abbrev linear:Linear ℚ a.G:=(a.hasLinear h g).some
lemma gaussian [Linear ℚ a.G]:Gaussian a.G:=by
 exact HeatProof.gaussian a h g
end CurveBSD.BSD.H.Bundles.Assembly
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.H.Model
open CategoryTheory CategoryTheory H2 P2 Count CountCat SharedCat Slot Filter
variable {σ:Scale} {p:Nat.Primes} {h:ℝ}
structure Film (p:Nat.Primes) (C:Cabinet.{0} (CountCat σ)) where
 draw {D:CountCat σ}:Trace p D → C.Cut D
variable {C:Cabinet.{0} (CountCat σ)}
namespace Film
structure TrueTo (F:Film p C) (h:ℝ):Prop where
 nn:0≤h
 length (D:CountCat σ):len (C.inc.obj D)=h*D.weight.toReal
 fee {D:CountCat σ} {f:Trace p D} (hf:f.Cap h):codim (F.draw f)=f.cost
 mono {D:CountCat σ} {f g:Trace p D} (hf:f.Cap h) (hg:g.Cap h)
  (hfg:f.Forces g):F.draw f≤F.draw g
 on_pair {D:CountCat σ} {f g:Trace p D} (hf:f.Cap h) (hg:g.Cap h):
  F.draw (f.concat g)=F.draw f⊓F.draw g
 comp_le {D E:CountCat σ} {f:Trace p D} (hf:f.Cap h)
  (hE : ∀ n,Dies p (E n)) (e : ∀ n,E n →+ D n):
  F.draw (f.comp hE e)≤C.pull (ofAdd E D e) (F.draw f)
end Film
variable {D E S:CountCat σ}
lemma pull_map (e:E ⟶ D) (d:S ⟶ E) (x:C.Cut D):
  C.pull d (C.pull e x)=C.pull (d ≫ e) x:=by
 simp [Cabinet.pull,Subobject.pull_comp]
lemma pull_inf (e:E ⟶ D) (x y:C.Cut D):
  C.pull e (x⊓y)=C.pull e x⊓C.pull e y:=Subobject.pull_inf ..
lemma pull_unit (x:C.Cut D):C.pull (𝟙 _) x=x:=by simp [Cabinet.pull]
lemma codim_pull_split (e:E ⟶ D) (d:D ⟶ E) (hd:d ≫ e=𝟙 _) (x:C.Cut D):
  codim (C.pull e x)=codim x:=by
 refine le_antisymm (codim_pull_le ..) ?_
 have a:C.pull d (C.pull e x)=x:=by rw [pull_map,hd,pull_unit]
 exact (congrArg codim a).ge.trans (codim_pull_le ..)
namespace Film.TrueTo
variable {F:Film p C} (R:F.TrueTo h)
include R
variable {f g:Trace p D}
lemma eq (hf:f.Cap h) (hg:g.Cap h) (hfg:f.Matches g):
  F.draw f=F.draw g:=
 (R.mono hf hg hfg.forces).antisymm (R.mono hg hf hfg.symm.forces)
lemma comp_split (hf:f.Cap h) (hE : ∀ n,Dies p (E n))
  (e : ∀ n,E n →+ D n) (d : ∀ n,D n →+ E n)
  (hed : ∀ n x,e n (d n x)=x):
  F.draw (f.comp hE e)=C.pull (ofAdd E D e) (F.draw f):=by
 have he:ofAdd D E d ≫ ofAdd E D e=𝟙 _:=by
  rw [comp_ofAdd,← ofAdd_id]
  exact congrArg _ (funext fun n => AddMonoidHom.ext (hed n))
 apply eq_of_codim (R.comp_le hf _ _)
 rw [R.fee (show (f.comp hE e).Cap h from hf),codim_pull_split _ _ he,R.fee hf,
   f.cost_comp_of_surj _ (fun n x => ⟨_,hed n x⟩)]
lemma comp (hf:f.Cap h) (hE : ∀ n,Dies p (E n)) (e : ∀ n,E n →+ D n):
  F.draw (f.comp hE e)=C.pull (ofAdd E D e) (F.draw f):=by
 let S:=E.prod D
 let i : ∀ n,E n →+ S n:=fun _ => .inl _ _
 let j : ∀ n,D n →+ S n:=fun _ => .inr _ _
 let d : ∀ n,S n →+ E n:=fun _ => .fst _ _
 let u : ∀ n,S n →+ D n:=fun _ => .snd _ _
 let w : ∀ n,S n →+ D n:=fun n => (e n).comp (d n)+u n
 have hw (n x):w n (j n x)=x:=by change e n 0+x=x; simp
 have hwd:ofAdd E S i ≫ ofAdd S D w=ofAdd E D e:=by
  rw [comp_ofAdd]
  refine congrArg _ (funext fun n => AddMonoidHom.ext fun x => ?_)
  exact add_zero (e n x)
 have hd:ofAdd E S i ≫ ofAdd S E d=𝟙 _:=by rw [comp_ofAdd,← ofAdd_id]; rfl
 have hu:ofAdd E S i ≫ ofAdd S D u=0:=by rw [comp_ofAdd,← ofAdd_zero]; rfl
 have hS : ∀ n,Dies p (S n):=fun n => (hE n).prod (f.dies n)
 let fe:=f.comp hE e
 have he:fe.Cap h:=hf
 have hue:(f.comp hS u).Cap h:=hf
 have hwe:(f.comp hS w).Cap h:=hf
 have hde:(fe.comp hS d).Cap h:=hf
 have hm:=f.graph f (Trace.Matches.refl f).forces hE hS e d u
 have heq:=R.eq ((Trace.cap_concat ..).2 ⟨hde,hue⟩) ((Trace.cap_concat ..).2 ⟨hwe,hue⟩) hm
 rw [R.on_pair hde hue,R.on_pair hwe hue,R.comp_split he _ d i (fun _ _ => rfl),
   R.comp_split hf _ u j (fun _ _ => rfl),R.comp_split hf _ w j hw] at heq
 have hp:=congrArg (C.pull (ofAdd E S i)) heq
 simp only [pull_inf,pull_map,hwd,hd,hu,pull_unit] at hp
 simpa [Cabinet.pull] using hp
lemma empty (hD : ∀ n,Dies p (D n)):F.draw (.empty hD)=⊤:=by
 have he:(Trace.empty hD).Matches (.full hD 0):=
  Eventually.of_forall fun _ _ hr => by
   simp [Trace.ker_empty,Trace.ker_full _ _ _ hr,Ink.slide_zero]
 rw [← codim_eq_zero,R.fee (Trace.cap_empty ..),he.cost_eq,Trace.cost_full _ le_rfl]
 simp
end Film.TrueTo
variable {K:Type} [Field K] [NumberField K] {c:Coords σ} {M:Radix σ}
 {U V:Job p K c}
namespace Film
variable (F:Film p C)
def eval (h:ℝ) (M:Radix σ) (U:Job p K c):C.Cut (spool K c M):=
 sSup {x | ∃ z, ∃ f:Trace p (digits K c p z),f.Cap h∧U.Presents f ∧
  x=C.pull (digit K c M p z) (F.draw f)}
namespace TrueTo
variable {F} (R:F.TrueTo h) {x:ℝ} {f:Trace p (digits K c p x)}
include R
lemma eval_of (M:Radix σ) (hf:f.Cap h) (hU:U.Presents f):
  F.eval h M U=C.pull (digit K c M p x) (F.draw f):=by
 refine le_antisymm (sSup_le ?_) (le_sSup (show ∃ _,_ from ⟨_,_,hf,hU,rfl⟩))
 rintro _ ⟨y,g,hg,hV,rfl⟩
 rw [digit_down _ _ _ _ (le_max_right x y), ← pull_map,
   digit_down _ _ _ _ (le_max_left x y), ← pull_map]
 have hd:=digits_dies K c p (max x y)
 rw [← R.comp hg hd,← R.comp hf hd]
 apply Subobject.pull_mono
 apply R.mono (by exact hg) (by exact hf)
 exact (hV.raise _).ker_sub (hU.raise _) (.of_le le_rfl)
lemma eval_le_cost (M:Radix σ) (hU:U.Finishes h):
  codim (F.eval h M U)≤U.cost:=by
 obtain ⟨_,_,hf,hU⟩:=hU
 rw [R.eval_of M hf hU,hU.cost_eq,← R.fee hf]
 exact codim_pull_le ..
lemma eval_mono (M:Radix σ) (hU:U.Finishes h) (hV:V.Finishes h)
  (sub:U.Sub V):F.eval h M U≤F.eval h M V:=by
 obtain ⟨_,⟨_,hf,hu⟩,_,hg,hv⟩:=(hU.eventually.and hV.eventually).exists
 rw [R.eval_of M hf hu,R.eval_of M hg hv]
 exact Subobject.pull_mono _ (R.mono hf hg (hu.ker_sub hv sub))
lemma eval_top (M:Radix σ):F.eval h M (⊤:Job p K c)=⊤:=by
 rw [R.eval_of M (Trace.cap_empty ..) (Job.Presents.top (x:=0)),R.empty]
 exact Subobject.pull_top _
lemma eval_inf (M:Radix σ) (hU:U.Finishes h) (hV:V.Finishes h):
  F.eval h M (U⊓V)=F.eval h M U⊓F.eval h M V:=by
 obtain ⟨_,⟨_,hf,hu⟩,_,hg,hv⟩:=(hU.eventually.and hV.eventually).exists
 rw [R.eval_of M ((Trace.cap_concat ..).mpr ⟨hf,hg⟩) (hu.inf hv),
   R.eval_of M hf hu,R.eval_of M hg hv,R.on_pair hf hg,pull_inf]
lemma eval_iInf (M:Radix σ) {ι:Type*} [Finite ι] {W:ι → Job p K c} (hu : ∀ i,(W i).Finishes h):
  F.eval h M (⨅ i,W i) = ⨅ i,F.eval h M (W i):=by
 classical
 let:=Fintype.ofFinite ι
 suffices ∀ s:Finset ι,(s.inf W).Finishes h∧F.eval h M (s.inf W)=s.inf fun i => F.eval h M (W i) by
  simpa only [Finset.inf_univ_eq_iInf] using (this Finset.univ).2
 intro s
 induction s using Finset.induction_on with
 | empty => simp only [Finset.inf_empty]; exact ⟨.top,R.eval_top _⟩
 | @insert i s _ ih =>
   simp only [Finset.inf_insert,R.eval_inf M (hu i) ih.1,ih.2]
   exact ⟨(hu i).inf ih.1,trivial⟩
lemma eval_pull {L:Type} [Field L] [NumberField L] {d:Coords σ} {N:Radix σ}
  {W:Job p L d} (hW:W.Finishes h)
  {u:spool K c M ⟶ spool L d N} {e:Lines K c L d} (hu:Digitizes p e u):
  C.pull u (F.eval h N W)=F.eval h M (Job.pull e W):=by
 obtain ⟨x,f,hf,hW⟩:=hW
 rw [R.eval_of N hf hW,R.eval_of M (by exact hf) (hW.pull e le_rfl),
  R.comp hf,pull_map,pull_map,hu]
 rfl
lemma eval_digit (hu:U.Presents f) (hf:f.Cap h):
  F.eval h (pRadix σ p x) U=F.draw f:=by
 rw [R.eval_of _ hf hu,digit_self,pull_unit]
lemma eval_digit_cost (hu:U.Valid h x):
  codim (F.eval h (pRadix σ p x) U)=U.cost:=by
 obtain ⟨_,hf,hu⟩:=hu
 rw [R.eval_digit hu hf,R.fee hf,hu.cost_eq]
lemma digits_len {x:ℝ} (hx:0≤x):
  len (C.inc.obj (digits K c p x)) =
   h*(c.volume*Module.finrank ℚ K * (x*Real.log p.val)):=by
 rw [R.length,digits,spool_weight,ENNReal.toReal_ofReal]
 · simp [pRadix,posPart_of_nonneg hx]
 · exact mul_nonneg (mul_nonneg c.volume_nonneg (by positivity)) (Radix.nonneg _)
lemma eval_loss (M:Radix σ) (hu:U.Valid h x) {y:ℝ} (hy:0≤y) (hxy:y≤x)
  (hw:y*Real.log p.val<M.width):
  U.cost-codim (F.eval h M U) ≤
   h*(c.volume*Module.finrank ℚ K * Real.log p.val*(x-y)):=by
 obtain ⟨g,hg⟩:=digit_split K c M p y (by rwa [posPart_of_nonneg hy])
 have e:len (C.inc.obj (digits K c p y))≤codim (C.pull (digit K c M p x) ⊥):=by
  rw [← codim_bot,← codim_pull_split _ _ hg,digit_down _ _ _ _ hxy,← pull_map]
  exact codim_anti (Subobject.pull_mono _ bot_le)
 obtain ⟨f,hf,hu⟩:=hu
 have d:=pull_delta (C.inc.map (digit K c M p x)) (bot_le (a:=F.draw f))
 rw [codim_bot] at d
 rw [R.eval_of _ hf hu,hu.cost_eq,← R.fee hf]
 rw [R.digits_len hy] at e
 rw [R.digits_len (hy.trans hxy)] at d
 linarith only [e,d]
end Film.TrueTo
structure Cinema (p:Nat.Primes) (C:ℝ → Cabinet.{0} (CountCat σ)) where
 atTime (h:ℝ):Film p (C h)
 good {h:ℝ}:0≤h → (atTime h).TrueTo h
 superadd {K:Type} [Field K] [NumberField K] {c:Coords σ}
  {U:ℝ → Job p K c} {τ L:ℝ} (M:Radix σ) (hU:Job.Steep U τ L)
  {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
   codim ((atTime s).eval s M (U s))+codim ((atTime t).eval t M (U t)) ≤
    codim ((atTime (s+t)).eval (s+t) M (U (s+t)))
namespace Cinema
variable {C:ℝ → Cabinet.{0} (CountCat σ)} (F:Cinema p C)
abbrev eval (h:ℝ) (M:Radix σ) (U:Job p K c):=
 (F.atTime h).eval h M U
variable {τ L:ℝ}
lemma exact_codim {W:ℝ → Job p K c} (hw:Job.Steep W τ L)
  (hτ:0<τ) (hm:τ*Real.log p.val≤M.width) (ρ:ℝ)
  (hh:0≤h) (hc : ∀ t,0≤t → t≤h → (W t).cost=t*ρ):
  codim (F.eval h M (W h))=h*ρ:=by
 apply le_antisymm (((F.good hh).eval_le_cost M (hw.finishes hh)).trans_eq (hc _ hh le_rfl))
 rw [← sub_nonpos]
 refine precision_loss hτ hh L (c.volume*Module.finrank ℚ K * Real.log p.val)
  (fun t => t*ρ-codim (F.eval t M (W t))) ?_ ?_
 · intro t ht _
   linarith only [F.superadd M hw ht ht]
 · intro t ht ht' x y hx hx' hy hy'
   rw [← hc _ ht ht']
   exact (F.good ht).eval_loss M (hw.valid ht hx) hy (hy'.le.trans hx')
    ((mul_lt_mul_of_pos_right hy' (log_pos p)).trans_le hm)
lemma codim_basic (e:K →+* CPlus p) (c:Coords σ) (B:FreqBox)
  (hm:B.Active p M.width) (hh:0≤h):
  codim (F.eval h M ((Wash.basic e).job B c h))=h*(c.volume*B.μ):=
 F.exact_codim (Wash.steep ..) B.pos hm _ hh (fun _ ht _ => Wash.cost_basic _ _ _ ht)
lemma codim_joint {ι:Type} [Fintype ι]
  (W:ι → Wash p K) (c:Coords σ) (B:ι → FreqBox)
  (hm : ∀ i,(B i).Active p M.width) (ρ:ι → ℝ)
  (hh:0≤h) (hc : ∀ i t,0≤t → ((W i).job (B i) c t).cost=t*ρ i)
  (he : ∀ n, ∀ r∈belt p,Pairwise (fun i j =>
   cellIdeal p σ (W i).gen h (B i) n r⊔cellIdeal p σ (W j).gen h (B j) n r=⊤)):
  codim (⨅ i,F.eval h M ((W i).job (B i) c h))=h * ∑ i,ρ i:=by
 cases isEmpty_or_nonempty ι with
 | inl _ => simp
 | inr _ =>
   obtain ⟨j,_,hj⟩:=Finset.exists_max_image Finset.univ (fun i => (B i).h) Finset.univ_nonempty
   obtain ⟨L,hL⟩:=(Set.finite_range fun i => (B i).b/Real.log p.val).bddAbove
   unfold eval
   rw [← (F.good hh).eval_iInf M (fun i => (Wash.steep ..).finishes hh)]
   apply F.exact_codim
    (Job.Steep.iInf (fun i => (Wash.steep (W i) (B i) c).mono (hj i (Finset.mem_univ i))
     (hL (Set.mem_range_self i)))) (B j).pos (hm j) _ hh
   intro t ht ht'
   rw [Wash.cost_multi _ _ _ ht ht' he,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun i _ => hc i _ ht)
end CurveBSD.BSD.H.Model.Cinema
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
open Showcase
variable {p:Problem ι}
structure Stock (A:Agenda p) (N:ℕ) where
 large:(1:ℝ)<N
 ε:ℝ
 εpos:0<ε
 εle:ε≤1
 absorb:16*ε≤rel N (save ι A.k)
 τ:ℝ
 τpos:0<τ
 τle:τ≤1
 τsq:1 / √N=τ^2
 near:exp (2/N)≤1+ε
 dark:exp (-(Showcase.range ι N/2))*(8*p.W)≤tiny ι N
 star:1/log N≤(A.L.degree:ℝ)⁻¹
 slope (i):1 / √N≤p.a i
 M:ℕ
 pos:0<M
 sharp (X) (deg : ∀ i,((p.P i).stamp (X i)).degree≤M):
  (p.W + ∑ i,A.rate τ X i)+(A.tag X).price A.k / √N≤(1+ε)*total p X
 high (i):(p.P i).HighSupply M
 low (i:ι):Finset (p.P i).Point
 qty_lo (i):qty ι N≤(low i).card
 qty_hi (i):(low i).card≤2*qty ι N
 degree (i x) (hx:x∈low i):((p.P i).stamp x).degree≤M
 swing (i x) (hx:x∈low i) (g:GQ) (hg:A.L.res g=1):
  (p.P i).swing g x∈low i
 small (X:Tuple p) (hx : ∀ i,X i∈low i):total p X≤(1+ε)*p.W
namespace Stock
variable {A:Agenda p} {N:ℕ} (s:Stock A N)
include s
lemma Npos:(0:ℝ)<N:=zero_lt_one.trans s.large
lemma unit_pos:(0:ℝ)<1/(N:ℝ)^4:=by have:=s.Npos; positivity
lemma triple:(1+s.ε)^3≤1+rel N (save ι A.k):=by
 have sq:=pow_le_of_le_one s.εpos.le s.εle (show 2≠0 by decide)
 have cu:=pow_le_of_le_one s.εpos.le s.εle (show 3≠0 by decide)
 linarith only [sq,cu,s.absorb,s.εpos]
end Stock
private lemma high_mono {P:Pencil} {d e} (h:P.HighSupply d) (le:d≤e):
  P.HighSupply e:=by
 intro L S hs U u ε pos H
 obtain ⟨y,t,m,more⟩:=h L S hs U u ε pos H
 exact ⟨y,t,m.trans le,more⟩
open Speed in
lemma Agenda.stocked [∀ i,(p.P i).IsArith] (A:Agenda p):
  ∀ᶠ N in atTop,Nonempty (Stock A N):=by
 choose D hi using fun i ↦ (A.full i).high_supply
 choose B lo using fun i ↦ (A.full i).low_supply (A.table i)
 let K:=1+univ.sup D+univ.sup B
 have kp:0<K:=by unfold K; omega
 have dk (i):D i≤K:=(le_sup (f:=D) (mem_univ i)).trans (by unfold K; omega)
 have bk (i):B i≤K:=(le_sup (f:=B) (mem_univ i)).trans (by unfold K; omega)
 let d:=priceExp ι A.k
 obtain ⟨R,_,rate⟩:=A.rate_bound
 obtain ⟨C,c,price⟩:=A.price_bound
 filter_upwards [eventually_gt_atTop 1,night_exp d,dark (ι:=ι) p.W_pos,
  Speed.star _ (inv_pos.mpr (Nat.cast_pos.mpr A.L.degree_pos)),
  eventually_all.mpr (fun i ↦ slopes (aper p i)),rates d R,prices d K c,
  Speed.enough (ι:=ι) d K,low_weights (ι:=ι) d (∑ i,(p.a i:ℝ)) p.W_pos]
  with N large near dark star slope save₁ save₂ enough cost
 have np:0<N:=by omega
 have rp:=roots_pos d np
 obtain ⟨tp,tl,ts⟩:=tau_spec np
 have lowM (i):=Nat.mul_le_mul_right (roots d N) (bk i)
 have kp':=Nat.le_mul_of_pos_right K rp
 choose T qty₁ qty₂ low using fun i ↦ lo i _ _ rp ((lowM i).trans enough)
 refine ⟨⟨by exact_mod_cast large,micro d N,micro_pos d np,micro_le d np,?_,
  tau N,tp,tl,ts,near,dark,star,slope,
  K * roots d N,kp.trans_le kp',?_,fun i ↦ high_mono (hi i) ((dk i).trans kp'),
  T,qty₁,qty₂,
  fun i x hx ↦ (low i x hx).1.trans (lowM i),fun i x hx ↦ (low i x hx).2.2,?_⟩⟩
 · exact le_of_eq (show 16*micro d N=rel N (Speed.δ d) by unfold micro; ring)
 · intro X deg
   refine le_trans (add_le_add (rate _ tp.le X)
    (div_le_div_of_nonneg_right (price X _ (kp.trans_le kp') deg) (sqrt_nonneg _))) ?_
   rw [mul_div_right_comm, ← add_mul]
   apply mul_le_mul_of_nonneg_right _ (total_pos p X).le
   linarith only [save₁,save₂]
 · intro X hx
   rw [total,add_mul,one_mul]
   apply add_le_add le_rfl
   refine le_trans ?_ cost
   rw [sum_mul]
   exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (low i _ (hx i)).2.1 (aper p i).le
end CurveBSD.BSD.P2.Primary.Prepare
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.H.Bundles.Joint
open H2 SharedCat Opposite
open scoped NNReal
section CallSum
variable {G:Type} [SmallCategory G] [Abelian G] [Length G]
 {X Y:G} {s:BinSum X Y}
open Subobject
lemma call_sum {d:Degree (Subobject X)} {e:Degree (Subobject Y)}
  {e':Degree (Subobject s.pt)}
  (add : ∀ a b,e' (s.subobj a b)=d a+e b) (r:ℝ):
  e'.call r=d.call r+e.call r:=by
 have rat {a b}:e'.Rat (s.subobj a b) ↔ d.Rat a∧e.Rat b:=by
  rw [Degree.Rat,add,WithBot.add_ne_bot]
  rfl
 have val {a b} (h:e'.Rat (s.subobj a b)):
   e'.val (s.subobj a b)=d.val a+e.val b:=by
  rw [← WithBot.coe_eq_coe,h.coe,add,WithBot.coe_add,
   (rat.mp h).1.coe,(rat.mp h).2.coe]
 have sz (a b):size (s.subobj a b)=size a+size b:=
  (len_iso ((s.subSum a b).iso (BinSum.std ..))).trans (len_biprod ..)
 apply le_antisymm
 · refine Degree.call_le (fun c hc => ?_)
   have meet:s.subobj ⊤ ⊥⊓c=s.subobj (c.pull s.inl) ⊥:=by
    simp [BinSum.subobj,push_top,push_pull]
   have join:s.subobj ⊤ ⊥⊔c=s.subobj ⊤ (c.push s.snd):=by
    simp [s.subobj_eq_pull,pull_bot,pull_push]
   have ha:=rat.mpr ⟨d.rat_top,e.rat_bot⟩
   have hi:=ha.inf hc
   have hu:=ha.sup hc
   rw [meet] at hi
   rw [join] at hu
   have gm:=Degree.val_super ha hc
   rw [val ha,meet,join,val hi,val hu] at gm
   have ms:=size_inf_add_size_sup (s.subobj ⊤ ⊥) c
   rw [meet,join,sz,sz,sz] at ms
   rw [show size c=_ from (eq_sub_of_add_eq' ms.symm)]
   linarith only [gm,Degree.le_call (rat.mp hi).1 r,Degree.le_call (rat.mp hu).2 r]
 · rw [← le_sub_iff_add_le]
   refine Degree.call_le (fun a ha => ?_)
   rw [le_sub_comm]
   refine Degree.call_le (fun b hb => ?_)
   have h:=rat.mpr ⟨ha,hb⟩
   have l:=Degree.le_call h r
   rw [val h,sz] at l
   linarith only [l]
end CallSum
namespace Display
variable {P:H2.Places} {R:Rig} {S:HSystem P R} {p:Seed S}
 (g:Display p) {X Y Z:p.C} {A B:Rᵒᵖ}
lemma call_split {s:SumFrame X Y Z} {x y z} (m:p.m.Split s x y z)
  {I:Type} {a:I → Subobject (g.F.obj X)} {b:I → Subobject (g.F.obj Y)}
  {c:I → Subobject (g.F.obj Z)}
  (h : ∀ i,g.Pcut.Split s (a i) (b i) (c i)) (u:Tilt I) (r:ℝ):
  ((g.deg z).tilt (u.via c)).call r =
   ((g.deg x).tilt (u.via a)).call r+((g.deg y).tilt (u.via b)).call r:=by
 apply call_sum (s:=(s.image g.F).bin)
 intro v w
 let t:=(s.image g.F).bin.subobj v w
 have sp:g.Pcut.Split s v w t:=g.taut.split_iff.mpr rfl
 have score:(u.via c).score t=(u.via a).score v+(u.via b).score w:=by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [Tilt.via_cons,Tilt.via_cons,Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,
     Tilt.score_cons,(sp.inf (h i.1)).size_eq,ih,mul_add,add_add_add_comm]
 rw [Degree.tilt_apply,Degree.tilt_apply,Degree.tilt_apply,g.deg_split m sp,score,
  WithBot.coe_add,add_add_add_comm]
def Steady (X Y:p.C):Prop:=
 ∀ (x:p.Mark X) (u:Tilt (Subobject (g.F.obj X))) (r:ℝ),
  ((g.deg (p.mt.mul x (p.zero Y))).tilt (u.via (g.left Y))).call r ≤
   ((g.deg x).tilt u).call r*len (g.F.obj Y)
variable {g} {W:p.C}
lemma Steady.left (s:SumFrame X Y Z) (m:p.m.Clear s) (k:g.Pcut.Clear s)
  (h₁:g.Steady X W) (h₂:g.Steady Y W):g.Steady Z W:=by
 intro z u r
 obtain ⟨x,y,h⟩:=m z
 choose a b sp using k
 have h' (i):=g.splitLeft W (sp i)
 rw [g.call_split (p.mt.right h _) h' u r]
 conv_rhs => rw [← u.via_id,g.call_split h (c:=id) sp u r,add_mul]
 exact add_le_add (by simpa [Tilt.via_via,Function.comp_def] using h₁ x (u.via a) r)
  (by simpa [Tilt.via_via,Function.comp_def] using h₂ y (u.via b) r)
lemma Steady.right (s:SumFrame X Y Z)
  (h₁:g.Steady W X) (h₂:g.Steady W Y):g.Steady W Z:=by
 intro x u r
 have l:len (g.F.obj Z)=len (g.F.obj X)+len (g.F.obj Y):=by
  simpa using (Pred.split_top g.F (s:=s)).size_eq
 rw [g.call_split (p.mt.left x (p.split_zero s)) (g.splitRight s) u r,l,mul_add]
 exact add_le_add (h₁ ..) (h₂ ..)
end Display
section Compete
variable {P:H2.Places} {R:Rig} {S:HSystem P R} {A:Rᵒᵖ}
 {ι:Type} [Fintype ι] {u:Tilt (K S A)} {r c t:ℝ} {f:ι → S.gen.pt A.unop}
private def Targets (r:ℝ) (u:Tilt (K S A)) (c t:ℝ) (f:ι → S.gen.pt A.unop):Prop:=
 ∀ x,r*size x-u.score x =
  c+t*vol (core x).val - ∑ i,CAT.pair (core x).val (f i)
private lemma nilTargets (r:ℝ):
  Targets (S:=S) (A:=A) r [] r (-r) (fun i:Empty => nomatch i):=by
 intro x
 simp [size_K]
 ring
lemma overlap (x y:K S A):
  size (x⊓y)=size y-vol (core x).val+CAT.pair (core x).val (core y).val:=by
 rw [size_K,core_inf,size_K y,(core x).isInd.pair_unit (core y).isInd.nonneg (core y).isInd.le,
  ← Inds.val_inf, ← Inds.size_eq_vol, ← Inds.size_eq_vol]
 linarith only [size_inf_add_size_sup (core x) (core y)]
private lemma Targets.add (h:Targets r u c t f) (y:K S A) (w:ℝ≥0):
  Targets r ((y,w)::u) (c-w*size y) (t+w)
   (fun i:Option ι => i.elim (CAT.scale w (core y).val) f):=by
 intro x
 rw [Fintype.sum_option,Tilt.score_cons]
 simp only [Option.elim_none,Option.elim_some,CAT.pair_scale_right w.coe_nonneg,overlap]
 linarith only [h x]
private lemma targets (r:ℝ) (B:Rᵒᵖ) (u:Tilt (K S A)):
  ∃ (ι:Type) (_:Fintype ι) (c t:ℝ) (f:ι → S.gen.pt A.unop),
   Targets r u c t f∧Targets r (u.via (L B)) c t (fun i => (BSD.H2.Device.ten _ (f i) 0)):=by
 induction u with
 | nil =>
   refine ⟨_,_,_,_,_,nilTargets _, ?_⟩
   rw [Tilt.via_nil]
   convert nilTargets r
 | cons i u ih =>
   obtain ⟨ι,_,c,t,f,h,k⟩:=ih
   obtain ⟨y,w⟩:=i
   refine ⟨_,_,_,_,_,h.add y w, ?_⟩
   rw [Tilt.via_cons, ← size_L (Y:=B) y]
   convert k.add (L B y) w
   rename_i i
   cases i with
   | some i => rfl
   | none =>
     rw [Option.elim_none,Option.elim_none,core_L,Raw.val_indTenZero, ← Raw.ten_scale]
     simp
def tab (z:M S A) (u:Tilt (K S A)) (r:ℝ) (x:K S A):WithTop ℝ:=
 bill z (core x).val + ↑(r*size x-u.score x+Refs.volume z)
private lemma Targets.tab_eq (h:Targets r u c t f) (z:M S A) {T}
  (b:bill z=aug P.weight (S.solar _) S.h T (Refs.val z)) (x:K S A):
  tab z u r x =
   expenses P.weight (S.solar _) S.h T (Refs.val z) f (core x).val +
    ↑(t*vol (core x).val) + ↑(c+Refs.volume z):=by
 rw [tab,b,h x,expenses,add_assoc,add_assoc,← WithTop.coe_add,← WithTop.coe_add]
 congr 2
 ring
lemma compete (h:Stable S) (z:M S A) (u:Tilt (K S A)) (B:Rᵒᵖ) (r:ℝ):
  ∃ y, ∀ x:K S (A ⊗ B),tab z u r y ≤
   tab ((Mtensor S).mul z 0) (u.via (L B)) r x:=by
 classical
 let w:Refs S (A ⊗ B).unop:=(Mtensor S).mul z 0
 have vol:w.volume=Refs.volume z:=(Refs.volume_ten z 0).trans (by simp)
 obtain ⟨ι,_,c,t,f,d,e⟩:=targets r B u
 obtain ⟨T,b,b'⟩:=((bill_aug z).and (bill_aug w)).exists
 obtain ⟨y,i,k⟩:=h.indicator B.unop T (Refs.val z) f t
 refine ⟨⟨y,i⟩,fun x => ?_⟩
 erw [d.tab_eq z b,e.tab_eq w b',vol]
 exact add_le_add (k _ (core x).isInd) le_rfl
end Compete
namespace Display
variable {P:H2.Places} {R:Rig} {S:HSystem P R} {p:Seed S}
 (g:Display p) {X Y Z:p.C} {A B:Rᵒᵖ}
private lemma call_bound {x:p.Mark X} {u r v}:
  ((g.deg x).tilt u).call r≤v ↔
   ∀ a,g.deg x a + ↑(u.score a-r*size a) ≤ ↑v:=by
 have e (a):g.deg x a + ↑(u.score a-r*size a) =
   (g.deg x).tilt u a + ↑(-(r*size a)):=by
  rw [Degree.tilt_apply,sub_eq_add_neg,WithBot.coe_add,add_assoc]
 simp only [e]
 constructor
 · intro h a
   by_cases q:((g.deg x).tilt u).Rat a
   · rw [← q.coe, ← WithBot.coe_add,WithBot.coe_le_coe]
     exact (Degree.le_call q r).trans h
   · rw [not_ne_iff.mp q,WithBot.bot_add]
     exact bot_le
 · intro h
   refine Degree.call_le (fun a q => ?_)
   specialize h a
   rw [← q.coe, ← WithBot.coe_add,WithBot.coe_le_coe] at h
   exact h
lemma score_cut (x:K S A) (u:Tilt (K S A)):
  (u.via g.cut).score (g.cut x)=wt A.unop*u.score x:=by
 induction u with
 | nil => simp
 | cons i u ih =>
   rw [Tilt.via_cons,Tilt.score_cons,Tilt.score_cons, ← g.cut.map_inf,size_cut,mass,ih]
   ring
lemma bound_cut (z:M S A) (u:Tilt (K S A)) (r v:ℝ):
  ((g.deg (p.mark.app z)).tilt (u.via g.cut)).call r≤wt A.unop*v ↔
   ∀ x, ↑(-v)≤tab z u r x:=by
 rw [call_bound,g.cut.surjective.forall]
 refine forall_congr' (fun x => ?_)
 have e:tab z u r x=bill z (core x).val + ↑(Refs.volume z) +
   ↑(r*size x-u.score x):=by rw [tab,add_comm (_-_),WithTop.coe_add,add_assoc]
 erw [deg_cut,pay,score_cut,size_cut,mass,e]
 rw [← Cost.smul_le_iff (c_ne A.unop),
  ← flip_le,smul_add _ (_+_),c_smul,c_smul,flip_add,flip_coe,flip_coe,mul_neg,neg_neg]
 ring_nf
lemma bound_trans {x:p.Mark X} {y:p.Mark Y} {e}
  (m:p.m.Trans x e y) {I:Type}
  {a:I → Subobject (g.F.obj X)} {b:I → Subobject (g.F.obj Y)}
  (k : ∀ i,g.Pcut.Trans (a i) e (b i))
  (u:Tilt I) (r v:ℝ):
  ((g.deg y).tilt (u.via b)).call r≤v →
   ((g.deg x).tilt (u.via a)).call r≤v:=by
 rw [call_bound,call_bound]
 intro h s
 obtain ⟨t,push⟩ : ∃ t,g.Pcut.Trans s e t:=⟨_,g.taut.trans_iff.mpr rfl⟩
 have score:(u.via b).score t=(u.via a).score s:=by
  clear h
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [Tilt.via_cons,Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,ih,
     (push.inf (k i.1)).size_eq]
 specialize h t
 rwa [score,g.deg_trans m push,push.size_eq] at h
lemma steady_single (h:Stable S) (A B:Rᵒᵖ):g.Steady (p.J.obj A) (p.J.obj B):=by
 intro x u r
 obtain ⟨z,rfl⟩:=p.mark.app.surjective x
 obtain ⟨u,rfl⟩ : ∃ a:Tilt (K S A),u=a.via g.cut:=
  ⟨u.via g.cut.symm,by rw [Tilt.via_via,show _∘_=id from funext g.cut.apply_symm_apply,u.via_id]⟩
 obtain ⟨v,hv⟩ : ∃ v,((g.deg (p.mark.app z)).tilt (u.via g.cut)).call r=wt A.unop*v:=
  ⟨_,(mul_div_cancel₀ _ (wt_pos A.unop).ne').symm⟩
 have w:wt A.unop*v*wt B.unop=wt (A ⊗ B).unop*v:=by erw [wt_tensor]; ring
 obtain ⟨y,k⟩:=compete h z u B r
 rw [hv,len_single,w,Tilt.via_via, ← p.zero_spec]
 refine g.bound_trans (p.mt_spec.mul z 0)
  (b := g.cut ∘ L B) (fun i => g.cut_left B i) _ _ _ ?_
 rw [← Tilt.via_via,bound_cut]
 exact fun x => ((g.bound_cut ..).mp hv.le y).trans (k x)
lemma steady (h:Stable S) (X Y:p.C):g.Steady X Y:=by
 revert X
 refine g.induct _ ?_ (fun s => Steady.left s)
 intro A
 revert Y
 exact g.induct _ (g.steady_single h A) (fun s _ _ => Steady.right s)
lemma generates':SplitGenerates (p.J ⋙ g.F):=by
 intro r start split sub Y
 obtain ⟨X,Z,i,q,m,e⟩:=g.generates Y
 apply sub i q m e
 clear i m
 induction X using g.induct with
 | a A => exact start A.unop
 | b s _ k ih ih' =>
   refine split (s.image g.F) ?_ ih ih'
   intro c
   obtain ⟨_,_,h⟩:=k c
   exact Subobject.MapsTo.comp h.fst h.inl
end Display
lemma assemble {P:H2.Places} {R:Rig} (S:HSystem P R) (h:Stable S):
  Nonempty (Assembly S):=by
 obtain ⟨p⟩:=seed S
 obtain ⟨g,⟨t⟩⟩:=Display.exists_tensor p
 let:=t.mon
 let:=t.sym
 let:=t.tex
 let:=t.mult
 let:=t.braid
 let ready:Ready g.scheme:={
  mul_left a _ _ _ k:=⟨p.mt.carry_left a k.hom,p.mt.carry_left a k.inv⟩
  distrib_left:=p.distrib_left
  base:=p.zero
  base_top:=g.base_top
  base_nonpos:=g.base_nonpos
  rat_iff:=g.rat_iff
  graph:=g.graph
  rect _ _ _ _ ha hb:=by
   rw [t.leftCut_eq,t.rightCut_eq]
   exact ((g.pair ..).cell ha hb).rect
  join _ _ _ _ ha hb:=by
   rw [t.leftCut_eq,t.rightCut_eq]
   exact ((g.pair ..).cell ha hb).join
  stable x Y u r:=by
   rw [funext (t.leftCut_eq Y)]
   exact g.steady h _ Y x u r
  variation:=g.variation }
 refine ⟨{
  C:=p.C
  ι:=p.J
  G:=g.G
  F:=g.F
  generates:=g.generates'
  D:=p.decor
  s:=g.scheme
  ready:=ready
  mark z:=p.mark.app z
  mark_zero A:=p.zero_spec (op A)
  shear _ _ _ k:=p.lower ((p.mark.carry ..).mpr k)
  tensor {A B} z w:=p.mt_spec.mul (A:=op A) (B:=op B) z w
  unit:=p.mt_spec.unit
  cut {A}:=(g.cut (A:=op A)).toEquiv
  carry_iff x f y:=(g.cut_carry (x:=y) (f:=f.op) (y:=x)).symm
  size_cut {A} x:=(g.size_cut (A:=op A) x).trans (by erw [mass,size_K] <;> rfl)
  cut_left := ?_
  cut_right := ?_
  rat_cut {A} z x:=g.rat_cut (A:=op A) z x
  degree_cut {A} z x _ h:=(g.deg_cut (A:=op A) z x).trans (pay_real z h) }⟩
 · intro A x B y e
   rw [t.leftCut_eq]
   have l:L (op B) (X:=op A) x=y:=
    core_injective (by erw [core_L]; exact Inds.val_injective e.symm)
   exact (congrArg g.cut l.symm).trans (g.cut_left (op B) x).push_eq.symm
 · intro A B x y e
   rw [t.rightCut_eq]
   have l:Rgt (op A) (Y:=op B) x=y:=
    core_injective (by erw [core_R]; exact Inds.val_injective e.symm)
   exact (congrArg g.cut l.symm).trans (g.cut_right (op A) x).push_eq.symm
end BSD.H.Bundles.Joint
end CurveBSD
end
end
namespace CurveBSD.BSD.H.Bundles
open H2
lemma assemble {P:H2.Places} {R:Rig} (S:HSystem P R) (h:Stable S):
  Nonempty (Assembly S):=by
 exact Joint.assemble S h
end CurveBSD.BSD.H.Bundles
