import Conjectures.Goldbach.Bsd386Dispersion.Volume077
import Conjectures.Goldbach.Bsd386Dispersion.Volume111
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {A B:Type}
namespace Stock
open scoped RealInnerProductSpace
variable {X Y:Stock F A} {e:Axis}
def Shade (X:Stock F A) (e:Axis) (P:Page) (d:Plane):Prop:=
 ∃ Z,Witness Z P d∧Continues Z e X
lemma Shade.cont {P d} (h:X.Shade e P d) (hc:X.Continues e Y):Y.Shade e P d:=by
 obtain ⟨Z,h,g⟩:=h; exact ⟨Z,h,g.trans hc⟩
lemma Shade.map {P d} (h:X.Shade e P d) (f:A → B):(X.map f).Shade e P d:=by
 obtain ⟨Z,h,g⟩:=h; exact ⟨_,h.map f,g.map f⟩
lemma Shade.same {P P' d d'} (h:X.Shade e P d)
  (he:P.place d=P'.place d'):X.Shade e P' d':=by
 obtain ⟨Z,⟨i,h⟩,g⟩:=h
 refine ⟨Z,⟨i,fun s => ?_⟩,g⟩
 rw [← P'.dilate_place (s i).coe_nonneg, ← he,P.dilate_place (s i).coe_nonneg]
 exact h s
def legDir (e:Axis) (i:Fin 7) (t σ:ℝ):Plane:=
 WithLp.toLp 2 (-t•e.val,PiLp.single 2 i σ)
lemma inner_legDir (e:Axis) (i:Fin 7) (t σ:ℝ) (q:Plane):
  ⟪legDir e i t σ,q⟫=σ*q.snd i-t*horizontal e q:=by
 rw [horizontal_fst,WithLp.prod_inner_apply,legDir]
 simp [real_inner_smul_left,EuclideanSpace.inner_single_left]
 ring
structure LegShade (X:Stock F A) (e:Axis) (i:Fin 7) (a:Fin 3) (t:ℝ):Prop where
 pos (P:Page) (h:(P i).pos=a):X.Shade e P (legDir e i t 1)
 neg (P:Page) (h:(P i).neg=a):X.Shade e P (legDir e i t (-1))
lemma LegShade.cont {i a t} (h:X.LegShade e i a t) (hc:X.Continues e Y):
  Y.LegShade e i a t:=
 ⟨fun P g => (h.pos P g).cont hc,fun P g => (h.neg P g).cont hc⟩
lemma LegShade.map {i a t} (h:X.LegShade e i a t) (f:A → B):
  (X.map f).LegShade e i a t:=
 ⟨fun P g => (h.pos P g).map f,fun P g => (h.neg P g).map f⟩
lemma Shade.leg {P i t} (h:X.Shade e P (legDir e i t 1)):
  X.LegShade e i (P i).pos t:=by
 constructor <;> intro P' hP <;> apply h.same <;> refine Space.ext rfl ?_ <;>
  apply PiLp.ext <;> intro j <;> by_cases he:j=i
 all_goals simp [legDir,he,TLine.place,hP]
private lemma through_triangle (X:Stock F A) {W:Config F A} {f:A → B} {P:Page} {x y:Plane}
  (hx:W.Holds (P.place x) f) (hy:W.Holds (P.place y) f) (z:Plane):
  X.through none (Obs.record (P.place z) f ::ₘ W)-X.through none W ≤
   (dist x z+dist y z-dist x y)/2*Real.log (Nat.card (X.map f).values):=by
 refine le_of_tendsto ((X.tendsto_through _ _).sub (X.tendsto_through _ _)) (.of_forall fun s => ?_)
 rw [Config.pull_cons,Obs.pull_record,Multiset.add_cons,sub_sub_sub_cancel_right]
 exact price_triangle none ((hx.pull X.sym).mono (Multiset.le_add_left ..))
  ((hy.pull X.sym).mono (Multiset.le_add_left ..)) z
private lemma add_record_le (X:Stock F A) (W:Config F A) (x:Point) (f:A → B):
  X.through none W≤X.through none (Obs.record x f ::ₘ W):=by
 refine le_of_tendsto_of_tendsto' (X.tendsto_through _ _) (X.tendsto_through _ _) (fun s => ?_)
 rw [Config.pull_cons,Obs.pull_record,Multiset.add_cons]
 exact sub_le_sub_right (price_le_record ..) _
private lemma side_pre (h:X.Ready e) (P:Page) (x:Plane) (f:A → B):
  X.entropy e.val ≤
   (X.through none ({Obs.record (P.place x) f}+{Obs.record e.val.place id}) -
    X.through none {Obs.record (P.place x) f}) +
   (1 + ‖x‖ - dist x (Base.plane e))/2*Real.log (Nat.card (X.map f).values):=by
 rw [sub_add_eq_add_sub,le_sub_iff_add_le',Multiset.singleton_add]
 have a:=h.free_shift none {Obs.record (P.place x) f} zero_le_one
 rw [one_smul,Config.shift_singleton,Obs.shift_record, ← P.place_add_ofBase,one_mul] at a
 rw [← a]
 refine (add_record_le X _ (P.place x) f).trans ?_
 rw [← sub_le_iff_le_add', ← Multiset.cons_zero,Multiset.cons_swap (Obs.record _ id),
  Multiset.cons_swap (Obs.record (P.place x) f)]
 have hx:dist x (x+Base.plane e)=1:=by simp [dist_eq_norm,e.property]
 have hy:dist (Base.plane e) (x+Base.plane e) = ‖x‖ := by simp [dist_eq_norm]
 rw [← congrArg₂ (· + ·) hx hy,Multiset.cons_zero]
 exact through_triangle X (Config.holds_record (by simp)) (by
  rw [P.place_ofBase]
  exact fun a b g => congrArg f (Config.holds_record (f:=id) (by simp [Base.place]) a b g)) _
private lemma cosine (d y : Plane) (hd : d ≠ 0) (s : ℝ) (hs : 0 ≤ s) :
  ‖s•d‖ - dist (s•d) y≤⟪d,y⟫ / ‖d‖ := by
 rw [norm_smul,Real.norm_of_nonneg hs,dist_eq_norm,le_div_iff₀ (norm_pos_iff.mpr hd)]
 have h:=real_inner_le_norm d (s•d-y)
 rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
 linarith
lemma side (X:Stock F A) (he:X.Ready e) (P:Page) (d:Plane) (hd:d≠0) (f:A → B):
  ∃ Y:Stock F A,Y.Ready e∧X.Continues e Y∧Y.height≤X.height ∧
   (Y.map f).Shade e P d ∧
   X.entropy e.val≤Y.entropy e.val +
    (1+⟪d,Base.plane e⟫ / ‖d‖)/2*Real.log (Nat.card (X.map f).values):=by
 let W:Config F A:={Obs.record (P.place d) f}
 refine ⟨_,ready_promote (X.adjoin W) e,(X.continues_adjoin W e).trans (continues_promote ..),
  (height_promote ..).trans (X.height_record ..), ?_, ?_⟩
 · exact ⟨_,X.witness_adjoin W P d f (by simp [W]),(continues_promote ..).map f⟩
 rw [entropy_promote]
 refine ge_of_tendsto ((X.tendsto_through_adjoin W {Obs.record e.val.place id} none).add_const _)
  (.of_forall fun s => ?_)
 have hw:W.dilate s={Obs.record (P.place ((s:ℝ)•d)) f}:=by
  simp [W,Config.dilate,Obs.record,Obs.dilate,Pose.dilate,P.dilate_place s.coe_nonneg]
 rw [hw]
 have hl:0≤Real.log (Nat.card (X.map f).values):=
  Real.log_nonneg (by exact_mod_cast Nat.card_pos)
 refine (side_pre he P ((s:ℝ)•d) f).trans ?_
 gcongr
 rw [add_sub_assoc]
 exact add_le_add le_rfl (cosine _ _ hd _ s.coe_nonneg)
namespace Side
def r (t:ℝ):ℝ:=(1-t/Real.sqrt (1+t^2))/2
lemma r_nonneg (t:ℝ):0≤r t:=by
 apply div_nonneg _ (by norm_num)
 refine sub_nonneg.mpr (div_le_one_of_le₀ ?_ (by positivity))
 exact Real.le_sqrt_of_sq_le (by linarith)
lemma r_le_inv {t:ℝ} (ht:0<t):r t≤t⁻¹:=by
 have h:t≤Real.sqrt (1+t^2):=Real.le_sqrt_of_sq_le (by linarith)
 have h':Real.sqrt (1+t^2)-t≤1:=
  sub_le_iff_le_add.mpr ((Real.sqrt_le_iff).mpr ⟨by positivity,by linarith⟩)
 calc
  r t≤1-t/Real.sqrt (1+t^2):=by
   have:=r_nonneg t
   unfold r at *; linarith
  _=(Real.sqrt (1+t^2)-t)/Real.sqrt (1+t^2):=by field_simp
  _≤t⁻¹:=by rw [← one_div]; gcongr
lemma r_neg (t:ℝ):r (-t)=1-r t:=by
 unfold r
 rw [neg_sq,neg_div]
 ring
private lemma r_lip_pos {x y:ℝ} (hx:0≤x) (h:x≤y):
  r x≤r y+(y-x)/2:=by
 have a:x/Real.sqrt (1+y^2)≤x/Real.sqrt (1+x^2):=by gcongr
 have b:(y-x)/Real.sqrt (1+y^2)≤y-x:=
  div_le_self (by linarith) (Real.le_sqrt_of_sq_le (by nlinarith))
 rw [sub_div] at b
 unfold r
 linarith
private lemma r_lip_neg {x y:ℝ} (hy:y≤0) (h:x≤y):
  r x≤r y+(y-x)/2:=by
 have:=r_lip_pos (neg_nonneg.mpr hy) (neg_le_neg h)
 rw [r_neg,r_neg] at this
 linarith
lemma r_lip {x y:ℝ} (h:x≤y):r x≤r y+(y-x)/2:=by
 rcases le_total 0 x with hx|hx
 · exact r_lip_pos hx h
 rcases le_total y 0 with hy|hy
 · exact r_lip_neg hy h
 linarith [r_lip_neg le_rfl hx,r_lip_pos le_rfl hy]
lemma r_pair (t:ℝ) {δ:ℝ} (h:0≤δ):
  r (t-δ)+r (-t-δ)≤1+δ:=by
 linarith [r_neg t,r_lip (sub_le_self t h),r_lip (sub_le_self (-t) h)]
end Side
open Side
lemma side_leg (X:Stock F A) (he:X.Ready e)
  (f:A → B) (i:Fin 7) (a:Fin 3) (t:ℝ):
  ∃ Y:Stock F A,Y.Ready e∧X.Continues e Y∧Y.height≤X.height ∧
   (Y.map f).LegShade e i a t ∧
   X.entropy e.val≤Y.entropy e.val+r t*Real.log (Nat.card (X.map f).values):=by
 obtain ⟨b,hb⟩:=exists_ne a
 let P:Page:=fun _ => ⟨a,b,hb.symm⟩
 have hnorm : ‖legDir e i t 1‖ = Real.sqrt (1+t^2):=by
  rw [WithLp.prod_norm_eq_of_L2,legDir]
  simp [norm_smul,e.property,add_comm]
 have hn:legDir e i t 1≠0:=norm_pos_iff.mp (by rw [hnorm]; positivity)
 obtain ⟨Y,hr,hc,hh,hs,h⟩:=X.side he P _ hn f
 refine ⟨Y,hr,hc,hh,hs.leg,?_⟩
 rw [inner_legDir,hnorm,horizontal_apply,real_inner_self_eq_norm_sq] at h
 simpa [Side.r,e.property,neg_div,sub_eq_add_neg] using h
def CompactShade (X:Stock F A) (e:Axis) (T:ℝ):Prop:=
 ∀ i a,X.LegShade e i a T
lemma CompactShade.cont {T} (h:X.CompactShade e T) (hc:X.Continues e Y):
  Y.CompactShade e T:=
 fun i a => (h i a).cont hc
lemma CompactShade.map {T} (h:X.CompactShade e T) (f:A → B):
  (X.map f).CompactShade e T:=
 fun i a => (h i a).map f
lemma side_compact (X:Stock F A) (he:X.Ready e) (f:A → B) (T:ℝ):
  ∃ Y:Stock F A,Y.Ready e∧X.Continues e Y∧Y.height≤X.height ∧
   (Y.map f).CompactShade e T ∧
   X.entropy e.val≤Y.entropy e.val +
    21*r T*Real.log (Nat.card (X.map f).values):=by
 suffices h : ∀ s:Finset (Fin 7×Fin 3), ∃ Y:Stock F A,
   Y.Ready e∧X.Continues e Y∧Y.height≤X.height ∧
   (∀ j∈s,(Y.map f).LegShade e j.1 j.2 T) ∧
   X.entropy e.val≤Y.entropy e.val +
    s.card*r T*Real.log (Nat.card (X.map f).values) by
  simpa [CompactShade,Finset.card_univ,show (7:ℝ)*3=21 by norm_num]
   using h Finset.univ
 intro s
 induction s using Finset.induction_on with
 | empty => exact ⟨X,he,.refl X e,le_rfl,by simp,by simp⟩
 | @insert j s hj ih =>
   obtain ⟨Y,yr,yc,yh,ys,yl⟩:=ih
   obtain ⟨Z,zr,zc,zh,zs,zl⟩:=Y.side_leg yr f j.1 j.2 T
   refine ⟨Z,zr,yc.trans zc,zh.trans yh,?_,?_⟩
   · intro k hk
     rcases Finset.mem_insert.mp hk with rfl|hk
     · exact zs
     · exact (ys k hk).cont (zc.map f)
   rw [(yc.map f).values] at zl
   rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
   linarith
private lemma side_both (X:Stock F A) (he:X.Ready e)
  (f:A → B) {M:ℝ} (hM:(Nat.card (X.map f).values:ℝ)≤M)
  (i:Fin 7) (a:Fin 3) (t T:ℝ):
  ∃ Y:Stock F A,Y.Ready e∧X.Continues e Y∧Y.height≤X.height ∧
   (Y.map f).LegShade e i a t∧(Y.map f).CompactShade e T ∧
   X.entropy e.val≤Y.entropy e.val+(r t+21*r T)*Real.log M:=by
 obtain ⟨Y,yr,yc,yh,ys,yl⟩:=X.side_leg he f i a t
 obtain ⟨Z,zr,zc,zh,zs,zl⟩:=Y.side_compact yr f T
 refine ⟨Z,zr,yc.trans zc,zh.trans yh,ys.cont (zc.map f),zs,?_⟩
 rw [(yc.map f).values] at zl
 have h:0≤r t+21*r T:=add_nonneg (r_nonneg _) (mul_nonneg (by norm_num) (r_nonneg _))
 linarith [mul_le_mul_of_nonneg_left
  (Real.log_le_log (by exact_mod_cast Nat.card_pos) hM) h]
namespace Side
variable {b β:ℝ}
def window (b β:ℝ):=10000*(1+Real.log b)/β^2
lemma window_pos (hb:1≤b) (hβ:0<β):0<window b β:=by
 have:=Real.log_nonneg hb
 unfold window; positivity
private lemma cost (hb:1≤b) (hβ:0<β) (hu:β≤1)
  {M:ℝ} (hM:0<M) (h:M≤15*b/β):
  43*(window b β)⁻¹*Real.log M≤β/2:=by
 have bpos:0<b:=by linarith
 have l:=Real.log_nonneg hb
 have l':Real.log M≤15/β+Real.log b:=by
  refine (Real.log_le_log hM h).trans ?_
  rw [mul_div_right_comm,Real.log_mul (by positivity) bpos.ne']
  gcongr
  exact Real.log_le_self (by positivity)
 rw [mul_right_comm, ← div_eq_mul_inv,div_le_iff₀ (window_pos hb hβ)]
 refine (mul_le_mul_of_nonneg_left l' (by norm_num)).trans ?_
 unfold window
 field_simp
 nlinarith
end Side
lemma card_int_le (X:Stock F A) (f:A → ℤ) (lo hi:ℝ)
  (h : ∀ x∈X.values,lo≤f x∧(f x:ℝ)≤hi):
  (Nat.card (X.map f).values:ℝ)≤hi-lo+1:=by
 have sub:(X.map f).values⊆(Finset.Icc ⌈lo⌉ ⌊hi⌋ : Set ℤ):=by
  rw [values_map]
  rintro _ ⟨x,hx,rfl⟩
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (h x hx).1,Int.le_floor.mpr (h x hx).2⟩
 obtain ⟨x,hx⟩:=(X.map f).nonempty_values
 obtain ⟨a,b⟩:=Finset.mem_Icc.mp (sub hx)
 have p:_≤Nat.card (Finset.Icc ⌈lo⌉ ⌊hi⌋):=
  Nat.card_le_card_of_injective _ (Set.inclusion_injective sub)
 rw [Nat.card_eq_finsetCard] at p
 replace p:(Nat.card (X.map f).values:ℤ) ≤ ⌊hi⌋ + 1 - ⌈lo⌉ :=
  (Int.ofNat_le.mpr p).trans_eq (Int.card_Icc_of_le _ _ (by omega))
 replace p:=(Int.cast_le (R:=ℝ)).mpr p
 push_cast at p
 linarith [Int.floor_le hi,Int.le_ceil lo]
variable {b β:ℝ}
lemma with_pad (X : Stock F A) (e : Axis) (m : ℕ) (hm : 0 < m) :
  ∃ Y:Stock F (A×ℤ),Y.Ready e∧X.Continues e (Y.map Prod.fst) ∧
   Y.height≤X.height ∧
   Y.entropy e.val=X.entropy e.val+Real.log m ∧
   ∀ y ∈ Y.values, 0 ≤ y.2 ∧ y.2 < m := by
 have:NeZero m:=⟨hm.ne'⟩
 let D:=X.prod (full F (Fin m))
 let f:A×Fin m → A×ℤ:=Prod.map id fun i => i.val
 have hf:Function.Injective f:=Function.injective_id.prodMap
  (Int.ofNat_injective.comp Fin.val_injective)
 refine ⟨(D.map f).promote e,ready_promote .., ?_, ?_, ?_, ?_⟩
 · exact (X.continues_prod_left _ e).trans (((D.map f).continues_promote e).map Prod.fst)
 · refine (height_promote ..).trans ((D.height_map f).trans ?_)
   simpa [height_full] using X.height_prod (full F (Fin m))
 · rw [entropy_promote,entropy_map_eq _ _ hf.injOn]
   simp [D,entropy_prod,entropy_full,e.property]
 · rw [values_promote,values_map]
   rintro _ ⟨⟨x,i⟩,_,rfl⟩
   exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr i.isLt⟩
private lemma pad_cost (hb:1≤b) (hβ:0<β) (hu:β≤1):
  ∃ m : ℕ, 0 < m ∧ (m : ℝ) + 2*b ≤ 20*b/β ∧
   (1+43*(window b β)⁻¹)*Real.log (m+2*b)≤Real.log m+β:=by
 let m := ⌈10*b/β⌉₊
 have bp:0<b:=by linarith
 have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
 have mp:0<(m:ℝ):=by exact_mod_cast hm
 have mh:(m:ℝ)+2*b≤15*b/β:=by
  have a:(m:ℝ)<10*b/β+1:=Nat.ceil_lt_add_one (by positivity)
  refine (add_le_add a.le le_rfl).trans ?_
  field_simp
  nlinarith
 refine ⟨m,hm,mh.trans (by gcongr; norm_num), ?_⟩
 have h:=Side.cost hb hβ hu (by positivity) mh
 have l:Real.log (m+2*b)-Real.log m≤β/2:=by
  rw [← Real.log_div (by positivity) mp.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  have ml:10*b≤(m:ℝ)*β:=(div_le_iff₀ hβ).mp (Nat.le_ceil _)
  field_simp
  linarith
 linarith
private lemma pair_cost (t T M:ℝ) (hT:0<T) (hM:1≤M):
  (r (t-T⁻¹)+21*r T)*Real.log M +
   (r (-t-T⁻¹)+21*r T)*Real.log M ≤
   (1+43*T⁻¹)*Real.log M:=by
 rw [← add_mul]
 refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hM)
 linarith [r_pair t (inv_nonneg.mpr hT.le),r_le_inv hT]
lemma slope_split (X:Stock F A) (e:Axis) (f:A → ℤ)
  (hb:1≤b) (hf : ∀ x∈X.values, |(f x:ℝ)| ≤ b)
  (hβ:0<β) (hu:β≤1)
  (i:Fin 7) (L:TLine) (t:ℝ):
  let T:=window b β
  let g:=fun y:A×ℤ => f y.1-y.2
  ∃ Y:Stock F (A×ℤ),Y.Ready e∧X.Continues e (Y.map Prod.fst) ∧
   Y.height≤X.height ∧
   X.entropy e.val≤Y.entropy e.val+β ∧
   (∀ y∈Y.values, |(y.2:ℝ)| ≤ 20*b/β ∧ |(g y:ℝ)| ≤ 20*b/β) ∧
   (Y.map Prod.snd).CompactShade e T∧(Y.map g).CompactShade e T ∧
   (Y.map Prod.snd).LegShade e i L.pos (t-T⁻¹) ∧
   (Y.map g).LegShade e i L.neg (-t-T⁻¹):=by
 intro T g
 obtain ⟨m,mp,mh,ml⟩:=pad_cost hb hβ hu
 obtain ⟨W,wr,wc,wh,we,wv⟩:=X.with_pad e m mp
 have w₁ : ∀ y ∈ W.values, 0 ≤ (y.2 : ℝ) ∧ (y.2 : ℝ) ≤ m - 1 := by
  intro y hy
  exact ⟨by exact_mod_cast (wv y hy).1,by exact_mod_cast Int.le_sub_one_of_lt (wv y hy).2⟩
 have w₂ : ∀ y∈W.values, -(m-1)-b≤(g y:ℝ)∧(g y:ℝ)≤b:=by
  intro y hy
  have hy':y.1∈X.values:=by rw [← wc.values,values_map]; exact ⟨y,hy,rfl⟩
  obtain ⟨a,a'⟩:=abs_le.mp (hf y.1 hy')
  obtain ⟨d,d'⟩:=w₁ y hy
  rw [show (g y:ℝ)=f y.1-y.2 from Int.cast_sub ..]
  constructor <;> linarith only [a,a',d,d']
 have h₁ : (Nat.card (W.map Prod.snd).values : ℝ) ≤ m + 2*b :=
  (W.card_int_le _ _ _ w₁).trans (by linarith only [hb])
 obtain ⟨V,vr,vc,vh,vs,vk,vl⟩:=side_both W wr _ h₁ i L.pos (t-T⁻¹) T
 have h₂ : (Nat.card (V.map g).values : ℝ) ≤ m + 2*b := by
  rw [(vc.map g).values]
  exact (W.card_int_le _ _ _ w₂).trans_eq (by ring)
 obtain ⟨Y,yr,yc,yh,ys,yk,yl⟩:=side_both V vr _ h₂ i L.neg (-t-T⁻¹) T
 have mp' : (0:ℝ) < m := by exact_mod_cast mp
 refine ⟨Y,yr,wc.trans ((vc.trans yc).map _),yh.trans (vh.trans wh),?_,?_,
  vk.cont (yc.map _),yk,vs.cont (yc.map _),ys⟩
 · have p:=pair_cost t T (m+2*b) (window_pos hb hβ) (by linarith only [hb,mp'])
   change (1+43*T⁻¹)*_≤_ at ml
   linarith only [we,vl,yl,p,ml]
 rw [yc.values,vc.values]
 intro y hy
 obtain ⟨a,a'⟩:=w₁ y hy
 obtain ⟨d,d'⟩:=w₂ y hy
 rw [abs_le,abs_le]
 constructor <;> constructor <;> linarith only [mh,a,a',d,d',hb,mp']
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
 {A B:Type}
def Sensor.here (s:Sensor F B) (f:A → B) (r:ℝ≥0):Obs F A:=
 (⟨_,f, .ink s⟩,⟨0,r⟩)
lemma Sensor.here_dilate (s:Sensor F B) (f:A → B) (r:ℝ≥0):
  Config.dilate r {s.here f 1}={s.here f r}:=by
 simp [Config.dilate,Obs.dilate,Pose.dilate,Sensor.here]
 refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp
namespace Stock
variable (X:Stock F A) (f:A → B) (s:Sensor F B)
def install:Stock F A:=
 (X.adjoin {s.here f 1}).promote s.axis
lemma ready_install:(X.install f s).Ready s.axis:=
 ready_promote ..
lemma continues_install:X.Continues s.axis (X.install f s):=
 (X.continues_adjoin _ _).trans (continues_promote ..)
def installTariff:Scheme F B → ℝ:=
 X.tariff (s.here f 1) 0
lemma isTariff_install:IsTariff (X.installTariff f s):=
 X.isTariff _ _
lemma install_adm:s.Admissible (X.installTariff f s):=
 X.isTariff_install f s _
lemma bill_here:X.bill {s.here f 1}=s.charge (X.installTariff f s):=by
 rw [bill_singleton,chargeObs,ite_eq_right (by simp [Sensor.here])]
 rfl
lemma installTariff_ink (s':Sensor F B):
  X.installTariff f s (.ink s') =
   X.through none {s'.here f 1}-X.through none {s.here f 1}:=by
 simp [installTariff,tariff,Sensor.here,Obs.change]
lemma mul_installTariff (r:ℝ≥0) (s':Sensor F B):
  (r:ℝ)*X.installTariff f s (.ink s') =
   X.through none {s'.here f r}-X.through none {s.here f r}:=by
 rw [installTariff_ink,mul_sub, ← through_dilate, ← through_dilate,
  Sensor.here_dilate,Sensor.here_dilate]
lemma height_install:
  (X.install f s).height≤X.height+s.charge (X.installTariff f s):=by
 rw [← bill_here]
 exact (height_promote ..).trans (X.height_adjoin _)
def installGain (v:FPlace F):ℝ:=
 (X.adjoin {s.here f 1}).state.gap (.full v)-X.state.gap (.full v)
lemma le_installGain (v:FPlace F) (r:ℝ≥0):
  X.through none {s.here f r}-X.through (some (.full v)) {s.here f r} ≤
   X.installGain f s v:=by
 rw [← Sensor.here_dilate]
 exact X.le_gap_adjoin _ _ _
lemma installGain_nonneg (v:FPlace F):0≤X.installGain f s v:=
 (sub_nonneg.mpr (X.through_le_global ..)).trans (X.le_installGain f s v 1)
lemma height_install_le (V:Finset (FPlace F)):
  (X.install f s).height≤X.height+s.charge (X.installTariff f s) -
   ∑ v∈V,wf v*X.installGain f s v:=by
 rw [← bill_here]
 exact (height_promote ..).trans (X.height_bill ..)
private def copyAt (r:ℝ≥0):ℝ:=
 X.through none (Obs.record (Base.place s.axis.val) id ::ₘ {s.here f r}) -
 X.through none {s.here f r}
private lemma tendsto_copyAt:
  Tendsto (X.copyAt f s) Scales.high
   (𝓝 ((X.install f s).entropy s.axis.val)):=by
 rw [install,entropy_promote,entropy]
 refine (X.tendsto_through_adjoin {s.here f 1} _ none).congr (fun r => ?_)
 rw [Sensor.here_dilate,add_comm]
 rfl
private lemma move (r:ℝ≥0) (hr:0<r) (z:s.I → ℝ)
  (hz : ∀ i,0≤z i) (hx : ∀ i, -(z i)/(r:ℝ)∈(s.band i).interval):
  let e:=s.axis.val
  let s':={s with band:=fun i => (s.band i).grow (-(z i)/r)}
  let rec0:Obs F A:=Obs.record (Base.place e) id
  X.through none (rec0 ::ₘ Config.shift e {s'.here f r}) ≤
   X.through none (rec0 ::ₘ {s.here f r}) + ∑ i,(s.band i).spread (z i):=by
 intro e s' rec0
 apply le_of_tendsto_of_tendsto (X.tendsto_through ..)
  ((X.tendsto_through ..).add_const _)
 filter_upwards with scales
 let y:=Base.place e
 let f':=f∘X.sym
 let rec1:Obs F X.Label:=rec0.pull X.sym
 let V:=X.state.eval scales
 let o':Obs F X.Label:=(⟨_,f', .ink s'⟩,⟨y,r⟩)
 have mul:=price_sensor_move none (rec1 ::ₘ V) f' s z r hr hz hx
 change price none (o' ::ₘ rec1 ::ₘ V) ≤
  price none (Obs.record y f' ::ₘ s.here f' r ::ₘ rec1 ::ₘ V)+_ at mul
 have hy:Config.Holds (rec1 ::ₘ V) y X.sym:=
  Config.holds_record (Multiset.mem_cons_self rec1 V)
 have hy':Config.Holds (rec1 ::ₘ V) y f':=fun _ _ a => congrArg f (hy _ _ a)
 rw [(hy'.cons _).price_record] at mul
 have eo:((s'.here f r).shift e).pull X.sym=o':=by
  have:Space.map (· + e) (0:Point)=y:=by refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp [y]
  simp [Obs.shift,Pose.shift,Sensor.here,this,o',Obs.pull,Look.pull,f']
 rw [Config.shift_singleton,Config.pull_cons,Config.pull_cons,
  Config.pull_singleton,Config.pull_singleton,eo]
 have perm (o:Obs F X.Label):V+(rec1 ::ₘ {o})=o ::ₘ rec1 ::ₘ V:=by
  rw [add_comm,Multiset.cons_add,Multiset.singleton_add,Multiset.cons_swap]
 rw [perm,perm,sub_add_eq_add_sub,sub_le_sub_iff_right]
 exact mul
private lemma move' (h:X.Ready s.axis)
  (r:ℝ≥0) (hr:0<r) (z:s.I → ℝ)
  (hz : ∀ i,0≤z i) (hx : ∀ i, -(z i)/(r:ℝ)∈(s.band i).interval):
  let s':={s with band:=fun i => (s.band i).grow (-(z i)/r)}
  X.entropy s.axis.val-X.copyAt f s r ≤
   ∑ i,(s.band i).spread (z i)-(r:ℝ)*X.installTariff f s (.ink s'):=by
 intro s'
 have a:=X.move f s r hr z hz hx
 have b:=h.free_shift none {s'.here f r} zero_le_one
 rw [one_smul,one_mul] at b
 dsimp only at a
 rw [b] at a
 rw [X.mul_installTariff,copyAt]
 linarith only [a]
lemma entropy_install (h:X.Ready s.axis):
  X.entropy s.axis.val-(X.install f s).entropy s.axis.val ≤
   ∑ i,(s.band i).len:=by
 apply le_of_tendsto (tendsto_const_nhds.sub (X.tendsto_copyAt f s))
 filter_upwards [Scales.high_le (eventually_gt_atTop 0)] with r hr
 simpa [installTariff_ink] using
  X.move' f s h r hr (fun _ => 0) (fun _ => le_rfl) (by simp [Band.zero_mem])
lemma entropy_install_band (h:X.Ready s.axis)
  (i:s.I) {z:ℝ} (hz:0≤z):
  X.entropy s.axis.val-(X.install f s).entropy s.axis.val ≤
   (∑ j,(s.band j).len) +
   ((s.band i).spread z-(s.band i).len) +
   z*s.actMinus (X.installTariff f s) i:=by
 classical
 let zs (j:s.I):=if j=i then z else 0
 have zs_nonneg (j):0≤zs j:=by unfold zs; split <;> positivity
 have sum:(∑ j,(s.band j).spread (zs j)) =
   (∑ j,(s.band j).len)+((s.band i).spread z-(s.band i).len):=by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [zs]
  · intro j _ e; simp [zs,e]
  · simp
 rw [← sum]
 have tend:Tendsto (fun r:ℝ≥0 => -z/(r:ℝ)) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
 apply le_of_tendsto (tendsto_const_nhds.sub (X.tendsto_copyAt f s))
 apply Scales.high_le
 filter_upwards [eventually_gt_atTop 0,tend.eventually (s.band i).interval_mem]
  with r hr hx
 have shave:{s with band:=fun j => (s.band j).grow (-(zs j)/r)} =
   s.grow i (-z/(r:ℝ)):=by
  unfold Sensor.grow
  congr 1
  funext j; by_cases e:j=i <;> simp [zs,e]
 refine (X.move' f s h r hr zs zs_nonneg (fun j => ?_)).trans ?_
 · by_cases e:j=i <;> simp [zs,e,Band.zero_mem]
   exact hx
 rw [shave]
 have a:=(X.install_adm f s).support i hx
 rw [X.installTariff_ink f s s,sub_self,sub_zero,Sensor.resp,div_mul_eq_mul_div,
  div_le_iff₀' (NNReal.coe_pos.mpr hr),neg_mul] at a
 linarith only [a]
lemma entropy_install_a (h:X.Ready s.axis) (i:s.I):
  X.entropy s.axis.val-(X.install f s).entropy s.axis.val ≤
   (∑ j,(s.band j).len) -
    (s.band i).a*((s.band i).mass-s.actMinus (X.installTariff f s) i):=by
 have k:=X.entropy_install_band f s h i (s.band i).pos.le
 rw [Band.spread_a] at k
 linarith only [k]
lemma entropy_install_single (h:X.Ready s.axis) [Subsingleton s.I] (i:s.I):
  X.entropy s.axis.val-(X.install f s).entropy s.axis.val ≤
   (s.band i).b*s.actMinus (X.installTariff f s) i:=by
 have k:=X.entropy_install_band f s h i (s.band i).pos_b.le
 rw [Band.spread_b,Fintype.sum_subsingleton _ i] at k
 linarith only [k]
lemma tendsto_shave (i:s.I) {z:ℝ} (hz:0<z):
  Tendsto (fun r:ℝ≥0 =>
   X.through none {s.here f r} -
   X.through none {(s.grow i (-z/(r:ℝ))).here f r})
   atTop (𝓝 (z*s.actMinus (X.installTariff f s) i)):=by
 have tend:Tendsto (fun r:ℝ≥0 => -z/(r:ℝ)) atTop (𝓝[<] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with r hr using
   div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (NNReal.coe_pos.mpr hr)
 refine ((((X.install_adm f s).tendsto_actMinus i).comp tend).const_mul z).congr ?_
 intro r
 dsimp only [Function.comp_apply,Sensor.resp]
 rw [X.installTariff_ink f s s,sub_self,sub_zero,
  div_div_eq_mul_div,div_neg,mul_neg,mul_div_cancel₀ _ hz.ne',
  mul_comm _ (r:ℝ),X.mul_installTariff,neg_sub]
lemma le_installGain_of_compare (v:FPlace F) (i:s.I)
  (δ:ℝ≥0) {z:ℝ} (hz:0<z)
  (h : ∀ᶠ r:ℝ≥0 in atTop,
   X.through (some (.full v)) {s.here f (δ*r)} ≤
    δ*X.through (some (.full v)) {(s.grow i (-z/(r:ℝ))).here f r}):
  (δ:ℝ)*z*s.actMinus (X.installTariff f s) i≤X.installGain f s v:=by
 rw [mul_assoc]
 apply le_of_tendsto ((X.tendsto_shave f s i hz).const_mul _)
 filter_upwards [h] with r hr
 refine le_trans ?_ (X.le_installGain f s v (δ*r))
 rw [mul_sub]
 apply sub_le_sub _ (hr.trans (mul_le_mul_of_nonneg_left
  (X.through_le_global ..) δ.coe_nonneg))
 rw [← Sensor.here_dilate s f r, ← Sensor.here_dilate s f (δ*r),
  through_dilate,through_dilate,NNReal.coe_mul,mul_assoc]
lemma le_installGain_of_compare_all (v:FPlace F) (i:s.I)
  {d:ℝ} (hd:0≤d)
  (h : ∀ δ:ℝ≥0,0<(δ:ℝ) → (δ:ℝ)<1 → ∀ z:ℝ,0<z →
   (δ:ℝ)*z=(1-(δ:ℝ))*d →
   ∀ᶠ r:ℝ≥0 in atTop,
    X.through (some (.full v)) {s.here f (δ*r)} ≤
     δ*X.through (some (.full v)) {(s.grow i (-z/(r:ℝ))).here f r}):
  d*s.actMinus (X.installTariff f s) i≤X.installGain f s v:=by
 obtain rfl | hd:=hd.eq_or_lt
 · simpa using X.installGain_nonneg f s v
 have tend:Tendsto (fun t:ℝ => (1-t)*d) (𝓝[>] 0) (𝓝 d):=by
  have t0:Tendsto (fun t:ℝ => t) (𝓝[>] 0) (𝓝 0):=
   tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub t0).mul_const d
 apply le_of_tendsto (tend.mul_const _)
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
   (gt_mem_nhds zero_lt_one)] with t ht ht'
 let δ:ℝ≥0:=⟨t,(show 0<t from ht).le⟩
 let z:=(1-t)*d/t
 have hz:0<z:=div_pos (mul_pos (sub_pos.mpr ht') hd) ht
 have e:(δ:ℝ)*z=(1-t)*d:=mul_div_cancel₀ _ (show 0<t from ht).ne'
 rw [← e]
 exact X.le_installGain_of_compare f s v i δ hz (h δ ht ht' z hz e)
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open scoped RealInnerProductSpace
def Straight (d:Base) (x:Scales → Base):Prop:=
 Tendsto (fun s => ‖d‖ * ‖x s‖ - ⟪d,x s⟫) Scales.lex (𝓝 0)
namespace Straight
variable {d:Base}
lemma self (d:Base):Straight d (fun _ => d):=by
 simp [Straight,sq]
private lemma slide {d:Base} (hd:d≠0) (v:Base):
  Tendsto (fun r:ℝ => ‖d‖ * ‖r•d+v‖ - ⟪d,r•d+v⟫) atTop (𝓝 0):=by
 let bot (r:ℝ) := ‖d‖ * ‖r•d+v‖ + ⟪d,r•d+v⟫
 have lim:Tendsto bot atTop atTop:=by
  refine tendsto_atTop_mono (fun r => le_add_of_nonneg_left
   (mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_
  simp_rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  exact tendsto_atTop_add_const_right _ _
   (tendsto_id.atTop_mul_const (sq_pos_of_pos (norm_pos_iff.mpr hd)))
 apply (lim.const_div_atTop (‖d‖^2 * ‖v‖^2-⟪d,v⟫^2)).congr'
 filter_upwards [lim.eventually (eventually_gt_atTop 0)] with r hr
 refine (div_eq_iff hr.ne').mpr ?_
 rw [mul_comm _ (bot r)]
 unfold bot
 rw [← sq_sub_sq,mul_pow,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,
  sq_abs,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
  real_inner_smul_left]
 ring
lemma ray (hd:d≠0) (i:ℕ) (v:Base):
  Straight d (fun s => (s i:ℝ)•d+v):=
 (slide hd v).comp (NNReal.tendsto_coe_atTop.mpr (Scales.lex_atTop i))
open Scales in
lemma lead_mul (hd:d≠0) (u:Coeff Base) (b:ℕ) (hs:u.Supp (Set.Ici b))
  {a:ℝ} (ha:0<a) (hu:u b=a•d) (v:Base):
  Straight d (fun s => u.eval s+v):=by
 refine (lex_splice (b+1)).combine (.of_forall fun t => ?_) tendsto_const_nhds
 refine ((slide hd (u.eval (pad (b+1) (drop (b+1) t))+v)).comp
  ((NNReal.tendsto_coe_atTop.mpr (lex_atTop b)).atTop_mul_const ha)).congr fun s => ?_
 have hu':u.eval (clip (b+1) s)=u.eval (s b•Pi.single b 1):=
  hs.dep fun i hi => by
   change b ≤ i at hi
   rcases eq_or_lt_of_le hi with rfl|g
   · simp [clip,splice]
   simp [clip,splice,show ¬ i<b+1 by omega,g.ne']
 simp only [Function.comp_apply,splice_eq,Coeff.eval_plus,hu',Coeff.eval_times,
  Coeff.eval_unit,hu,NNReal.smul_def,smul_smul,add_assoc]
lemma lead (hd:d≠0) (u:Coeff Base) (b:ℕ) (hs:u.Supp (Set.Ici b))
  (hu:u b=d) (v:Base):
  Straight d (fun s => u.eval s+v):=
 lead_mul hd u b hs zero_lt_one (by simpa) v
lemma excess (hd:d≠0) {x y:Scales → Base}
  (hx:Straight d x) (hy:Straight d y):
  Tendsto (fun s => ‖x s‖ + ‖y s‖ - ‖x s+y s‖) Scales.lex (𝓝 0):=by
 have h:=((show Tendsto _ _ _ from hx).add hy).div_const ‖d‖
 rw [zero_add,zero_div] at h
 refine squeeze_zero (fun _ => sub_nonneg.mpr (norm_add_le ..)) (fun s => ?_) h
 apply (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr
 have:=real_inner_le_norm d (x s+y s)
 rw [inner_add_right] at this
 linarith
lemma price [Finite Λ] [Nonempty Λ] (c:Channel F) (W:Scales → Config F Λ)
  (f:Λ → A) (x y z:Scales → Base)
  (hx : ∀ s,(W s).Holds (x s).place f) (hy : ∀ s,(W s).Holds (y s).place f)
  (hd:d≠0) (h₁:Straight d (fun s => z s-x s)) (h₂:Straight d (fun s => y s-z s)):
  Tendsto (fun s => price c (Obs.record (z s).place f ::ₘ W s)-price c (W s))
   Scales.lex (𝓝 0):=by
 have h:=((excess hd h₁ h₂).div_const 2).mul_const (Real.log (Nat.card (Set.range f)))
 rw [zero_div,zero_mul] at h
 refine squeeze_zero (fun _ => sub_nonneg.mpr (price_le_record ..)) (fun s => ?_) h
 have place (v:Base):(default:Page).place (Base.plane v)=v.place:=by
  simp [Base.place,Base.plane]
 have g:=price_triangle c (P:=default) (x:=Base.plane (x s)) (y:=Base.plane (y s))
  ((place _).symm ▸ hx s) ((place _).symm ▸ hy s) (Base.plane (z s))
 simp only [place,Base.plane.dist_map] at g
 rw [dist_comm (x s) (z s),dist_comm (x s) (y s),dist_eq_norm,dist_eq_norm,
  dist_eq_norm] at g
 rwa [show z s-x s+(y s-z s)=y s-x s by abel]
end Straight
lemma Stock.free_opposite (X:Stock F A) (d v:Base) (hd:d≠0)
  (h:X.entropy d=0) (h':X.entropy (-d)=0):X.entropy v=0:=by
 obtain ⟨Y,-,he,-,-,g⟩:=X.enforce_all (fun b:Bool => if b then d else -d)
  (by rintro (_|_); exact h'; exact h)
 obtain ⟨i,hi⟩:=(show Y.Also (-d) from g false)
 obtain ⟨j,hj⟩:=(show Y.Also d from g true)
 rw [← he]
 apply tendsto_nhds_unique (Y.tendsto_through _ _)
 have p:=Straight.price none Y.state.eval Y.sym
  (fun s => (s i:ℝ) • -d) (fun s => (s j:ℝ)•d) (fun _ => v)
  ?_ ?_ hd ?_ ?_
 · have E (W:Config F Y.Label) (o):W+{o}=o ::ₘ W:=by rw [add_comm,Multiset.singleton_add]
   simpa [E] using p
 · intro s
   specialize hi s
   have g (w:Base):(default:Page).place (Base.plane w)=w.place:=by simp [Base.place,Base.plane]
   rwa [← g,map_smul]
 · intro s
   specialize hj s
   have g (w:Base):(default:Page).place (Base.plane w)=w.place:=by simp [Base.place,Base.plane]
   rwa [← g,map_smul]
 · simpa [add_comm] using Straight.ray hd i v
 · simpa [sub_eq_add_neg] using Straight.ray hd j (-v)
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Set Scales
namespace Coeff
variable {V W:Type*} [AddCommGroup V] [AddCommGroup W] {J:Set ℕ}
lemma Supp.sub {u v:Coeff V} (h:u.Supp J) (g:v.Supp J):
  Supp (u-v) J:=by simpa only [sub_eq_add_neg] using h.add g.neg
@[simp] lemma eval_sub [Module ℝ≥0 V] (u v:Coeff V) (s):
  eval (u-v) s=u.eval s-v.eval s:=by simp [sub_eq_add_neg]
variable [Module ℝ V] [Module ℝ W]
def lin (f:V →ₗ[ℝ] W) (u:Coeff V):Coeff W:=
 u.mapRange f (map_zero _)
@[simp] lemma lin_apply (f:V →ₗ[ℝ] W) (u:Coeff V) (i):u.lin f i=f (u i):=rfl
lemma Supp.lin {u:Coeff V} (h:u.Supp J) (f:V →ₗ[ℝ] W):
  (u.lin f).Supp J:=fun i hi => by simp [h i hi]
@[simp] lemma eval_lin (f:V →ₗ[ℝ] W) (u:Coeff V) (s):
  (u.lin f).eval s=f (u.eval s):=by
 rw [eval,lin,Finsupp.sum_mapRange_index (by simp)]
 simp [eval,Finsupp.sum,NNReal.smul_def]
lemma exists_fork [FiniteDimensional ℝ V] (n:ℕ) (v w:V):
  ∃ u:Coeff V,u.Supp (Ici n)∧u n=v∧u (n+1)=w∧Function.Surjective u.eval:=by
 let b:=Module.finBasis ℝ V
 let ι:=Fin (Module.finrank ℝ V)×Bool
 let k:ι ↪ ℕ:=⟨fun i => n+2+Encodable.encode i,
  fun _ _ h => Encodable.encode_injective (Nat.add_left_cancel h)⟩
 let xs:ι →₀ V:=Finsupp.equivFunOnFinite.symm fun i => if i.2 then b i.1 else -b i.1
 have hk (i):n+2≤k i:=Nat.le_add_right ..
 have hz (i) (hi:i<n+2):xs.embDomain k i=0:=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨i,rfl⟩; exact hi.not_ge (hk i))
 let u:Coeff V:=xs.embDomain k+Finsupp.single n v+Finsupp.single (n+1) w
 refine ⟨u,Supp.add (Supp.add (fun i hi => hz i (by simp at hi; omega)) (supp_single (Set.mem_Ici.mpr le_rfl) _))
  (supp_single (Nat.le_succ n) _), ?_, ?_, ?_⟩
 · simp [u,hz]
 · simp [u,hz]
 have hu (i:ι):u (k i)=if i.2 then b i.1 else -b i.1:=by
  have:=hk i
  simp [u,xs,show n≠k i by omega,show n+1≠k i by omega]
 let L:Scales →ₗ[ℝ≥0] V:=⟨⟨u.eval,u.eval_plus⟩,u.eval_times⟩
 have he (i:ι):(if i.2 then b i.1 else -b i.1)∈LinearMap.range L:=
  ⟨_,(u.eval_unit (k i)).trans (hu i)⟩
 intro x
 change x∈LinearMap.range L
 rw [← b.sum_repr x]
 refine Submodule.sum_mem _ (fun i _ => ?_)
 generalize b.repr x i=r
 rcases le_total 0 r with h|h
 · exact Submodule.smul_mem _ (⟨r,h⟩:ℝ≥0) (he (i,true))
 rw [← neg_smul_neg]
 exact Submodule.smul_mem _ (⟨-r,by simpa⟩:ℝ≥0) (he (i,false))
lemma Supp.eval_two {u:Coeff V} {n:ℕ} (h:u.Supp (Ici n)) {s:Scales}
  (hs:First (n+2) s):
  u.eval s=(s n:ℝ)•u n+(s (n+1):ℝ)•u (n+1):=by
 have:u.eval s=u.eval (s n•Pi.single n 1+s (n+1)•Pi.single (n+1) 1):=
  h.dep fun i (hi : n ≤ i) => by
   simp only [Pi.add_apply,Pi.smul_apply,Pi.single_apply]
   split_ifs with g g' g'
   · omega
   · simp [g]
   · simp [g']
   · simp [hs i (by omega)]
 rw [this,eval_plus,eval_times,eval_times,eval_unit,eval_unit]
 rfl
end Coeff
namespace Stock
structure Fork (X:Stock F A) (e:Axis) (f:A → B) (v:Base) where
 joint:Coeff (Base×ℝ)
 bound:ℕ
 after:X.bound<bound
 low:joint.Supp (Ici X.bound)
 high:joint.Supp (Iio bound)
 here:joint X.bound=(e.val,1)
 next:joint (X.bound+1)=(e.val-v,1)
 surj:Function.Surjective joint.eval
end Stock
namespace Stock
variable {X:Stock F A} {e:Axis} {f:A → B} {v:Base}
namespace Fork
variable (p:Fork X e f v)
instance:Nonempty (Fork X e f v):=by
 obtain ⟨u,lo,a,b,g⟩:=Coeff.exists_fork X.bound (e.val,(1:ℝ)) (e.val-v,1)
 obtain ⟨n,h⟩:=u.exists_supp
 exact ⟨⟨u,max n (X.bound+1),le_max_right n (X.bound+1),lo,
  h.mono (Iio_subset_Iio (le_max_left ..)),a,b,g⟩⟩
def y:Coeff Base:=p.joint.lin (.fst ..)
def l:Coeff ℝ:=p.joint.lin (.snd ..)
def z:Coeff Base:=p.l.lin (.toSpanSingleton ℝ Base e.val)
def delta:Coeff Base:=p.z-p.y
def a (_p:Fork X e f v):Coeff ℝ:=Finsupp.single X.bound (-3/2)
def side:Coeff Base:=p.y+p.a.lin (.toSpanSingleton ℝ Base e.val)
lemma low_y:p.y.Supp (Ici X.bound):=p.low.lin _
lemma low_l:p.l.Supp (Ici X.bound):=p.low.lin _
lemma low_z:p.z.Supp (Ici X.bound):=p.low_l.lin _
lemma low_delta:p.delta.Supp (Ici X.bound):=p.low_z.sub p.low_y
lemma low_a:p.a.Supp (Ici X.bound):=Coeff.supp_single (Set.mem_Ici.mpr le_rfl) _
lemma low_side:p.side.Supp (Ici X.bound):=p.low_y.add (p.low_a.lin _)
lemma high_y:p.y.Supp (Iio p.bound):=p.high.lin _
lemma high_l:p.l.Supp (Iio p.bound):=p.high.lin _
lemma high_z:p.z.Supp (Iio p.bound):=p.high_l.lin _
lemma high_delta:p.delta.Supp (Iio p.bound):=p.high_z.sub p.high_y
lemma high_a:p.a.Supp (Iio p.bound):=Coeff.supp_single (show X.bound∈Iio p.bound from p.after) _
lemma high_side:p.side.Supp (Iio p.bound):=p.high_y.add (p.high_a.lin _)
lemma eval_y (s):p.y.eval s=(p.joint.eval s).1:=by simp [y]
lemma eval_l (s):p.l.eval s=(p.joint.eval s).2:=by simp [l]
lemma eval_z (s):p.z.eval s=p.l.eval s•e.val:=by simp [z]
lemma eval_delta (s):p.delta.eval s=p.z.eval s-p.y.eval s:=by simp [delta]
lemma eval_side (s):p.side.eval s=p.y.eval s+p.a.eval s•e.val:=by simp [side]
lemma here_y:p.y X.bound=e.val:=by simp [y,p.here]
lemma here_z:p.z X.bound=e.val:=by simp [z,l,p.here]
lemma here_side:p.side X.bound=(-1/2:ℝ)•e.val:=by
 simp [side,p.here_y,a]; module
lemma axis_ne (e:Axis):e.val≠0:=norm_ne_zero_iff.mp (by rw [e.property]; norm_num)
lemma along_y:Straight e.val p.y.eval:=by
 simpa using Straight.lead (axis_ne e) _ _ p.low_y p.here_y 0
lemma along_z:Straight e.val p.z.eval:=by
 simpa using Straight.lead (axis_ne e) _ _ p.low_z p.here_z 0
lemma along_side:Straight e.val (fun s => p.side.eval s+p.y.eval s):=by
 simpa using Straight.lead_mul (axis_ne e) _ _ (p.low_side.add p.low_y)
  (a:=1/2) (by norm_num) (by simp [p.here_side,p.here_y]; module) 0
lemma after_side (w:Base):Straight e.val (fun s => w-p.side.eval s):=by
 simpa [sub_eq_add_neg,add_comm] using Straight.lead_mul (axis_ne e) _ _ p.low_side.neg
  (a:=1/2) (by norm_num) (by simp [p.here_side]; module) w
lemma along_gap (hv:v≠0):Straight v (fun s => p.delta.eval s-v):=by
 simp only [sub_eq_add_neg]
 refine Straight.lead hv _ (X.bound+1) ?_ ?_ _
 · intro i hi
   rcases eq_or_ne i X.bound with rfl|hne
   · simp [delta,p.here_z,p.here_y]
   exact p.low_delta i (by simp only [mem_Ici] at *; omega)
 simp [delta,z,l,y,p.next]
end Fork
end Stock
namespace Coeff
lemma motion {V:Type*} [AddCommGroup V] [Module ℝ≥0 V]
  (u:Coeff V) (hu:Function.Surjective u.eval) (q:V → ℝ)
  (ha : ∀ x y,q (x+y)≤q x+q y)
  (hs : ∀ (c:ℝ≥0) x,q (c•x)=c*q x):
  ∃ r:V →+ ℝ,
   (∀ x,Tendsto (fun s => q (u.eval s+x)-q (u.eval s)) stream (𝓝 (r x))) ∧
   ∀ b,AddFirst (q∘u.eval) b → ∀ i<b,r (u i)=q (u i):=by
 have h:Regular (q∘u.eval):=by
  constructor
  · obtain ⟨n,h⟩:=u.exists_supp
    exact Short.map ⟨n,h.dep⟩ q
  · simpa only [Function.comp_apply,eval_plus] using fun s t => ha (u.eval s) (u.eval t)
  · simp [eval_times,hs]
  · intro y
    exact ⟨_,fun x => by
     simpa [eval_plus] using ha (u.eval (x+y)) (-u.eval y)⟩
 obtain ⟨m,hm⟩:=h.correction
 have g (t):Tendsto (fun s => q (u.eval s+u.eval t)-q (u.eval s)) stream (𝓝 (m t)):=by
  simpa [eval_plus] using hm.increment 0 t
 let r (x:V):=limUnder stream fun s => q (u.eval s+x)-q (u.eval s)
 have eq (t):r (u.eval t)=m t:=(g t).limUnder_eq
 have add (x y):r (x+y)=r x+r y:=by
  obtain ⟨s,rfl⟩:=hu x
  obtain ⟨t,rfl⟩:=hu y
  rw [← eval_plus,eq,eq,eq,map_add]
 have zero:r 0=0:=by simpa using add 0 0
 refine ⟨⟨⟨r,zero⟩,add⟩,fun x => ?_,fun b ha i hi => ?_⟩
 · obtain ⟨t,rfl⟩:=hu x
   change Tendsto _ _ (𝓝 (r _))
   rw [eq]
   exact g _
 · change r _=_
   rw [← eval_unit,eq,hm.exact_first b ha (single_first hi 1)]
   rfl
end Coeff
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
namespace Packet
def flat (a P v h:ℝ) (I:Band):=
 a*(v*I.mass+h/I.a)+P*I.len
end Packet
namespace Stock
open Packet
variable {F A B:Type} [Field F] [NumberField F] [Places F]
def pot (X:Stock F A) (e:Axis) (a P:ℝ):=
 a*X.height-P*X.entropy e.val
variable (X:Stock F A) (f:A → B) (s:Sensor F B)
private lemma absorb {fee m α β r L E:ℝ}
  (hr : 0 ≤ r) (hm : α ≤ β) (hp : β ≤ m) (pos : 0 < L)
  (h:L*(m-α)≤E):
  fee*(if 0≤fee then β else α)-r*α ≤
   (fee-r)*m+((|fee|+r)/L)*E:=by
 refine le_trans ?_ (add_le_add le_rfl
  (mul_le_mul_of_nonneg_left h (by positivity)))
 rw [← mul_assoc,div_mul_cancel₀ _ pos.ne']
 split
 · rename_i hn
   rw [abs_of_nonneg hn]
   nlinarith
 · rw [abs_of_neg (by linarith)]
   exact le_of_eq (by ring)
lemma pot_install (r:X.Ready s.axis) {a P:ℝ} (ha:0≤a)
  (c:s.I → ℝ) (hc : ∀ i,0≤c i)
  (ht:(X.install f s).height≤X.height+s.charge (X.installTariff f s) -
    ∑ i,c i*s.actMinus (X.installTariff f s) i)
  (hp:a*(∑ i,(|s.fee i|+c i)/(s.band i).a)≤P):
  (X.install f s).pot s.axis a P ≤
   X.pot s.axis a P + ∑ i,flat a P (s.fee i-c i) (arch (s.cert.v i)) (s.band i):=by
 let E:=(∑ i,(s.band i).len) -
  (X.entropy s.axis.val-(X.install f s).entropy s.axis.val)
 have ee:0≤E:=sub_nonneg.mpr (X.entropy_install f s r)
 let H i:=(s.fee i-c i)*(s.band i).mass+s.slack i
 have adm:=X.install_adm f s
 have dif:(X.install f s).height-X.height≤(∑ i,H i) +
   (∑ i,(|s.fee i|+c i)/(s.band i).a)*E:=by
  rw [add_sub_assoc,add_comm, ← sub_le_iff_le_add] at ht
  apply ht.trans
  rw [Sensor.charge,← Finset.sum_sub_distrib,
   Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  dsimp only [H]
  rw [add_sub_right_comm,add_right_comm _ (s.slack i) (_*E)]
  apply add_le_add _ le_rfl
  exact absorb (hc i) (adm.actMinus_le i) (adm.actPlus_le i) (s.band i).pos
   (le_sub_comm.mp (X.entropy_install_a f s r i))
 have b:a*((X.install f s).height-X.height)≤a*(∑ i,H i)+P*E:=by
  apply (mul_le_mul_of_nonneg_left dif ha).trans
  rw [mul_add,← mul_assoc _ _ E]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hp ee)
 change _≤_ + ∑ i,(a*H i+P*(s.band i).len)
 rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
 dsimp only [E] at b
 unfold pot
 linarith only [b]
end Stock
namespace Packet
open Filter Topology Real
structure Fat (a P v h L ε:ℝ) (I:Band):Prop where
 left:L≤I.a
 wide:2*I.a<I.b
 cost:flat a P v h I≤a*((h+v/2)/L)+P*log 2+ε
variable (a P v h:ℝ) {L ε:ℝ}
private def term (x y:ℝ):=
 a*(v*(1/x-1/y)+h/x)+P*log (y/x)
private lemma near_cost (hp:0<L) (he:0<ε) (k:ℝ):
  ∀ᶠ t in 𝓝[>] (0:ℝ),term a P v h (L+k*t) (2*L+3*t)
   ≤ a*((h+v/2)/L)+P*log 2+ε:=by
 have ct:ContinuousAt (fun t => term a P v h (L+k*t) (2*L+3*t)) 0:=by
  unfold term
  fun_prop (disch:=simp only [mul_zero,add_zero]; positivity)
 refine ct.continuousWithinAt.tendsto.eventually (eventually_le_nhds ?_)
 simp only [term,mul_zero,add_zero,mul_div_cancel_right₀ _ hp.ne']
 rw [show v*(1/L-1/(2*L))+h/L=(h+v/2)/L from by field_simp; ring]
 exact lt_add_of_pos_right _ he
lemma fat (hp:0<L) (he:0<ε):
  ∃ I,Fat a P v h L ε I∧I.a=L:=by
 obtain ⟨t,c,ht⟩:=((near_cost a P v h hp he 0).and self_mem_nhdsWithin).exists
 change 0<t at ht
 rw [zero_mul,add_zero] at c
 exact ⟨⟨L,2*L+3*t,hp,by linarith⟩,⟨le_rfl,by dsimp; linarith,c⟩,rfl⟩
lemma fat_inner (I:Band) (left:I.a=L) (wide:2*I.a<I.b) (he:0<ε):
  ∃ J,Fat a P v h L ε J∧J.inside I:=by
 subst L
 have hp:=I.pos
 obtain ⟨t,c,ht⟩:=((near_cost a P v h hp he 1).and
  (eventually_mem_set.mpr (Ioo_mem_nhdsGT
   (show 0<(I.b-2*I.a)/3 from by linarith)))).exists
 obtain ⟨lo,hi⟩:=ht
 rw [one_mul] at c
 exact ⟨⟨I.a+t,2*I.a+3*t,by linarith,by linarith⟩,
  ⟨by dsimp; linarith,by dsimp; linarith,c⟩,
  by constructor <;> dsimp <;> linarith⟩
end CurveBSD.BSD.H.Packet
end
namespace CurveBSD.BSD.P1.Bands
open H
variable {K:Type} [Field K] [NumberField K] [Places K]
 {A B C:Type}
abbrev deficit (X:Stock K A) (v:FPlace K):=X.state.gap (.full v)
def total (X:Stock K A) := ∑' v,wf v*deficit X v
def Account (b:ℕ) (r w:ℝ) (X:Stock K A):Prop:=
 b≤X.bound∧X.state.Quote b X.sym r∧X.state.charge-r=w
section
open PState
variable {X:Stock K A} {Y:Stock K B} {Z:Stock K C} {e:Axis}
lemma Account.close {b r w} (a:Account b r w X):X.height≤w-total X:=by
 obtain ⟨hb,h,rfl⟩:=a
 rw [Stock.height_def,sub_right_comm _ r]
 exact sub_le_sub le_rfl (X.rebate_bound hb h)
structure Link (X:Stock K A) (Y:Stock K B):Prop where
 carry {b r w}:Account b r w X → Account b r w Y
 gap (v):deficit X v≤deficit Y v
lemma Link.trans (h:Link X Y) (g:Link Y Z):Link X Z:=
 ⟨fun a => g.carry (h.carry a),fun v => (h.gap v).trans (g.gap v)⟩
lemma Link.gain (h:Link X Y) (s:Finset (FPlace K)):
  ∑ v∈s,wf v*(deficit Y v-deficit X v)≤total Y-total X:=by
 have y:Summable (fun v => wf v*deficit Y v):=Y.state.summable_gap
 have x:Summable (fun v => wf v*deficit X v):=X.state.summable_gap
 rw [total,total, ← y.tsum_sub x]
 simp only [mul_sub]
 exact (y.sub x).sum_le_tsum _ (fun v _ =>
  sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.gap v) (wf_pos _).le))
lemma Link.mono (h:Link X Y):total X≤total Y:=by simpa using h.gain ∅
abbrev reveal (e:Axis) (X:Stock K A) (f:A → B):=
 X.adjoin {Obs.record e.val.place f}
lemma link_map (X:Stock K A) (f:A → B):Link X (X.map f):=
 ⟨fun a => ⟨a.1,a.2.1.read (Reads.of X.sym f),a.2.2⟩,fun _ => le_rfl⟩
lemma link_reveal (e:Axis) (X:Stock K A) (f:A → B):Link X (reveal e X f):=by
 have r:=X.plant_later {Obs.record e.val.place f}
 have cut:=X.state_cut
 constructor
 · rintro b _ _ ⟨hb,q,rfl⟩
   refine ⟨hb.trans (Nat.le_succ _),q.add (r.mono hb (Reads.self _)), ?_⟩
   have eq:=cut.charge r
   rw [X.supp.face,X.plant_extra,X.bill_record,add_zero] at eq
   exact congrArg (· - _) eq
 · intro v
   have h:=cut.gap_le r (.full v)
   rw [X.supp.face] at h
   exact h
open Set PState in
lemma link_promote (X:Stock K A) (e:Axis):Link X (X.promote e):=by
 let v := -(Finsupp.single X.bound e.val)
 let R:PState K X.Label:={DynObs.record 0 X.sym}
 have g:Coeff.Supp v (Ici X.bound):=(Coeff.supp_single (Set.mem_Ici.mpr le_rfl) _).neg
 have r:R.Later X.bound X.sym := .record (Coeff.supp_zero _) (Reads.self _)
 have eq:(X.state.shift v).face X.bound=X.state:=by
  rw [face_shift,X.supp.face,g.face_eq_zero,shift_zero]
 have cut:(X.state.shift v).Cut X.bound X.sym:=
  ⟨by simp [X.supp.front],by rw [eq]; exact X.holds⟩
 constructor
 · rintro b _ _ ⟨hb,q,rfl⟩
   refine ⟨hb.trans (Nat.le_succ _),(q.shift (g.mono (Ici_subset_Ici.mpr hb))).add
    (r.mono hb (Reads.self _)), ?_⟩
   have c:=cut.charge r
   rw [eq,(free_record _ _).extra,add_zero] at c
   exact congrArg (· - _) c
 · intro w
   have h:=cut.gap_le r (.full w)
   rw [eq] at h
   exact h
end
section
variable {e:Axis}
inductive Path (e:Axis):Stock K A → Stock K A → ℝ → Prop
 | nil (X):Path e X X 0
 | one (X) {B:Type} (f:A → B):
    Path e X (reveal e X f) ((X.map f).entropy e.val)
 | join {X Y Z R Q}:Path e X Y R → Path e Y Z Q → Path e X Z (R+Q)
variable {X Y:Stock K A} {R:ℝ}
lemma Path.continues (h:Path e X Y R):X.Continues e Y:=by
 induction h with
 | nil => exact .refl ..
 | one => exact Stock.continues_adjoin ..
 | join _ _ a b => exact a.trans b
lemma Path.ready (h:Path e X Y R) (hr:X.Ready e):Y.Ready e:=by
 induction h with
 | nil => exact hr
 | one => exact Stock.ready_residual _ hr _
 | join _ _ a b => exact b (a hr)
lemma Path.split (h:Path e X Y R) (hr:X.Ready e):
  R+Y.entropy e.val=X.entropy e.val:=by
 induction h with
 | nil => rw [zero_add]
 | one => rw [reveal,Stock.entropy_residual _ hr,add_sub_cancel]
 | join p _ a b => rw [add_assoc,b (p.ready hr),a hr]
lemma Path.link (h:Path e X Y R):Link X Y:=by
 induction h with
 | nil => exact ⟨id,fun _ => le_rfl⟩
 | one => exact link_reveal ..
 | join _ _ a b => exact a.trans b
end
open PState Scales
private def delay (d:ℕ) (X:Stock K A):Stock K A where
 Label:=X.Label
 state:=X.state.delay d
 bound:=d+X.bound
 supp:=X.delay_supp le_rfl
 sym:=X.sym
 holds:=fun s => by rw [eval_delay]; exact X.holds _
private lemma delay_entropy (d) (X:Stock K A) (u):
  (delay d X).entropy u=X.entropy u:=by
 let W:Config K A:={Obs.record u.place id}
 let bill (S:Config K X.Label):=price none (S+W.pull X.sym)-price none S
 refine tendsto_nhds_unique ((delay d X).tendsto_through none W) ?_
 change Filter.Tendsto (fun s => bill ((X.state.delay d).eval s)) _ _
 simp only [eval_delay]
 exact ((X.state.short.map bill).tendsto_drop d).mpr (X.tendsto_through none W)
private lemma delay_continues (d) (X:Stock K A) (e):
  X.Continues e (delay d X):=by
 constructor
 · apply Relation.ReflTransGen.single
   refine ⟨d,id,0,0,Function.surjective_id,rfl,Coeff.supp_zero _,Coeff.supp_zero _, ?_⟩
   intro s
   constructor
   · change Config.shift _ (Config.pull id (X.state.eval (drop d s)))≤(X.state.delay d).eval s
     simp
   · simpa using (delay d X).holds s
 exact fun f u => (delay_entropy d (X.map f) u).le
variable {I:Type} [Fintype I] {D:I → Type}
 (X:(i:I) → Stock K (D i))
private def start (i:I):=
 (Fintype.equivFin I i).val*Finset.univ.sup (fun j => (X j).bound)
def align:Stock K ((i:I) → D i):=
 Stock.pi (fun i => delay (start X i) (X i))
lemma continues_align (i:I) (e):
  (X i).Continues e ((align X).map (fun a => a i)):=
 (delay_continues ..).trans (Stock.continues_pi (fun i => delay (start X i) (X i)) i _)
lemma entropy_align (u):(align X).entropy u = ∑ i,(X i).entropy u:=by
 rw [align,Stock.entropy_pi]
 simp only [delay_entropy]
private abbrev rack:=Rack.pi (fun i => (X i).Label)
private abbrev placed (i):=(X i).state.delay (start X i)
lemma account_align:
  ∃ b r,Account b r ((∑ i,(X i).height)+total (align X)) (align X):=by
 let b:=(align X).bound
 let r := ∑ i,(X i).rebate
 refine ⟨b,r,le_rfl, ?_, ?_⟩
 · have post i:start X i+(X i).bound≤b:=
    Finset.le_sup (f:=fun i => start X i+(X i).bound) (Finset.mem_univ i)
   exact (rack X).pile_quote (S:=placed X) (fun i =>
    by simpa only [Stock.send_zero] using Quote.send (X i) (post i) (Coeff.supp_zero _))
 · have eq:(align X).state.charge-total (align X) = ∑ i,(X i).state.potential:=by
    change ((rack X).pile (placed X)).potential=_
    rw [Rack.potential_pile]
    simp only [placed,potential_delay]
   simp only [Stock.height_def,Finset.sum_sub_distrib, ← eq,r]
   abel
end CurveBSD.BSD.P1.Bands
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
abbrev DeskIx:=Scales×Temp
def DeskZoom:Zoom DeskIx:=uZoom.product Scales.lex
@[simp] lemma DeskZoom.t_eq (i:DeskIx):DeskZoom.t i=i.2:=rfl
lemma DeskZoom.eventually {p:DeskIx → Prop}:
  (∀ᶠ i in DeskZoom.ul,p i) ↔
  ∀ᶠ s in (Scales.lex:Filter Scales), ∀ᶠ t in (uTemp:Filter Temp),p (s,t):=
 Iff.rfl
lemma DeskZoom.tendsto_scales:Tendsto Prod.fst DeskZoom.ul Scales.lex:=
 fun _ h => DeskZoom.eventually.mpr ((eventually_mem_set.mpr h).mono fun _ h => .of_forall fun _ => h)
namespace Submean
variable (u:Submean F)
def ensemble (t:Temp):Ensemble (CPlus u.place.p) t where
 Ω:=(supply F).Ω u.place t
 mean:=u.mean t
 p:=(supply F).loc u.place t
 tf _:=⟨(supply F).loc_realizes _ _ _,(supply F).loc_temp _ _ _,
  (supply F).loc_large _ _ _,(supply F).loc_invariant _ _ _⟩
def staticLens:Lens Temp (CPlus u.place.p) where
 toZoom:=uZoom
 atStep:=u.ensemble
abbrev lens:Lens DeskIx (CPlus u.place.p) where
 toZoom:=DeskZoom
 atStep i:=u.ensemble i.2
@[simp] lemma lens_toZoom:u.lens.toZoom=DeskZoom:=rfl
end Submean
namespace Config
variable (W V:Config F Λ)
def reel (v:FPlace F):Reel DeskIx (CPlus v.p) Λ:=
 fun i => W.loc v i.2
lemma reel_apply (v:FPlace F) (i:DeskIx):W.reel v i=W.loc v i.2:=rfl
@[simp] lemma reel_zero (v:FPlace F):reel (0:Config F Λ) v=1:=by
 funext; simp [reel_apply,loc]
@[simp] lemma reel_add (v:FPlace F):
  (W+V:Config F Λ).reel v=W.reel v*V.reel v:=by
 funext; simp [reel_apply,loc]
@[simp] lemma reel_record (v:FPlace F) (x:Point) (f:Λ → A):
  reel {Obs.record x f} v=Reel.record (fun _ => x) f:=by
 funext; simp [reel_apply,loc]
@[simp] lemma reel_pull (v:FPlace F) (p:Λ' → Λ):
  (W.pull p).reel v=Reel.pull p (W.reel v):=
 funext fun _ => loc_pull ..
@[simp] lemma reel_shift (v:FPlace F) (x:Base):
  (W.shift x).reel v=Reel.shift (fun _ => x) (W.reel v):=
 funext fun _ => loc_shift ..
lemma reel_sum (s:Finset I) (w:I → Config F Λ) (v:FPlace F):
  reel (∑ i∈s,w i) v = ∏ i∈s,(w i).reel v:=by
 classical
 induction s using Finset.induction_on <;> simp [*]
variable [Finite Λ] [Nonempty Λ]
lemma good_static (u:Submean F):u.staticLens.Good (W.loc u.place) ∧
  u.staticLens.press (W.loc u.place)=price (some u) W:=
 Lens.good_of_tendsto (.of_forall fun _ =>
  ⟨fun _ => W.bdd_loc .., W.dom_localCost ..⟩) (tendsto_price ..)
lemma good_family (w:Scales → Config F Λ) (u:Submean F)
  {b:Scales → ℝ} {a:ℝ} {r:Reel DeskIx (CPlus u.place.p) Λ}
  (e : ∀ s t,r (s,t)=(w s).loc u.place t*Factor.cash (-b s))
  (h:Tendsto (fun s => price (some u) (w s)-b s) Scales.lex (𝓝 a)):
  u.lens.Good r∧u.lens.press r=a:=by
 have ok s:u.staticLens.Good (fun t => r (s,t)) ∧
   u.staticLens.press (fun t => r (s,t))=price (some u) (w s)-b s:=by
  rw [show (fun t => r (s,t))=(w s).loc u.place*Reel.cash (fun _ => -b s)
   from funext (e s)]
  obtain ⟨g,p⟩:=(w s).good_static u
  have c:=g.cash (tendsto_const_nhds (x := -b s))
  refine ⟨c.good, ?_⟩
  have q:=c.eq
  rw [Lens.inc,p] at q
  linarith
 exact Lens.good_product_of_limit (l:=u.staticLens) (u:=Scales.lex)
  (F:=fun s t => r (s,t)) (.of_forall fun s => (ok s).1)
  (h.congr fun s => (ok s).2.symm)
lemma live_family (w:DeskIx → Config F Λ) (v:FPlace F)
  {a:DeskIx → ℝ} {r:Reel DeskIx (CPlus v.p) Λ}
  (e : ∀ i,r i=(w i).loc v i.2*Factor.cash (a i)):
  DeskZoom.Live r:=by
 filter_upwards with i
 rw [e,DeskZoom.t_eq]
 obtain ⟨j⟩:Nonempty ((supply F).Ω v i.2):=inferInstance
 refine ⟨_,((Submean.full v).ensemble i.2).tf j, ?_⟩
 change Factor.Bdd _ ((supply F).loc v i.2 j)
 apply Factor.bdd_of_eq
 rw [Factor.price_mul_cash,((w i).bdd_loc ..).price_eq, ← EReal.coe_add]
end Config
def PState.reel [Finite Λ] (S:PState F Λ) (v:FPlace F):
  Reel DeskIx (CPlus v.p) Λ:=
 fun i => (S.eval i.1).loc v i.2*Factor.cash (-price none (S.eval i.1))
namespace Stock
variable (X:Stock F A)
abbrev reel (v:FPlace F):Reel DeskIx (CPlus v.p) X.Label:=
 X.state.reel v
@[simp] lemma reel_map (f:A → B) (v:FPlace F):(X.map f).reel v=X.reel v:=rfl
lemma held (v:FPlace F):DeskZoom.Holds (X.reel v) 0 X.sym:=
 .of_forall fun _ => ((X.holds _).loc ..).mul _
private lemma ok (u:Submean F) (W:Config F A):
  u.lens.Good (X.reel u.place*Reel.pull X.sym (W.reel u.place)) ∧
  u.lens.press (X.reel u.place*Reel.pull X.sym (W.reel u.place)) =
   X.through (some u) W-X.state.gap u:=by
 refine Config.good_family
  (fun s => X.state.eval s+W.pull X.sym) u
  (b:=fun s => price none (X.state.eval s)) ?_ ?_
 · intro s t
   rw [← Config.reel_pull]
   simp [reel,PState.reel,Config.reel_apply,Config.loc,mul_right_comm, -Config.reel_pull]
 · refine ((X.tendsto_through (some u) W).sub (X.state.tendsto_gap u)).congr ?_
   intro
   unfold deficit
   ring
lemma good (u:Submean F):u.lens.Good (X.reel u.place):=by
 simpa using (X.ok u 0).1
lemma press (u:Submean F):u.lens.press (X.reel u.place) = -X.state.gap u:=by
 simpa [through_zero] using (X.ok u 0).2
lemma live (v:FPlace F):DeskZoom.Live (X.reel v):=
 (X.good (.full v)).live
lemma range (u:Submean F) (W:Config F A):
  u.lens.Range (X.reel u.place) (Reel.pull X.sym (W.reel u.place))
   (X.through (some u) W) (X.through (some u) W):=by
 obtain ⟨h,p⟩:=X.ok u W
 refine ⟨h,?_,?_⟩ <;> rw [Lens.inc,p,X.press] <;> linarith
lemma Ready.range_copy {X:Stock F A} {e:Axis} (h:X.Ready e)
  (u:Submean F) {t:ℝ} (ht:0≤t):
  u.lens.Range (X.reel u.place)
   (Reel.record (locs (fun _ => t•e.val)) X.sym)
   (t*X.entropy e.val) (t*X.entropy e.val):=by
 have H:=h.free_shift (some u) 0 ht
 rw [Config.shift,Multiset.map_zero,Multiset.cons_zero,through_zero,zero_add] at H
 unfold locs
 simpa only [H,Config.reel_record,Reel.pull_record,id_eq] using
  (X.range u {Obs.record (Base.place (t•e.val)) id})
abbrev alg (v:FPlace F):BandAlg (CPlus v.p):=DeskZoom.alg (X.reel v) 0
@[simp] lemma alg_map (f:A → B) (v:FPlace F):
  (X.map f).alg v=X.alg v:=rfl
def mic (v:FPlace F):Listener A (X.alg v):=
 DeskZoom.mic (X.reel v) 0 X.sym
@[simp] lemma mic_map (f:A → B) (v:FPlace F):
  (X.map f).mic v=(X.mic v).comp f:=rfl
lemma mic_apply (v:FPlace F) (f):
  X.mic v f=DeskZoom.eval (X.reel v) 0 (f∘X.sym):=rfl
lemma mic_congr (v:FPlace F) {f g} (h:X.values.EqOn f g):
  X.mic v f=X.mic v g:=by
 rw [mic_apply,mic_apply,show f∘X.sym=g∘X.sym from
  funext fun l => h (X.sym_mem l)]
lemma reel_at (v:FPlace F) (i:DeskIx):
  X.reel v i=(X.state.eval i.1).reel v i *
   Factor.cash (-price none (X.state.eval i.1)):=rfl
lemma reel_prod (Y:Stock F B) (v:FPlace F):
  (X.prod Y).reel v =
   Reel.pull Prod.fst (X.reel v)*Reel.pull Prod.snd (Y.reel v):=by
 funext i
 rw [Pi.mul_apply,Reel.pull_apply,Reel.pull_apply,reel_at,reel_at,reel_at]
 change
  let S:=(X.state.pull Prod.fst+Y.state.pull Prod.snd:
   PState F (X.Label×Y.Label)).eval i.1
  S.reel v i*Factor.cash (-price none S)=_
 dsimp only
 rw [PState.eval_add,PState.eval_pull,PState.eval_pull,
  price_prod,Config.reel_add,Config.reel_pull,Config.reel_pull,
  neg_add,Factor.cash_add,Pi.mul_apply,Reel.pull_apply,Reel.pull_apply,
  map_mul,map_mul,Factor.pull_cash,Factor.pull_cash,mul_mul_mul_comm]
lemma reel_full (F:Type) [Field F] [NumberField F] [Places F] (A:Type)
  [Finite A] [Nonempty A] (v:FPlace F):
  (full F A).reel v=Reel.record 0 (id:A → A):=by
 funext i
 have st:(full F A).state.eval i.1=({Obs.record 0 id}:Config F A):=by
  simp [full,PState.eval_singleton,DynObs.eval_record]
 have p:price none ({Obs.record 0 id}:Config F A)=0:=by
  have h:Config.Holds ({Obs.record 0 id}:Config F A) 0 id:=
   Config.holds_record (by simp)
  rw [← h.price_record,price_wire,dist_self,zero_mul]
 rw [reel_at,st,Config.reel_record,p,neg_zero,Factor.cash_zero,mul_one]
 rfl
private lemma cash_iff {v:FPlace F} (p:Standard (CPlus v.p) A)
  (t:Temp) (r:Factor Point (CPlus v.p) Λ) (c:Base) (sym:Λ → A) (a:ℝ):
  p.accepts t (r*Factor.cash a) c sym ↔ p.accepts t r c sym:=by
 refine ⟨fun h => p.dvd h ?_,fun h => p.dvd h (dvd_mul_right ..)⟩
 exact ⟨Factor.cash (-a),by simp [mul_assoc, ← Factor.cash_add]⟩
open Scales in
lemma standards {v:FPlace F} {T:MicTest (CPlus v.p) A} (h:ClosedTest T):
  ∃ S:Set (Standard (CPlus v.p) A),
   (∀ X:Stock F A,T (X.mic v) ↔
    ∀ p∈S, ∀ᶠ s in (Scales.lex:Filter Scales), ∀ᶠ t in (uTemp:Filter Temp),
     p.accepts t ((X.state.eval s).loc v t) 0 X.sym) ∧
   (∀ {Λ:Type} [Finite Λ] [Nonempty Λ] {r:Reel DeskIx (CPlus v.p) Λ}
    {c:Base} {sym:Λ → A},
    DeskZoom.Live r → DeskZoom.Holds r (fun _ => c.place) sym →
    (T (DeskZoom.mic r (fun _ => c) sym) ↔
     ∀ p∈S, ∀ᶠ s in (Scales.lex:Filter Scales), ∀ᶠ t in (uTemp:Filter Temp),
      p.accepts t (r (s,t)) c sym)):=by
 obtain ⟨S,g⟩:=h.standards
 refine ⟨S,fun X => ?_,fun live held => g live held⟩
 refine (g (X.live v) (c:=0) (X.held v)).trans ?_
 simp only [DeskZoom.eventually,DeskZoom.t_eq,Pi.zero_apply,reel,PState.reel,cash_iff]
lemma live_add (v:FPlace F) (W:Config F A):
  DeskZoom.Live (X.reel v*Reel.pull X.sym (W.reel v)):=
 (X.range (Submean.full v) W).good.live
lemma pass_adjoin (W:Config F A) {v:FPlace F} {T:MicTest (CPlus v.p) A}
  (closed:ClosedTest T)
  (h : ∀ᶠ r in (Scales.high:Filter ℝ≥0),
   T (DeskZoom.mic
    (X.reel v*Reel.pull X.sym ((W.dilate r).reel v))
    0 X.sym)):
  T ((X.adjoin W).mic v):=by
 obtain ⟨S,g,f⟩:=standards closed
 refine (g _).mpr (fun p hp => ?_)
 apply (Scales.lex_splice X.bound _).mpr
 filter_upwards [(Scales.lex_proj X.bound).eventually h] with late ok
 have live:=X.live_add v (W.dilate (late X.bound))
 have hh:=(f (c:=0) live ((X.held v).mul _)).mp ok p hp
 filter_upwards [hh] with s hs
 filter_upwards [hs] with t ht
 rw [eval_adjoin,Scales.splice_left X.supp.dep,Scales.splice_here]
 rw [← Config.reel_pull,Pi.mul_apply,Config.reel_apply,reel_at,
  Config.reel_apply,mul_right_comm,cash_iff] at ht
 simp only [Config.loc,Config.factor_add,map_mul]
 exact ht
variable {X Y:Stock F A} {e:Axis} {v:FPlace F} {T:MicTest (CPlus v.p) A}
def Mobile (e:Axis) (T:MicTest (CPlus v.p) A):Prop:=
 ∀ {Λ:Type} [Finite Λ] [Nonempty Λ] {r:Reel DeskIx (CPlus v.p) Λ}
  {sym:Λ → A} (d:Base) (a:ℝ),
  DeskZoom.Live r →
  DeskZoom.Holds r (locs (fun _ => -d)) sym →
  DeskZoom.Holds r (locs (fun _ => d+a•e.val)) sym →
  DeskZoom.Holds r (locs 0) sym →
  T (DeskZoom.mic r (fun _ => -d) sym) →
  T (DeskZoom.mic r 0 sym)
open Scales in
lemma Step.transfer (g:X.Step e Y)
  (test:ClosedTest T) (mobile:Mobile e T)
  (hx:T (X.mic v)):T (Y.mic v):=by
 obtain ⟨S,testPort,testAt⟩:=standards test
 obtain ⟨k,f,d,a,-,sym,ds,as',h⟩:=g
 refine (testPort Y).mpr fun p hp => ?_
 let b:=k+X.bound
 apply (lex_splice b _).mpr
 refine .of_forall fun late => ?_
 let W (s:Scales):=Y.state.eval (splice b s late)
 let R:Reel DeskIx (CPlus v.p) Y.Label:=fun i => (W i.1).loc v i.2
 have live:DeskZoom.Live R:=
  Config.live_family (fun i => W i.1) v (a:=fun _ => 0) (by simp [R])
 let D:=d.eval late
 let E:=D+a.eval late•e.val
 have part (s:Scales):
   (((X.state.eval (drop k s)).pull f).shift (-D))≤W s ∧
   (W s).Holds E.place Y.sym:=by
  let t:=splice b s late
  have ext:X.state.eval (drop k s)=X.state.eval (fun i => t (k+i)):=
   X.supp.dep (fun i (hi:i<X.bound) => Eq.symm (ite_eq_left (Nat.add_lt_add_left hi k)))
  rw [ext]
  dsimp [E,D]
  rw [← splice_right ds.dep s late, ← splice_right as'.dep s late]
  exact h t
 have side:DeskZoom.Holds R (locs (fun _ => E)) Y.sym:=
  .of_forall fun i => (part i.1).2.loc ..
 have back:DeskZoom.Holds R (locs (fun _ => -D)) Y.sym:=by
  refine .of_forall fun i => ?_
  rw [sym]
  apply Config.Holds.loc
  apply Config.Holds.mono _ (part i.1).1
  have place:Space.map (· + -D) (0:Point)=(-D).place:=by
   change (0 + -D).place=_; rw [zero_add]
  simpa only [place,locs_apply] using ((X.holds (drop k i.1)).pull f).shift (-D)
 have here:DeskZoom.Holds R (locs 0) Y.sym:=
  .of_forall fun _ => (Y.holds _).loc ..
 refine (testAt (c:=0) live here).mp (mobile _ _ live back side here ?_) p hp
 refine (testAt (c := -D) live back).mpr fun q hq => ?_
 let P (s:Scales) := ∀ᶠ t in (uTemp:Filter Temp),
  q.accepts t ((X.state.eval s).loc v t) 0 X.sym
 have qs : ∀ᶠ s in stream,P (drop k s):=
  (eventual_drop (p:=P) (b:=X.bound)
   (fun _ _ g => by simp only [P,X.supp.dep g]) k).mpr
    ((testPort X).mp hx q hq)
 filter_upwards [qs] with s hs
 filter_upwards [hs] with t ht
 refine Standard.transport ht ⟨f,sym,?_⟩
 rw [sub_zero, ← Config.loc_pull, ← Config.loc_shift]
 exact Config.loc_dvd (part s).1 ..
lemma Continues.transfer (g:X.Continues e Y)
  (test:ClosedTest T) (mobile:Mobile e T)
  (hx:T (X.mic v)):T (Y.mic v):=by
 obtain ⟨steps,-⟩:=g
 induction steps with
 | refl => exact hx
 | tail _ s ih => exact Step.transfer s test mobile ih
open scoped RealInnerProductSpace
lemma Witness.zero {P:Page} {d:Plane} {U:Cell}
  (h:X.Witness P d) {δ:ℝ} (hδ:0<δ)
  (margin : ∀ q∈U,δ≤⟪d,q⟫)
  (f:A → CPlus v.p):
  (X.alg v).pr.proj P U (X.mic v f)=0:=by
 obtain ⟨i,h⟩:=h
 obtain ⟨b,hb⟩ : ∃ b, ∀ l,Deep b (f (X.sym l)):=by
  choose g hg using fun l => Deep.exists_deep (f (X.sym l))
  obtain ⟨b,hb⟩:=(Set.finite_range g).bddBelow
  exact ⟨b,fun l => (hg l).mono (hb (Set.mem_range_self l))⟩
 refine Deep.eq_zero (fun a => (X.live v).displaced (c:=0)
  (d:=fun k => (k.1 i:ℝ)•d) ((X.held v).comp f) ?_ hb ?_)
 · simp only [Pi.zero_apply,map_zero,add_zero]
   exact Zoom.Holds.comp (.of_forall fun _ => ((h _).loc ..).mul _) f
 · have hi:Tendsto (fun k:DeskIx => (k.1 i:ℝ)) DeskZoom.ul atTop:=
    NNReal.tendsto_coe_atTop.mpr ((Scales.lex_atTop i).comp DeskZoom.tendsto_scales)
   filter_upwards [(hi.atTop_mul_const hδ).eventually (eventually_ge_atTop (a-b))] with k hk q hq
   rw [real_inner_smul_left]
   exact sub_le_iff_le_add'.mp (hk.trans (mul_le_mul_of_nonneg_left (margin _ hq) (by positivity)))
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open scoped RealInnerProductSpace
variable {U V:Cell} {e:Axis}
def Cell.AxBound (U:Cell) (e:Axis):Prop:=
 ∃ b, ∀ q∈U, |horizontal e q| ≤ b
lemma Cell.AxBound.mono (h:U.AxBound e) (le:V≤U):V.AxBound e:=
 h.imp fun _ g q hq => g q (le hq)
lemma Cell.AxBound.dilate (h:U.AxBound e) {s:ℝ} (hs:s≠0):
  (U.dilate s).AxBound e:=by
 obtain ⟨b,g⟩:=h
 refine ⟨|s| * b,fun q hq => ?_⟩
 rw [← smul_inv_smul₀ hs q,map_smul,smul_eq_mul,abs_mul]
 exact mul_le_mul_of_nonneg_left (g _ hq) (abs_nonneg _)
lemma Cell.axBound_band {a b:ℝ} (ha:a≠0) (hb:b≠0):
  (Cell.band e a b).AxBound e:=by
 refine ⟨max (-a) b,fun q hq => ?_⟩
 obtain ⟨lo,hi⟩:=(Cell.mem_band ha hb).mp hq
 exact abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans lo.le,hi.le.trans (le_max_right ..)⟩
lemma Band.axBound (I:Band) (e:Axis):(I.cell e).AxBound e:=
 Cell.axBound_band I.pos.ne' I.pos_b.ne'
open NumberField
variable {K:Type} [Field K] [NumberField K]
namespace Listener
variable {p:Nat.Primes} {Z:BandAlg (CPlus p)} (l:Listener A Z) (P:Page) (U:Cell)
lemma font_zero_iff (x:A → Ink p):
  Z.fontProj P U (l.font x)=0 ↔
  ∀ j:ℤ,Z.pr.proj P (U.dilate ((p:ℝ)^j)) (l (fun a => Font.ghost j (x a)))=0:=by
 simp_rw [← ghost_font, ← BandAlg.ghost_fontProj]
 refine ⟨fun h => by simp [h],fun h => Font.ext_ghost fun j => by rw [h,map_zero]⟩
lemma twist_zero_iff (x:A → Twist (Ink p) K):
  Z.twistProj P U (l.twist x)=0 ↔
  ∀ (j:ℤ) (σ:K →+* CPlus p),
   Z.pr.proj P (U.dilate ((p:ℝ)^j)) (l (fun a => Twist.eval j σ (x a)))=0:=by
 simp_rw [← eval_twist, ← BandAlg.eval_twistProj]
 refine ⟨fun h => by simp [h],fun h => Twist.ext_eval fun j σ => by rw [h,map_zero]⟩
end Listener
lemma ClosedTest.zero_proj {k:Type} [NontriviallyNormedField k]
  (P:Page) (U:Cell) (x:A → k):
  ClosedTest (fun {Z:BandAlg k} (l:Listener A Z) => Z.pr.proj P U (l x)=0):=
 (ClosedTest.eq (.proj P U (.atom x)) (.const 0)).congr fun _ => by simp
namespace Stock
variable {X Y:Stock F A} {v:FPlace F} {P:Page} {d:Plane}
section
variable (X) (v)
lemma readK_congr {f g:A → 𝓞 K} (h:X.values.EqOn f g):
  (X.mic v).readK f=(X.mic v).readK g:=by
 rw [mic,Zoom.mic_readK,Zoom.mic_readK]
 exact congrArg _ (funext fun l => h (X.sym_mem l))
end
lemma Also.page {z:Base} (h:X.Also z) (P:Page):X.Witness P (Base.plane z):=by
 simpa only [Also,Witness, ← map_smul,Pages.place_ofBase] using h
namespace Witness
variable (h:X.Witness P d) {δ:ℝ} (hδ:0<δ) (margin : ∀ q∈U,δ≤⟪d,q⟫)
include h hδ margin
private lemma vanish {s:ℝ} (hs:0<s) (x:A → CPlus v.p):
  (X.alg v).pr.proj P (U.dilate s) (X.mic v x)=0:=by
 refine h.zero (mul_pos hs hδ) (fun q hq => ?_) x
 rw [← smul_inv_smul₀ hs.ne' q,real_inner_smul_right]
 exact mul_le_mul_of_nonneg_left (margin _ hq) hs.le
lemma zero_font (x:A → Ink v.p):
  (X.alg v).fontProj P U ((X.mic v).font x)=0:=
 (Listener.font_zero_iff ..).mpr fun _ => vanish h hδ margin (Ink.pz_pos ..) _
lemma zero_twist (x:A → Twist (Ink v.p) K):
  (X.alg v).twistProj P U ((X.mic v).twist x)=0:=
 (Listener.twist_zero_iff ..).mpr fun _ _ => vanish h hδ margin (Ink.pz_pos ..) _
lemma zero_readZ (x:A → ℤ):
  (X.alg v).fontProj P U ((X.mic v).readZ x)=0:=
 zero_font h hδ margin (fun a => x a)
lemma zero_readK (x:A → 𝓞 K):
  (X.alg v).twistProj P U ((X.mic v).readK x)=0:=
 zero_twist h hδ margin (fun a => Twist.inc _ (x a))
end Witness
lemma mobile {T:MicTest (CPlus v.p) A} (hb:U.AxBound e)
  (collar : ∀ {Z Z' Z'':BandAlg (CPlus v.p)}
   {l:Listener A Z} {l':Listener A Z'} {l'':Listener A Z''} {d s b},
   Listener.Moves d l l' → Listener.Moves s l'' l' →
   (∀ q∈U,⟪d+s,q⟫≤b) → T l → T l'):
  Mobile e T:=by
 obtain ⟨b,hb⟩:=hb
 intro Λ _ _ r sym d a live src side tar
 let v':=d+a•e.val
 refine collar (b := |-a| * b)
  (live.moves (d:=d) src tar (.of_forall fun _ => (neg_add_cancel d).symm))
  (live.moves (d := -v') side tar (.of_forall fun _ => (add_neg_cancel v').symm)) ?_
 intro q hq
 rw [← map_add,show d + -v' = -a•e.val from by dsimp [v']; rw [neg_smul]; abel,
  map_smul,real_inner_smul_left, ← horizontal_apply]
 refine (le_abs_self _).trans ?_
 rw [abs_mul]
 exact mul_le_mul_of_nonneg_left (hb q hq) (abs_nonneg _)
namespace Continues
variable (h:X.Continues e Y) (hb:U.AxBound e)
include h hb
lemma zero {x:A → CPlus v.p}:
  (X.alg v).pr.proj P U (X.mic v x)=0 →
  (Y.alg v).pr.proj P U (Y.mic v x)=0:=
 h.transfer (.zero_proj P U x) (mobile hb fun s => s.zero_collar)
lemma zero_font {x:A → Ink v.p}:
  (X.alg v).fontProj P U ((X.mic v).font x)=0 →
  (Y.alg v).fontProj P U ((Y.mic v).font x)=0:=by
 rw [Listener.font_zero_iff,Listener.font_zero_iff]
 exact fun g j => h.zero (hb.dilate (Ink.pz_pos _ j).ne') (g j)
lemma zero_twist {x:A → Twist (Ink v.p) K}:
  (X.alg v).twistProj P U ((X.mic v).twist x)=0 →
  (Y.alg v).twistProj P U ((Y.mic v).twist x)=0:=by
 rw [Listener.twist_zero_iff,Listener.twist_zero_iff]
 exact fun g j σ => h.zero (hb.dilate (Ink.pz_pos _ j).ne') (g j σ)
lemma zero_readZ {x:A → ℤ}:
  (X.alg v).fontProj P U ((X.mic v).readZ x)=0 →
  (Y.alg v).fontProj P U ((Y.mic v).readZ x)=0:=by
 rw [Listener.readZ_eq,Listener.readZ_eq]
 exact h.zero_font hb
lemma zero_readK {x:A → 𝓞 K}:
  (X.alg v).twistProj P U ((X.mic v).readK x)=0 →
  (Y.alg v).twistProj P U ((Y.mic v).readK x)=0:=by
 rw [Listener.readK_eq,Listener.readK_eq]
 exact h.zero_twist hb
variable {j:ℤ} {σ:K →+* CPlus v.p} {m:ℕ}
lemma tag {x:A → Twist (Ink v.p) K}:
  Twist.Tag j σ m ((X.alg v).twistProj P U ((X.mic v).twist x)) →
  Twist.Tag j σ m ((Y.alg v).twistProj P U ((Y.mic v).twist x)):=
 h.transfer (.tag x P U j σ m) (mobile hb fun s => s.tag_collar)
lemma tag_readK {x:A → 𝓞 K}:
  Twist.Tag j σ m ((X.alg v).twistProj P U ((X.mic v).readK x)) →
  Twist.Tag j σ m ((Y.alg v).twistProj P U ((Y.mic v).readK x)):=by
 rw [Listener.readK_eq,Listener.readK_eq]
 exact h.tag hb
end Continues
namespace Shade
variable (h:X.Shade e P d) (hb:U.AxBound e)
 {δ:ℝ} (hδ:0<δ) (margin : ∀ q∈U,δ≤⟪d,q⟫)
include h hb hδ margin
lemma zero_readZ (x:A → ℤ):
  (X.alg v).fontProj P U ((X.mic v).readZ x)=0:=by
 obtain ⟨_,a,p⟩:=h
 exact p.zero_readZ hb (a.zero_readZ hδ margin x)
lemma zero_readK (x:A → 𝓞 K):
  (X.alg v).twistProj P U ((X.mic v).readK x)=0:=by
 obtain ⟨_,a,p⟩:=h
 exact p.zero_readK hb (a.zero_readK hδ margin x)
end Shade
lemma Witness.readZ {x:A → ℤ} (h:(X.map x).Witness P d)
  {δ:ℝ} (hδ:0<δ) (margin : ∀ q∈U,δ≤⟪d,q⟫):
  (X.alg v).fontProj P U ((X.mic v).readZ x)=0:=by
 simpa using! h.zero_readZ (v:=v) hδ margin id
lemma Witness.readK {x:A → 𝓞 K} (h:(X.map x).Witness P d)
  {δ:ℝ} (hδ:0<δ) (margin : ∀ q∈U,δ≤⟪d,q⟫):
  (X.alg v).twistProj P U ((X.mic v).readK x)=0:=by
 simpa using! h.zero_readK (v:=v) hδ margin id
lemma Also.readK {x:A → 𝓞 K} (h:(X.map x).Also e.val) (I:Band):
  (X.alg v).twistProj P (I.cell e) ((X.mic v).readK x)=0:=
 (h.page P).readK I.pos (fun _ g => (Band.mem_cell.mp g).1.le)
lemma Shade.readZ {x:A → ℤ} (h:(X.map x).Shade e P d)
  (hb:U.AxBound e)
  {δ:ℝ} (hδ:0<δ) (margin : ∀ q∈U,δ≤⟪d,q⟫):
  (X.alg v).fontProj P U ((X.mic v).readZ x)=0:=by
 simpa using! h.zero_readZ (v:=v) hb hδ margin id
lemma Shade.readK {x:A → 𝓞 K} (h:(X.map x).Shade e P d)
  (hb:U.AxBound e)
  {δ:ℝ} (hδ:0<δ) (margin : ∀ q∈U,δ≤⟪d,q⟫):
  (X.alg v).twistProj P U ((X.mic v).readK x)=0:=by
 simpa using! h.zero_readK (v:=v) hb hδ margin id
variable {Z:Stock F B}
lemma Continues.signal_tag {x:A → 𝓞 K} {z:B → 𝓞 K}
  {j:ℤ} {σ:K →+* CPlus v.p} {m:ℕ}
  (h:(X.map x).Continues e (Z.map z)) (hb:U.AxBound e):
  Twist.Tag j σ m ((X.alg v).twistProj P U ((X.mic v).readK x)) →
  Twist.Tag j σ m ((Z.alg v).twistProj P U ((Z.mic v).readK z)):=by
 simpa using! h.tag_readK (v:=v) (P:=P) (j:=j) (σ:=σ) (m:=m) (x:=id) hb
end Stock
end CurveBSD.BSD.H
end
namespace CurveBSD
namespace BSD.H
open Font
variable {p:Nat.Primes}
lemma BandAlg.blur_scale (A:BandAlg (CPlus p)):
  A.fontPrism.MuteScale p (blur p A) where
 stable _ _ h P U:=map_mem_blur (A.fontProj P U) h
 anti _ _:=blur_anti
 zero:=blur_zero
 step _ _:=p_mul_mem_blur
 thin k:=by
  rw [blur_eq,pow_one]
  exact sup_le_sup_right thick_le_blur _
namespace Listener
variable {A:BandAlg (CPlus p)} {D E:Type}
variable (m:Listener D A) (e:Axis)
def Muffled (k:ℕ) (x:D → ℤ):Prop:=
 A.fontPrism.Mute e (blur p A k) (m.readZ x)
def Quiet (x:D → ℤ):Prop:=
 A.fontPrism.Mute e (thick p A) (m.readZ x)
def Same (a b:D):Prop:=
 ∀ x,m.Quiet e x → x a=x b
def NoMinus:Prop:=
 ∀ x,A.fontPrism.NoMinus e (m.readZ x)
variable {m e} {x y:D → ℤ} {k:ℕ}
lemma Quiet.muffled (h:m.Quiet e x) (k:ℕ):
  m.Muffled e k x:=
 Prism.Mute.mono h thick_le_blur
lemma quiet_iff_forall:
  m.Quiet e x ↔ ∀ k,m.Muffled e k x:=
 ⟨Quiet.muffled,fun h B => mem_thick.mpr fun k => h k B⟩
lemma muffled_band (P:Page):
  m.Muffled e k x ↔ ∀ B:Band,A.fontProj P (B.cell e) (m.readZ x)∈blur p A k:=
 Prism.mute_page ..
lemma quiet_band (P:Page):
  m.Quiet e x ↔ ∀ B:Band,A.fontProj P (B.cell e) (m.readZ x)∈thick p A:=
 Prism.mute_page ..
lemma muffled_shell (P:Page) {a:ℝ} (ha:0<a):
  m.Muffled e k x ↔
   A.fontProj P (.band e a (p*a)) (m.readZ x)∈blur p A k:=by
 constructor
 · intro h
   exact (muffled_band P).mp h ⟨_,_,ha,lt_mul_of_one_lt_left ha (Ink.p_one_lt p)⟩
 · intro h
   apply Prism.Mute.of_shells (A.blur_scale.stable _) P (Ink.p_one_lt p) ha
   intro n
   have g:=(phi_mem_blur n).mpr h
   rwa [A.phi_fontProj,m.phi_readZ] at g
lemma noMinus_of
  (h : ∀ x:D → ℤ,A.pr.NoMinus e (m (fun i => x i))):
  m.NoMinus e:=by
 intro x b hb _
 rw [A.fontPrism_proj]
 apply ext_ghost
 intro j
 have hb':=mul_neg_of_pos_of_neg (Ink.pz_pos p j) hb
 rw [A.ghost_fontProj,map_zero,m.ghost_readZ,Cell.dilate_cut (Ink.pz_pos p j)]
 exact h x _ hb' hb'.ne
lemma quiet_comp (f:D → E) (x:E → ℤ):
  (m.comp f).Quiet e x ↔ m.Quiet e (x∘f):=by
 rw [Quiet,Quiet,comp_readZ]
 rfl
lemma NoMinus.comp (h:m.NoMinus e) (f:D → E):
  (m.comp f).NoMinus e:=by
 intro x
 rw [comp_readZ]
 exact h _
lemma Same.refl (a:D):m.Same e a a:=fun _ _ => rfl
lemma Same.symm {a b:D} (h:m.Same e a b):
  m.Same e b a:=fun _ g => (h _ g).symm
lemma Same.trans {a b c:D}
  (h:m.Same e a b) (j:m.Same e b c):
  m.Same e a c:=fun _ g => (h _ g).trans (j _ g)
structure Tame (m:Listener D A) (e:Axis) (s:Set D):Prop where
 noMinus:m.NoMinus e
 finite:s.Finite
 nonempty:s.Nonempty
 support : ∀ x y:D → ℤ,s.EqOn x y → m.readZ x=m.readZ y
variable {s:Set D}
namespace Tame
lemma muffled_iff (t:m.Tame e s):
  m.Muffled e k x ↔ ∀ a∈s, ∀ b∈s,m.Same e a b →
   x a ≡ x b [ZMOD (p:ℕ)^k]:=by
 classical
 have:=t.finite.to_subtype
 have:=t.nonempty.to_subtype
 obtain ⟨r,hr⟩:=Subtype.val_injective (p:=fun x => x∈s) |>.hasLeftInverse
 let T:=A.blur_scale.tuning e (m.comp r).readZ (t.noMinus.comp r)
 have agree (z:D → ℤ):
   (m.comp r).readZ (fun a => z a)=m.readZ z:=by
  rw [comp_readZ]
  exact t.support _ _ (fun a ha => congrArg z
   (congrArg Subtype.val (hr ⟨a,ha⟩)))
 have same (a b:s):T.Same a b ↔ m.Same e a b:=by
  constructor
  · intro h z hz
    have hz':(m.comp r).Quiet e (fun i => z i):=by
     rw [Quiet,agree]
     exact hz
    exact T.quiet_iff.mp (quiet_iff_forall.mp hz') h
  · intro h
    let z:=fun b => if T.Same a b then (1:ℤ) else 0
    have hz:T.Quiet z:=by
     apply T.quiet_iff.mpr
     intro i j g
     exact if_congr ⟨(·.trans g),(·.trans g.symm)⟩ rfl rfl
    have hz':(m.comp r).Quiet e z:=quiet_iff_forall.mpr hz
    have g:=h _ ((quiet_comp ..).mp hz')
    simpa [hr a,hr b,z,Tuning.Same.refl,eq_comm] using g
 have tc:m.Muffled e k x ↔ (fun i => x i.val)∈T.ring k:=by
  rw [Muffled, ← agree]
  rfl
 rw [tc,T.mem_iff]
 simp only [same,Subtype.forall]
lemma quiet_iff (t:m.Tame e s):
  m.Quiet e x ↔ ∀ a∈s, ∀ b∈s,m.Same e a b → x a=x b:=by
 refine ⟨fun h _ _ _ _ g => g x h,fun h =>
  quiet_iff_forall.mpr fun _ => t.muffled_iff.mpr ?_⟩
 intro a ha b hb g
 rw [h a ha b hb g]
lemma exists_code (t:m.Tame e s):
  ∃ x:D → ℤ, ∃ k:ℕ,m.Quiet e x ∧
   ∀ a∈s, ∀ b∈s,x a ≡ x b [ZMOD (p:ℕ)^k] → m.Same e a b:=by
 classical
 let S:Setoid s:=
  ⟨fun a b => m.Same e a b,⟨fun _ => .refl _,Same.symm,Same.trans⟩⟩
 have:=t.finite.to_subtype
 obtain ⟨x,k,c⟩:=Tuning.code (Quotient S) p
 refine ⟨fun a => if h:a∈s then x (Quotient.mk S ⟨a,h⟩) else 0,
  k,t.quiet_iff.mpr ?_, ?_⟩
 · intro a ha b hb g
   simp only [ha,hb,dite_true]
   exact congrArg x (Quotient.sound g)
 · intro a ha b hb g
   simp only [ha,hb,dite_true] at g
   exact Quotient.exact (c _ _ g)
end Tame
end Listener
end BSD.H
namespace BSD.H
open scoped RealInnerProductSpace
private lemma depth_small {p:Nat.Primes} {A:BandAlg (CPlus p)} {D:Type}
  {m:Listener D A} {x:D → ℤ} {k:ℕ} {S:Shell p}
  (h:m.Muffled S.axis k x) (P:Page):
  ∃ t:ℝ,0<t ∧ ∀ q∈S.region,
   A.GDepth P q k (pitch (t•S.axis.val) q) (m.readZ x):=by
 let B:Band:=⟨S.a,S.b,S.pos,S.lt⟩
 obtain ⟨δ,hδ,g⟩:=(Listener.muffled_band P).mp h B
 refine ⟨δ/S.b,div_pos hδ S.pos_b, ?_⟩
 intro q hq
 rw [pitch_smul,pitch_axis]
 by_cases hneg:horizontal S.axis q≤0
 · exact .nonpos (mul_nonpos_of_nonneg_of_nonpos (div_pos hδ S.pos_b).le hneg)
 rw [S.mem,abs_of_pos (lt_of_not_ge hneg)] at hq
 have le:=(mul_le_mul_of_nonneg_left hq.2.le (div_pos hδ S.pos_b).le).trans_eq
  (div_mul_cancel₀ _ S.pos_b.ne')
 have mem:q∈B.cell S.axis:=Band.mem_cell.mpr hq
 exact (BandAlg.GDepth.of mem g).mono le_rfl le
namespace Stock
variable {F:Type} [Field F] [NumberField F] [Places F]
  {A:Type} {X:Stock F A} {e:Axis} {v:FPlace F} {x:A → ℤ}
lemma tame_of_behind (b:X.Also (-e.val)) (v:FPlace F):
  (X.mic v).Tame e X.values where
 noMinus:=by
  apply Listener.noMinus_of
  intro y r hr hr0
  refine Witness.zero b (neg_pos.mpr hr) (fun q hq => ?_) _
  rw [map_neg,inner_neg_left]
  exact neg_le_neg ((Cell.mem_cut hr0).mp hq).le
 support y z h:=by
  apply Font.ext_ghost
  intro j
  rw [Listener.ghost_readZ,Listener.ghost_readZ]
  exact X.mic_congr v (fun _ ha => by rw [h ha])
 finite:=X.finite_values
 nonempty:=X.nonempty_values
lemma Ready.tame (h:X.Ready e) (v:FPlace F):
  (X.mic v).Tame e X.values:=
 tame_of_behind h.behind v
private lemma copy_muffled (u:Submean F) {k:ℕ}
  (h:(X.mic u.place).Muffled e k x):
  ∃ t:ℝ,0<t∧u.lens.Range (X.reel u.place)
   (Reel.record (locs (fun _ => t•e.val))
    (fun i => (x (X.sym i):ZMod ((u.place.p:ℕ)^k)))) 0 0:=by
 let S:=Shell.std u.place.p e
 obtain ⟨t,ht,g⟩:=depth_small (S:=S) h default
 refine ⟨t,ht,?_⟩
 have id:locs (fun _:DeskIx => t•e.val) =
   locs (fun i => (0:DeskIx → Base) i+t•e.val):=by simp
 rw [id]
 apply Copy.free (x:=fun i => x (X.sym i)) (P:=default)
  (c:=0) S (X.good u)
 · exact (X.held u.place).comp (fun a => (x a:ZMod ((u.place.p:ℕ)^k)))
 · filter_upwards [S.ae_region] with q hq
   rw [← Zoom.mic_readZ _ _ _ X.sym x]
   exact g q hq
private lemma exhaust_submean (r:X.Ready e) (u:Submean F)
  (h : ∀ a∈X.values, ∀ b∈X.values,(X.mic u.place).Same e a b → a=b):
  X.entropy e.val=0:=by
 obtain ⟨x,k,hx,c⟩:=(r.tame u.place).exists_code
 obtain ⟨t,ht,g⟩:=copy_muffled u (hx.muffled k)
 rw [Reel.record_congr (t:=X.sym) (h := ?_)] at g
 · exact (mul_eq_zero.mp ((r.range_copy u ht.le).eq.symm.trans g.eq)).resolve_left ht.ne'
 · intro i j
   apply Iff.intro _ (fun e => by rw [e])
   intro e
   rw [ZMod.intCast_eq_intCast_iff,Nat.cast_pow] at e
   exact h _ (X.sym_mem _) _ (X.sym_mem _) (c _ (X.sym_mem _) _ (X.sym_mem _) e)
lemma Ready.exhaust (r:X.Ready e) (v:FPlace F)
  (h : ∀ a∈X.values, ∀ b∈X.values,(X.mic v).Same e a b → a=b):
  X.entropy e.val=0:=
 exhaust_submean r (.full v) h
end Stock
end BSD.H
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.H.Approx
open Filter Topology
open BSD.P2.Count (Scale)
structure Shot where
 n:ℕ
 R:ℕ+
 N:ℕ+
structure Tick extends Shot where
 t:Temp
abbrev Draft:=ℕ+ × ℕ+
def Draft.shoot (n:ℕ) (d:Draft):Shot:=⟨n,d.1,d.2⟩
def U (σ:Scale) (b:Shot):ℝ:=σ.k b.n*Real.sqrt (σ.s b.n*b.N/2)
lemma U_pos (σ:Scale) (b:Shot):0<U σ b:=by
 unfold U
 have:=σ.k_pos b.n
 have:=σ.s_pos b.n
 positivity
def uMany:Ultrafilter ℕ+ := uTemp
lemma uMany_top:(uMany:Filter ℕ+)≤atTop:=by
 rw [← tendsto_id']
 exact tendsto_atTop.2 fun b => uTemp_nat.eventually (eventually_ge_atTop (b:ℕ))
lemma uMany_real:Tendsto (fun x:ℕ+ => (x:ℝ)) uMany atTop:=uTemp_real
def uDraft:Ultrafilter Draft:=
 uMany.bind (fun R => uMany.map (Prod.mk R))
def shot (σ:Scale):Ultrafilter Shot:=
 σ.u.bind (fun n => uDraft.map (Draft.shoot n))
def tickAt (n:ℕ):Ultrafilter Tick:=
 uDraft.bind (fun d => uTemp.map (Tick.mk (d.shoot n)))
def tick (σ:Scale):Ultrafilter Tick:=
 (shot σ).bind (fun b => uTemp.map (Tick.mk b))
lemma eventually_shot {σ:Scale} {P:Shot → Prop}:
  (∀ᶠ b in (shot σ).toFilter,P b) ↔
   ∀ᶠ n in σ.f, ∀ᶠ R in uMany.toFilter, ∀ᶠ N in uMany.toFilter,P ⟨n,R,N⟩:=Iff.rfl
lemma eventually_tick {σ:Scale} {P:Tick → Prop}:
  (∀ᶠ i in (tick σ).toFilter,P i) ↔
   ∀ᶠ n in σ.f, ∀ᶠ i in (tickAt n).toFilter,P i:=Iff.rfl
lemma tendsto_shot_n (σ:Scale):Tendsto Shot.n (shot σ) σ.f:=
 fun s h => (eventually_shot (P:=fun b => b.n∈s)).mpr
  ((eventually_mem_set.mpr h).mono fun _ h => Eventually.of_forall fun _ =>
   Eventually.of_forall fun _ => h)
lemma tendsto_shot_R (σ:Scale):Tendsto Shot.R (shot σ) uMany:=by
 intro s h
 refine (eventually_shot (P:=fun b => b.R∈s)).mpr ?_
 exact Eventually.of_forall fun _ => (eventually_mem_set.mpr h).mono fun _ h =>
  Eventually.of_forall fun _ => h
lemma tendsto_U_N (σ:Scale) (n:ℕ) (R:ℕ+):
  Tendsto (fun N => U σ ⟨n,R,N⟩) uMany atTop:=
 (Real.tendsto_sqrt_atTop.comp ((uMany_real.const_mul_atTop (σ.s_pos n)).atTop_div_const
  (by norm_num:(0:ℝ)<2))).const_mul_atTop (Nat.cast_pos.mpr (σ.k_pos n))
lemma tendsto_U_draft (σ:Scale) (n:ℕ):
  Tendsto (fun d:Draft => U σ (d.shoot n)) uDraft atTop:=by
 intro s h
 exact show ∀ᶠ R in uMany.toFilter, ∀ᶠ N in uMany.toFilter,U σ ⟨n,R,N⟩∈s from
  Eventually.of_forall fun R => tendsto_U_N σ n R h
lemma eventually_tick_shot {σ:Scale} {P:Tick → Prop}:
  (∀ᶠ i in (tick σ).toFilter,P i) ↔
   ∀ᶠ b in (shot σ).toFilter, ∀ᶠ t in uTemp.toFilter,P ⟨b,t⟩:=Iff.rfl
lemma eventually_tickAt {n:ℕ} {P:Tick → Prop}:
  (∀ᶠ i in (tickAt n).toFilter,P i) ↔
   ∀ᶠ d:Draft in uDraft.toFilter, ∀ᶠ t in uTemp.toFilter,P ⟨d.shoot n,t⟩:=Iff.rfl
lemma tickAt_t (n:ℕ):Tendsto Tick.t (tickAt n) uTemp:=
 fun s h => (eventually_tickAt (P:=fun i => i.t∈s)).mpr (Eventually.of_forall fun _ => h)
lemma tickAt_U (σ:Scale) (n:ℕ):
  Tendsto (U σ∘Tick.toShot) (tickAt n) atTop:=by
 intro s h
 refine (eventually_tickAt (P:=fun i => U σ i.toShot∈s)).mpr ?_
 exact ((tendsto_U_draft σ n).eventually (eventually_mem_set.mpr h)).mono fun d hd =>
  Eventually.of_forall fun _ => hd
variable {F:Type} [Field F] [NumberField F] [Places F] (v:FPlace F)
abbrev Coin (t:Temp):Type:=(supply F).Ω v t
structure Toss where
 t:Temp
 ω:Coin v t
structure Draw extends Tick where
 ω:Coin v t
variable {v}
def Toss.draw (b:Shot) (x:Toss v):Draw v:=⟨⟨b,x.t⟩,x.ω⟩
def ave (f:Toss v → ℝ) (t:Temp):ℝ:=
 (supply F).mean v t fun ω => f ⟨t,ω⟩
lemma ave_dom {f:Toss v → ℝ} (h:Dom f):Dom (ave f):=by
 obtain ⟨c,h⟩:=h
 exact ⟨_,fun _ => Mean.abs_le_of _ (fun _ => h _)⟩
lemma converges {ι:Type*} (u:Ultrafilter ι) {f:ι → ℝ}
  (h : ∃ C, ∀ᶠ i in u.toFilter, |f i| ≤ C):
  Tendsto f u (𝓝 (limUnder u f)):=by
 obtain ⟨C,h⟩:=h
 obtain ⟨x,_,hx⟩:=(isCompact_Icc (a := -C) (b:=C)).ultrafilter_le_nhds'
  (u.map f) (h.mono fun _ hi => abs_le.mp hi)
 change Tendsto f u (𝓝 x) at hx
 rwa [hx.limUnder_eq]
lemma converges_dom {ι:Type*} (u:Ultrafilter ι) {f:ι → ℝ} (h:Dom f):
  Tendsto f u (𝓝 (limUnder u f)):=
 converges u ⟨_,Eventually.of_forall h.choose_spec⟩
def sure (v:FPlace F):Filter (Toss v) where
 sets:={s | ∃ c:Toss v → ℝ,(∀ t,Dom (c∘Toss.mk t))∧0≤c ∧
  Tendsto (ave c) uTemp (𝓝 0) ∧ ∀ x∉s,1≤c x}
 univ_sets:=⟨0,fun _ => .zero,le_rfl,by
  simp [show ave (v:=v) 0=fun _ => 0 by ext; simp [ave]],by simp⟩
 sets_of_superset:=by
  rintro s t ⟨c,h,p,l,b⟩ e
  exact ⟨c,h,p,l,fun x a => b x (mt (@e x) a)⟩
 inter_sets:=by
  rintro s t ⟨c,h,p,l,b⟩ ⟨d,k,q,m,e⟩
  refine ⟨c+d,fun t => (h t).add (k t),add_nonneg p q, ?_, ?_⟩
  · rw [show ave (c+d)=ave c+ave d from funext fun t =>
     map_add ((supply F).mean v t) (c∘Toss.mk t) (d∘Toss.mk t)]
    simpa [← Pi.add_def] using l.add m
  · intro x hx
    rcases not_and_or.mp hx with h | h
    · exact le_add_of_le_of_nonneg (b x h) (q x)
    · exact le_add_of_nonneg_of_le (p x) (e x h)
structure Pick (v:FPlace F) where
 u:Ultrafilter (Toss v)
 le : u.toFilter ≤ sure v
lemma Pick.temp (p:Pick v):Tendsto Toss.t p.u.toFilter uTemp:=by
 classical
 intro s h
 exact p.le (U:=Toss.t ⁻¹' s) ⟨fun x => if x.t∈s then 0 else 1,
  fun t => Dom.const (if t∈s then 0 else 1),fun x => by simp; split <;> norm_num,
  tendsto_const_nhds.congr' ((eventually_mem_set.mpr h).mono fun t ht => by simp [ave,ht]),
  fun x hx => by simp [show x.t∉s from hx]⟩
lemma exists_pick {f:Toss v → ℝ} (d:Dom f) {a:ℝ} (h:a<limUnder uTemp (ave f)):
    ∃ p:Pick v,a≤limUnder p.u f:=by
  let s:={x | a≤f x}
  have:(sure v⊓𝓟 s).NeBot:=by
    constructor
    intro eq
    obtain ⟨c,dc,p,l,b⟩:=inf_principal_eq_bot.mp eq
    let K := |d.choose| + |a|
    have hL:=le_of_tendsto_of_tendsto' (converges_dom uTemp (ave_dom d))
      ((l.const_mul K).const_add a) (fun t => by
        let m:=(supply F).mean v t
        change m (f∘Toss.mk t)≤a+K * m (c∘Toss.mk t)
        rw [← smul_eq_mul, ← map_smul, ← m.const a, ← map_add]
        refine m.mono (d.comp _) ((Dom.const _).add ((dc t).smul K)) ?_
        suffices ∀ x,f x≤a+K*c x by exact fun ω => this _
        intro x
        by_cases hx:a≤f x
        · calc f x≤a+K:=by
                  dsimp [K]
                  linarith [d.choose_spec x,le_abs_self (f x),le_abs_self d.choose,neg_le_abs a]
               _≤_:=by
                  gcongr
                  exact le_mul_of_one_le_right (by unfold K; positivity) (b x (not_not_intro hx))
        · exact (not_le.mp hx).le.trans
            (le_add_of_nonneg_right (mul_nonneg (by unfold K; positivity) (p x))))
    exact h.not_ge (by simpa using hL)
  let p:Pick v:=⟨Ultrafilter.of (sure v⊓𝓟 s),(Ultrafilter.of_le _).trans inf_le_left⟩
  exact ⟨p,ge_of_tendsto (converges_dom p.u d)
    (le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right))⟩
instance:Nonempty (Pick v):=
 (exists_pick (v:=v) .zero (sub_one_lt _)).nonempty
abbrev Sample (v:FPlace F):=Draft → Pick v
structure Site (v:FPlace F) where
 n:ℕ
 sample:Sample v
def Site.u (z:Site v):Ultrafilter (Draw v):=
 uDraft.bind fun d => (z.sample d).u.map (Toss.draw (d.shoot z.n))
lemma Site.eventually {z:Site v} {P:Draw v → Prop}:
  (∀ᶠ i in z.u.toFilter,P i) ↔
   ∀ᶠ d in uDraft.toFilter, ∀ᶠ x in (z.sample d).u.toFilter,P (x.draw (d.shoot z.n)):=
 Iff.rfl
lemma Site.tick (z:Site v):Tendsto Draw.toTick z.u.toFilter (tickAt z.n):=by
 intro s h
 refine Site.eventually.mpr ?_
 filter_upwards [eventually_tickAt.mp (eventually_mem_set.mpr h)] with d hd
 exact (z.sample d).temp.eventually hd
section SampleMean
def sampleLimit (f:Draft → Toss v → ℝ) (s:Sample v):=
 limUnder uDraft fun d => limUnder (s d).u (f d)
lemma sample_tendsto {C:ℝ} {f:Draft → Toss v → ℝ}
  (h : ∀ d x, |f d x| ≤ C) (s:Sample v):
  Tendsto (fun d => limUnder (s d).u (f d)) uDraft (𝓝 (sampleLimit f s)):=
 converges_dom uDraft ⟨C,fun d => le_of_tendsto_of_tendsto'
  ((converges_dom (s d).u ⟨_,h d⟩).abs) tendsto_const_nhds (h d)⟩
lemma Site.tendsto {Y:Type*} [TopologicalSpace Y]
  (z:Site v) {f:Draw v → Y} {g:Draft → Y} {a:Y}
  (h:Tendsto g uDraft (𝓝 a))
  (k : ∀ᶠ d in uDraft.toFilter,Tendsto (f∘Toss.draw (d.shoot z.n)) (z.sample d).u (𝓝 (g d))):
  Tendsto f z.u (𝓝 a):=by
 intro s hs
 obtain ⟨b,hb,o,m⟩:=mem_nhds_iff.mp hs
 refine Site.eventually.mpr ?_
 filter_upwards [k,h.eventually (eventually_mem_set.mpr (o.mem_nhds m))] with d k hd
 exact k (mem_of_superset (o.mem_nhds hd) hb)
private lemma exists_sampleMean (v:FPlace F):
  ∃ m:Mean (Sample v), ∀ (C:ℝ) (f:Draft → Toss v → ℝ),(∀ d x, |f d x| ≤ C) →
   Tendsto (fun d => limUnder uTemp (ave (f d))) uDraft (𝓝 (m (sampleLimit f))):=by
 let I:={f:Draft → Toss v → ℝ // ∃ C, ∀ d x, |f d x| ≤ C}
 let target (i:I) d:=limUnder uTemp (ave (i.val d))
 have dom (i:I) d:Dom (i.val d):=⟨_,i.property.choose_spec d⟩
 have at_target (i:I) d:Tendsto (ave (i.val d)) uTemp (𝓝 (target i d)):=
  converges_dom uTemp (ave_dom (dom i d))
 have converges_target (i:I):
   Tendsto (target i) uDraft (𝓝 (limUnder uDraft (target i))):=
  converges_dom uDraft ⟨_,fun d => le_of_tendsto_of_tendsto' (at_target i d).abs
   tendsto_const_nhds fun t => Mean.abs_le_of _ (fun ω => i.property.choose_spec d _)⟩
 refine (Mean.exists_eq (fun i:I => sampleLimit i.val)
  (fun i => limUnder uDraft (target i)) ?_ ?_).elim ?_
 · intro i
   obtain ⟨C,h⟩:=i.property
   refine ⟨C,fun s => le_of_tendsto_of_tendsto' (sample_tendsto h s).abs tendsto_const_nhds ?_⟩
   exact fun d => le_of_tendsto_of_tendsto' ((converges_dom _ (dom i d)).abs) tendsto_const_nhds (h d)
 · intro A _ g p x hx
   by_contra! h
   let w d (b:Pick v) := ∑ a,p a*limUnder b.u ((g a).val d)
   have ex (d:Draft) : ∃ b,(∑ a,p a*target (g a) d)+x/2≤w d b:=by
    let f := ∑ a,p a•(g a).val d
    have D:Dom f:=(bounded _).sum_mem fun a _ => (dom _ _).smul _
    have m:Tendsto (ave f) uTemp (𝓝 (∑ a,p a*target (g a) d)):=by
     convert tendsto_finsetSum _ (fun a _ => (at_target (g a) d).const_mul (p a)) using 1
     ext t
     let L:=((supply F).mean v t).map (Toss.mk t)
     change L f = ∑ a,p a*L ((g a).val d)
     simp [f]
    obtain ⟨b,hb⟩:=exists_pick D (show (∑ a,p a*target (g a) d)+x/2<_
     from m.limUnder_eq.symm ▸ by linarith)
    have l:Tendsto f b.u (𝓝 (w d b)):=by
     convert
      tendsto_finsetSum Finset.univ
       (fun a _ => (converges_dom b.u (dom (g a) d)).const_mul (p a)) using 1
     ext; simp [f,Finset.sum_apply]
    exact ⟨b,hb.trans_eq l.limUnder_eq⟩
   choose s hs using ex
   have L:=le_of_tendsto_of_tendsto'
    ((tendsto_finsetSum Finset.univ fun a _ => (converges_target (g a)).const_mul (p a)).add_const (x/2))
    (tendsto_finsetSum Finset.univ
     fun a _ => (sample_tendsto (g a).property.choose_spec s).const_mul (p a))
    hs
   specialize hx s
   simp only [mul_sub,Finset.sum_sub_distrib] at hx
   linarith
 · intro m hm
   refine ⟨m,fun C f h => ?_⟩
   exact hm ⟨f,C,h⟩ ▸ converges_target ⟨f,C,h⟩
def sampleMean (v:FPlace F):Mean (Sample v):=(exists_sampleMean v).choose
lemma sampleMean_eq (n:ℕ) {f:Draw v → ℝ} (h:Dom f):
  Tendsto (fun d:Draft => limUnder uTemp (ave (f∘Toss.draw (d.shoot n))))
   uDraft (𝓝 (sampleMean v (fun s => limUnder (Site.mk n s).u f))):=by
 let g (d:Draft):=f∘Toss.draw (d.shoot n)
 have eq (s:Sample v):
   limUnder (Site.mk n s).u f=sampleLimit g s:=
  ((Site.mk n s).tendsto (sample_tendsto (f:=g) (fun _ _ => h.choose_spec _) s)
   (Eventually.of_forall fun _ => converges_dom _ (h.comp _))).limUnder_eq
 simp_rw [eq]
 exact (exists_sampleMean v).choose_spec _ g (fun _ _ => h.choose_spec _)
end SampleMean
section Bound
structure Reweight (v:FPlace F) where
 mean : ∀ t,Mean (Coin v t)
 bound:ℝ
 pos:0<bound
 dom : ∀ t f,Dom f → 0≤f → mean t f≤bound*(supply F).mean v t f
def Reweight.sub (r:Reweight v):Submean F:=⟨v,r.mean,r.bound,r.pos,r.dom⟩
private lemma condition {Ω:Type} (m:Mean Ω) (w:Ω → ℝ)
  (hw:0≤w) (le:w≤1) {c:ℝ} (pos:0<c) (lc:c≤1):
  ∃ m':Mean Ω,
   (∀ f,Dom f → 0≤f → m' f≤c⁻¹*m f) ∧
   (c ≤ m w → ∀ a f, Dom f → (∀ i, w i ≠ 0 → a ≤ f i) → a ≤ m' f) := by
 by_cases h : c ≤ m w
 · have d:Dom w:=Dom.zero.sandwich Dom.one hw le
   have l:=pos.trans_le h
   let M:Mean Ω:={
    toFun f:=(m w)⁻¹*m (w*f)
    map_add' f g:=by simp [mul_add]
    map_smul' a f:=by simp [mul_left_comm]
    one':=by simpa using inv_mul_cancel₀ l.ne'
    nonneg':=by
     intro f df hf
     exact mul_nonneg (by positivity)
      (m.nonneg (d.mul df) (fun i => mul_nonneg (hw i) (hf i)))
   }
   refine ⟨M, ?_, ?_⟩
   · intro f df hf
     calc M f≤(m w)⁻¹*m f:=
        mul_le_mul_of_nonneg_left (m.mono (d.mul df) df
              fun i => mul_le_of_le_one_left (hf i) (le i)) (inv_nonneg.mpr l.le)
        _≤_:=mul_le_mul_of_nonneg_right (inv_anti₀ pos h) (m.nonneg df hf)
   · intro _ a f df e
     change a≤(m w)⁻¹*m (w*f)
     rw [le_inv_mul_iff₀ l,mul_comm, ← smul_eq_mul, ← map_smul]
     refine m.mono (d.smul _) (d.mul df) fun i => ?_
     change a*w i≤w i*f i
     by_cases z:w i=0
     · simp [z]
     · rw [mul_comm]
       exact mul_le_mul_of_nonneg_left (e i z) (hw i)
 · exact ⟨m,fun f df hf => le_mul_of_one_le_left (m.nonneg df hf) ((one_le_inv₀ pos).mpr lc),
    fun hc => (h hc).elim⟩
lemma Pick.exists_above (p:Pick v) {f:Toss v → ℝ}
  (d : ∀ᶠ t in uTemp.toFilter,Dom (f∘Toss.mk t)) {a:ℝ}
  (h : ∀ᶠ x in p.u.toFilter,a≤f x):
  ∃ r:Reweight v, ∀ᶠ t in uTemp.toFilter,a≤r.mean t (f∘Toss.mk t):=by
 classical
 let w (x:Toss v):ℝ:=if a≤f x then 1 else 0
 have hw:0≤w:=by intro; dsimp [w]; split <;> norm_num
 have lw:w≤1:=by intro; dsimp [w]; split <;> norm_num
 have dw:Dom w:=Dom.zero.sandwich Dom.one hw lw
 have l:=converges_dom uTemp (ave_dom dw)
 have pos:0<limUnder uTemp (ave w):=by
  by_contra! h'
  have e:=le_antisymm h' (ge_of_tendsto' l fun t =>
   Mean.nonneg _ (dw.comp _) (fun ω => hw _))
  rw [e] at l
  have j : ∀ᶠ x in p.u.toFilter, ¬ a≤f x:=
   p.le ⟨w,fun _ => dw.comp _,hw,l,fun x hx => by
    simp [w,show a≤f x from not_not.mp hx]⟩
  obtain ⟨_,hx,hj⟩:=(h.and j).exists
  exact hj hx
 obtain ⟨c,cpos,k⟩:=exists_between pos
 have lc:c≤1:=k.le.trans (le_of_tendsto' l fun t =>
  Mean.le _ (dw.comp _) (fun ω => lw _))
 choose m j reach using fun t => condition ((supply F).mean v t)
  (w∘Toss.mk t) (fun ω => hw _) (fun ω => lw _) cpos lc
 refine ⟨⟨m,_,inv_pos.mpr cpos,j⟩, ?_⟩
 filter_upwards [l.eventually (lt_mem_nhds k),d] with t tpos dt
 apply reach t tpos.le _ _ dt
 simp [w]
lemma Pick.bound (p:Pick v) {f:Toss v → ℝ}
  (d:Dom f) {c:ℝ}
  (h : ∀ r:Reweight v,limUnder uTemp (fun t => r.mean t (f∘Toss.mk t))≤c):
  limUnder p.u f≤c:=by
 by_contra! j
 obtain ⟨a,k,l⟩:=exists_between j
 obtain ⟨r,e⟩:=p.exists_above (Eventually.of_forall fun _ => d.comp _)
  ((converges_dom p.u d).eventually (le_mem_nhds l))
 exact k.not_ge ((ge_of_tendsto (converges_dom uTemp
  ⟨_,fun t => Mean.abs_le_of (r.mean t) (fun ω => d.choose_spec (Toss.mk t ω))⟩) e).trans (h r))
lemma Pick.vanish (p:Pick v) {f:Toss v → ℝ}
  (d : ∀ t,Dom (f∘Toss.mk t)) (pos:0≤f)
  (l:Tendsto (ave f) uTemp (𝓝 0)):
  Tendsto f p.u (𝓝 0):=by
 refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun x => ha.trans_le (pos x),
  fun a ha => ?_⟩
 refine p.le ⟨a⁻¹•f,fun t => (d t).smul _,fun x => mul_nonneg (by positivity) (pos x),
  ?_,fun x h => (le_inv_mul_iff₀ ha).mpr (by simpa using (show a≤f x from not_lt.mp h))⟩
 have E:ave (a⁻¹•f)=fun t => a⁻¹*ave f t:=
  funext fun t => map_smul ((supply F).mean v t) _ (f∘Toss.mk t)
 rw [E]
 simpa using l.const_mul a⁻¹
end Bound
section Thermal
open BSD.Flat
variable {d:Type} [Fintype d] (atlas:AdelicAtlas (supply F).toSampling d)
lemma Pick.tensor (p:Pick v) (a:Ten (Space Base d) F) (h : ∀ w,a.BasicAt w):
  Tendsto (fun x:Toss v => (atlas.loc v x.t x.ω).real (a.mapCoeff (CPlus.embed v)))
   p.u (𝓝 (atlas.geo.real a)):=by
 have nz:(a.mapCoeff (CPlus.embed v)).NZ ↔ a.NZ:=by
  rw [Ten.nz_iff,Ten.nz_iff]
  exact exists_congr fun i => show CPlus.embed v (a.val i)≠0 ↔ _ by simp
 by_cases ha:a.NZ
 swap
 · have hm : ¬ (a.mapCoeff (CPlus.embed v)).NZ:=mt nz.mp ha
   simp [TF.real_eq_zero _ ha,TF.real_eq_zero _ hm]
 let c:=atlas.geo.real a
 let f (x:Toss v):=(atlas.loc v x.t x.ω).real (a.mapCoeff (CPlus.embed v))
 let g x:=c-f x
 have D (t):Dom (g∘Toss.mk t):=
  (Dom.const c).sub (atlas.loc_dom v t _)
 have P:0≤g:=by
  intro x
  apply sub_nonneg.mpr
  unfold c f
  rw [← WithBot.coe_le_coe,TF.coe_real _ ha,TF.coe_real _ (nz.mpr ha)]
  exact atlas.loc_le _ _ _ _ (h v)
 have L:Tendsto (ave g) uTemp (𝓝 0):=by
  have K:Tendsto (fun t:Temp => a.logHeight/t/wf v) uTemp (𝓝 0):=by
   simpa using ((tendsto_const_nhds (x:=a.logHeight)).div_atTop uTemp_real).div_const (wf v)
  refine squeeze_zero (fun t => Mean.nonneg _ (D t) (fun _ => P _)) (fun t => ?_) K
  change (supply F).mean v t ((fun _ => c)-f∘Toss.mk t)≤_
  rw [map_sub,Mean.const,le_div_iff₀ (wf_pos v),mul_comm]
  have:=atlas.formula t a ha {v} (fun w _ => h w)
  rw [Finset.sum_singleton] at this
  exact this
 have:=(p.vanish D P L).const_sub c
 simpa only [g,sub_sub_cancel,sub_zero] using this
lemma Site.tensor (z:Site v) (σ:Scale) (a:Ten (Space Base d) F) (h : ∀ w,a.BasicAt w):
  Tendsto (fun i:Draw v =>
    (atlas.loc v i.t i.ω).real
     ((a.push (Space.dilate (U σ i.toShot))).mapCoeff (CPlus.embed v))
     / U σ i.toShot)
   z.u (𝓝 (atlas.geo.real a)):=by
 refine z.tendsto tendsto_const_nhds (Eventually.of_forall fun b => ?_)
 let L:=U σ (b.shoot z.n)
 have hL:0<L:=U_pos _ _
 have:=((z.sample b).tensor atlas (a.push (Space.dilate L)) h).div_const L
 rw [atlas.geo_homogeneous hL,mul_div_cancel_left₀ _ hL.ne'] at this
 exact this
end Thermal
end CurveBSD.BSD.H.Approx
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Set Scales
namespace Stock
variable {X:Stock F A} {e:Axis} {f:A → B} {v:Base}
namespace Fork
variable (p:Fork X e f v)
def ends (_p:Fork X e f v) (x:Base×ℝ):Config F A:=
 .record x.1.place id ::ₘ {Obs.record (Base.place (x.2•e.val)) f}
def ask (x:Base×ℝ):ℝ:=
 X.through none (p.ends x)
lemma ask_add (x y):p.ask (x+y)≤p.ask x+p.ask y:=by
 apply CoreImpl.through_join
 simp only [ends,Prod.snd_add,add_smul]
 exact .cons (.singleton (Config.Join.record ..)) (Config.Join.record ..)
lemma ask_smul (c:ℝ≥0) (x):p.ask (c•x)=c*p.ask x:=by
 unfold ask
 rw [← X.through_dilate]
 simp [ends,Obs.dil_record_base,NNReal.smul_def,mul_smul]
lemma ask_diag:p.ask (e.val,1)=X.entropy e.val:=by
 simp only [ask,ends,one_smul,entropy]
 rw [← Multiset.cons_zero,Multiset.cons_swap]
 exact CoreImpl.through_held X none fun s =>
  Config.Holds.post (Config.holds_record (by simp [plus])) _
lemma ask_ready (h:X.Ready e) (r t:ℝ≥0):
  p.ask ((r:ℝ)•(e.val,(1:ℝ))+(t:ℝ)•((0:Base),(1:ℝ))) =
   r*X.entropy e.val+t*(X.map f).entropy e.val:=by
 rw [add_comm (_*_), ← (X.map f).entropy_smul t.coe_nonneg, ← through_record,
  ← h.free_shift _ _ r.coe_nonneg]
 simp only [ask,ends,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
  smul_eq_mul,mul_one,smul_zero,add_zero,Config.shift_singleton,Obs.shift_record_base, add_smul]

 rw [add_comm ((r:ℝ)•e.val)]
def rate:Base×ℝ →+ ℝ:=
 (p.joint.motion p.surj _ p.ask_add p.ask_smul).choose
lemma tends_ask (x):Tendsto (fun s => p.ask (p.joint.eval s+x)-p.ask (p.joint.eval s))
  stream (𝓝 (p.rate x)):=
 (p.joint.motion p.surj _ p.ask_add p.ask_smul).choose_spec.1 x
lemma rate_first (b) (h:AddFirst (p.ask∘p.joint.eval) b) (i) (hi:i<b):
  p.rate (p.joint i)=p.ask (p.joint i):=
 (p.joint.motion p.surj _ p.ask_add p.ask_smul).choose_spec.2 b h i hi
lemma rate_sum:p.rate (e.val,0)+p.rate (0,1)=X.entropy e.val:=by
 have eq (s) (hs:First (X.bound+1) s):
   (p.ask∘p.joint.eval) s=s X.bound*X.entropy e.val:=by
  rw [Function.comp_apply,p.low.eval_two (hs.mono (by omega)),p.here,
   hs _ le_rfl,NNReal.coe_zero,zero_smul,add_zero,← p.ask_diag]
  exact p.ask_smul ..
 rw [← map_add,Prod.mk_add_mk,add_zero,zero_add, ← p.ask_diag, ← p.here]
 apply p.rate_first (X.bound+1) _ _ (Nat.lt_succ_self _)
 intro s t hs ht
 rw [eq _ (hs.add ht),eq _ hs,eq _ ht]
 simp [add_mul]
lemma rate_ready (h:X.Ready e) (hv:v=e.val):
  p.rate (0,1)=(X.map f).entropy e.val:=by
 have eq (s) (hs:First (X.bound+2) s):
   (p.ask∘p.joint.eval) s =
    s X.bound*X.entropy e.val+s (X.bound+1)*(X.map f).entropy e.val:=by
  rw [Function.comp_apply,p.low.eval_two hs,p.here,p.next]
  subst v
  rw [sub_self,p.ask_ready h]
 have ha:AddFirst (p.ask∘p.joint.eval) (X.bound+2):=by
  intro s t hs ht
  rw [eq _ (hs.add ht),eq _ hs,eq _ ht]
  simp
  ring
 subst v
 have g:=p.rate_first _ ha _ (Nat.lt_succ_self _)
 rw [p.next,sub_self] at g
 exact g.trans (by simpa using p.ask_ready h 0 1)
def bare (s:Scales) (a:Base) (b:ℝ):Config F X.Label:=
 .record a.place X.sym ::ₘ
 .record (Base.place (p.delta.eval s+b•e.val)) (f∘X.sym) ::ₘ
 (X.state.eval s).shift (-p.y.eval s)
def M (s:Scales) (a:Base) (b:ℝ):Config F X.Label:=
 .record (p.side.eval s).place X.sym ::ₘ p.bare s a b
lemma M_dep (a b):DependsOn (fun s => p.M s a b) (Iio p.bound):=by
 intro s t h
 change p.M s a b=p.M t a b
 rw [M,bare,p.high_side.dep h,p.high_y.dep h,p.high_delta.dep h,
  (X.supp.mono (Iio_subset_Iio p.after.le)).dep h]
 rfl
lemma M_join (s t a b c d):
  Config.Join (p.M s a b) (p.M t c d) (p.M (s+t) (a+c) (b+d)):=by
 simp only [M,bare,Coeff.eval_plus,neg_add,add_smul]
 rw [add_add_add_comm (p.delta.eval s) (p.delta.eval t)]
 exact .cons (.cons (.cons ((X.state.join ..).shift ..) (Config.Join.record ..))
  (Config.Join.record ..)) (Config.Join.record ..)
lemma M_old (s a b):(X.state.eval s).shift (-p.y.eval s)≤p.M s a b:=by
 unfold M bare
 exact (Multiset.le_cons_self ..).trans ((Multiset.le_cons_self ..).trans (Multiset.le_cons_self ..))
lemma bare_old (s a b):(p.bare s a b).Holds (Base.place (-p.y.eval s)) X.sym:=by
 have h:((X.state.eval s).shift (-p.y.eval s)).Holds
   (Base.place (0 + -p.y.eval s)) X.sym:=(X.holds s).shift _
 rw [zero_add] at h
 exact h.mono ((Multiset.le_cons_self ..).trans (Multiset.le_cons_self ..))
lemma holds_old (s a b):(p.M s a b).Holds (Base.place (-p.y.eval s)) X.sym:=
 (p.bare_old s a b).mono (Multiset.le_cons_self ..)
lemma holds_side (s a b):(p.M s a b).Holds (p.side.eval s).place X.sym:=
 Config.holds_rec _ _ _
lemma holds_y (s a b):(p.M s a b).Holds a.place X.sym:=
 Config.holds_record (by simp [M,bare])
lemma holds_z (s a b):
  (p.M s a b).Holds (Base.place (p.delta.eval s+b•e.val)) (f∘X.sym):=
 Config.holds_record (by simp [M,bare])
lemma holds_z_zero (s a):
  (p.M s a 0).Holds (p.delta.eval s).place (f∘X.sym):=by simpa using p.holds_z s a 0
lemma side_zero (a b):
  Tendsto (fun s => price none (p.M s a b)-price none (p.bare s a b)) stream (𝓝 0):=by
 exact Straight.price none (fun s => p.bare s a b) X.sym
  (fun s => -p.y.eval s) (fun _ => a) _ (fun s => p.bare_old s a b) (fun _ => Config.holds_rec _ _ _)
  (axis_ne e) (by simpa using p.along_side) (p.after_side a)
lemma bare_splice (s t a b):
  p.bare (splice X.bound s t) a b =
   (X.plus (p.ends (p.joint.eval t+(a,b))) s).shift (-p.y.eval t):=by
 simp only [bare,ends,splice_left X.supp.dep,splice_right p.low_delta.dep,
  splice_right p.low_y.dep,Prod.fst_add,Prod.snd_add,plus,Config.pull_cons,
  Config.pull_singleton,Obs.pull_record,Function.id_comp,Multiset.add_cons,
  Config.plus_singleton,Config.shift_cons,Obs.shift_record_base,add_smul]
 rw [← p.eval_y,← p.eval_l, ← p.eval_z,p.eval_delta,
  show p.y.eval t+a + -p.y.eval t=a by abel,
  show p.z.eval t+b•e.val + -p.y.eval t=_-p.y.eval t+b•e.val by abel]
lemma rate_bare (a b):
  Tendsto (fun s => price none (p.bare s a b)-price none (p.bare s 0 0)) stream
   (𝓝 (p.rate (a,b))):=by
 refine (lex_splice X.bound).combine (.of_forall fun t => ?_) (p.tends_ask (a,b))
 simp only [bare_splice,price_shift,Prod.mk_zero_zero,add_zero]
 exact CoreImpl.tendsto_sub ..
lemma rate_M (a b):
  Tendsto (fun s => price none (p.M s a b)-price none (p.M s 0 0)) stream
   (𝓝 (p.rate (a,b))):=by
 have h:=((p.side_zero a b).add (p.rate_bare a b)).sub (p.side_zero 0 0)
 rw [zero_add,sub_zero] at h
 exact h.congr fun s => by ring
lemma rate_drop (a b m):
  Tendsto (fun s => price none (p.M (drop m s) a b)-price none (p.M (drop m s) 0 0))
   stream (𝓝 (p.rate (a,b))):=
 (Short.tendsto_drop
  (Short.map₂ ⟨_,p.M_dep a b⟩ ⟨_,p.M_dep 0 0⟩ (fun w w' => price none w-price none w')) m).mpr
  (p.rate_M a b)
lemma pass_y (s):
  Obs.record e.val.place X.sym ::ₘ p.M s 0 0 =
   Obs.record (Base.place 0) X.sym ::ₘ p.M s e.val 0:=by
 unfold M bare
 rw [Multiset.cons_swap,Multiset.cons_swap (Obs.record (Base.place 0) _)
  (Obs.record (p.side.eval s).place _),Multiset.cons_swap (Obs.record e.val.place _)]
lemma pass_z (s a):
  Obs.record (Base.place (p.delta.eval s+e.val)) (f∘X.sym) ::ₘ p.M s a 0 =
   Obs.record (p.delta.eval s).place (f∘X.sym) ::ₘ p.M s a 1:=by
 simp only [M,bare,zero_smul,one_smul,add_zero]
 simp only [← Multiset.singleton_add]
 ac_rfl
lemma copy_y:
  Tendsto (fun s => price none (.record e.val.place X.sym ::ₘ p.M s 0 0) -
    price none (p.M s 0 0)) stream (𝓝 (p.rate (e.val,0))):=by
 have t:=Straight.price none (fun s => p.M s e.val 0) X.sym _ _ (fun _ => 0)
  (fun s => p.holds_old s e.val 0) (fun s => p.holds_y s e.val 0) (axis_ne e)
  (by simpa using p.along_y) (by simpa using Straight.self e.val)
 simpa only [pass_y,sub_add_sub_cancel,zero_add] using t.add (p.rate_M e.val 0)
lemma copy_z:
  Tendsto (fun s => price none
    (.record (Base.place (p.delta.eval s+e.val)) (f∘X.sym) ::ₘ p.M s 0 0) -
    price none (p.M s 0 0)) stream (𝓝 (p.rate (0,1))):=by
 have t:=Straight.price none (fun s => p.M s 0 1) (f∘X.sym) _ _ p.delta.eval
  (fun s => (p.holds_old s 0 1).post f) (fun s => p.holds_z s 0 1) (axis_ne e)
  (by simpa [p.eval_delta] using p.along_z) (by simpa using Straight.self e.val)
 simpa only [pass_z,sub_add_sub_cancel,zero_add] using t.add (p.rate_M 0 1)
lemma free_y (hv:v≠0):
  Tendsto (fun s => price none (.record v.place (f∘X.sym) ::ₘ p.M s 0 0) -
    price none (p.M s 0 0)) stream (𝓝 0):=
 Straight.price none _ _ _ _ _ (fun s => (p.holds_y s 0 0).post f)
  (fun s => p.holds_z_zero s 0) hv (by simpa using Straight.self v) (p.along_gap hv)
lemma free_z (hv:v≠0):
  Tendsto (fun s => price none
    (.record (Base.place (p.delta.eval s + -v)) (f∘X.sym) ::ₘ p.M s 0 0) -
    price none (p.M s 0 0)) stream (𝓝 0):=
 Straight.price none _ _ _ _ _ (fun s => (p.holds_y s 0 0).post f)
  (fun s => p.holds_z_zero s 0) hv (by simpa [sub_eq_add_neg] using p.along_gap hv) (by simpa using Straight.self v)
end Fork
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Set Scales PState
lemma Config.Holds.base {W:Config F Λ} {f:Λ → A} {x:Base}
  (h:W.Holds x.place f) (u:Base):
  (W.shift u).Holds (Base.place (x+u)) f:=
 h.shift u
lemma Config.Holds.back {W:Config F Λ} {f:Λ → A} {x:Base}
  (h:W.Holds x.place f):(W.shift (-x)).Holds 0 f:=by
 simpa [Base.place] using h.base (-x)
lemma DynObs.face_record_late (f:Λ → A) {u:Coeff Base} {b} (h:u.Supp (Ici b)):
  face b (record u f)=(record 0 f:DynObs F Λ):=by
 simp [face,record,DynPose.face,h.plane.face_eq_zero,(Coeff.supp_zero _).face_eq_zero]
 simp [Coeff.plane]
lemma Coeff.Supp.clip_zero {u:Coeff Base} {b} (h:u.Supp (Ici b)) (s):
  u.eval (clip b s)=0:=by
 rw [← Coeff.eval_face,h.face_eq_zero,Coeff.eval_zero]
lemma drop_splice (m b s t):
  drop m (splice (m+b) s t)=splice b (drop m s) (drop m t):=by
 funext; simp [drop,splice]
lemma Coeff.Supp.delay_low {V:Type*} [Zero V] {u:Coeff V} {b}
  (h:u.Supp (Ici b)) (m):(u.delay m).Supp (Ici (m+b)):=
 h.delay _ (fun _ hi => Nat.add_le_add_left hi m)
namespace Stock
variable {X:Stock F A} {e:Axis} {f:A → B} {v:Base}
namespace Fork
variable (p:Fork X e f v)
def old:=X.state.shift (-p.y)
lemma old_face:p.old.face X.bound=X.state:=by
 rw [old,face_shift,X.supp.face,p.low_y.neg.face_eq_zero,shift_zero]
lemma old_cut:p.old.Cut X.bound X.sym:=
 ⟨by simp [old,X.supp.front],by rw [p.old_face]; exact X.holds⟩
def sides:PState F X.Label:=
 {DynObs.record p.delta (f∘X.sym)}+{DynObs.record p.side X.sym}
lemma sides_later:p.sides.Later X.bound X.sym:=
 .add (.record p.low_delta (.of _ _)) (.record p.low_side (.self _))
def trunk:PState F X.Label:=p.old+p.sides
lemma trunk_supp:p.trunk.Supp (Iio p.bound):=by
 rw [trunk,sides,supp_add,supp_add]
 exact ⟨(X.supp.mono (Iio_subset_Iio p.after.le)).shift p.high_y.neg,
  supp_record p.high_delta _,supp_record p.high_side _⟩
lemma trunk_quote:p.trunk.Quote X.bound X.sym X.rebate:=
 ((Quote.of_stock X le_rfl).shift p.low_y.neg).add p.sides_later
lemma trunk_eval (s a):
  p.trunk.eval s+{Obs.record a.place X.sym}=p.M s a 0:=by
 simp only [trunk,old,sides,eval_add,eval_shift,Coeff.eval_neg,eval_singleton,
  DynObs.eval_record,M,bare,zero_smul,add_zero,← Multiset.singleton_add]
 ac_rfl
abbrev Y:Stock F A where
 Label:=X.Label
 state:=p.trunk+{DynObs.record 0 X.sym}
 sym:=X.sym
 bound:=p.bound
 supp:=(supp_add ..).mpr ⟨p.trunk_supp,supp_record (Coeff.supp_zero _) _⟩
 holds:=holds_record_zero _ _ (by simp)
lemma Y_eval (s):p.Y.state.eval s=p.M s 0 0:=by
 simp only [Y,eval_add,eval_singleton,DynObs.eval_record,Coeff.eval_zero,trunk_eval]
abbrev Z:Stock F B where
 Label:=X.Label
 state:=p.Y.state.shift (-p.delta)
 sym:=f∘X.sym
 bound:=p.bound
 supp:=p.Y.supp.shift p.high_delta.neg
 holds s:=by
  rw [eval_shift,Coeff.eval_neg,Y_eval]
  exact (p.holds_z_zero s 0).back
lemma Y_eq:p.Y.state=p.old+(p.sides+{DynObs.record 0 X.sym}):=add_assoc ..
lemma late:Later (p.sides+{DynObs.record 0 X.sym}) X.bound X.sym:=
 p.sides_later.add (.record (Coeff.supp_zero _) (.self _))
lemma potential_Y:p.Y.state.potential≤X.state.potential:=by
 rw [p.Y_eq]
 exact (p.old_cut.le p.late (by simp only [sides,free_add,free_record,and_self])).trans_eq
  (by rw [p.old_face])
lemma fare_clip (z:X.Label → C) (x s):
  (p.Y.state.eval (clip X.bound s)).fare z x=(X.state.eval s).fare z x:=by
 rw [p.Y_eq,p.old_cut.fare_clip p.late,p.old_face]
lemma continues_Y:X.Continues e p.Y where
 le g d:=(p.Y.map g).entropy_clip_le X.bound d <|
  (X.fare_map g d).congr fun s => (p.fare_clip _ _ s).symm
 steps:=by
  refine .single ⟨0,id,p.y,p.a,Function.surjective_id,rfl,
   by simpa using p.low_y,by simpa using p.low_a,fun s => ?_⟩
  rw [p.Y_eval, ← p.eval_side]
  exact ⟨by simpa using p.M_old s 0 0,p.holds_side s 0 0⟩
lemma Y_rate:p.Y.entropy e.val=p.rate (e.val,0):=by
 refine tendsto_nhds_unique (p.Y.fare _) ?_
 simp only [p.Y_eval]
 exact p.copy_y
lemma Y_free:(p.Y.map f).entropy v=0:=by
 by_cases hv:v=0
 · subst v; exact entropy_zero _
 refine tendsto_nhds_unique (p.Y.fare_map f _) ?_
 simp only [p.Y_eval]
 exact p.free_y hv
lemma fare_Z (z:X.Label → C) (x s):
  (p.Z.state.eval s).fare z x=(p.Y.state.eval s).fare z (p.delta.eval s+x):=by
 simp only [Z,eval_shift,Coeff.eval_neg,Config.fare_shift,sub_neg_eq_add,add_comm]
lemma Z_le (g:B → C) (d):
  (p.Z.map g).entropy d≤((X.map f).map g).entropy d:=by
 refine (p.Z.map g).entropy_clip_le X.bound d <|
  (X.fare_map (g∘f) d).congr fun s => ?_
 change _=(p.Z.state.eval _).fare _ _
 rw [p.fare_Z,p.low_delta.clip_zero,zero_add,p.fare_clip]
 rfl
lemma Z_rate:p.Z.entropy e.val=p.rate (0,1):=by
 refine tendsto_nhds_unique (p.Z.fare _) ?_
 simp only [p.fare_Z,p.Y_eval]
 exact p.copy_z
lemma Z_free:p.Z.entropy (-v)=0:=by
 by_cases hv:v=0
 · subst v; simp
 refine tendsto_nhds_unique (p.Z.fare _) ?_
 simp only [p.fare_Z,p.Y_eval]
 exact p.free_z hv
def align (m:ℕ) (d:Coeff Base):PState F X.Label:=
 p.trunk.delay m+{DynObs.record d X.sym}
lemma align_eval (m d s):
  (p.align m d).eval s=p.M (drop m s) (d.eval s) 0:=by
 simp only [align,eval_add,eval_delay,eval_singleton,DynObs.eval_record,trunk_eval]
lemma align_z (m d s):
  ((p.align m d).eval s).Holds ((p.delta.delay m).eval s).place (f∘X.sym):=by
 rw [align_eval,Coeff.eval_delay]
 exact p.holds_z_zero _ _
lemma align_old (m d s):
  (X.state.eval (drop m s)).shift (-(p.z.delay m).eval s) ≤
   ((p.align m d).eval s).shift (-(p.delta.delay m).eval s):=by
 rw [align_eval,Coeff.eval_delay,Coeff.eval_delay]
 have e (t) : -p.z.eval t = -p.y.eval t + -p.delta.eval t:=by
  rw [p.eval_delta]; abel
 rw [e,Config.shift_add]
 exact Multiset.map_le_map (p.M_old ..)
variable {m:ℕ} {d:Coeff Base} (h:d.Supp (Ici (m+p.bound)))
include h
lemma align_quote:(p.align m d).Quote (m+X.bound) X.sym X.rebate:=
 (p.trunk_quote.delay m).add (.record
  (h.mono (Ici_subset_Ici.mpr (Nat.add_le_add_left p.after.le _))) (.self _))
omit h in
lemma trunk_delayed:(p.trunk.delay m).Supp (Iio (m+p.bound)):=
 p.trunk_supp.delay _ (fun _ hi => Nat.add_lt_add_left hi _)
lemma align_face:
  (p.align m d).face (m+p.bound)=p.Y.state.delay m:=by
 rw [align,face_add,p.trunk_delayed.face]
 change _+{DynObs.face _ _}=_
 have:Coeff.delay m (0:Coeff Base)=0:=Finsupp.embDomain_zero _
 simp only [DynObs.face_record_late _ h,Y,delay_add_state,delay_singleton,DynObs.delay_record,this]
lemma align_cut:(p.align m d).Cut (m+p.bound) X.sym where
 front:=by
  rw [align,front_add]
  exact ⟨p.trunk_delayed.front,by simp [Front,DynObs.record,-Prod.forall]⟩
 holds s:=by
  rw [p.align_face h,eval_delay]
  exact p.Y.holds _
lemma align_splice (s t):
  (p.align m d).eval (splice (m+p.bound) s t)=p.M (drop m s) (d.eval t) 0:=by
 rw [align_eval,drop_splice,splice_right h.dep]
 exact splice_left (p.M_dep ..) _ _
lemma start_splice (s t):
  (p.Y.send m d).eval (splice (m+p.bound) s t)=(p.M (drop m s) 0 0).shift (d.eval t):=by
 rw [p.Y.send_splice (b:=m+p.bound) le_rfl h,p.Y_eval]
omit h in
lemma echo_M {S:PState F X.Label} {L:Scales → Config F X.Label}
  (hs:S.face (m+p.bound)=p.Y.state.delay m) (t) (a:Base) (b:ℝ)
  (j : ∀ s,Config.Join (L s) ((p.M (drop m s) a b).shift (-a))
   (S.eval (splice (m+p.bound) (s+s) t))):
  S.Echo (m+p.bound) X.sym t L (p.rate (a,b)):=by
 refine ⟨_,fun _ => (p.holds_y _ a b).back,j,?_⟩
 simp only [price_shift,hs,eval_delay,p.Y_eval]
 exact p.rate_drop a b m
lemma swing:(p.align m d).Swing (p.Y.send m d) (m+p.bound) X.sym:=by
 have s:=p.Y.send_face (b:=m+p.bound) le_rfl h
 refine ⟨p.align_cut h,p.Y.cut_send le_rfl h,(p.align_face h).trans s.symm,fun t => ?_⟩
 refine ⟨_,p.echo_M (p.align_face h) t (d.eval t) 0 (fun r => ?_),?_⟩
 · rw [p.align_splice h,p.start_splice h,drop_add]
   simpa using (p.M_join (drop m r) (drop m r) 0 0 (d.eval t) 0).shift
    (d.eval t) (-d.eval t)
 rw [← map_neg,Prod.neg_mk,neg_zero]
 refine p.echo_M s t _ _ fun r => ?_
 rw [p.align_splice h,p.start_splice h,drop_add]
 simpa using (p.M_join (drop m r) (drop m r) (d.eval t) 0 (-d.eval t) 0).shift 0 (d.eval t)
lemma earns:(p.align m d).Earns (m+p.bound) X.sym (f∘X.sym)
  (fun s => (p.delta.delay m).eval s+e.val) (p.rate (0,1)):=by
 intro t
 rw [← map_neg,Prod.neg_mk,neg_zero]
 refine ⟨(fun s => p.M (drop m s) (d.eval t) 1),
  p.echo_M (p.align_face h) t _ _ (fun s => ?_),fun s => ?_⟩
 · rw [p.align_splice h,drop_add]
   simpa using p.M_join (drop m s) (drop m s) (d.eval t) 1 0 (-1)
 dsimp only
 rw [p.align_splice h,Coeff.eval_delay,drop_splice,splice_left p.high_delta.dep]
 exact Config.After.record (p.pass_z ..)
end Fork
end Stock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
open Set Scales PState HeightGame
namespace Stock
variable {X:Stock F A} {e:Axis} {f:A → B} {v:Base}
namespace Fork
variable (p:Fork X e f v)
variable (q:Extractor p.Y)
def lane (i:q.I):q.Λ → X.Label:=q.rack.p (some i)
def aligned (i:q.I):PState F p.Y.Label:=
 p.align q.m (q.d i)
lemma substate (i:q.I) (s):
  ((p.aligned q i).eval s).pull (p.lane q i)≤(q.load (p.aligned q)).eval s:=by
 rw [Extractor.load,eval_add,Extractor.heap,Rack.eval_pile]
 refine le_trans ?_ (Multiset.le_add_right ..)
 exact q.rack.le_stack _ (some i)
def output:PState F q.Λ:=(q.load (p.aligned q)).shift (-(p.delta.delay q.m))
abbrev harvest:Stock F (q.I → B) where
 Label:=q.Λ
 state:=p.output q
 bound:=max (q.m+X.bound) (p.output q).exists_supp.choose
 supp:=(p.output q).exists_supp.choose_spec.mono (Iio_subset_Iio (le_max_right ..))
 sym l i:=f (X.sym (p.lane q i l))
 holds s:=by
  rw [output,eval_shift,Coeff.eval_neg]
  exact (Config.holds_tuple (fun i =>
   ((p.align_z q.m (q.d i) s).pull _).mono (p.substate q i s))).back
lemma fare_harvest (z:q.Λ → C) (x s):
  ((p.harvest q).state.eval s).fare z x =
   ((q.load (p.aligned q)).eval s).fare z ((p.delta.delay q.m).eval s+x):=by
 simp only [harvest,output,eval_shift,Coeff.eval_neg,Config.fare_shift,sub_neg_eq_add,add_comm]
lemma reads_output:Reads q.key (p.harvest q).sym:=
 fun _ _ h => funext fun i => congrArg f (congrFun h (some i))
lemma harvest_swing:
  (q.heap (p.aligned q)).Swing (q.heap q.start) (q.m+p.bound) q.key:=by
 apply q.rack.swing
 rintro (_|i)
 · exact q.cut_aux.swing
 · exact p.swing (q.shift i)
lemma harvest_rebate:
  q.aux.discount+Fintype.card q.I*X.rebate≤(p.harvest q).rebate:=
 rebate_bound _ (le_max_left ..)
  (((q.load_quote (S:=p.aligned q) p.after.le (fun i => p.align_quote (q.shift i))).shift
   (p.low_delta.delay_low q.m).neg).read (p.reads_output q))
lemma height_split {ε:ℝ} (h:q.Extracts ε):
  p.Y.height+(p.harvest q).height/Fintype.card q.I≤X.height+ε:=by
 have pot:(p.harvest q).state.potential=(q.load q.start).potential:=
  (potential_shift ..).trans ((p.harvest_swing q).settle q.late)
 have step:(p.harvest q).height/Fintype.card q.I≤p.Y.rebate-X.rebate+ε:=by
  rw [div_le_iff₀ (by positivity),height_def,pot]
  refine (sub_le_sub (show _<_ from h).le (p.harvest_rebate q)).trans_eq ?_
  ring
 rw [height_def,X.height_def]
 linarith [p.potential_Y]
lemma face_fare (i:q.I) (z:X.Label → C) (x s):
  (((q.heap (p.aligned q)).face (q.m+p.bound)).eval s).fare (z∘p.lane q i) x =
   (p.Y.state.eval (drop q.m s)).fare z x:=by
 rw [Extractor.heap,Rack.face_pile,Rack.eval_pile]
 refine (q.rack.fare _ (some i) z x).trans ?_
 change (((p.align q.m (q.d i)).face (q.m+p.bound)).eval s).fare z x=_
 rw [p.align_face (q.shift i),eval_delay]
lemma fare_lane (i:q.I) (z:X.Label → C) (x s):
  ((p.harvest q).state.eval (clip (q.m+p.bound) s)).fare (z∘p.lane q i) x =
   (p.Z.state.eval (drop q.m s)).fare z x:=by
 rw [p.fare_harvest,Extractor.load,(p.harvest_swing q).left.fare_clip q.late,
  p.face_fare,p.fare_Z,Coeff.eval_delay,clip,drop_splice,
  splice_left p.high_delta.dep]
lemma lane_le (i:q.I) (g:B → C) (x):
  ((p.harvest q).map fun z => g (z i)).entropy x≤(p.Z.map g).entropy x:=
 Stock.entropy_clip_le _ (q.m+p.bound) x <|
  (((p.Z.state.short.map (fun W => W.fare (g∘p.Z.sym) x)).tendsto_drop q.m).mpr
   (p.Z.fare_map g x)).congr fun s => (p.fare_lane q i (g∘p.Z.sym) x s).symm
lemma continues_harvest (i:q.I):(X.map f).Continues e ((p.harvest q).map fun z => z i) where
 le g x:=(p.lane_le q i g x).trans (p.Z_le g x)
 steps:=by
  refine .single ⟨q.m,p.lane q i,p.z.delay q.m,-(p.l.delay q.m),
   q.rack.surj (some i),rfl,p.low_z.delay_low q.m,(p.low_l.delay_low q.m).neg,
   fun s => ⟨?_,?_⟩⟩
  · change _≤(p.output q).eval s
    rw [output,eval_shift,Coeff.eval_neg,← Config.pull_shift]
    have le:_≤(Config.shift (-(p.delta.delay q.m).eval s)
      ((p.aligned q i).eval s)).pull (p.lane q i):=
     Multiset.map_le_map (p.align_old q.m (q.d i) s)
    rw [Config.pull_shift] at le
    exact le.trans (Multiset.map_le_map (p.substate q i s))
  · simpa [p.eval_z,Base.place] using ((p.harvest q).map (fun z => z i)).holds s
lemma harvest_upper (x):
  (p.harvest q).entropy x≤Fintype.card q.I*p.Z.entropy x:=by
 refine ((p.harvest q).entropy_tuple id x).trans ?_
 simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => p.lane_le q i id x)
lemma harvest_free:(p.harvest q).entropy (-v)=0:=
 ((p.harvest_upper q (-v)).trans (by rw [p.Z_free,mul_zero])).antisymm ((p.harvest q).entropy_nonneg _)
lemma harvest_earns:
  (q.heap (p.aligned q)).Earns (q.m+p.bound) q.key (p.harvest q).sym
   (fun s => (p.delta.delay q.m).eval s+e.val)
   (Fintype.card q.I*p.rate (0,1)):=by
 let r (i:Option q.I):=i.elim 0 (fun _ => p.rate (0,1))
 rw [show _*p.rate (0,1) = ∑ i,r i by simp [r,Fintype.sum_option]]
 apply q.rack.earns (Sockets.funcs (fun _ => ()) (fun _ => f∘X.sym))
 · rintro (_|i)
   · exact q.cut_aux.earns_zero _ _
   · exact p.earns (q.shift i)
 · rintro (_|i)
   · exact fun _ _ _ => rfl
   · exact fun _ _ h => congrFun h i
lemma harvest_rate:
  (p.harvest q).entropy e.val=Fintype.card q.I*p.rate (0,1):=
 le_antisymm ((p.harvest_upper q e.val).trans_eq (by rw [p.Z_rate]))
  ((p.harvest_earns q).le (p.harvest_swing q).left q.late
   (((p.harvest q).fare e.val).congr fun s => p.fare_harvest q _ _ s))
lemma split {ε:ℝ} (hε:0<ε):
  ∃ (R:Stock F A) (I:Type) (_:Fintype I) (_:Nonempty I) (T:Stock F (I → B)),
   R.Ready e∧T.Ready e ∧
   X.Continues e R∧(∀ i,(X.map f).Continues e (T.map fun z => z i)) ∧
   (R.map f).Also v∧T.entropy (-v)=0 ∧
   R.entropy e.val=p.rate (e.val,0) ∧
   T.entropy e.val=Fintype.card I*p.rate (0,1) ∧
   R.height+T.height/Fintype.card I≤X.height+ε:=by
 obtain ⟨t,ht⟩:=extractor p.Y hε
 have y:=p.Y.continues_promote e
 have z:=(p.harvest t).continues_promote e
 obtain ⟨R,costock,eq,le,ready,also⟩:=(p.Y.promote e).enforce
  (fun _:Unit => f) (fun _ => v) (fun _ => (y.map f).free p.Y_free)
 refine ⟨R,t.I,inferInstance,inferInstance,(p.harvest t).promote e,
  ready e (p.Y.ready_promote e),ready_promote .., (p.continues_Y.trans y).trans (costock e),
  fun i => (p.continues_harvest t i).trans (z.map _),also (),
  z.free (p.harvest_free t), ?_,(entropy_promote ..).trans (p.harvest_rate t),
  le_trans (add_le_add (le.trans (height_promote ..))
   (div_le_div_of_nonneg_right (height_promote ..) (by positivity))) (p.height_split t ht)⟩
 rw [← p.Y_rate, ← p.Y.entropy_promote e,entropy,eq]
 rfl
end Fork
end Stock
namespace Stock.SplitImpl
variable (X:Stock F A)
lemma reveal {e:Axis} (he:X.Ready e) (f:A → B) {ε:ℝ} (hε:0<ε):
  ∃ (Y:Stock F A) (I:Type) (_:Fintype I) (_:Nonempty I) (Z:Stock F (I → B)),
   Y.Ready e∧Z.Ready e ∧
   X.Continues e Y∧(∀ i,(X.map f).Continues e (Z.map fun z => z i)) ∧
   (Y.map f).Also e.val ∧
   Y.entropy e.val=X.entropy e.val-(X.map f).entropy e.val ∧
   Z.entropy e.val=Fintype.card I*(X.map f).entropy e.val ∧
   Y.height+Z.height/Fintype.card I≤X.height+ε:=by
 obtain ⟨p⟩:Nonempty (Fork X e f e.val):=inferInstance
 obtain ⟨Y,I,i,j,Z,a,b,c,d,v,-,y,z,w⟩:=p.split hε
 refine ⟨Y,I,i,j,Z,a,b,c,d,v,?_,by rw [z,p.rate_ready he rfl],w⟩
 rw [y, ← p.rate_sum,p.rate_ready he rfl,add_sub_cancel_right]
lemma cut (e:Axis) (v:Base) {ε:ℝ} (hε:0<ε):
  ∃ (Y:Stock F A) (I:Type) (_:Fintype I) (_:Nonempty I) (Z:Stock F (I → A)),
   Y.Ready e∧Z.Ready e ∧
   X.Continues e Y∧(∀ i,X.Continues e (Z.map fun z => z i)) ∧
   Y.entropy v=0∧Z.entropy (-v)=0 ∧
   Y.entropy e.val+Z.entropy e.val/Fintype.card I=X.entropy e.val ∧
   Y.height+Z.height/Fintype.card I≤X.height+ε:=by
 obtain ⟨p⟩:Nonempty (Fork X e id v):=inferInstance
 obtain ⟨Y,I,i,j,Z,a,b,c,d,v',z',y,z,w⟩:=p.split hε
 refine ⟨Y,I,i,j,Z,a,b,c,d,Y.entropy_zero_of_also v',z', ?_,w⟩
 rw [y,z,mul_div_cancel_left₀ _ (by positivity),p.rate_sum]
end Stock.SplitImpl
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped Topology NNReal
variable {F:Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I:Type}
namespace Stock
variable (X:Stock F A)
lemma reveal {e:Axis} (he:X.Ready e) (f:A → B) {ε:ℝ} (hε:0<ε):
  ∃ (Y:Stock F A) (I:Type) (_:Fintype I) (_:Nonempty I) (Z:Stock F (I → B)),
   Y.Ready e∧Z.Ready e ∧
   X.Continues e Y∧(∀ i,(X.map f).Continues e (Z.map fun z => z i)) ∧
   (Y.map f).Also e.val ∧
   Y.entropy e.val=X.entropy e.val-(X.map f).entropy e.val ∧
   Z.entropy e.val=Fintype.card I*(X.map f).entropy e.val ∧
   Y.height+Z.height/Fintype.card I≤X.height+ε:=by
 exact SplitImpl.reveal X he f hε
lemma cut (e:Axis) (v:Base) {ε:ℝ} (hε:0<ε):
  ∃ (Y:Stock F A) (I:Type) (_:Fintype I) (_:Nonempty I) (Z:Stock F (I → A)),
   Y.Ready e∧Z.Ready e ∧
   X.Continues e Y∧(∀ i,X.Continues e (Z.map fun z => z i)) ∧
   Y.entropy v=0∧Z.entropy (-v)=0 ∧
   Y.entropy e.val+Z.entropy e.val/Fintype.card I=X.entropy e.val ∧
   Y.height+Z.height/Fintype.card I≤X.height+ε:=by
 exact SplitImpl.cut X e v hε
end Stock
end CurveBSD.BSD.H
end
end
