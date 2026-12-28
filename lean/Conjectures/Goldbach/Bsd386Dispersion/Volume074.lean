import Conjectures.Goldbach.Bsd386Dispersion.Volume059
import Conjectures.Goldbach.Bsd386Dispersion.Volume064
import Conjectures.Goldbach.Bsd386Dispersion.Volume065
import Conjectures.Goldbach.Bsd386Dispersion.Volume066
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open MeasureTheory Set Filter
open scoped Classical
namespace BSD.P2.Primary
open SharedCat
variable {ι:Type}
open Real Score
open scoped Topology
variable [Fintype ι]
section
variable {I:Ink ι} {X:Type*} [CompleteLattice X] [MetricSpace X]
  [LengthLattice X] [CompleteSpace X]
omit [Fintype ι] in
lemma add_of_support {f g h:Score X} (hf:0≤f) (hg:0≤g)
  (d:Disjoint (f.strict 0) (g.strict 0)) (le:f≤h) (le':g≤h)
  (eq : ∀ t:ℝ,0≤t →
   size (h.strict t)=size (f.strict t)+size (g.strict t)):
  f+g=h:=by
 apply le_antisymm
 · apply add_le_iff'.mpr; intro a b
   obtain ia|ia:=le_or_gt a 0
   · exact inf_le_right.trans ((le' _).trans (h.antitone (by linarith)))
   obtain ib|ib:=le_or_gt b 0
   · exact inf_le_left.trans ((le _).trans (h.antitone (by linarith)))
   · exact (d (inf_le_left.trans (f.level_le_strict ia))
       (inf_le_right.trans (g.level_le_strict ib))).trans bot_le
 · suffices h≤f⊔g by
    exact this.trans (sup_le (by simpa using add_mono (le_refl f) hg)
     (by simpa using add_mono hf (le_refl g)))
   rw [le_iff_strict]
   intro t
   obtain ht|ht:=lt_or_ge t 0
   · exact le_trans (by simp [ht]) (strict_mono (hf.trans le_sup_left) t)
   · refine (eq_of_le_of_size_eq (strict_mono (sup_le le le') t) ?_).ge
     rw [eq t ht,strict_sup]
     exact Layout.Good.size_sup_disjoint (d.mono (f.antitone_strict ht) (g.antitone_strict ht))
variable {g:Layout I X} {W:ℝ} {a:Blob I}
omit [CompleteSpace X] in
lemma Layout.Good.simplex_strict_zero_le (hg:g.Good W) (ha:a.OK W):
  (g.simplex a).strict 0≤g.pad a.tint a.B:=
 ((Chart.plain hg ha.usable a.tint a.paint).R_here_strict ha.nn rfl rfl rfl le_rfl).le_pad
omit [Fintype ι] in
lemma Blob.OK.replace (ha:a.OK W) {C:FreqBox} (h:C≤a.B):
  Blob.OK W {a with B:=C}:=
 ⟨(FreqBox.μ_mono h).trans ha.usable,ha.nn⟩
lemma Layout.Good.simplex_subdivision (hg:g.Good W) (ha:a.OK W)
  {C D:FreqBox} (hC:C≤a.B) (hD:D≤a.B)
  (hd:Disjoint C.band D.band) (hs:a.B.μ=C.μ+D.μ):
  g.simplex {a with B:=C}+g.simplex {a with B:=D}=g.simplex a:=by
 have hc:=ha.replace hC
 have hd':=ha.replace hD
 refine add_of_support (g.simplex_nonneg _) (g.simplex_nonneg _) ?_ ?_ ?_ ?_
 · apply Disjoint.mono (hg.simplex_strict_zero_le hc) (hg.simplex_strict_zero_le hd')
   apply hg.pad_disjoint hc.usable hd'.usable hd
   dsimp only
   rw [← add_mul, ← hs]
   exact (mul_le_of_le_one_right a.B.μ_pos.le (I.frac_le_one _)).trans ha.usable
 · exact hg.simplex_mono hc ha (by rfl) hC le_rfl (fun _ _ _ _ ↦ rfl)
 · exact hg.simplex_mono hd' ha (by rfl) hD le_rfl (fun _ _ _ _ ↦ rfl)
 · intro t ht
   rw [hg.simplex_strict_size ha ht,hg.simplex_strict_size hc ht,
     hg.simplex_strict_size hd' ht,hg.pad_size _ ha.usable,hg.pad_size _ hc.usable,
     hg.pad_size _ hd'.usable,hs]
   dsimp only; ring
end
variable {u:Ultrafilter ℕ}
  {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
  [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
  {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
  {I:ℕ → Ink ι}
variable {Z:ℝ → Type} [∀ z,CompleteLattice (Z z)] [∀ z,MetricSpace (Z z)]
 [∀ z,LengthLattice (Z z)] [∀ z,CompleteSpace (Z z)]
open Cascade
def bandRate (b:ℝ):=(1-exp (-b))/b
lemma le_bandRate {b} (hb:0<b):exp (-b)≤bandRate b:=by
 rw [bandRate,le_div_iff₀ hb]
 have e:exp (-b)*exp b=1:=by rw [← exp_add,neg_add_cancel,exp_zero]
 have:=exp_pos (-b)
 linear_combination e+exp (-b)*add_one_le_exp b
lemma bandRate_pos {b} (hb:0<b):0<bandRate b:=
 (exp_pos _).trans_le (le_bandRate hb)
lemma bandRate_le {b} (hb:0<b):bandRate b≤1:=by
 rw [bandRate,div_le_iff₀ hb]
 linear_combination add_one_le_exp (-b)
def WeakReaches (T : ∀ z,Transport u X (Z z))
  (g : ∀ n,Layout (I n) (X n)ᵒᵈ) (s : ∀ n,Showcase (I n))
  (W:ℝ):=
 ∀ (a : ∀ n,Blob (I n)) (B:FreqBox) (k:ι → ℝ),(∀ i,0<k i) →
  ∀ (m : ℝ), 0 < m →
   (∀ᶠ n in atTop,(s n).Test (a n)∧(a n).OK W∧(a n).B=B ∧
    (a n).k=k∧(I n).frac (a n).tint=m) →
   ∀ t:ℝ,0≤t → t<1 →
    let c:=fun z => decay z*((T z).send (fun n => ((g n).simplex (a n)).op)).op.call t
    Fade c ∧ ∀ z,
     bandRate B.len*B.μ*(m*(∫ u in t..1,simplexVol k u))*decay z ≤
      iter (dimAxes ι) c z
namespace WeakReaches
variable (tr:Transport u X Y)
  (g : ∀ n,Layout (I n) (X n)ᵒᵈ) {s : ∀ n,Showcase (I n)} {W:ℝ}
  (a : ∀ n,Blob (I n))
def test (C:FreqBox) : ∀ n,Score (X n):=
 fun n ↦ ((g n).simplex {a n with B:=C}).op
omit [∀ n,MetricSpace (X n)] [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)] in
private lemma bnd (C:FreqBox) (n:ℕ):
  const (-1)≤test g a C n∧test g a C n≤0:=by
 constructor
 · exact (show const (-1)=((const 1:Score (X n)ᵒᵈ).op) from (op_const ..).symm).le.trans
    ((op_le_op ..).mpr ((g n).simplex_le_one _))
 · exact ((op_le_op ..).mpr ((g n).simplex_nonneg _)).trans (by rw [op_zero]; exact le_rfl)
omit [∀ n,MetricSpace (X n)] [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)] in
private lemma uni (u:Ultrafilter ℕ) (C:FreqBox):Uniform u (test g a C):=
 ⟨-1,0, .of_forall (bnd g a C)⟩
private lemma op_range {L:Type} [CompleteLattice L] {f:Score L}
  (lo:const (-1)≤f) (hi:f≤0):
  0≤f.op∧f.op≤const 1:=by
 constructor
 · exact le_trans (by simp) ((op_le_op ..).mpr hi)
 · exact ((op_le_op ..).mpr lo).trans (by simp)
private lemma send_range (C:FreqBox):
  0≤(tr.send (test g a C)).op∧(tr.send (test g a C)).op≤const 1:=
 let ⟨l,r⟩:=tr.send_bounds (.of_forall (bnd g a C)); op_range l r
private lemma bar_range (C:FreqBox):
  0≤(tr.bar (test g a C)).op∧(tr.bar (test g a C)).op≤const 1:=by
 apply op_range
 · simpa using tr.bar_mono (.const (-1)) (uni g a u C)
    (.of_forall fun n ↦ (bnd g a C n).1)
 · simpa using tr.bar_mono (uni g a u C) .zero
    (.of_forall fun n ↦ (bnd g a C n).2)
open FreqBox
private lemma halves (B:FreqBox):
  ∃ C D:FreqBox,C≤B∧D≤B∧Disjoint C.band D.band ∧
   B.μ=C.μ+D.μ∧C.len=B.len/2∧D.len=B.len/2:=by
 obtain ⟨x,y,h,hxy,l,p⟩:=B
 refine ⟨⟨x,(x+y)/2,h,by linarith,by linarith,p⟩,
  ⟨(x+y)/2,y,h,by linarith,by linarith,p⟩, ?_⟩
 simp only [FreqBox.le_iff,band_subset,band_disjoint,FreqBox.μ,FreqBox.len]
 refine ⟨?_,?_,.inl le_rfl,by ring,by ring,by ring⟩ <;> constructor
 · constructor <;> linarith
 · exact le_rfl
 · constructor <;> linarith
 · exact le_rfl
variable {tr g a}
private lemma bisect (E:FreqBox)
  (hg : ∀ᶠ n in u,(g n).Good W∧Blob.OK W {a n with B:=E})
  (C D:FreqBox) (hC:C≤E) (hD:D≤E) (hd:Disjoint C.band D.band)
  (hs:E.μ=C.μ+D.μ) {t:ℝ} (ht:0≤t):
  (tr.send (test g a C)).op.call t+(tr.send (test g a D)).op.call t ≤
   (tr.send (test g a E)).op.call t:=by
 have b (B:FreqBox):=(tr.send_bounded (uni g a u B)).l1.op
 apply (call_superadd (b C) (b D) (send_range ..).1 (send_range ..).1 ht).trans
 apply call_mono ((b C).add (b D)) (b E)
 rw [← op_add,op_le_op]
 refine le_trans ?_ (tr.send_add_le (uni g a u C) (uni g a u D))
 apply le_of_eq; apply tr.send_congr
 filter_upwards [hg] with n hn
 exact (congrArg Score.op (hn.1.simplex_subdivision hn.2 hC hD hd hs).symm).trans (op_add ..)
private lemma parent (B:FreqBox) (k:ι → ℝ) (m:ℝ)
  (hm : ∀ n,size (⊤:X n)=W)
  (hg : ∀ᶠ n in u,(g n).Good W∧Blob.OK W {a n with B:=B} ∧
   (a n).k=k∧(I n).frac (a n).tint=m)
  {t} (ht:0≤t) (ht':t<1):
  (tr.bar (test g a B)).op.call t=B.μ*(m*(∫ u in t..1,simplexVol k u)):=by
 have b:=uni g a u B
 rw [call_interval (tr.bar_bounded b).l1.op (bar_range ..).2, ← mul_assoc,
  ← intervalIntegral.integral_const_mul]
 let f:=(tr.bar (test g a B)).op
 have ok : ∀ᵐ r:ℝ,ContinuousAt (fun v => size (f.level v)) r:=
  (size_mono.comp_antitone f.antitone).countable_not_continuousAt.measure_zero _
 apply intervalIntegral.integral_congr_ae
 filter_upwards [ok] with r hr
 rw [uIoc_of_le ht'.le]
 intro ir
 have same:size (f.level r)=size (f.strict r):=
  tendsto_nhds_unique (hr.tendsto.mono_left nhdsWithin_le_nhds)
   ((continuous_size.tendsto _).comp (f.tendsto_level_right _))
 let x n:=(test g a B n).op.strict r
 have sandwich:size (f.level r) =
   size (OrderDual.toDual (tr.cut (fun n => OrderDual.ofDual (x n)))):=by
  have h:=(tr.tracks b).op
  apply le_antisymm (same.le.trans (size_mono (h.strict_le r)))
  apply size_mono (le_trans _ (h.le_level r))
  exact OrderHomClass.mono tr.cutHom (fun n => (test g a B n).op.strict_le_level _)
 rw [sandwich,size_toDual]
 have hl:=(tr.tendsto fun _ => ⊤)
 rw [tr.cut_top] at hl
 apply tendsto_nhds_unique (hl.sub (tr.tendsto fun n => OrderDual.ofDual (x n)))
 apply tendsto_const_nhds.congr'
 filter_upwards [hg] with n hn
 change _=size (x n)
 have e:(test g a B n).op=(g n).simplex {a n with B:=B}:=op_op _
 have top:size (⊤:(X n)ᵒᵈ)=W:=by rw [size_dual]; simp [hm]
 rw [show x n=_ from congrArg (fun f ↦ Score.strict f r) e,
  hn.1.simplex_strict_size hn.2.1 (ht.trans ir.1.le),
  hn.1.pad_size _ hn.2.1.usable,top,div_self hn.1.pos.ne',mul_one]
 dsimp only
 rw [hn.2.2.1,hn.2.2.2]
private lemma sharpen (D:ℕ) (B:FreqBox) (K:ℝ)
  (c:FreqBox → ℝ → ℝ)
  (base : ∀ E≤B,Fade (c E) ∧ ∀ z,
   bandRate E.len * E.μ * K * decay z ≤ iter D (c E) z)
  (super : ∀ E≤B, ∀ C A,C≤E → A≤E → Disjoint C.band A.band →
   E.μ=C.μ+A.μ → ∀ z,c C z+c A z≤c E z)
  (upper : ∀ z,c B z≤B.μ*K * decay z):
  c B=fun z => B.μ*K * decay z:=by
 have sub (z) (n:ℕ) (E) (hE:E≤B):
   bandRate (E.len/2^n) * E.μ * K * decay z ≤ iter D (c E) z := by
  induction n generalizing E with
  | zero => simpa using (base E hE).2 z
  | succ n ih =>
    obtain ⟨C,A,hC,hA,hd,hs,ec,ea⟩:=halves E
    have fC:=(base _ (hC.trans hE)).1
    have fA:=(base _ (hA.trans hE)).1
    apply le_trans _ (iter_le D (fC.add fA) (base E hE).1
     (super _ hE _ _ hC hA hd hs) z)
    rw [iter_add D fC fA]
    refine le_trans ?_ (add_le_add (ih _ (hC.trans hE)) (ih _ (hA.trans hE)))
    rw [hs,mul_add,add_mul,add_mul,ec,ea,div_div,pow_succ']
 have fb:=(base B le_rfl).1
 have nn:0≤B.μ*K:=
  nonneg_of_mul_nonneg_left ((fb.nn _).trans (upper 0)) (decay_pos _)
 apply of_iter_eq_decay (n:=D) fb nn
 have mono:=iter_le D fb (fade_decay.mul nn) upper
 rw [iter_mul,iter_decay] at mono
 refine le_antisymm mono fun z => ?_
 have pos (n:ℕ):0<B.len/2^n:=div_pos B.len_pos (by positivity)
 have lim:Tendsto (fun n:ℕ => bandRate (B.len/2^n)) atTop (𝓝 1):=by
  have d:=(tendsto_const_nhds (x:=B.len) |>.div_atTop
   (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2))).neg.rexp
  rw [neg_zero,exp_zero] at d
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le d tendsto_const_nhds
   (fun n => le_bandRate (pos n)) (fun n => bandRate_le (pos n))
 simpa using le_of_tendsto (((lim.mul_const B.μ).mul_const K).mul_const (decay z))
  (.of_forall fun n => sub z n B le_rfl)
private lemma recover (B:FreqBox)
  (hg : ∀ᶠ n in u,(g n).Good W∧Blob.OK W {a n with B:=B})
  (h : ∀ t:ℝ,0≤t → t<1 →
   (tr.send (test g a B)).op.call t=(tr.bar (test g a B)).op.call t):
  tr.Rec (test g a B):=by
 have q:=uni g a u B
 refine ⟨q, ?_,fun hb => tr.send_mono hb q ?_⟩
 · apply law_op_eq_iff.mp
   apply law_eq_of_nonneg_call (tr.send_bounded q).l1.op (tr.bar_bounded q).l1.op
    _ (send_range ..).1 (bar_range ..).1
   · intro t ht
     rcases lt_or_ge t 1 with ht'|ht'
     · exact h t ht ht'
     rw [call_high ((send_range ..).2.trans (const_mono ht')),
      call_high ((bar_range ..).2.trans (const_mono ht'))]
   · rw [size_dual,size_dual]; simp [tr.mass]
 · filter_upwards [hg] with n hn
   intro t
   obtain ⟨z,hz⟩:=hn.1.simplex_strict_comp hn.2 (-t)
   exact ⟨_,hz.dual⟩
lemma reaches {T : ∀ z,Transport u X (Z z)} (h:WeakReaches T g s W)
  (hu:(u:Filter ℕ)≤atTop)
  (hm : ∀ n,size (⊤:X n)=W)
  (hg : ∀ᶠ n in atTop,(g n).Good W)
  (z:ℝ):Reaches (T z) g s W:=by
 intro a B k hk m hp ha
 suffices (T z).Rec (test g a B) by
  apply this.congr
  apply hu
  filter_upwards [ha] with n hn
  rw [test, ← hn.2.2.1]
 have H : ∀ᶠ n in u,(g n).Good W∧Blob.OK W {a n with B:=B}:=by
  apply hu
  filter_upwards [ha,hg] with n hn hg'
  rw [← hn.2.2.1]; exact ⟨hg',hn.2.1⟩
 apply recover B H
 intro t ht ht'
 let c E x:=decay x*((T x).send (test g a E)).op.call t
 let K:=m * ∫ u in t..1,simplexVol k u
 have eq (x):((T x).bar (test g a B)).op.call t=B.μ*K:=
  parent B k m hm ((H.and (hu ha)).mono fun _ hn =>
   ⟨hn.1.1,hn.1.2,hn.2.2.2.2⟩) ht ht'
 rw [eq]
 apply mul_left_cancel₀ (decay_pos z).ne'
 rw [mul_comm _ (B.μ*K)]
 refine congrFun (sharpen (dimAxes ι) B K c ?_ ?_ ?_) z
 · intro E hE
   apply h (fun n => {a n with B:=E}) E k hk m hp _ t ht ht'
   filter_upwards [ha] with n hn
   exact ⟨⟨hn.1.tint,hn.1.labels⟩,hn.2.1.replace (hn.2.2.1.symm ▸ hE),rfl,hn.2.2.2⟩
 · intro E hE C A hC hA hd hs x
   unfold c; rw [← mul_add]
   exact mul_le_mul_of_nonneg_left
    (bisect E (H.mono fun _ hn => ⟨hn.1,hn.2.replace hE⟩)
     C A hC hA hd hs ht) (decay_nn x)
 · intro x
   rw [mul_comm, ← eq x]
   apply mul_le_mul_of_nonneg_left _ (decay_nn x)
   rw [call_op,call_op,(T x).mass]
   exact sub_le_sub_right (neg_le_neg ((T x).le_trace_send_inf (uni ..) _)) _
end WeakReaches
end BSD.P2.Primary
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
open BSD.P2.Count
namespace BSD.H2
universe u
namespace Label
variable {σ:Option Scale} {A B:Label σ}
def S (f:Map A B):A ⊗ B ≅ A ⊗ B:=
 iso (shear f).e
@[simp] theorem S_hom (f:Map A B):(S f).hom=shear f:=rfl
@[simp] theorem S_inv_apply (f:Map A B) (n) (x:(A ⊗ B) n):
  (S f).inv n x=(x.1,x.2 + -f n x.1):=rfl
def control (g : ∀ n,A n → Equiv.Perm (B n)):A ⊗ B ≅ A ⊗ B:=
 iso (controlled g).e
@[simp] theorem control_apply (g : ∀ n,A n → Equiv.Perm (B n)) (n) (x:(A ⊗ B) n):
  (control g).hom n x=(x.1,g n x.1 x.2):=rfl
end Label
open Label (Map)
section
variable {σ:Option Scale} {A B:Label σ} {X:Device (Label σ)}
def displacement (x:X.pt A) (f:Map A B) (y:X.pt B):ℝ:=
 dist ((Device.act _ (Label.S f) (((Device.ten _ x y))))) ((Device.ten _ x y))
def Emit (x:X.pt A) (f:Map A B) (y:X.pt B):Prop:=
 (Device.act _ (Label.S f) (((Device.ten _ x y))))=(Device.ten _ x y)
abbrev Emits (x y:X.pt A):Prop:=Emit x (fun _ a => a) y
@[simp] theorem displacement_eq_zero (x:X.pt A) (f:Map A B) (y:X.pt B):
  displacement x f y=0 ↔ Emit x f y:=dist_eq_zero
namespace Device
def EA (c:X.Family):Prop:=
 ∀ ⦃A B C⦄ (f:Map A B) (g:Map B C) (x:X.pt A),
  displacement x (fun n => g n∘f n) (c C)≤4*displacement x f (c B)
def Control (c d:X.Family):Prop:=
 ∀ ⦃A B⦄ (g : ∀ n,A n → Equiv.Perm (B n)),
  (Device.act _ (Label.control g) (((Device.ten _ (c A) (d B)))))=(Device.ten _ (c A) (d B))
lemma Control.emit {c d:X.Family} (h:Control c d) (f:Map A B):
  Emit (c A) f (d B):=
 h (fun n a => Equiv.addRight (f n a))
lemma EA.emit {c:X.Family} (h:EA c) {C:Label σ}
  {x:X.pt A} {f:Map A B} (hf:Emit x f (c B)) (g:Map B C):
  Emit x (fun n => g n∘f n) (c C):=by
 rw [← displacement_eq_zero]
 exact le_antisymm ((h f g x).trans (by rw [(displacement_eq_zero ..).mpr hf,mul_zero]))
  dist_nonneg
structure Coil (S:Set ℝ) (c:ℝ → X.Family):Prop where
 coherent (t:ℝ) (ht:t∈S):Coherent (c t)
 control {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (h : t ≤ s) : Control (c s) (c t)
 ea (t:ℝ) (ht:t∈S):EA (c t)
end Device
end
structure Therm (σ:Scale) extends Device.{0,0,u} (Label σ) where
 c:ℝ → toDevice.Family
 coil:Device.Coil Set.univ c
 c_eq {A:Label σ} (h:A.rate=0) (s t:ℝ):c s A=c t A
 ten_injective {A B:Label σ} {x x':pt A} {y y':pt B}
  (h:ten x y=ten x' y'):x=x'∧y=y'
namespace Therm
variable {σ:Scale} (T:Therm σ) {A B:Label σ}
lemma coherent (t:ℝ):Device.Coherent (T.c t):=
 T.coil.coherent t trivial
theorem control {s t : ℝ} (h : t ≤ s) : Device.Control (T.c s) (T.c t) :=
 T.coil.control trivial trivial h
lemma ea (t:ℝ):Device.EA (T.c t):=
 T.coil.ea t trivial
@[simp] theorem act_c (t:ℝ) (e:A ≅ B):
  (Device.act _ e (T.c t A))=T.c t B:=(T.coherent t).act e
lemma c_tensor (t:ℝ) (A B:Label σ):
  T.c t (A ⊗ B)=(Device.ten _ (T.c t A) (T.c t B)):=
 (T.coherent t).tensor A B
def Low (t:ℝ) (x:T.pt A):Prop:=
 Emits x (T.c t A)
def High (t:ℝ) (x:T.pt A):Prop:=
 Emits (T.c t A) x
def Lower (x:T.pt A):Prop := ∃ t,T.Low t x
def Upper (x:T.pt A):Prop := ∃ t,T.High t x
structure Bounds (a b:ℝ) (x:T.pt A):Prop where
 low:T.Low a x
 high:T.High b x
structure Capped (x:T.pt A):Prop where
 lower:T.Lower x
 upper:T.Upper x
structure Emitter (x:T.pt A):Prop extends T.Capped x where
 self_emit:Emits x x
lemma low_c {s t:ℝ} (h:s≤t):T.Low s (T.c t A):=
 (T.control h).emit _
lemma high_c {s t:ℝ} (h:s≤t):T.High t (T.c s A):=
 T.low_c h
variable {T} {x:T.pt A} {t a b:ℝ}
lemma Low.emits (h:T.Low t x):Emits x (T.c t A):=h
lemma Low.lower (h:T.Low t x):T.Lower x:=⟨_,h⟩
lemma High.upper (h:T.High t x):T.Upper x:=⟨_,h⟩
lemma Bounds.lower (h:T.Bounds a b x):T.Lower x:=h.low.lower
lemma Bounds.upper (h:T.Bounds a b x):T.Upper x:=h.high.upper
lemma Bounds.capped (h:T.Bounds a b x):T.Capped x:=⟨h.lower,h.upper⟩
lemma Emitter.capped (h:T.Emitter x):T.Capped x:=h.toCapped
lemma Capped.exists_bounds (h:T.Capped x) : ∃ a b,T.Bounds a b x:=by
 obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩:=h
 exact ⟨a,b,ha,hb⟩
variable (T)
lemma bounds_c (ha:a≤t) (hb:t≤b):T.Bounds a b (T.c t A):=
 ⟨T.low_c ha,T.high_c hb⟩
lemma emitter_c (t:ℝ) (A:Label σ):T.Emitter (T.c t A):=
 ⟨(T.bounds_c le_rfl le_rfl).capped,T.low_c le_rfl⟩
end Therm
namespace Device
variable {σ:Option Scale} {X Y:Device (Label σ)} {S:Set ℝ}
lemma Coil.induce {c:ℝ → X.Family} {d:ℝ → Y.Family}
  (h:Coil S d) (i : ∀ A,X.pt A → Y.pt A)
  (r:ℝ) (hr:0<r)
  (hi : ∀ {A} (x y:X.pt A),dist (i A x) (i A y)=r*dist x y)
  (ha : ∀ {A B} (e:A ≅ B) (x:X.pt A),i B ((Device.act _ e x))=(Device.act _ e (i A x)))
  (hm : ∀ {A B} (x:X.pt A) (y:X.pt B),i _ ((Device.ten _ x y))=(Device.ten _ (i A x) (i B y)))
  (hc : ∀ t∈S, ∀ A,i A (c t A)=d t A):Coil S c:=by
 have inj (A):Function.Injective (i A):=fun x y eq =>
  dist_eq_zero.mp ((mul_eq_zero.mp ((hi x y).symm.trans (dist_eq_zero.mpr eq))).resolve_left hr.ne')
 refine ⟨?_, ?_, ?_⟩
 · intro t ht
   refine ⟨?_, ?_⟩
   · intro A B e
     apply inj
     rw [ha,hc _ ht,hc _ ht,(h.coherent _ ht).act]
   · intro A B
     apply inj
     rw [hm,hc _ ht,hc _ ht,hc _ ht,(h.coherent _ ht).tensor]
 · intro s t hs ht hle A B g
   apply inj
   rw [ha,hm,hc _ hs,hc _ ht]
   exact h.control hs ht hle g
 · intro t ht A B C f g x
   have aux {D} (p:Map A D):
     r*displacement x p (c t D)=displacement (i A x) p (d t D):=by
    rw [displacement, ← hi,ha,hm,hc _ ht]
    rfl
   apply (mul_le_mul_iff_right₀ hr).mp
   rw [mul_left_comm _ 4,aux,aux]
   exact h.ea _ ht f g _
variable {R:Type*} [Category R] [MonoidalCategory R] [SymmetricCategory R]
variable {R':Type*} [Category R'] [MonoidalCategory R'] [SymmetricCategory R']
lemma coil_pull_comp (Z:Device R') (F:Label σ ⥤ R) [F.Braided] (G:R ⥤ R')
  [G.Braided] (c:ℝ → (Z.pull (F ⋙ G)).Family)
  (h:Coil (X:=(Z.pull G).pull F) S c):Coil S c:=
 h.induce (fun _ x => x) 1 one_pos (fun _ _ => (one_mul _).symm)
  (fun _ _ => rfl) (fun _ _ => pull_comp_ten ..) (fun _ _ _ => rfl)
end Device
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
open BSD.P2.Count
namespace BSD.H2
namespace Label
variable {σ:Option Scale}
abbrev square (σ:Option Scale):Label σ ⥤ Label σ where
 obj A:=A ⊗ A
 map f:=f ⊗ₘ f
 map_id _:=rfl
 map_comp _ _:=rfl
instance (σ:Option Scale):(Label.square σ).Braided where
 ε:=(λ_ _).inv
 η:=(λ_ _).hom
 μ A B:=(shuffle4 A A B B).hom
 δ A B:=(shuffle4 A B A B).hom
 μ_natural_left _ _:=rfl
 μ_natural_right _ _:=rfl
 δ_natural_left _ _:=rfl
 δ_natural_right _ _:=rfl
 associativity _ _ _:=rfl
 left_unitality _:=rfl
 right_unitality _:=rfl
 oplax_associativity _ _ _:=rfl
 oplax_left_unitality _:=rfl
 oplax_right_unitality _:=rfl
 ε_η:=rfl
 η_ε:=rfl
 μ_δ _ _:=rfl
 δ_μ _ _:=rfl
 braided _ _:=rfl
end Label
open Label (Map square)
namespace Device
variable {σ:Option Scale} {X:Device (Label σ)}
def doubleMap {A B:Label σ} (f:Map A B):Map (A ⊗ A) (B ⊗ B):=
 fun n a => (f n a.1,f n a.2)
variable {A B:Label σ}
lemma square_displacement (f:Map A B)
  (x:X.pt (A ⊗ A)) (y:X.pt (B ⊗ B)):
  displacement (X:=X.pull (Label.square σ)) x f y =
   displacement x (doubleMap f) y:=by
 change dist
  ((Device.act _ ((Label.square σ).mapIso (Label.S f)) ((Device.act _ (shuffle4 ..) (((Device.ten _ x y)))))))
  ((Device.act _ (shuffle4 ..) (((Device.ten _ x y)))))=_
 rw [← act_trans,show shuffle4 .. ≪≫ (Label.square σ).mapIso (Label.S f)
   = Label.S (doubleMap f) ≪≫ shuffle4 .. from rfl,
   act_trans,dist_act]
 rfl
lemma EA.square {c:X.Family} (h:EA c):EA (c.pull (Label.square σ)):=by
 intro A B C f g x
 erw [square_displacement (X:=X) (A:=A) (B:=C),square_displacement (X:=X) f]
 exact h (doubleMap f) (doubleMap g) x
lemma Control.square {c d:X.Family} (h:Control c d):
  Control (c.pull (Label.square σ)) (d.pull (Label.square σ)):=by
 intro A B g
 let p:=(Device.ten _ (c (A ⊗ A)) (d (B ⊗ B)))
 change (Device.act _ ((Label.square σ).mapIso (Label.control g)) ((Device.act _ (shuffle4 ..) p))) =
  (Device.act _ (shuffle4 A A B B) p)
 let g' (n) (a:(A ⊗ A) n):Equiv.Perm ((B ⊗ B) n):=
  Equiv.prodCongr (g n a.1) (g n a.2)
 rw [← act_trans,show shuffle4 .. ≪≫ (Label.square σ).mapIso (Label.control g)
   = Label.control g' ≪≫ shuffle4 .. from rfl,
   act_trans,act_inj]
 exact h g'
lemma Coil.square {S:Set ℝ} {c:ℝ → X.Family} (h:Coil S c):
  Coil S (fun t => (c t).pull (Label.square σ)) where
 coherent t ht:=(h.coherent t ht).pull _
 control hs ht hle:=(h.control hs ht hle).square
 ea t ht:=(h.ea t ht).square
def double (x:X.pt A):(X.pull (Label.square σ)).pt A:=
 X.ten x x
end Device
end BSD.H2
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Real NumberField Filter
namespace BSD.P2.Collision
open CurveBSD.BSD.P2.Count
variable {F:Level}
lemma round_arch (F:Level) : ∃ C:ℝ,0<C ∧ ∀ x:IPlace F → F,
  ∃ z:𝓞 F, ∀ v:IPlace F,(gauge F (.infinite v)).av (z-x v)≤C:=by
 obtain ⟨c,hc⟩:=(Set.finite_range (fun v:InfinitePlace F => ∑ i,v (Count.basis F i)+1)).bddAbove
 refine ⟨max c 1,zero_lt_one.trans_le (le_max_right ..),fun x => ?_⟩
 obtain ⟨z,hz⟩:=BalanceProof.arch (fun v => x (IPlace.equivInfinite.symm v))
 refine ⟨z,fun v => ?_⟩
 rw [gauge_norm]
 have h:=hz (IPlace.equivInfinite v)
 rw [Equiv.symm_apply_apply] at h
 exact (v.norm_eq _).trans_le (h.trans ((hc (Set.mem_range_self _)).trans (le_max_left ..)))
lemma gauge_int (z:𝓞 F) (v:FPlace F):
  (gauge F (.finite v)).av z≤1:=by
 rw [gauge_av]
 exact AbsPlace.abs_le_one (AbsPlace.not_isArch_of_res (Level.res_above _))
  (z.2.map (IsScalarTower.toAlgHom ℤ F Qbar))
variable {p:Pole}
private lemma lattice_scale (hp:p.Valid F) (hw:0<p.width) (A:ℝ):
  ∀ᶠ K:ℕ in atTop, ∃ a:F,a≠0 ∧ ∀ v:Place F,
   (gauge F v).av a≤exp (K * p.down F v-A*(gauge F v).H):=by
 let d:=Pole.H + |p|
 have hd:d.Valid F:=Pole.Valid.H.add (hp.sup hp.neg)
 have hdw:0<d.width:=by
  simpa [d] using add_pos_of_pos_of_nonneg zero_lt_one
   (Pole.width_nonneg (abs_nonneg p))
 let r:=p.width/d.width
 have hr:0<r:=div_pos hw hdw
 let b:=p-r•d
 have hb:=BalanceProof.balance_spec (hp.sub (hd.smul r))
  (by simp [r,div_mul_cancel₀ _ hdw.ne'])
 let a (k):F:=⟨balance F b k,hb.mem k⟩
 obtain ⟨err,-,-,he⟩:=hb.error
 let s:=(d.finite_support_down F).toFinset
 have hd₀:0≤d:=add_nonneg Pole.H_nonneg (abs_nonneg p)
 have large : ∀ᶠ K:ℕ in atTop, ∀ v∈s,
   err.down F v+A*(gauge F v).H≤K * (r*d.down F v):=by
  refine (eventually_all_finset _).mpr fun v hv => ?_
  have hv:0<d.down F v:=(Pole.down_nonneg hd₀ _).lt_of_ne'
   ((Set.Finite.mem_toFinset _).mp hv)
  exact (tendsto_natCast_atTop_atTop.atTop_mul_const' (mul_pos hr hv)).eventually (eventually_ge_atTop _)
 filter_upwards [large] with K hK
 have ne:a K≠0:=fun h => hb.nonzero K (congrArg Subtype.val h)
 refine ⟨_,ne,fun v => ?_⟩
 by_cases hv:v∈s
 · apply (log_le_iff_le_exp ((gauge F v).av.pos ne)).mp
   have hh:log ((gauge F v).av (a K))-K * b.down F v≤err.down F v:=by
    rw [gauge_av,Pole.down_eq,Pole.down_eq]
    rw [← Pole.growth_inl]
    exact ((le_abs_self _).trans (he K)) (.inl (F.above v))
   rw [Pole.down_sub,Pole.down_smul] at hh
   linarith [hK v hv]
 have hz:d.down F v=0:=by_contra fun h => hv ((Set.Finite.mem_toFinset _).mpr h)
 obtain ⟨hz₁,hz₂⟩:(gauge F v).H=0∧p.down F v=0:=by
  have H:(gauge F v).H + |p.down F v| = 0:=by
   rw [← down_H,Pole.down_eq,Pole.down_eq, ← Pole.abs_apply, ← Pole.add_apply,
    ← Pole.down_eq]
   exact hz
  simpa using (add_eq_zero_iff_of_nonneg (gauge F v).H_nn (abs_nonneg _)).mp H
 have hf : ¬(F.above v).IsArch:=by
  intro ha
  rw [← down_H,Pole.down_eq,Pole.H_inl,ite_eq_left ha] at hz₁
  simp at hz₁
 have hzb:b.down F v≤0:=by rw [Pole.down_sub,Pole.down_smul,hz,hz₂]; simp
 rw [hz₁,hz₂,mul_zero,mul_zero,sub_self,exp_zero,gauge_av]
 rw [Pole.down_eq] at hzb
 exact (hb.finite K _ hf).1 hzb
lemma lattice_round (hp:p.Valid F) (hw:0<p.width):
  ∀ᶠ K:ℕ in atTop, ∀ x:Place F → F,(∀ v,x (.finite v)=0) →
   ∃ y:F, ∀ v:Place F,(gauge F v).av (y-x v)≤exp (K * p.down F v):=by
 obtain ⟨C,hC,h⟩:=round_arch F
 filter_upwards [lattice_scale hp hw (log C)] with K hK x hx
 obtain ⟨a,ha,ha'⟩:=hK
 obtain ⟨z,hz⟩:=h (fun v => x (.infinite v)/a)
 refine ⟨a*z,fun v => ?_⟩
 have h':(gauge F v).av (z-x v/a)≤exp (log C*(gauge F v).H):=by
  cases v with
  | finite v => simpa [hx] using gauge_int z v
  | infinite v => simpa [exp_log hC] using hz v
 simpa [← exp_add, ← map_mul,mul_sub,mul_div_cancel₀ _ ha] using
  mul_le_mul (ha' v) h' ((gauge F v).av.nonneg _) (exp_pos _).le
open Polynomial
lemma round_poly (hp:p.Valid F) (hw:0<p.width):
  ∀ᶠ K:ℕ in atTop, ∀ n k (z:F[X]) (x:Place F → F[X]),
   z.natDegree≤n → (∀ v,(x v).natDegree≤n) → (∀ v,x (.finite v)=0) →
   (∀ v i,i<k → (gauge F v).av ((z-x v).coeff i)≤exp (K * p.down F v)) →
   ∃ y:F[X],y.natDegree≤n∧X^k∣z-y ∧
    ∀ v i,(gauge F v).av ((y-x v).coeff i)≤exp (K * p.down F v):=by
 filter_upwards [lattice_round hp hw] with K h n k z x hz hx h0 hk
 choose a ha using fun i => h (fun v => (x v).coeff i) (by simp [h0])
 let y := ∑ i∈Finset.range (n+1),monomial i (if i<k then z.coeff i else a i)
 have hy (i):y.coeff i=if i≤n then (if i<k then z.coeff i else a i) else 0:=by
  unfold y
  rw [finsetSum_coeff]
  simp [coeff_monomial,Finsupp.single_apply]
 have dy:y.natDegree≤n:=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => (hy _).trans (ite_eq_right hi.not_ge)
 refine ⟨y,dy,X_pow_dvd_iff.mpr fun i hi => ?_,fun v i => ?_⟩
 · rw [coeff_sub,sub_eq_zero,hy,ite_eq_left hi]
   split
   · rfl
   · exact coeff_eq_zero_of_natDegree_lt (hz.trans_lt (by omega))
 · rcases le_or_gt i n with hi|hi
   · rw [coeff_sub,hy,ite_eq_left hi]
     split
     · rw [← coeff_sub]
       exact hk v i ‹_›
     · exact ha i v
   · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le ..).trans_lt
      ((max_le dy (hx v)).trans_lt hi)),map_zero]
     exact (exp_pos _).le
end BSD.P2.Collision
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Real NumberField
open scoped Classical
namespace BSD.P2.Collision
structure Columns (F:Level) where
 r:F
 m:F
 s:F
 t:F
 m_ne:m≠0
 t_ne:t≠0
 det:r*t-s*m=1
 unit (u:FPlace F):
  let v:=(gauge F (.finite u)).av
  v r≤1∧v m≤1∧v s≤1∧v t≤1
namespace Columns
variable {F:Level} (c:Columns F)
def x:F:=c.r/c.m
def y:F:=c.s/c.t
lemma difference:c.x-c.y=1/(c.m*c.t):=by
 rw [x,y,div_sub_div _ _ c.m_ne c.t_ne,mul_comm c.m c.s,c.det]
lemma ne:c.x≠c.y:=by
 rw [← sub_ne_zero,difference]
 exact div_ne_zero one_ne_zero (mul_ne_zero c.m_ne c.t_ne)
end Columns
variable {F:Level}
abbrev ag (F:Level) (v:IPlace F):=gauge F (.infinite v)
def embed (F:Level) (v:IPlace F):=v.toInfinite.embedding
lemma arch_norm (v:IPlace F) (x:F):
  (ag F v).av x = ‖embed F v x‖ := by
 rw [gauge_norm,embed,InfinitePlace.norm_embedding_eq]
 exact v.norm_eq _
lemma dense_embed (v:IPlace F):DenseRange (embed F v):=by
 let S:=(embed F v).fieldRange
 rcases Complex.subfield_eq_of_closed S.isClosed_topologicalClosure with h|h
 · exfalso
   apply (InfinitePlace.isComplex_iff.mp (IsTotallyComplex.isComplex v.toInfinite))
   unfold ComplexEmbedding.IsReal IsSelfAdjoint
   ext1 x
   change star (embed F v x)=embed F v x
   obtain ⟨y,hy⟩:=h ▸ S.le_topologicalClosure (show embed F v x∈S from ⟨x,rfl⟩)
   rw [← hy]
   simp
 · intro x
   change x∈S.topologicalClosure
   rw [h]
   trivial
abbrev sun (F:Level) (v:IPlace F):=(Cell.place F (.infinite v)).pole
lemma sun_valid (F:Level) (v:IPlace F):(sun F v).Valid F:=
 ⟨Cell.isPin_place _ _,Cell.atLevel _⟩
lemma sun_width (F:Level) (v:IPlace F):0<(sun F v).width:=by
 rw [Cell.width_pole]
 exact Cell.mass_pos _
lemma sun_down (v w:IPlace F):
  (sun F v).down F (.infinite w)=if w=v then 1 else 0:=by
 simp [sun,Pole.down_place]
private lemma bend (F:Level) (v:IPlace F):
  ∃ C:ℕ, ∀ᶠ h:ℝ in atTop, ∀ f:IPlace F → F, ∃ y:F,
   (∀ u:FPlace F,(gauge F (.finite u)).av y≤1) ∧
   (ag F v).av (y-f v)≤h^C ∧
   ∀ w≠v,(ag F w).av (y-f w)≤(h^40)⁻¹:=by
 obtain ⟨C,hC⟩:=exists_nat_gt (80/(sun F v).width)
 let p:=(C:ℝ)•sun F v-(80:ℝ)•Pole.H
 have hp:p.Valid F:=((sun_valid F v).smul _).sub (Pole.Valid.H.smul _)
 have hw:0<p.width:=by simpa [p] using (div_lt_iff₀ (sun_width F v)).mp hC
 refine ⟨C,?_⟩
 filter_upwards [(tendsto_nat_floor_atTop.comp tendsto_log_atTop).eventually
  (lattice_round hp hw),eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
  with h hround hpos hlog f
 let g:Place F → F
  | .finite _ => 0
  | .infinite w => f w
 obtain ⟨y,hy⟩:=hround g (fun _ => rfl)
 simp only [Function.comp_apply,p,Pole.down_sub,Pole.down_smul,down_H] at hy
 refine ⟨y,fun u => ?_,?_,fun w hw => ?_⟩
 · simpa [g,sun,Pole.down_place] using hy (.finite u)
 · refine (hy (.infinite v)).trans ?_
   rw [sun_down,ite_eq_left rfl,gauge_infinite,mul_one,mul_one]
   conv_rhs => rw [← exp_log hpos, ← exp_nat_mul]
   rw [exp_le_exp]
   nlinarith [Nat.floor_le (show 0≤log h by linarith)]
 · refine (hy (.infinite w)).trans ?_
   rw [sun_down,ite_eq_right hw,gauge_infinite]
   conv_rhs => rw [← exp_log hpos, ← exp_nat_mul, ← exp_neg]
   rw [exp_le_exp]
   push_cast
   linarith [Nat.lt_floor_add_one (log h)]
structure Outline (v:IPlace F) (h:ℝ) (c:Columns F):Prop where
 m_win (w:IPlace F):(ag F w).av c.m∈Set.Icc (h^6) (2*h^6)
 x_win:(ag F v).av c.x∈Set.Icc (1-(h^5)⁻¹) (1+(h^5)⁻¹)
 t_win:(ag F v).av c.t∈Set.Icc (exp h/2) (2*exp h)
 x_far (w:IPlace F):w≠v → (ag F w).av c.x≤h⁻¹
 t_far (w:IPlace F):w≠v → (ag F w).av c.t≤(h^30)⁻¹
private lemma arch_two (w:IPlace F):(ag F w).av 2=2:=by
 norm_num [arch_norm,map_ofNat]
private lemma pow_two (x:ℝ) (hx:1≤x) : ∃ n:ℕ,(2:ℝ)^n∈Set.Icc x (2*x):=by
 obtain ⟨n,h,h'⟩:=exists_nat_pow_near hx (show (1:ℝ)<2 by norm_num)
 exact ⟨n+1,h'.le,by rw [pow_succ']; gcongr⟩
private lemma first_column (F:Level):
  ∀ᶠ h:ℝ in atTop, ∀ q:IPlace F → F,
   ∃ r m s t:𝓞 F,(r:F)*t-(s:F)*m=1 ∧
    (∀ w:IPlace F,(ag F w).av m∈Set.Icc (h^6) (2*h^6)) ∧
    ∀ w:IPlace F,(ag F w).av (r/(m:F)-q w)≤(h^5)⁻¹/4:=by
 obtain ⟨C,hC,hround⟩:=round_arch F
 filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (8*C)] with h hh hh' q
 have h1:1≤h:=by linarith
 obtain ⟨n,hn⟩:=pow_two (h^6) (one_le_pow₀ h1)
 let m:𝓞 F:=2^n
 obtain ⟨z,hz⟩:=hround (fun w => (m*q w-1)/2)
 let r:=1+2*z
 obtain ⟨t,s,ht⟩:=show IsCoprime r m from IsCoprime.pow_right ⟨1,-z,by dsimp [r];ring⟩
 have mp:(m:F)≠0:=by simp [m]
 have me (w:IPlace F):(ag F w).av m=2^n:=by simp [m,map_ofNat,arch_two]
 refine ⟨r,m,-s,t,?_,fun w => (me w).symm ▸ hn,fun w => ?_⟩
 · simpa [mul_comm] using congrArg (fun a:𝓞 F => (a:F)) ht
 have hr:(r:F)=1+2*z:=by simp [r,map_ofNat]
 rw [show r/(m:F)-q w=2*(z-(m*q w-1)/2)/m by rw [hr]; field_simp; ring,
  map_div₀,map_mul,arch_two,me]
 calc
  _≤2*C/h^6:=by
   gcongr
   · exact hz w
   · exact hn.1
  _≤(h^5)⁻¹/4:=by field_simp; linarith
private lemma second_column (F:Level) (v:IPlace F):
  ∀ᶠ h:ℝ in atTop, ∀ r m s t:𝓞 F,(r:F)*t-(s:F)*m=1 →
   (∀ w:IPlace F,(ag F w).av m∈Set.Icc (h^6) (2*h^6)) →
   ∃ c:Columns F,c.r=r∧c.m=m ∧
    (ag F v).av c.t∈Set.Icc (exp h/2) (2*exp h) ∧
    ∀ w≠v,(ag F w).av c.t≤(h^30)⁻¹:=by
 obtain ⟨C,hC⟩:=bend F v
 filter_upwards [eventually_ge_atTop 2,hC,(tendsto_exp_div_pow_atTop (C+6)).eventually
  (eventually_ge_atTop 6)] with h hh hb he r m s t heq hm
 obtain ⟨z,hz⟩:=(dense_embed v).exists_dist_lt (exp h) zero_lt_one
 let g (w:IPlace F):=if w=v then z else 0
 let f (w:IPlace F):=(g w-t)/m
 obtain ⟨a,ha,hv,hw⟩:=hb f
 let s':=s+a*r
 let t':=t+a*m
 have hm':(m:F)≠0:=(ag F v).av.pos_iff.mp ((hm v).1.trans_lt' (by positivity))
 have eq (w):(ag F w).av (t'-g w)=(ag F w).av (a-f w)*(ag F w).av m:=by
  rw [← map_mul,sub_mul]
  dsimp only [t',f]
  rw [div_mul_cancel₀ _ hm']
  congr 1
  ring
 have hv':(ag F v).av t'∈Set.Icc (exp h/2) (2*exp h):=by
  have e:=mul_le_mul hv (hm v).2 ((ag F v).av.nonneg _) (by positivity)
  rw [← eq,arch_norm,map_sub,show g v=z by simp [g]] at e
  rw [arch_norm]
  have d:=dist_triangle (embed F v t') (embed F v z) (exp h)
  rw [dist_comm] at hz
  have r:=(abs_norm_sub_norm_le ..).trans
   ((dist_eq_norm ..).symm.trans_le (d.trans (add_le_add
    ((dist_eq_norm ..).trans_le e) hz.le)))
  rw [Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _),abs_le] at r
  have hs:=one_le_pow₀ (show 1≤h by linarith) (n:=C+6)
  rw [le_div_iff₀ (by positivity)] at he
  rw [pow_add] at hs he
  constructor <;> linarith only [r.1,r.2,hs,he]
 have ht':=(ag F v).av.pos_iff.mp (hv'.1.trans_lt' (by positivity))
 refine ⟨⟨r,m,s',t',hm',ht',?_,?_⟩,rfl,rfl,hv',?_⟩
 · dsimp [s',t']
   linear_combination heq
 · intro u
   let G:=gauge F (.finite u)
   have good (x y:𝓞 F):G.av (x+a*y)≤1:=by
    refine (G.ultra (gauge_finite u) ..).trans (max_le (gauge_int _ _) ?_)
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left (G.av.nonneg _) (ha u)) (gauge_int ..)
   exact ⟨gauge_int ..,gauge_int ..,good s r,good t m⟩
 · intro w ne
   have e:=mul_le_mul (hw w ne) (hm w).2 ((ag F w).av.nonneg _) (by positivity)
   rw [← eq,show g w=0 by simp [g,ne],sub_zero] at e
   refine e.trans ?_
   field_simp
   exact hh.trans (le_self_pow₀ (by linarith) (by decide))
private lemma one_pair (F:Level) (v:IPlace F):
  ∀ᶠ h:ℝ in atTop, ∀ ξ:ℂ, ‖ξ‖ = 1 → ∃ c:Columns F,
   Outline v h c∧dist ξ (embed F v c.x)<(h^5)⁻¹:=by
 filter_upwards [eventually_ge_atTop 2,first_column F,second_column F v] with h hh h₁ h₂ ξ hξ
 obtain ⟨z,hz⟩:=(dense_embed v).exists_dist_lt ξ (show 0<(h^5)⁻¹/4 by positivity)
 obtain ⟨r,m,s,t,he,hm,hr⟩:=h₁ (fun w => if w=v then z else 0)
 obtain ⟨c,er,em,hv,hw⟩:=h₂ r m s t he hm
 have e:c.x=r/(m:F):=by rw [Columns.x,er,em]
 have hc:dist ξ (embed F v c.x)<(h^5)⁻¹:=by
  have hr':=hr v
  rw [← e,ite_eq_left rfl,arch_norm,map_sub, ← dist_eq_norm,dist_comm] at hr'
  exact (dist_triangle ..).trans_lt ((add_lt_add_of_lt_of_le hz hr').trans_le
   (by linarith [show 0≤(h^5)⁻¹ by positivity]))
 refine ⟨c,⟨by rwa [em], ?_,hv, ?_,hw⟩,hc⟩
 · rw [arch_norm]
   have:=(abs_norm_sub_norm_le ξ (embed F v c.x)).trans
    ((dist_eq_norm ..).symm.trans_le hc.le)
   rw [hξ,abs_le] at this
   constructor <;> linarith
 · intro w hw
   have hr':=hr w
   rw [← e,ite_eq_right hw,sub_zero] at hr'
   refine hr'.trans ?_
   field_simp
   linarith [one_le_pow₀ (show 1≤h by linarith) (n:=4)]
structure Mesh (v:IPlace F) (h:ℝ) (s:Finset (Columns F)):Prop where
 outline (c):c∈s → Outline v h c
 net (z:ℂ) : ‖z‖ = 1 → ∃ c∈s, ‖z-embed F v c.x‖ ≤ (h^5)⁻¹
lemma Mesh.nonempty {v:IPlace F} {h s} (hm:Mesh v h s):s.Nonempty:=by
 obtain ⟨c,hc,-⟩:=hm.net 1 norm_one
 exact ⟨c,hc⟩
lemma mesh (F:Level) (v:IPlace F) : ∀ᶠ h:ℝ in atTop, ∃ s,Mesh v h s:=by
 filter_upwards [one_pair F v] with h hp
 obtain ⟨s,hs⟩:=(isCompact_sphere (0:ℂ) 1).elim_finite_subcover
  (fun c:{c // Outline v h c} => Metric.ball (embed F v c.1.x) ((h^5)⁻¹))
  (fun _ => Metric.isOpen_ball)
  (fun z hz => by
   obtain ⟨c,hc,h⟩:=hp z (by simpa using hz)
   exact Set.mem_iUnion.mpr ⟨⟨c,hc⟩,h⟩)
 refine ⟨s.image Subtype.val,fun c hc => ?_,fun z hz => ?_⟩
 · obtain ⟨c,-,rfl⟩:=Finset.mem_image.mp hc
   exact c.2
 · obtain ⟨c,hc,h⟩:=Set.mem_iUnion₂.mp (hs (show z∈Metric.sphere 0 1 by simpa))
   exact ⟨c.1,Finset.mem_image_of_mem _ hc,(dist_eq_norm ..).symm.trans_le
    (Metric.mem_ball.mp h).le⟩
end BSD.P2.Collision
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Polynomial Real
namespace BSD.P2.Collision
def Shape {R:Type*} [Field R] (n k l:ℕ) (x y:R) (f g:R[X]):=
 g.natDegree≤n∧Vanish (f-g) x k∧Vanish g y l
namespace Columns
variable {F:Level} (c:Columns F)
def lin (r m:F):=C r-C m*X
abbrev lx:=lin c.r c.m
abbrev ly:=lin c.s c.t
lemma basis_id:C c.t*c.lx-C c.m*c.ly=1:=by
 have h:=congrArg C c.det
 simp only [map_mul,map_sub,map_one] at h
 unfold lx ly lin
 linear_combination h
lemma basis_x:C c.s*c.lx-C c.r*c.ly=X:=by
 have h:=congrArg C c.det
 simp only [map_mul,map_sub,map_one] at h
 unfold lx ly lin
 linear_combination X*h
variable {n k l:ℕ} {r m:F} {f g:F[X]}
lemma lin_eq (hm:m≠0):lin r m=C (-m)*(X-C (r/m)):=by
 have h:C m*C (r/m)=C r:=by rw [← map_mul,mul_div_cancel₀ _ hm]
 rw [lin,map_neg, ← h]
 ring
lemma lin_degree (hm:m≠0):(lin r m).natDegree=1:=by
 rw [lin_eq hm,natDegree_C_mul_of_isUnit (neg_ne_zero.mpr hm).isUnit,natDegree_X_sub_C]
lemma dx:c.lx.natDegree=1:=lin_degree c.m_ne
lemma dy:c.ly.natDegree=1:=lin_degree c.t_ne
lemma lin_dvd (hm:m≠0):Vanish f (r/m) k ↔ (lin r m)^k∣f:=by
 rw [lin_eq hm,mul_pow,vanish_iff]
 have h:=(isUnit_C.mpr (neg_ne_zero.mpr hm).isUnit).pow k
 refine ⟨fun h₁ => dvd_trans ?_ h₁,dvd_trans (dvd_mul_left ..)⟩
 exact (mul_dvd_mul_right h.dvd _).trans (by rw [one_mul])
lemma shape:Shape n k l c.x c.y f g ↔
  g.natDegree≤n∧c.lx^k∣f-g∧c.ly^l∣g:=by
 rw [Shape,x,y,lin_dvd c.m_ne,lin_dvd c.t_ne]
def both (k l):=c.lx^k*c.ly^l
lemma both_degree (k l):(c.both k l).natDegree=k+l:=by
 rw [both,natDegree_mul,natDegree_pow,natDegree_pow,dx,dy,mul_one,mul_one]
 · exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n:=0) (by rw [dx];decide))
 · exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n:=0) (by rw [dy];decide))
lemma diff_dvd {g':F[X]} (hg:Shape n k l c.x c.y f g)
  (hg':Shape n k l c.x c.y f g'):c.both k l∣g-g':=by
 rw [c.shape] at hg hg'
 have cop:IsCoprime c.lx c.ly:=⟨C c.t, -C c.m,by linear_combination c.basis_id⟩
 refine cop.pow.mul_dvd ?_ (dvd_sub hg.2.2 hg'.2.2)
 simpa using dvd_sub hg'.2.1 hg.2.1
lemma patch (h:Shape n k l c.x c.y f g) {z}
  (hz:(c.both k l*z).natDegree≤n):
  Shape n k l c.x c.y f (g+c.both k l*z):=by
 rw [c.shape] at h ⊢
 rw [← sub_sub]
 exact ⟨(natDegree_add_le ..).trans (max_le h.1 hz),
  dvd_sub h.2.1 (dvd_mul_of_dvd_left (dvd_mul_right ..) _),
  dvd_add h.2.2 (dvd_mul_of_dvd_left (dvd_mul_left ..) _)⟩
lemma quotient {g':F[X]} (hg:Shape n k l c.x c.y f g)
  (hg':Shape n k l c.x c.y f g'):
  ∃ z,g-g'=c.both k l*z∧z.natDegree≤n-(k+l):=by
 by_cases h:g-g'=0
 · exact ⟨0,by simp [h],by simp⟩
 obtain ⟨z,hz⟩:=c.diff_dvd hg hg'
 refine ⟨z,hz,?_⟩
 have hd:=(natDegree_sub_le g g').trans (max_le hg.1 hg'.1)
 rw [hz,← Ne.eq_def,mul_ne_zero_iff] at h
 rw [hz,natDegree_mul h.1 h.2,c.both_degree] at hd
 omega
def Safe (f:F[X]) := ∀ u,(gauge F (.finite u)).Fits f 0
lemma Safe.sub (hf:Safe f) (hg:Safe g):Safe (f-g):=by
 intro u
 simpa using (hf u).sub (hg u)
lemma Safe.add (hf:Safe f) (hg:Safe g):Safe (f+g):=by
 intro u
 simpa using (hf u).add (hg u)
lemma Safe.mul (hf:Safe f) (hg:Safe g):Safe (f*g):=by
 intro u
 simpa using (hf u).mul (hg u)
lemma safe_C (h : ∀ u,(gauge F (.finite u)).av r≤1):Safe (C r):=
 fun u => Gauge.C_fit _ ((h u).trans (exp_zero.ge))
lemma safe_x:Safe c.lx:=
 (safe_C fun u => (c.unit u).1).sub ((safe_C fun u => (c.unit u).2.1).mul (fun _ => Gauge.X_fit _))
lemma safe_y:Safe c.ly:=
 (safe_C fun u => (c.unit u).2.2.1).sub ((safe_C fun u => (c.unit u).2.2.2).mul (fun _ => Gauge.X_fit _))
lemma safe_both (k l):Safe (c.both k l):=by
 intro u
 simpa [both] using ((c.safe_x u).pow k).mul ((c.safe_y u).pow l)
lemma peel (hd:f.natDegree≤n+1) (hf:Safe f):
  ∃ a b,f=c.lx*a-c.ly*b∧a.natDegree≤n∧b.natDegree≤n∧Safe a∧Safe b:=by
 let u:=C (f.coeff 0)
 let w:=f.divX
 have hu:Safe u:=fun i => Gauge.C_fit _ ((hf i).coeff _)
 have hw:Safe w:=fun i => Gauge.of_ultra _ (gauge_finite i) (fun j => by
  rw [coeff_divX]; exact (hf i).coeff _)
 have hd':w.natDegree≤n:=by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_divX]
  exact coeff_eq_zero_of_natDegree_lt (by omega)
 have hd'' (r m:F):(C r*u+C m*w).natDegree≤n:=
  (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (by simp [u]))
   (natDegree_mul_le.trans (by simpa)))
 refine ⟨C c.t*u+C c.s*w,C c.m*u+C c.r*w, ?_,hd'' .., hd'' ..,
  ((safe_C fun i => (c.unit i).2.2.2).mul hu).add ((safe_C fun i => (c.unit i).2.2.1).mul hw),
  ((safe_C fun i => (c.unit i).2.1).mul hu).add ((safe_C fun i => (c.unit i).1).mul hw)⟩
 have hu':w*X+u=f:=divX_mul_X_add _
 linear_combination -hu'-w*c.basis_x-u*c.basis_id
lemma homogeneous (h:k+l=n+1) (hd:f.natDegree≤n) (hf:Safe f):
  ∃ g,Shape n k l c.x c.y f g∧Safe g:=by
 simp only [c.shape]
 induction n using Nat.strong_induction_on generalizing k l f with
 | ind n ih =>
   cases k with
   | zero =>
     exact ⟨0,by simp,fun _ => Gauge.zero_fit _ _⟩
   | succ k =>
     cases l with
     | zero =>
       exact ⟨f,by simp [hd],hf⟩
     | succ l =>
       obtain _|n:=n
       · omega
       obtain ⟨a,b,rfl,da,db,ha,hb⟩:=c.peel hd hf
       obtain ⟨g,⟨dg,gg,gg'⟩,hg⟩:=ih n (by omega) (show k+(l+1)=n+1 by omega) da ha
       obtain ⟨z,⟨dz,zz,zz'⟩,hz⟩:=ih n (by omega) (show k+1+l=n+1 by omega) db hb
       refine ⟨c.lx*g-c.ly*z,⟨(natDegree_sub_le ..).trans (max_le
        (natDegree_mul_le.trans (by rw [c.dx]; omega))
        (natDegree_mul_le.trans (by rw [c.dy]; omega))), ?_,?_⟩,
        (c.safe_x.mul hg).sub (c.safe_y.mul hz)⟩
       · rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
         exact dvd_sub (by rw [pow_succ']; exact mul_dvd_mul_left _ gg)
          (dvd_mul_of_dvd_right zz _)
       · exact dvd_sub (dvd_mul_of_dvd_right gg' _)
          (by rw [pow_succ']; exact mul_dvd_mul_left _ zz')
lemma safe_solution (h:k+l≤n) (hd:f.natDegree≤n) (hf:Safe f):
  ∃ g,Shape n k l c.x c.y f g∧Safe g:=by
 obtain ⟨g,⟨h₁,h₂,h₃⟩,hg⟩:=c.homogeneous (show k+(n+1-k)=n+1 by omega) hd hf
 exact ⟨g,⟨h₁,h₂,h₃.weaken (by omega)⟩,hg⟩
private lemma budget_coeff (G:Gauge F) (hG:G.H=1) {f g:F[X]} {r s:ℝ}
  (hf:G.Fits f r) (hg : ∀ i,G.av (g.coeff i)≤exp s) (i:ℕ):
  G.av ((f*g).coeff i)≤exp (r+s):=by
 rw [coeff_mul,exp_add]
 rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 refine (G.av.sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
  (hf.total hG (Finset.range i.succ)) (exp_pos _).le))
 rw [Finset.sum_mul]
 refine Finset.sum_le_sum fun j _ => ?_
 rw [map_mul]; exact mul_le_mul_of_nonneg_left (hg _) (G.av.nonneg _)
open Filter
lemma global {p:Pole} (hp:p.Valid F) (hw:0<p.width)
  (fin : ∀ v:FPlace F,p.down F (.finite v)=0)
  (w:ℝ):
  ∀ᶠ K:ℕ in atTop, ∀ n k l,k+l≤n →
   (∀ v,(ag F v).Fits (c.both k l) (K * (w-p.down F (.infinite v)))) →
   ∀ f,f.natDegree≤n → Safe f →
    (∀ v, ∃ g,Shape n k l c.x c.y f g ∧
     ∀ i,(ag F v).av (g.coeff i)≤exp (K*w+2)) →
    ∃ g,Shape n k l c.x c.y f g∧Price F K n (w•Pole.H) 3 g:=by
 filter_upwards [round_poly hp hw] with K hround n k l hkl cost f hd hf h
 obtain ⟨g,hg,safe⟩:=c.safe_solution hkl hd hf
 choose a ha ha' using h
 choose z hz dz using fun v => c.quotient (ha v) hg
 let x:Place F → _
  | .infinite v => z v
  | .finite _ => 0
 obtain ⟨y,dy,-,hy⟩:=hround (n-(k+l)) 0 0 x (by simp)
  (by rintro (_|v) <;> simp [x,dz]) (fun _ => rfl)
  (fun _ _ h => (Nat.not_lt_zero _ h).elim)
 have hs:=c.patch hg (natDegree_mul_le.trans (by rw [c.both_degree]; omega):
  (c.both k l*y).natDegree≤n)
 refine ⟨_,hs,hs.1,fun v i => ?_⟩
 rw [Pole.down_smul,down_H]
 cases v with
 | finite v =>
   have hsafe:Safe y:=fun u => Gauge.of_ultra _ (gauge_finite u)
    (fun j => by simpa [x,fin] using hy (.finite u) j)
   simpa using ((safe.add ((c.safe_both k l).mul hsafe)) v).coeff i
 | infinite v =>
   let G:=ag F v
   have hh:=budget_coeff G (gauge_infinite v) (cost v) (hy (.infinite v)) i
   rw [mul_sub _ w,sub_add_cancel] at hh
   change G.av ((c.both k l*(y-z v)).coeff i)≤_ at hh
   have eq:g+c.both k l*y=a v+c.both k l*(y-z v):=by
    rw [mul_sub,← hz]; abel
   rw [eq,coeff_add,gauge_infinite,mul_one,mul_one]
   refine (G.av.add_le ..).trans ((add_le_add (ha' v i) (hh.trans (show _≤exp (K*w+2) from ?_))).trans ?_)
   · exact exp_le_exp.mpr (show K*w≤K*w+2 by linarith)
   · rw [← two_mul,show K*w+3=1+(K*w+2) by ring,exp_add 1]
     gcongr
     exact Gauge.two_exp
end Columns
end BSD.P2.Collision
end CurveBSD
end
namespace CurveBSD
open Real
namespace BSD.P2.Collision
open scoped Classical
def tax (h:ℝ):=20*log h+100
namespace Outline
variable {F:Level} {v:IPlace F} {h:ℝ} {c:Columns F} (hh:8≤h) (o:Outline v h c)
include hh o
lemma near:(ag F v).av (c.y-c.x)≤exp (-h):=by
 rw [(ag F v).av.map_sub,c.difference,one_div,map_inv₀,map_mul,exp_neg]
 refine inv_anti₀ (exp_pos _) ?_
 have hm:2≤(ag F v).av c.m:=
  (show 2≤(h:ℝ)^6 from by exact le_trans (by norm_num:(2:ℝ)≤8^6) (by gcongr)).trans
   (o.m_win v).1
 exact le_trans (by linarith)
  (mul_le_mul hm o.t_win.1 (by positivity) ((ag F v).av.nonneg _))
lemma x_small (w:IPlace F):(ag F w).av c.x≤2:=by
 by_cases hw:w=v
 · subst w
   exact o.x_win.2.trans (by
    linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (n:=5) (show 1≤h by linarith))])
 · exact (o.x_far w hw).trans (by field_simp;linarith)
lemma x_ne:c.x≠0:=(ag F v).av.pos_iff.mp ((show 0<1-(h^5)⁻¹ from by
  rw [sub_pos]; field_simp; exact one_lt_pow₀ (by linarith) (by decide)).trans_le o.x_win.1)
lemma y_far (w:IPlace F) (hw:w≠v):h≤(ag F w).av c.y:=by
 let G:=ag F w
 have lower:2*h≤G.av (c.x-c.y):=by
  rw [c.difference,map_div₀,map_one,map_mul,
   le_div_iff₀ (mul_pos (G.av.pos c.m_ne) (G.av.pos c.t_ne))]
  have:2*h*(2*h^6*(h^30)⁻¹)≤1:=by
   field_simp
   exact (show (2:ℝ)^2≤8^23 by norm_num).trans (by gcongr)
  apply le_trans _ this
  have:=G.av.nonneg c.t
  gcongr
  · exact (o.m_win w).2
  · exact o.t_far w hw
 rw [sub_eq_add_neg] at lower
 have hx:=lower.trans (G.av.add_le ..)
 rw [AbsoluteValue.map_neg] at hx
 linarith [show G.av c.x≤2 from o.x_small hh w]
lemma separation:(ag F v).av (c.y-c.x)⁻¹≤exp (h+6*log h+2):=by
 rw [map_inv₀,(ag F v).av.map_sub,c.difference,one_div,map_inv₀,inv_inv,map_mul]
 refine (mul_le_mul (o.m_win v).2 o.t_win.2 ((ag F v).av.nonneg _) (by positivity)).trans ?_
 rw [exp_add,exp_add,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (by positivity)]
 calc
  _=exp h*h^6*(2*2):=by ring
  _≤_:=by
   gcongr
   rw [show (2:ℝ)=1+1 by norm_num,exp_add]
   gcongr <;> exact add_one_le_exp 1
lemma fee (w:IPlace F) (k l:ℕ):
  (ag F w).Fits (c.both k l)
   (((k:ℝ)+l)*tax h+if w=v then l*h else 0):=by
 let G:=ag F w
 have one:G.H=1:=gauge_infinite _
 let d:=if w=v then h else 0
 have hd:0≤d:=by unfold d; split <;> positivity
 have he:(1:ℝ)≤exp d:=one_le_exp hd
 have h₁:=o.m_win w
 have h₂:G.av c.t≤2*exp d:=by
  by_cases hw:w=v
  · subst w; simpa [d] using o.t_win.2
  · exact (o.t_far w hw).trans (by linarith [inv_le_one_of_one_le₀ (one_le_pow₀ (n:=30) (show 1≤h by linarith))])
 have h₃:G.av c.r≤4*h^6:=by
  rw [show c.r=c.x*c.m by rw [Columns.x,div_mul_cancel₀ _ c.m_ne],map_mul]
  exact (mul_le_mul (o.x_small hh w) h₁.2 (G.av.nonneg _) (by norm_num)).trans (by linarith)
 have h₄:G.av c.s≤5*exp d:=by
  have e:c.s=c.x*c.t + -(c.m)⁻¹:=by
   rw [Columns.x]
   field_simp [c.m_ne]
   linear_combination -c.det
  rw [e]
  refine (G.av.add_le ..).trans ?_
  rw [map_mul,AbsoluteValue.map_neg,map_inv₀]
  have mm:(G.av c.m)⁻¹≤1:=inv_le_one_of_one_le₀
   ((one_le_pow₀ (show 1≤h by linarith)).trans h₁.1)
  linarith [mul_le_mul (show G.av c.x≤2 from o.x_small hh w)
   h₂ (G.av.nonneg _) (by norm_num)]
 have loose:5*h^6≤exp (tax h-1):=by
  rw [← exp_log (by positivity:0<5*h^6),log_mul (by norm_num) (by positivity),
   log_pow,exp_le_exp,tax]
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<5),log_nonneg (show 1≤h by linarith)]
 have lin (r m) (t:ℝ) (hr:G.av r≤exp t) (hm:G.av m≤exp t):
   G.Fits (Columns.lin r m) (t+1):=by
  rw [← one]
  exact (G.C_fit hr).sub (by simpa using (G.C_fit hm).mul G.X_fit)
 have lx:=lin c.r c.m (tax h-1)
  (by linarith [show 0≤h^6 by positivity]) ((show G.av c.m≤2*h^6 from h₁.2).trans
   (by linarith [show 0≤h^6 by positivity]))
 have slack:5*exp d≤exp (tax h-1+d):=by
  rw [exp_add]
  gcongr
  linarith [one_le_pow₀ (n:=6) (show 1≤h by linarith)]
 have ly:=lin c.s c.t _ (h₄.trans slack) (by linarith)
 refine ((lx.pow k).mul (ly.pow l)).mono ?_
 unfold d
 split <;> apply le_of_eq <;> ring
end Outline
end BSD.P2.Collision
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Real Polynomial Filter Topology Metric
namespace BSD.P2.Collision
namespace Flares
variable {h:ℝ} (hh:8≤h)
include hh
private lemma near_exp:exp (-h)≤h⁻¹/2:=by
 rw [exp_neg,inv_eq_one_div]
 have t:2*h≤exp h:=by
  have he:=add_one_le_exp (h/2)
  nth_rw 2 [show h=h/2+h/2 by ring]
  rw [exp_add]
  nlinarith
 field_simp
 linarith
private lemma gain {n k l:ℕ} {x y:ℂ} (hx : ‖x‖ ≤ 1+(h^5)⁻¹)
  (hxy : ‖y-x‖ ≤ exp (-h)) {g:ℂ[X]} (hdeg:g.natDegree≤n) (hy:Vanish g y l)
  {r:ℝ} (hg : ∀ i, ‖g.coeff i‖ ≤ exp r)
  (i:ℕ) (hi:i≤k):
  ‖(taylor x g).coeff i‖ ≤
   exp (r+log (n+1)+3*n/h+l*(-h+1+log h)+k*h):=by
 obtain ⟨q,hq⟩:=vanish_iff.mp hy
 have ev (z:ℂ) : ‖g.eval z‖ = ‖z-y‖ ^ l * ‖q.eval z‖ := by simp [hq]
 let c:=log (n+1)+n*(3*h⁻¹)
 have e:=near_exp hh
 have hb (z:ℂ) (hz : ‖z-y‖ ≤ h⁻¹) : ‖q.eval z‖ ≤ exp (c+r+l*log h):=by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U:=closedBall y h⁻¹)
   isBounded_closedBall q.differentiable.diffContOnCl ?_
   (subset_closure (mem_closedBall.mpr (by rwa [dist_eq_norm])))
  rw [frontier_closedBall y (by positivity)]
  intro z hz
  rw [mem_sphere,dist_eq_norm] at hz
  have h₅:(h^5)⁻¹≤h⁻¹:=by
   rw [inv_le_inv₀ (by positivity) (by positivity)]
   exact le_self_pow₀ (by linarith) (by decide)
  have H:=norm_eval_exp hdeg hg (u:=3*h⁻¹) (by positivity)
   (z:=z) (by
    apply le_trans _ (add_one_le_exp _)
    linarith [show 0<h⁻¹ by positivity,norm_le_norm_sub_add z y,norm_le_norm_sub_add y x])
  rw [ev,hz,← exp_add,inv_pow,inv_mul_le_iff₀ (by positivity)] at H
  refine H.trans ?_
  rw [exp_add (c+r),exp_nat_mul,exp_log (by positivity),mul_comm]
 have hm (z:ℂ) (hz : ‖z‖ = exp (-h)):
   ‖(taylor x g).eval z‖ ≤ exp (l*(-h+1)+(c+r+l*log h)):=by
  have hz' : ‖z+x-y‖ ≤ 2*exp (-h):=by
   rw [show z+x-y=z-(y-x) by ring]
   exact (norm_sub_le ..).trans (by linarith)
  rw [taylor_eval,ev,exp_add,exp_nat_mul]
  refine mul_le_mul ?_ (hb _ (hz'.trans (by linarith))) (by positivity) (by positivity)
  gcongr
  exact hz'.trans (by rw [exp_add,mul_comm]; gcongr; linarith [add_one_le_exp 1])
 apply le_of_mul_le_mul_right _ (pow_pos (exp_pos (-h)) i)
 refine (cauchy (exp_pos _) hm i).trans ?_
 rw [← exp_nat_mul, ← exp_add,exp_le_exp]
 unfold c
 rw [div_eq_mul_inv]
 linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hi) (show 0≤h by positivity)]
private lemma flare {n k l:ℕ} {x y ζ:ℂ}
  (hx : ‖x‖ ≤ 1+(h^5)⁻¹) (hxy : ‖y-x‖ ≤ exp (-h)) (hζ : ‖ζ-x‖ ≤ (h^5)⁻¹)
  {f g:ℂ[X]} (hdeg:f.natDegree≤n) (hdg:g.natDegree≤n)
  (hfx:Vanish (f-g) x k) (hy:Vanish g y l)
  {r:ℝ} (hg : ∀ i, ‖g.coeff i‖ ≤ exp r)
  (hf : ∀ i, ‖f.coeff i‖ ≤ ‖f.eval ζ‖)
  (small:2*log (n+1)+2*n*(h^4)⁻¹<k*log h):
  ‖f.eval ζ‖ ≤ exp (r+2*log (n+1)+3*n/h+l*(-h+1+log h)+k*h):=by
 let M := ‖f.eval ζ‖
 let A:=r+log (n+1)+3*n/h+l*(-h+1+log h)+k*h
 let B:=log (n+1)+n*(2*(h^4)⁻¹)
 have hM:0≤M:=norm_nonneg _
 have hb (z:ℂ) (hz : ‖z‖ = (h^4)⁻¹):
   ‖(taylor x f).eval z‖ ≤ exp B*M:=by
  rw [taylor_eval]
  apply norm_eval_exp hdeg hf (by positivity)
  apply (norm_add_le ..).trans
  apply le_trans _ (add_one_le_exp _)
  have:(h^5)⁻¹≤(h^4)⁻¹:=by
   rw [inv_le_inv₀ (by positivity) (by positivity)]
   gcongr <;> linarith
  linarith
 have hi (i:ℕ) : ‖(taylor x f).coeff i‖ * ‖ζ-x‖ ^ i ≤
   max (exp A) (exp (B-k*log h)*M):=by
  rcases lt_or_ge i k with hi|hi
  · apply le_max_of_le_left
    rw [Vanish,map_sub,X_pow_dvd_iff] at hfx
    have:=hfx i hi
    rw [coeff_sub,sub_eq_zero] at this
    rw [this]
    apply le_trans _ (gain hh hx hxy hdg hy hg i hi.le)
    apply mul_le_of_le_one_right (by positivity)
    apply pow_le_one₀ (by positivity)
    exact hζ.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  · apply le_max_of_le_right
    rw [exp_sub,exp_nat_mul,exp_log (by positivity),div_mul_eq_mul_div,
     le_div_iff₀ (by positivity),mul_assoc]
    apply le_trans _ (cauchy (by positivity) hb i)
    gcongr
    calc
     _≤((h^5)⁻¹)^i*h^i:=by gcongr; linarith
     _=_:=by rw [← mul_pow]; congr 1; field_simp
 have ht:=norm_eval_deg (by simpa using hdeg) (fun i (_:i≤n) => hi i)
 rw [taylor_eval,sub_add_cancel,mul_max_of_nonneg _ _ (by positivity)] at ht
 rcases le_max_iff.mp ht with hlo|hhi
 · refine hlo.trans ?_
   convert le_refl (exp (log (n+1)+A)) using 1
   · rw [exp_add _ A,exp_log (by positivity)]
   · congr 1; unfold A; ring
 · rcases hM.eq_or_lt with h0|pos
   · exact h0.ge.trans (by positivity)
   rw [← mul_assoc] at hhi
   have hh:(n+1:ℝ)*exp (B-k*log h)<1:=by
    nth_rw 1 [← exp_log (show (0:ℝ)<n+1 by positivity)]
    rw [← exp_add,exp_lt_one_iff]
    unfold B
    linarith only [small]
   exact False.elim (not_lt_of_ge hhi (mul_lt_of_lt_one_left pos hh))
end Flares
variable {F:Level} (v:IPlace F)
variable {a:ℝ} (ha:0<a) {B ε:ℝ} (hε:0<ε)
include ha
lemma tiny_degree_log {δ:ℝ} (hδ:0<δ) (c:ℝ):
  ∀ᶠ K:ℕ in atTop,2*log (K*a+1)+c<K*δ:=by
 have k:Tendsto (fun K:ℕ => (K:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 have t:Tendsto (fun K:ℕ => (K:ℝ)*a+1) atTop atTop:=
  tendsto_atTop_add_const_right _ _ (k.atTop_mul_const ha)
 let h:=((((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t).mul
  ((tendsto_const_nhds (x:=a)).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop k))).const_mul 2).add
  ((tendsto_const_nhds (x:=c)).div_atTop k))
 simp only [id_eq,zero_mul,mul_zero,add_zero,Function.comp_def] at h
 filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds hδ)] with K hK h
 rw [show a+1/K=(K*a+1)/(K:ℝ) by field_simp,
  ← mul_div_assoc,div_mul_cancel₀ _ (by positivity),← mul_div_assoc,← add_div] at h
 exact (div_lt_iff₀' (by positivity)).mp h
private lemma tail_param:
  ∀ᶠ h:ℝ in atTop, ∀ᶠ K:ℕ in atTop,
   2*log (K*a+1)+2*(K*a)*(h^4)⁻¹ < ⌊K*(h^2)⁻¹⌋₊*log h:=by
 filter_upwards [eventually_gt_atTop 1,
  tendsto_log_atTop.eventually (eventually_gt_atTop (2*a))] with h hh hlog
 have hδ:0<(h^2)⁻¹*log h-2*a*(h^4)⁻¹:=by
  field_simp
  nlinarith [one_le_pow₀ (n:=2) hh.le]
 filter_upwards [tiny_degree_log ha hδ (log h)] with K hk
 linarith only [hk,mul_lt_mul_of_pos_right
  (Nat.lt_floor_add_one ((K:ℝ)*(h^2)⁻¹)) (log_pos hh)]
include hε
private lemma gain_param:
  ∀ᶠ h:ℝ in atTop, ∀ᶠ K:ℕ in atTop, ∀ d∈Set.Icc (0:ℝ) B,
   2*log (K*a+1)+3*(K*a)/h +
    ⌊K*((d+ε/2)/h)⌋₊ * (-h+1+log h) + ⌊K*(h^2)⁻¹⌋₊ * h ≤ -(K*d):=by
 have f (x:ℝ):Tendsto (fun h:ℝ => x/h) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_id
 have t:=(f (3*a+1)).add (((f 1).add
  isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (B+ε/2))
 simp only [add_zero,mul_zero,id_eq,← add_div] at t
 filter_upwards [eventually_gt_atTop 1,t.eventually (gt_mem_nhds
  (by positivity:0<ε/4))] with h hh ht
 filter_upwards [tiny_degree_log ha (by positivity:0<ε/4) h]
  with K hk d hd
 have hs : ⌊K*((d+ε/2)/h)⌋₊ * (1+log h)≤K*((B+ε/2)*((1+log h)/h)):=by
  have:=log_pos hh
  have:=hd.1
  calc
   _≤K*((d+ε/2)/h)*(1+log h):=by gcongr; exact Nat.floor_le (by positivity)
   _=K*((d+ε/2)*((1+log h)/h)):=by ring
   _≤_:=by gcongr; exact hd.2
 have hu:=mul_lt_mul_of_pos_right
  (Nat.lt_floor_add_one ((K:ℝ)*((d+ε/2)/h))) (show 0<h by positivity)
 rw [mul_assoc,div_mul_cancel₀ _ (by positivity)] at hu
 have he:(⌊K*(h^2)⁻¹⌋₊ : ℝ)*h≤K/h:=by
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))
  field_simp
  exact le_rfl
 have hx:=mul_le_mul_of_nonneg_left ht.le (show (0:ℝ)≤K by positivity)
 linear_combination hu+hk+hs+he+hx
lemma local_recover:
  ∀ᶠ h:ℝ in atTop, ∀ᶠ K:ℕ in atTop,
   ∀ (n:ℕ) (d:ℝ),(n:ℝ)=K*a → d∈Set.Icc (0:ℝ) B →
   ∀ s,Mesh v h s → ∀ (f:F[X]),f.natDegree≤n →
   ∀ w:ℝ,
    (∀ c∈s, ∃ g,Shape n ⌊K*(h^2)⁻¹⌋₊ ⌊K*((d+ε/2)/h)⌋₊ c.x c.y f g ∧
     ∀ i,(ag F v).av (g.coeff i)≤exp (K*w)) →
    ∀ i,(ag F v).av (f.coeff i)≤exp (K*(w-d)):=by
 filter_upwards [eventually_ge_atTop 8,tail_param ha,gain_param ha (B:=B) hε] with h hh ht hp
 filter_upwards [ht,hp] with K ht hp n d hn hd s hm f hf w hsplit i
 let e:=embed F v
 obtain ⟨ζ,hζ,hmax⟩:=(isCompact_sphere (0:ℂ) 1).exists_isMaxOn ⟨1,by simp⟩
  ((f.map e).continuous.norm.continuousOn)
 obtain ⟨c,hc,hx⟩:=hm.net ζ (by simpa using hζ)
 have o:=hm.outline c hc
 have hw:=o.x_win.2
 have hn':=o.near hh
 rw [arch_norm] at hw hn'
 rw [map_sub] at hn'
 obtain ⟨g,⟨hgd,hfx,hy⟩,hg⟩:=hsplit c hc
 have coeff (i) : ‖(f.map e).coeff i‖ ≤ ‖(f.map e).eval ζ‖ := by
  simpa only [one_pow,mul_one] using cauchy (f:=f.map e) one_pos
   (fun z hz => hmax (show z∈_ from by simpa)) i
 have fx:=(vanish_map_iff e).mpr hfx
 rw [Polynomial.map_sub] at fx
 rw [← hn] at ht hp
 have E (j) : ‖(g.map e).coeff j‖ ≤ exp (K*w):=by simpa [arch_norm,e] using hg j
 have hi:=(coeff i).trans (Flares.flare hh hw hn' hx
  (natDegree_map_le.trans hf) (natDegree_map_le.trans hgd)
  fx ((vanish_map_iff e).mpr hy) E coeff ht)
 rw [coeff_map] at hi
 rw [arch_norm]
 exact hi.trans (exp_le_exp.mpr (by linear_combination hp d hd))
end BSD.P2.Collision
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Polynomial Filter Real
open scoped Classical
namespace BSD.P2.Collision
private lemma Vanish.reflect_at {R:Type*} [Field R] {f:R[X]} {x:R} {n k:ℕ}
  (hf:Vanish f x⁻¹ k) (hx:x≠0) (hd:f.natDegree≤n):
  Vanish (f.reflect n) x k:=by
 have dvd:(X-C x)^k∣((X-C x⁻¹)^k).reverse:=by
  clear hf
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,reverse_mul_of_domain]
    refine mul_dvd_mul ih (dvd_iff_isRoot.mpr ?_)
    simp [reverse,IsRoot,hx]
 rw [vanish_iff,← Nat.add_sub_of_le hd]
 nth_rw 3 [← mul_one f]
 rw [reflect_mul _ _ le_rfl (by simp)]
 apply dvd_mul_of_dvd_left
 change _∣f.reverse
 obtain ⟨q,rfl⟩:=vanish_iff.mp hf
 rw [reverse_mul_of_domain]
 exact dvd_mul_of_dvd_left dvd _
namespace Arc
variable {F:Level} {z:IPlace F}
private lemma division {k l:ℕ} {f:ℂ[X]} {D:ℂ} {r s M:ℝ}
  (hs : 0 ≤ s) (hr : exp (-s-2) ≤ r)
  (hD : ‖D‖ * r≤1/2)
  (hf : ∀ z:ℂ, ‖z‖ = r → ‖f.eval z‖ ≤ exp M) (i:ℕ):
  ‖(solve k l (linkPoly D) f).coeff i‖ ≤ exp (M+l+k*(s+2)):=by
 rcases le_or_gt k i with hi|hi
 · rw [solve,coeff_low,ite_eq_right hi.not_gt,norm_zero]
   positivity
 let g:=linkPoly D^l
 have hg (z:ℂ) (hz : ‖z‖ ≤ r):exp (-l) ≤ ‖g.eval z‖ := by
  rw [show -(l:ℝ)=l*(-1) by ring,exp_nat_mul]
  simp only [g,linkPoly,eval_pow,eval_sub,eval_mul,eval_X,eval_C,eval_one,norm_pow]
  gcongr
  have ht:=norm_le_norm_sub_add 1 (D*z)
  rw [norm_one,norm_mul] at ht
  rw [exp_neg]
  exact (inv_anti₀ (by norm_num) Gauge.two_exp).trans (by
   linarith [mul_le_mul_of_nonneg_left hz (norm_nonneg D)])
 have hb (z) (hz : ‖z‖ = r) : ‖f.eval z‖ / ‖g.eval z‖ ≤ exp (M+l):=by
  rw [← sub_neg_eq_add,exp_sub]
  gcongr
  · exact hf z hz
  · exact hg z hz.le
 rw [← sub_neg_eq_add,exp_sub,le_div_iff₀ (exp_pos _)]
 have hd:X^k∣f-g*solve k l (linkPoly D) f:=
  low_eq_low.mp (low_patched (linkPoly_coeff _)).symm
 apply le_trans _ (cauchy_quotient ((exp_pos _).trans_le hr) hd
  (fun z hz => norm_pos_iff.mp ((exp_pos _).trans_le (hg z hz))) hb hi)
 apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
 apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le hr i)
 rw [← exp_nat_mul,exp_le_exp,show -s-2 = -(s+2) by ring,mul_neg,neg_le_neg_iff]
 gcongr
private lemma approx {n k l:ℕ} {x y:F} {f:F[X]} {r s M b:ℝ}
  (hn:k+l≤n) (hx:(ag F z).av x≤2)
  (hs : 0 ≤ s) (hd : (ag F z).av (y-x)⁻¹ ≤ exp s) (hr : exp (-s-2) ≤ r)
  (hsep:2*r≤(ag F z).av (y-x))
  (hb:M+(k+(l:ℝ))*(s+7)≤b)
  (hf : ∀ t:ℂ, ‖t‖ = r → ‖(f.map (embed F z)).eval (t+embed F z x)‖ ≤ exp M):
  ∃ g,Shape n k l x y f g ∧ ∀ i,(ag F z).av (g.coeff i)≤exp b:=by
 let D:=(y-x)⁻¹
 have hpos:=(exp_pos _).trans_le hr
 have hne:=(show 0<2*r by positivity).trans_le hsep
 have root:=root_linkPoly (inv_ne_zero ((ag F z).av.pos_iff.mp hne))
 rw [inv_inv] at root
 have hdeg:(atPatch k l x (linkPoly D) f).natDegree≤k+l:=by
  apply le_trans (natDegree_le_iff_degree_le.mpr (degree_atPatch (degree_linkPoly D)).le)
  omega
 refine ⟨_,⟨hdeg.trans hn,vanish_sub_atPatch (by simp),vanish_atPatch root⟩,?_⟩
 have d : ‖embed F z D‖ * r≤1/2:=by
  rw [← arch_norm,map_inv₀,inv_mul_le_iff₀ hne]
  linarith
 have bound (i):
   (ag F z).av ((solve k l (linkPoly D) (taylor x f)).coeff i) ≤
    exp (M+l+k*(s+2)):=by
  rw [arch_norm,← coeff_map]
  simpa [solve] using division (k:=k) (l:=l) hs hr d
   (f:=taylor (embed F z x) (f.map (embed F z))) (M:=M)
   (by simpa only [taylor_eval]) i
 have H:=((Gauge.link_fit hs hd).pow l).mul
  ((ag F z).of_coeff bound (natDegree_le_iff_degree_le.mpr degree_solve.le))
 rw [atPatch,natDegree_taylor] at hdeg
 apply ((H.taylor_bound hdeg zero_le_one (a := -x)
  (by simpa using hx.trans Gauge.two_exp)).mono _).coeff
 rw [show (ag F z).H=1 from gauge_infinite _,Nat.cast_add]
 linarith
private lemma far_one {n k l:ℕ} {x y:F} {f:F[X]} {p:ℝ}
  (hn:k+l≤n) (hx:(ag F z).av x≤1/4) (hy:4≤(ag F z).av y)
  (hd:f.natDegree≤n) (hf : ∀ i,(ag F z).av (f.coeff i)≤exp p)
  (h0 : ∀ i,2*i<n → f.coeff i=0)
  (hb:log (n+1)+(k+(l:ℝ))*7≤n*(log 2/2)):
  ∃ g,Shape n k l x y f g ∧ ∀ i,(ag F z).av (g.coeff i)≤exp p:=by
 have he:=(ag F z).av.add_le (y-x) x
 rw [sub_add_cancel] at he
 have ha:1≤(ag F z).av (y-x):=by linarith
 apply approx (r:=1/4) (M:=log (n+1)+(p-n*(log 2/2))) hn (by linarith) (le_refl 0)
 · simpa using inv_le_one_of_one_le₀ ha
 · rw [neg_zero,zero_sub,exp_neg]
   have:(4:ℝ)≤exp 2:=by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]; nlinarith [Gauge.two_exp]
   simpa using inv_anti₀ (by norm_num) this
 · linarith
 · linarith
 intro t ht
 rw [exp_add,exp_log (by positivity)]
 apply norm_eval_deg (natDegree_map_le.trans hd)
 intro i _
 rw [coeff_map,← arch_norm]
 rcases lt_or_ge (2*i) n with h|h
 · rw [h0 i h,map_zero,zero_mul]
   positivity
 have he' : ‖t+embed F z x‖ ≤ exp (-log 2):=by
  apply (norm_add_le ..).trans
  rw [ht,← arch_norm,exp_neg,exp_log (by norm_num)]
  linarith
 refine (mul_le_mul (hf i) (pow_le_pow_left₀ (by positivity) he' i)
  (by positivity) (exp_pos _).le).trans ?_
 rw [← exp_nat_mul, ← exp_add,exp_le_exp]
 linarith [mul_le_mul_of_nonneg_right (show (n:ℝ)≤2*i by exact_mod_cast h)
  (log_nonneg (show (1:ℝ)≤2 by norm_num))]
private lemma far {n k l:ℕ} {x y:F} {f:F[X]} {p:ℝ}
  (hn:k+l≤n) (hx:(ag F z).av x≤1/4) (hy:4≤(ag F z).av y) (hxn:x≠0)
  (hd:f.natDegree≤n) (hf : ∀ i,(ag F z).av (f.coeff i)≤exp p)
  (hb:log (n+1)+(k+(l:ℝ))*7≤n*(log 2/2)):
  ∃ g,Shape n k l x y f g ∧ ∀ i,(ag F z).av (g.coeff i)≤exp (p+2):=by
 let u:=low (n/2+1) f
 have hd₀:u.natDegree≤n:=by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp [u,show ¬ i<n/2+1 by omega]
 have hu (i):(ag F z).av (u.coeff i)≤exp p:=by
  simp only [u,coeff_low]
  split
  · exact hf i
  · rw [map_zero]; positivity
 have ha (i):(ag F z).av ((f-u).coeff i)≤exp p:=by
  rw [coeff_sub,coeff_low]
  split
  · rw [sub_self,map_zero]; positivity
  · simpa using hf i
 obtain ⟨g,⟨dg,xg,yg⟩,hg⟩:=far_one hn hx hy
  ((natDegree_sub_le ..).trans (max_le hd hd₀)) ha
  (fun i hi => by simp [u,show i<n/2+1 by omega]) hb
 have dr:=natDegree_reflect_le.trans (max_le (le_refl n) hd₀)
 have hr0 (i) (hi:2*i<n):(u.reflect n).coeff i=0:=by
  rw [coeff_reflect,revAt_le (by omega),coeff_low,ite_eq_right (by omega)]
 have iy:(ag F z).av y⁻¹≤1/4:=by simpa using inv_anti₀ (by norm_num) hy
 have ix:4≤(ag F z).av x⁻¹:=by simpa using inv_anti₀ ((ag F z).av.pos hxn) hx
 obtain ⟨q,⟨dq,yq,xq⟩,hq⟩:=far_one (show l+k≤n by omega) iy ix dr (p:=p)
  (fun i => by rw [coeff_reflect]; exact hu _) hr0 (by linarith)
 have hyn:=(ag F z).av.pos_iff.mp ((by norm_num:(0:ℝ)<4).trans_le hy)
 have e:=yq.reflect_at hyn ((natDegree_sub_le ..).trans (max_le dr dq))
 rw [reflect_sub,reflect_reflect] at e
 refine ⟨(u-q.reflect n)+g,⟨?_,?_,?_⟩,?_⟩
 · exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans
    (max_le hd₀ (natDegree_reflect_le.trans (max_le le_rfl dq)))) dg)
 · rw [show f-(u-q.reflect n+g)=f-u-g+q.reflect n by abel,Vanish,map_add]
   exact dvd_add xg (xq.reflect_at hxn dq)
 · rw [Vanish,map_add]
   exact dvd_add e yg
 intro i
 rw [coeff_add,coeff_sub,coeff_reflect,sub_eq_add_neg]
 apply ((ag F z).av.add_le ..).trans
 apply (add_le_add ((ag F z).av.add_le ..) (hg _)).trans
 rw [AbsoluteValue.map_neg,exp_add]
 linarith [hu i,hq (revAt n i),mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos p).le]
private lemma close {n k l:ℕ} {c:Columns F} {f:F[X]} {p b h:ℝ}
  (hn:k+l≤n) (hh:8≤h) (o:Outline z h c)
  (hd:f.natDegree≤n) (hf : ∀ i,(ag F z).av (f.coeff i)≤exp p)
  (hb:log (n+1)+n*(2/h)+p+(k+(l:ℝ))*(h+6*log h+9)≤b):
  ∃ g,Shape n k l c.x c.y f g ∧ ∀ i,(ag F z).av (g.coeff i)≤exp b:=by
 have:=log_nonneg (show 1≤h by linarith)
 let r:=(ag F z).av (c.y-c.x)/2
 refine approx (r:=r) (M:=log (n+1)+n*(2/h)+p) hn (o.x_small hh z)
  (by positivity) (o.separation hh) ?_ (by unfold r; linarith) (by linarith) ?_
 · rw [exp_sub,exp_neg]
   have e:=o.separation hh
   rw [map_inv₀] at e
   have pos:=(ag F z).av.pos (sub_ne_zero.mpr c.ne.symm)
   have e':=inv_anti₀ (by positivity) e
   rw [inv_inv] at e'
   unfold r
   gcongr
   linarith [add_one_le_exp (2:ℝ)]
 intro t ht
 rw [exp_add]
 apply norm_eval_exp (natDegree_map_le.trans hd) (fun i => by simpa [arch_norm] using hf i)
  (by positivity)
 have he:exp (-h)≤h⁻¹:=by
  rw [exp_neg]
  exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp h])
 have hp:(h^5)⁻¹≤h⁻¹:=inv_anti₀ (by positivity)
  (le_self_pow₀ (by linarith) (by decide))
 apply (norm_add_le ..).trans
 rw [ht, ← arch_norm,div_eq_mul_inv]
 apply le_trans _ (add_one_le_exp _)
 unfold r
 linarith [o.x_win.2,o.near hh,show 0<h⁻¹ by positivity]
end Arc
open Topology
variable {F:Level} (v:IPlace F)
variable {a:ℝ} (ha:0<a) {B ε:ℝ} (hε:0<ε)
include ha hε
lemma local_splits:
  ∀ᶠ h:ℝ in atTop, ∀ᶠ K:ℕ in atTop,
   ∀ (n k l:ℕ) (d:ℝ),(n:ℝ)=K*a → d≤B → h*(k+(l:ℝ))≤K*d → k+l≤n →
   ∀ c,Outline v h c → ∀ (z:IPlace F) (f:F[X]),f.natDegree≤n →
   ∀ w:ℝ,
    (∀ i,(ag F z).av (f.coeff i)≤exp (K * (w-if z=v then d+ε else 0))) →
    ∃ g,Shape n k l c.x c.y f g ∧ ∀ i,(ag F z).av (g.coeff i)≤exp (K*w+2):=by
 let D:=min ε (a*(log 2/2))
 have hD:0<D:=by unfold D; positivity
 have t (u:ℝ):Tendsto (fun h:ℝ => u/h) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_id
 have q:Tendsto (fun h:ℝ => a*(2/h)+B*(6*log h+9)/h) atTop (𝓝 0):=by
  simpa only [id_eq,mul_zero,add_zero,← mul_div_assoc,← add_div] using
   ((t 2).const_mul a).add (((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 6).add
    (t 9)).const_mul B)
 filter_upwards [eventually_ge_atTop 8,q.eventually (gt_mem_nhds (half_pos hD))]
  with h hh hq
 filter_upwards [tiny_degree_log ha hD 0] with K ht n k l d hn hd hk hkl c o z f hf w hc
 rw [← hn] at ht
 have:=log_nonneg (show 1≤h by linarith)
 have hp:0≤6*log h:=by positivity
 have hkey:log (n+1)+n*(2/h)+(k+(l:ℝ))*(6*log h+9)≤K*D:=by
  have hqk:=mul_le_mul_of_nonneg_left hq.le (show (0:ℝ)≤K by positivity)
  rw [mul_add,← mul_assoc,← hn] at hqk
  have hkl':k+(l:ℝ)≤K*B/h:=(le_div_iff₀' (by positivity)).mpr
   (hk.trans (by gcongr))
  linear_combination ht/2+hqk+mul_le_mul_of_nonneg_right hkl' (show 0≤6*log h+9 by linarith)
 by_cases hz:z=v
 · subst z
   simp only [ite_eq_left] at hc
   apply Arc.close hkl hh o hf hc
   have:K*D≤K*ε:=by gcongr; exact min_le_left ..
   linarith only [this,hkey,hk]
 simp only [ite_eq_right hz,sub_zero] at hc
 refine Arc.far hkl ((o.x_far z hz).trans (by field_simp;linarith))
  ((show 4≤h by linarith).trans (o.y_far hh z hz)) (o.x_ne hh) hf hc ?_
 apply le_trans _ (le_trans hkey _)
 · gcongr
   · exact le_add_of_nonneg_right (by positivity)
   · linarith
 · rw [hn,mul_assoc]
   gcongr
   exact min_le_right ..
end BSD.P2.Collision
end CurveBSD
end
noncomputable section
section
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory Filter Topology
namespace BSD.H.Model
open P2 P2.Count
variable {σ:Scale}
structure Radix (σ:Scale) where
 val:ℕ → ℕ
 pos : ∀ n,0<val n
 width:ℝ
 tendsto:Tendsto (fun n => Real.log (val n)/σ.k n) σ.f (𝓝 width)
namespace Radix
instance:CoeFun (Radix σ) (fun _ => ℕ → ℕ):=⟨val⟩
instance (N:Radix σ) (n:ℕ):NeZero (N n):=⟨(N.pos n).ne'⟩
lemma nonneg (N:Radix σ):0≤N.width:=
 ge_of_tendsto' N.tendsto fun n =>
  div_nonneg (Real.log_nonneg (by exact_mod_cast N.pos n)) (Nat.cast_nonneg _)
lemma eventually_lt {M N:Radix σ} (h:M.width<N.width):
  ∀ᶠ n in σ.f,M n<N n:=by
 filter_upwards [M.tendsto.eventually_lt N.tendsto h] with n h
 by_contra! hn
 exact h.not_ge (div_le_div_of_nonneg_right
  (Real.log_le_log (by exact_mod_cast N.pos n) (by exact_mod_cast hn)) (Nat.cast_nonneg _))
def standard (σ:Scale) (w:ℝ):Radix σ:=
 ⟨fun n => modulus (σ.k n) w,fun _ => NeZero.pos _,w⁺, limit_modulus σ w⟩
lemma k_pos (σ:Scale) (n:ℕ):(0:ℝ)<σ.k n:=by
 exact_mod_cast σ.k_pos n
end Radix
open Radix
def rounds (σ:Scale) (x:ℝ) (n:ℕ):ℕ := ⌈σ.k n*x⌉₊
lemma rounds_mono {x y:ℝ} (h:x≤y) (n):rounds σ x n≤rounds σ y n:=
 Nat.ceil_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
lemma rounds_tendsto (σ:Scale) {x:ℝ} (hx:0≤x):
  Tendsto (fun n => (rounds σ x n:ℝ)/σ.k n) σ.f (𝓝 x):=by
 have h:=(tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop σ.k_real).const_add x
 rw [add_zero] at h
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h <;> intro n
 · rw [le_div_iff₀ (k_pos σ n),mul_comm]
   exact Nat.le_ceil _
 · rw [div_le_iff₀ (k_pos σ n),add_mul,div_mul_cancel₀ _ (k_pos σ n).ne',mul_comm]
   exact (Nat.ceil_lt_add_one (by positivity)).le
def pRadix (σ:Scale) (p:Nat.Primes) (x:ℝ):Radix σ where
 val n:=(p:ℕ)^rounds σ x n
 pos _:=pow_pos p.property.pos _
 width:=x⁺ * Real.log (p:ℕ)
 tendsto:=((rounds_tendsto σ (posPart_nonneg x)).mul_const _).congr fun n => by
  have hx:rounds σ x⁺ n=rounds σ x n:=by
   rcases le_total 0 x with h | h
   · rw [posPart_of_nonneg h]
   · symm; simp [posPart_of_nonpos h,rounds,mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (σ.k n)) h]
  rw [Nat.cast_pow,Real.log_pow,div_mul_eq_mul_div,hx]
lemma pRadix_dvd (p:Nat.Primes) {x y:ℝ} (h:x≤y) (n:ℕ):
  pRadix σ p x n∣pRadix σ p y n:=
 pow_dvd_pow _ (rounds_mono h n)
lemma log_pos (p:Nat.Primes):0<Real.log (p:ℕ):=
 Real.log_pos (by exact_mod_cast p.property.one_lt)
lemma exists_powers {M N:Radix σ} (h:M.width<N.width) (p:Nat.Primes):
  ∃ e:ℕ → ℕ,Tendsto (fun n => e n*Real.log (p:ℕ)/σ.k n) σ.f
    (𝓝 (N.width-M.width)) ∧ ∀ᶠ n in σ.f,(p:ℕ)^e n*M n≤N n:=by
 let P:=Real.log (p:ℕ)
 have hp:0<P:=log_pos p
 let x (n):=Real.log (N n)-Real.log (M n)
 have tx:Tendsto (fun n => x n/σ.k n) σ.f (𝓝 (N.width-M.width)):=by
  simp only [x,sub_div]
  exact N.tendsto.sub M.tendsto
 let e (n) := ⌊x n/P⌋₊
 have he : ∀ᶠ n in σ.f,e n*P≤x n:=by
  filter_upwards [eventually_lt h] with n hn
  have hx:0≤x n:=sub_nonneg.mpr
   (Real.log_le_log (by exact_mod_cast M.pos n) (by exact_mod_cast hn.le))
  exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hx hp.le))
 refine ⟨e, ?_, ?_⟩
 · have l:=tx.sub (tendsto_const_nhds (x:=P) |>.div_atTop σ.k_real)
   rw [sub_zero] at l
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tx
   · filter_upwards with n
     rw [← sub_div]
     exact div_le_div_of_nonneg_right (by
      have h':=(div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (x n/P)); linarith) (k_pos σ n).le
   · exact he.mono fun n hn => div_le_div_of_nonneg_right hn (k_pos σ n).le
 · have p0:(0:ℝ)<(p:ℕ):=by exact_mod_cast p.property.pos
   filter_upwards [he] with n hn
   have m:(0:ℝ)<M n:=by exact_mod_cast M.pos n
   rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul,Nat.cast_pow,
    ← Real.log_le_log_iff (by positivity) (by exact_mod_cast N.pos n),
    Real.log_mul (by positivity) m.ne',Real.log_pow]
   exact (le_sub_iff_add_le).mp hn
open NumberField
variable (K:Type) [Field K] [NumberField K]
abbrev Idx:=Module.Free.ChooseBasisIndex ℤ (𝓞 K)
abbrev coef:𝓞 K ≃ₗ[ℤ] (Idx K → ℤ):=
 (RingOfIntegers.basis K).equivFun
lemma card_idx:Fintype.card (Idx K)=Module.finrank ℚ K:=
 (Module.finrank_eq_card_basis (RingOfIntegers.basis K)).symm.trans (RingOfIntegers.rank K)
abbrev Letter (m:ℕ):=Idx K → ZMod m
def stamp (m:ℕ):𝓞 K →+ Letter K m where
 toFun x i:=coef K x i
 map_zero':=by ext i; simp
 map_add' x y:=by ext i; simp
def readLetter (m:ℕ) (x:Letter K m):𝓞 K:=
 (coef K).symm fun i => (x i).val
lemma stamp_apply (m:ℕ) (x) (i):stamp K m x i=(coef K x i:ZMod m):=rfl
@[simp] lemma coef_readLetter (m:ℕ) (x):coef K (readLetter K m x)=fun i => ((x i).val:ℤ):=
 (coef K).apply_symm_apply _
@[simp] lemma stamp_readLetter (m:ℕ) [NeZero m] (x):stamp K m (readLetter K m x)=x:=by
 ext i
 simp only [stamp_apply,coef_readLetter,Int.cast_natCast,ZMod.natCast_zmod_val]
lemma stamp_eq_zero (m:ℕ) (x):stamp K m x=0 ↔ ∃ y,x=m•y:=by
 constructor
 · intro h
   have hdiv (i:Idx K):(m:ℤ)∣coef K x i:=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
   choose y hy using hdiv
   refine ⟨(coef K).symm y,(coef K).injective ?_⟩
   rw [map_nsmul,LinearEquiv.apply_symm_apply]
   exact funext fun i => (hy i).trans (nsmul_eq_mul ..).symm
 · rintro ⟨y,rfl⟩
   ext i
   rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
   rfl
variable (I:Type)
abbrev Letters (m:ℕ):=I → Letter K m
def record (m:ℕ):(I → 𝓞 K) →+ Letters K I m where
 toFun x i:=stamp K m (x i)
 map_zero':=funext fun _ => map_zero _
 map_add' _ _:=funext fun _ => map_add ..
def recover (m:ℕ) (x:Letters K I m):I → 𝓞 K:=
 fun i => readLetter K m (x i)
@[simp] lemma record_recover (m:ℕ) [NeZero m] (x):
  record K I m (recover K I m x)=x:=
 funext fun _ => stamp_readLetter ..
lemma record_surj (m:ℕ) [NeZero m]:Function.Surjective (record K I m):=
 fun _ => ⟨_,record_recover ..⟩
lemma record_eq_zero (m:ℕ) (x):record K I m x=0 ↔ ∃ y,x=m•y:=by
 constructor
 · intro h
   choose y hy using fun i => (stamp_eq_zero K m (x i)).mp (congrFun h i)
   exact ⟨y,funext hy⟩
 · rintro ⟨y,rfl⟩
   exact funext fun i => (stamp_eq_zero K _ _).mpr ⟨y i,rfl⟩
section
variable {K I} {L J:Type} [Field L] [NumberField L]
variable {m m':ℕ} [NeZero m]
variable (h:m'∣m) (f:(I → 𝓞 K) →+ (J → 𝓞 L))
def modMap (h:m'∣m) (f:(I → 𝓞 K) →+ (J → 𝓞 L)):
  Letters K I m →+ Letters L J m':=
 (record K I m).liftOfRightInverse _ (record_recover K I m) ⟨(record L J m').comp f,by
  rintro x hx
  obtain ⟨y,rfl⟩:=(record_eq_zero ..).mp hx
  apply (record_eq_zero ..).mpr
  obtain ⟨q,hq⟩:=h
  exact ⟨q•f y,by rw [map_nsmul,hq,mul_smul]⟩⟩
@[simp] lemma modMap_record (x):
  modMap h f (record K I m x)=record L J m' (f x):=by simp [modMap]
end
variable (c:Coords σ) (N:Radix σ)
def packet:P2.Count.Packet σ where
 word n:=Letter K (N n)
 idx:=Idx K
 radix:=N
 radix_pos:=N.pos
 equiv _:=⟨AddEquiv.refl _⟩
 width:=N.width
 width_nonneg:=N.nonneg
 limit:=N.tendsto
def spool:CountCat σ:=
 (packet K N).tape c
lemma spool_weight:
  (spool K c N).weight=ENNReal.ofReal (c.volume*Module.finrank ℚ K * N.width):=by
 rw [← card_idx]
 exact (packet K N).weight_tape c
abbrev digits (p:Nat.Primes) (x:ℝ):CountCat σ:=spool K c (pRadix σ p x)
end BSD.H.Model
namespace BSD.H.Model
open P2 P2.Count
variable {σ:Scale}
open scoped NumberField
variable (K:Type) [Field K] [NumberField K] (c:Coords σ)
lemma coeff_recover (I:Type) (m:ℕ) [NeZero m] (x:Letters K I m) (i j):
  |coef K (recover K I m x i) j| ≤ m:=by
 simp only [recover,coef_readLetter,Int.abs_natCast,Int.ofNat_le]
 exact (ZMod.val_lt _).le
lemma cost_carry {S:ℕ → Type} (M:Radix σ) (x : ∀ n,S n → c n → 𝓞 K) (C:ℤ)
  (hx : ∀ᶠ n in σ.f, ∀ a i j, |coef K (x n a i) j| ≤ C*M n):
  cost σ (fun n a => recover K (c n) (M n) (record K (c n) (M n) (x n a))-x n a)=0:=by
 let T:=Idx K → Set.Icc (-(1+C)) (1+C)
 let y (n) (w:c n → T):=(M n)•(fun i => (coef K).symm fun j => (w i j).val)
 have low:cost σ y≤rate σ (fun n => Nat.card T^c.card n):=by
  refine rate_mono (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← Nat.card_coe_set_eq]
  calc
   _≤Nat.card (c n → T):=Nat.card_le_card_of_surjective _
    Set.rangeFactorization_surjective
   _=_:=by rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=c n)]; rfl
 have hr:rate σ (fun n => Nat.card T^c.card n)=0:=by
  have h:=c.small.mul_const (Real.log (Nat.card T))
  rw [zero_mul] at h
  rw [rate_of_tendsto (h.congr fun n => ?_),ENNReal.ofReal_zero]
  rw [Nat.cast_pow,Real.log_pow,div_mul_eq_mul_div]
 refine le_antisymm ((cost_le_of_subset ?_).trans (low.trans hr.le)) zero_le
 filter_upwards [hx] with n hx
 rintro _ ⟨a,rfl⟩
 let z:=record K (c n) (M n) (x n a)
 obtain ⟨e,he⟩:=(record_eq_zero ..).mp (show record K (c n) (M n)
   (recover K _ _ z-x n a)=0 by rw [map_sub,record_recover]; exact sub_self z)
 have bnd (i j) : |coef K (e i) j| ≤ 1+C:=by
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<M n by exact_mod_cast M.pos n)
  rw [← abs_of_nonneg (Int.natCast_nonneg (M n)), ← abs_mul]
  have B:=(abs_sub (coef K (recover K _ _ z i) j) (coef K (x n a i) j)).trans
   (add_le_add (coeff_recover K _ _ z i j) (hx a i j))
  have hh:=congrArg (fun t => coef K (t i) j) he
  simp only [Pi.sub_apply,map_sub,Pi.smul_apply,map_nsmul] at hh
  rw [nsmul_eq_mul] at hh
  rw [← hh,Int.abs_natCast]
  exact B.trans_eq (by ring)
 exact ⟨fun i j => ⟨_,abs_le.mp (bnd i j)⟩,by
  change (M n)•(fun i => (coef K).symm (coef K (e i)))=_
  simpa only [LinearEquiv.symm_apply_apply] using he.symm⟩
abbrev unpack (M:Radix σ) (n):spool K c M n → c n → 𝓞 K:=
 recover K (c n) (M n)
abbrev pack (M:Radix σ) (n):(c n → 𝓞 K) →+ spool K c M n:=
 record K (c n) (M n)
@[simp] lemma pack_unpack (M:Radix σ) (n) (x):
  pack K c M n (unpack K c M n x)=x:=
 record_recover ..
lemma cost_unpack_add (M:Radix σ):
  cost σ (fun n (x:spool K c M n×spool K c M n) =>
   unpack K c M n (x.1+x.2)-(unpack K c M n x.1+unpack K c M n x.2))=0:=by
 have h:=cost_carry K c M (fun n (x:spool K c M n×spool K c M n) =>
  unpack K c M n x.1+unpack K c M n x.2) 2 (Eventually.of_forall fun n x i j => by
   rw [Pi.add_apply,map_add,Pi.add_apply,two_mul]
   exact (abs_add_le ..).trans (add_le_add (coeff_recover ..) (coeff_recover ..)))
 refine (cost_congr ?_).trans h
 filter_upwards with n
 funext z
 erw [map_add,record_recover,record_recover]
 rfl
lemma coeff_bound {L ι:Type} [Field L] [NumberField L] [Finite ι]
  (f:𝓞 K →+ (ι → 𝓞 L)):
  ∃ C:ℤ, ∀ (x:𝓞 K) (b:ℕ),(∀ i, |coef K x i| ≤ b) →
   ∀ j k, |coef L (f x j) k| ≤ C*b:=by
 let basis:=NumberField.RingOfIntegers.basis K
 let key (jk:ι×Idx L) := ∑ i, |coef L (f (basis i) jk.1) jk.2|
 obtain ⟨C,hC⟩:=Set.finite_range key |>.bddAbove
 refine ⟨C,fun x b h j k => ?_⟩
 apply le_trans _ (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self (j,k))) (Int.natCast_nonneg b))
 dsimp only [key]
 rw [Finset.sum_mul, ← basis.sum_repr x,map_sum,Finset.sum_apply,map_sum,Finset.sum_apply]
 apply (Finset.abs_sum_le_sum_abs ..).trans
 apply Finset.sum_le_sum
 intro i _
 rw [map_zsmul,Pi.smul_apply,map_zsmul,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,
  abs_mul,mul_comm]
 exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
open CountCat
def readRaw (M:Radix σ) (X:CountCat σ) (f : ∀ n,(c n → 𝓞 K) →+ X n):
  spool K c M ⟶ X:=
 byRep _ _ (fun n x => f n (unpack K c M n x))
lemma readRaw_rep (M:Radix σ) (X:CountCat σ) (f : ∀ n,(c n → 𝓞 K) →+ X n):
  Rep (readRaw K c M X f) (fun n x => f n (unpack K c M n x)):=by
 apply rep_byRep
 have h:=(cost_map_le σ (fun n (x:spool K c M n×spool K c M n) =>
  unpack K c M n (x.1+x.2)-(unpack K c M n x.1+unpack K c M n x.2))
  (fun n => f n)).trans (cost_unpack_add K c M).le
 exact le_antisymm (by simpa only [map_sub,map_add] using h) zero_le
def digit (M:Radix σ) (p:Nat.Primes) (x:ℝ):
  spool K c M ⟶ digits K c p x:=
 readRaw K c M _ (pack K c _)
lemma digit_rep (M:Radix σ) (p:Nat.Primes) (x:ℝ):
  Rep (digit K c M p x)
   (fun n z => pack K c (pRadix σ p x) n (unpack K c M n z)):=
 readRaw_rep ..
section
variable {K c} {L:Type} [Field L] [NumberField L] {d:Coords σ}
abbrev dMap (K:Type) [Field K] [NumberField K] (c:Coords σ)
  (L:Type) [Field L] [NumberField L] (d:Coords σ)
  (p:Nat.Primes) {x y:ℝ} (hxy:x≤y)
  (f : ∀ n,(c n → 𝓞 K) →+ (d n → 𝓞 L)) (n:ℕ):
  digits K c p y n →+ digits L d p x n:=
 modMap (pRadix_dvd (σ:=σ) p hxy n) (f n)
lemma digit_natural {M N:Radix σ} {u:spool K c M ⟶ spool L d N} {r}
  (hr:Rep u r)
  (f : ∀ n,(c n → 𝓞 K) →+ (d n → 𝓞 L))
  (hf:cost σ (fun n z => unpack L d N n (r n z)-f n (unpack K c M n z))=0)
  (p:Nat.Primes) {x y:ℝ} (hxy:x≤y):
  u ≫ digit L d N p x =
   digit K c M p y ≫ ofAdd _ _ (dMap K c L d p hxy f):=by
 apply ((hr.comp (digit_rep ..)).eq_iff ((digit_rep ..).comp (rep_ofAdd _))).mpr
 have h:=le_antisymm ((cost_map_le σ _ (fun n => pack L d (pRadix σ p x) n)).trans hf.le) zero_le
 refine (cost_congr ?_).trans h
 filter_upwards with n
 funext z
 simp only [Pi.sub_apply,Function.comp_apply,pack,dMap]
 erw [modMap_record,map_sub] <;> rfl
end
lemma digit_down (M:Radix σ) (p:Nat.Primes) {x y:ℝ} (h:x≤y):
  digit K c M p x =
   digit K c M p y ≫ ofAdd _ _ (dMap K c K c p h (fun _ => .id _)):=
 (Category.id_comp _).symm.trans (digit_natural Rep.id _ (by
  simp only [AddMonoidHom.id_apply,sub_self]; exact cost_zero σ) p h)
lemma digit_self (p:Nat.Primes) (x:ℝ):
  digit K c (pRadix σ p x) p x=𝟙 _:=
 (digit_rep ..).eq_of_eventually Rep.id
  (Eventually.of_forall fun _ _ => pack_unpack ..)
def launch (M N:Radix σ) (q:ℕ → ℕ):spool K c M ⟶ spool K c N:=
 readRaw K c M _ (fun n => (pack K c N n).comp (q n•(.id _)))
lemma launch_digit {M N:Radix σ} {q:ℕ → ℕ} (h : ∀ᶠ n in σ.f,q n*M n≤N n)
  (p:Nat.Primes) (x:ℝ):
  launch K c M N q ≫ digit K c N p x =
   digit K c M p x ≫ ofAdd (digits K c p x) (digits K c p x)
    (dMap K c K c p le_rfl (fun n => q n•(.id _))):=by
 apply digit_natural (readRaw_rep ..)
 refine cost_carry K c N (fun n a => q n•unpack K c M n a) 1 ?_
 filter_upwards [h] with n hn a i j
 rw [Pi.smul_apply,map_nsmul,Pi.smul_apply,nsmul_eq_mul,abs_mul,Int.abs_natCast,one_mul]
 exact (mul_le_mul_of_nonneg_left (coeff_recover K _ _ a i j) (Int.natCast_nonneg _)).trans
  (by exact_mod_cast hn)
lemma digit_split (N:Radix σ) (p:Nat.Primes) (x:ℝ)
  (h:x⁺ * Real.log (p:ℕ)<N.width):
  ∃ g,g ≫ digit K c N p x=𝟙 _:=by
 refine ⟨launch K c (pRadix σ p x) N (fun _ => 1), ?_⟩
 rw [launch_digit,digit_self]
 · erw [Category.id_comp]
   apply (rep_ofAdd _).eq_of_eventually Rep.id
   filter_upwards with n z
   simp only [one_smul,dMap]
   exact record_recover ..
 · exact (Radix.eventually_lt (M:=pRadix σ p x) (N:=N) h).mono fun n hn => by
    simpa using hn.le
end BSD.H.Model
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Model
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
def Expands (B E:ℝ) (f:ℝ → ℝ):Prop:=
 Tendsto (fun H => 4*H*(f H-B*H)) atTop (𝓝 E)
namespace Expands
variable {B C E F:ℝ} {f g:ℝ → ℝ}
lemma congr (h:Expands B E f) (he : ∀ H:ℝ,0<H → f H=g H):Expands B E g:=
 Tendsto.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH; rw [he H hH]) h
end Expands
local instance:NullSingletonClass (Lam:Measure ℝ):=by rw [Lam_real]; infer_instance
local instance:SFinite (Lam:Measure ℝ):=by rw [Lam_real]; infer_instance
private lemma mp_neg:MeasurePreserving Neg.neg (Lam:Measure ℝ) Lam:=by
 have h : ‖(-1:ℝ)‖ = 1:=by simp
 have he:(Neg.neg:ℝ → ℝ) = ⇑(adj (rayIso h)):=by ext; simp
 rw [he]
 exact mp_Lam _
structure Collar (p:Nat.Primes) where
 a:ℝ
 pos:0<a
namespace Collar
variable {p:Nat.Primes} (C:Collar p)
abbrev b:=(p:ℝ)*C.a
lemma lt:C.a<C.b:=lt_mul_of_one_lt_left C.pos (p_one p)
def sun:Measure ℝ:=Lam.restrict (Ioc C.a C.b)
instance:IsFiniteMeasure C.sun:=
 ⟨by rw [sun,Measure.restrict_apply_univ]; exact Lam_finite_Ioc C.pos _⟩
lemma ae_sun : ∀ᵐ r ∂C.sun,0<r:=
 (ae_restrict_mem measurableSet_Ioc).mono fun _ h => C.pos.trans h.1
lemma sun_integral : ∫ r,r ∂C.sun=Real.log p:=by
 rw [sun,integral_Lam C.pos C.lt.le,b,Real.log_mul (p_pos p).ne' C.pos.ne']; ring
def unit (p:Nat.Primes):Collar p:=⟨1,zero_lt_one⟩
@[simp] lemma sun_unit:(unit p).sun=ringMeasure p:=by
 simp [sun,b,unit,ringMeasure,belt]
def strip:Set ℝ:={r | |r| ∈ Ioo C.a C.b}
lemma measurable_strip:MeasurableSet C.strip:=measurableSet_Ioo.preimage measurable_id.abs
def radial:=Lam.restrict C.strip
lemma ae : ∀ᵐ r ∂C.radial,r∈C.strip:=ae_restrict_mem C.measurable_strip
lemma ae_ne : ∀ᵐ r ∂C.radial,r≠0:=
 C.ae.mono fun _ h => abs_pos.mp (C.pos.trans h.1)
lemma radial_add:C.radial=C.sun+C.sun.map Neg.neg:=by
 have ho:C.sun=Lam.restrict (Ioo C.a C.b):=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
 let s:=Ioo C.a C.b
 let t:=Neg.neg ⁻¹' s
 have hd:Disjoint s t:=disjoint_left.mpr fun _ h k =>
  (C.pos.trans h.1).asymm (neg_pos.mp (C.pos.trans k.1))
 have ht:MeasurableSet t:=measurableSet_Ioo.preimage measurable_neg
 have h:C.strip=s∪t:=by
  ext r
  change |r| ∈ s ↔ r∈s ∨ -r∈s
  constructor
  · rcases abs_choice r with e|e <;> rw [e] <;> tauto
  · rintro (hr|hr)
    · simpa [abs_of_pos (C.pos.trans hr.1)]
    · rwa [abs_of_neg (neg_pos.mp (C.pos.trans hr.1))]
 have e:=(mp_neg.restrict_preimage ht).map_eq
 have eq:Neg.neg ⁻¹' t=s:=by ext; simp [t]
 rw [eq] at e
 rw [ho,radial,h,Measure.restrict_union hd ht, ← e]
instance:IsFiniteMeasure C.radial:=by rw [C.radial_add]; infer_instance
lemma abs_integrable:Integrable (fun r => |r|) C.radial:=
 (integrable_const C.b).mono' measurable_id.abs.aestronglyMeasurable
  (C.ae.mono fun _ hr => by simpa using hr.2.le)
lemma radial_integral {f:ℝ → ℝ} (hi:Integrable f C.radial):
  ∫ r,f r ∂C.radial=(∫ r,f r ∂C.sun) + ∫ r,f (-r) ∂C.sun:=by
 rw [C.radial_add,integrable_add_measure] at hi
 rw [C.radial_add,integral_add_measure hi.1 hi.2,integral_map
  measurable_neg.aemeasurable hi.2.aestronglyMeasurable]
lemma abs_integral : ∫ r, |r| ∂C.radial=2*Real.log p:=by
 rw [C.radial_integral C.abs_integrable]
 simp_rw [abs_neg]
 rw [integral_congr_ae (C.ae_sun.mono fun _ h => abs_of_pos h),C.sun_integral,two_mul]
def shell (e:Axis):=Lam.restrict ((horizontal e) ⁻¹' C.strip)
open SlopeLaw (law root)
variable {e f:Axis}
lemma mp (hef:⟪(e:Base),(f:Base)⟫=0):
  MeasurePreserving (fun q => (horizontal e q,horizontal f q / |horizontal e q|))
   (C.shell e) (C.radial.prod law):=by
 have h:=(SlopeLaw.horizontal_mp hef).restrict_preimage
  (C.measurable_strip.prod MeasurableSet.univ)
 rw [← Measure.prod_restrict,Measure.restrict_univ] at h
 simpa [shell,radial,preimage] using h
lemma lift (hef:⟪(e:Base),(f:Base)⟫=0) (V:ℝ → ℝ → ℝ)
  (hV:Integrable (fun ry => V ry.1 (|ry.1| * ry.2)) (C.radial.prod law)):
  Integrable (fun q => V (horizontal e q) (horizontal f q)) (C.shell e) ∧
   ∫ q,V (horizontal e q) (horizontal f q) ∂C.shell e =
    ∫ ry,V ry.1 (|ry.1| * ry.2) ∂C.radial.prod law:=by
 let F (ry:ℝ×ℝ):=V ry.1 (|ry.1| * ry.2)
 let π (q):=(horizontal e q,horizontal f q / |horizontal e q|)
 have hm:MeasurePreserving π _ _:=C.mp hef
 have eq:F∘π =ᵐ[C.shell e] fun q => V (horizontal e q) (horizontal f q):=by
  have hr : ∀ᵐ q ∂C.shell e,horizontal e q∈C.strip:=
   ae_restrict_mem (C.measurable_strip.preimage (by fun_prop))
  refine hr.mono fun q hq => ?_
  simp [F,π,mul_div_cancel₀ _ (C.pos.trans hq.1).ne']
 refine ⟨((hm.integrable_comp hV.aestronglyMeasurable).mpr hV).congr eq, ?_⟩
 rw [← integral_congr_ae eq, ← hm.map_eq]
 exact (integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hV.1)).symm
def square (ψ:ℝ → ℝ):ℝ := ∫ r,ψ r^2 / |r| ∂C.radial
structure Pulse (ψ:ℝ → ℝ):Prop where
 measurable:Measurable ψ
 le (r:ℝ) : |ψ r| ≤ |r|
variable {ψ:ℝ → ℝ}
lemma Pulse.integrable (h:Pulse ψ):Integrable ψ C.radial:=
 C.abs_integrable.mono' h.measurable.aestronglyMeasurable (Eventually.of_forall h.le)
lemma Pulse.sq_le (h:Pulse ψ) (r:ℝ):ψ r^2 / |r| ≤ |r| :=
 if hr:r=0 then by simp [hr]
 else (div_le_iff₀ (abs_pos.mpr hr)).mpr (by nlinarith [h.le r,sq_abs (ψ r),abs_nonneg (ψ r)])
lemma Pulse.sq_integrable (h:Pulse ψ):
  Integrable (fun r => ψ r^2 / |r|) C.radial:=
 C.abs_integrable.mono' ((h.measurable.pow_const _).div
  measurable_id.abs).aestronglyMeasurable (Eventually.of_forall fun r => by
   rw [Real.norm_of_nonneg (by positivity)]; exact h.sq_le r)
def peak (γ m x y:ℝ) (ψ:ℝ → ℝ) (H r z:ℝ):=
 γ*(H*z)⁺ + m*max (x*ψ r) (y*ψ r+H*z)
variable (γ m x y:ℝ)
lemma peak_integrable (h:Pulse ψ) (H:ℝ):
  Integrable (fun ry => peak γ m x y ψ H ry.1 (|ry.1| * ry.2)) (C.radial.prod law):=by
 have hz:=(C.abs_integrable.mul_prod SlopeLaw.integrable).const_mul H
 exact (hz.pos_part.const_mul γ).add (((((h.integrable C).comp_fst law).const_mul x).sup
  ((((h.integrable C).comp_fst law).const_mul y).add hz)).const_mul m)
private lemma peak_inner {H r:ℝ} (hH:0<H) (hr:r≠0):
  ∫ u,peak γ m x y ψ H r (|r| * u) ∂law =
   γ*(H*|r| /2)+m*((x*ψ r+y*ψ r)/2 +
    H*|r| * root ((x*ψ r-y*ψ r)/(H*|r|))/2):=by
 have hp:0<H * |r| := by positivity
 have hp' : ∫ u,(H*|r| *u)⁺ ∂law=H*|r| /2:=by
  simpa [posPart,max_comm] using SlopeLaw.hinge hp 0 0
 have hi:=SlopeLaw.integrable.const_mul (H*|r|)
 simp only [peak, ← mul_assoc H]
 rw [integral_add,integral_const_mul,integral_const_mul,SlopeLaw.hinge hp,hp']
 · exact hi.pos_part.const_mul _
 · exact ((integrable_const _).sup ((integrable_const _).add hi)).const_mul _
private def excess (H r:ℝ) (ψ:ℝ → ℝ):=
 (ψ r^2 / |r|)*(2/(root ((x*ψ r-y*ψ r)/(H*|r|))+1))
private lemma excess_eq {H r:ℝ} (hH:0<H) (hr:r≠0):
  4*H*((∫ u,peak γ m x y ψ H r (|r| * u) ∂law)-m*(x+y)/2*ψ r -
   ((γ+m)*H/2) * |r|)=m*(x-y)^2*excess x y H r ψ:=by
 rw [peak_inner _ _ _ _ hH hr,excess]
 generalize hu:(x*ψ r-y*ψ r)/(H*|r|)=u
 have:=SlopeLaw.root_pos u
 have ht:=SlopeLaw.root_sq u
 field_simp at hu ⊢
 rw [← mul_pow,hu]
 linear_combination 4*H^2 * |r|^2*m*ht
private lemma excess_limit (h:Pulse ψ):
  Tendsto (fun H => ∫ r,excess x y H r ψ ∂C.radial) atTop (𝓝 (C.square ψ)):=by
 unfold square
 refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (h.sq_integrable C) ?_
 · have:=h.measurable
   exact Eventually.of_forall fun _ => by
    unfold excess SlopeLaw.root
    apply Measurable.aestronglyMeasurable; fun_prop
 · refine Eventually.of_forall fun H => Eventually.of_forall fun r => ?_
   unfold excess
   have:=SlopeLaw.root_ge ((x*ψ r-y*ψ r)/(H*|r|))
   rw [Real.norm_of_nonneg]
   · exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
   · exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (by linarith))
 · filter_upwards [C.ae_ne] with r hr
   have hr:=tendsto_id.atTop_mul_const (abs_pos.mpr hr)
   have hz:=SlopeLaw.root_cont.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=x*ψ r-y*ψ r)).div_atTop hr)
   simpa [excess,Function.comp_def,one_add_one_eq_two] using
    ((tendsto_const_nhds (x:=(2:ℝ))).div (hz.add_const 1) (by norm_num)).const_mul (ψ r^2 / |r|)
lemma ray_expands (hef:⟪(e:Base),(f:Base)⟫=0) (h:Pulse ψ):
  Expands ((γ+m)*Real.log p) (m*(x-y)^2*C.square ψ)
   (fun H => (∫ q,peak γ m x y ψ H (horizontal e q) (horizontal f q) ∂C.shell e) -
    m*(x+y)/2*(∫ r,ψ r ∂C.radial)):=by
 refine ((C.excess_limit x y h).const_mul _).congr' ?_
 filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
 have hi:=C.peak_integrable γ m x y h H
 rw [(C.lift hef _ hi).2,integral_prod _ hi]
 have hk:(γ+m)*Real.log p*H=((γ+m)*H/2)*(∫ r, |r| ∂C.radial):=by
  rw [abs_integral]; ring
 rw [hk, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
  ← integral_sub hi.integral_prod_left ((h.integrable C).const_mul _),
  ← integral_sub _ (C.abs_integrable.const_mul _), ← integral_const_mul]
 · exact integral_congr_ae (C.ae_ne.mono fun r hr => (excess_eq γ m x y hH hr).symm)
 · exact hi.integral_prod_left.sub ((h.integrable C).const_mul _)
lemma pulse_pos:Pulse (fun r => r⁺) where
 measurable:=measurable_id.max measurable_const
 le r:=by rw [abs_of_nonneg (posPart_nonneg _)]; exact max_le (le_abs_self _) (abs_nonneg _)
lemma pos_integral : ∫ r,r⁺ ∂C.radial=Real.log p:=by
 rw [C.radial_integral (pulse_pos.integrable C),
  integral_congr_ae (C.ae_sun.mono fun _ h => posPart_eq_self.mpr h.le),
  integral_congr_ae (C.ae_sun.mono fun _ h => posPart_eq_zero.mpr (neg_nonpos.mpr h.le)),
  C.sun_integral,integral_zero,add_zero]
lemma pos_square:C.square (fun r => r⁺)=Real.log p:=by
 have he (r:ℝ):r⁺ ^ 2 / |r| = r⁺ := by
  rcases lt_or_ge 0 r with h|h
  · rw [posPart_eq_self.mpr h.le,abs_of_pos h]; field_simp
  · rw [posPart_eq_zero.mpr h]; simp
 rw [square]
 simp_rw [he,C.pos_integral]
lemma anchor_expands (B:ℝ) (hef:⟪(e:Base),(f:Base)⟫=0):
  Expands B (B*(x-y)^2)
   (fun H =>
    (∫ q,B/Real.log p *
     max (x*(horizontal e q)⁺) (y*(horizontal e q)⁺ + H*horizontal f q)
      ∂C.shell e) -
    B*(x+y)/2):=by
 have hp:Real.log p≠0:=(Real.log_pos (p_one p)).ne'
 have h:=C.ray_expands 0 (B/Real.log p) x y hef pulse_pos
 simp only [pos_square,pos_integral,zero_add,div_mul_cancel₀ _ hp,
  peak,zero_mul] at h
 rwa [show B/Real.log p*(x-y)^2*Real.log p=B*(x-y)^2 by field_simp,
  show B/Real.log p*(x+y)/2*Real.log p=B*(x+y)/2 by field_simp] at h
lemma radial_band {f:ℝ → ℝ} {S:Set ℝ} (h:S⊆C.strip) (hz : ∀ r∉S,f r=0):
  ∫ r,f r ∂C.radial = ∫ r in S,f r ∂Lam:=by
 rw [radial,setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => hz r (mt (@h r) hr)),
  setIntegral_eq_integral_of_forall_compl_eq_zero hz]
lemma square_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
  {ψ:ι → ℝ → ℝ} (h : ∀ i,Pulse (ψ i))
  (I:Band) (hI:I.range⊆C.strip)
  (hz : ∀ i, ∀ r∉I.range,ψ i r=0)
  (ht : ∀ r∈I.range,Tendsto (fun i => ψ i r) l (𝓝 r)):
  Tendsto (fun i => C.square (ψ i)) l (𝓝 I.len):=by
 have eq i:C.square (ψ i) = ∫ r in I.range,(ψ i r)^2 / |r| ∂Lam:=
  C.radial_band hI fun r hr => by simp [hz i r hr]
 have hm : ∀ᵐ r ∂Lam.restrict I.range,r∈I.range:=ae_restrict_mem measurableSet_Ioo
 have e:Lam.restrict I.range=Lam.restrict (Ioc I.a I.b):=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc
 have ev : ∫ r in I.range,r ∂Lam=I.len:=by
  rw [e,integral_Lam I.pos I.lt.le,Band.len,Real.log_div I.pos_b.ne' I.pos.ne']
 simp_rw [eq]
 rw [← ev]
 refine tendsto_integral_filter_of_dominated_convergence (fun r => |r|) ?_ ?_ ?_ ?_
 · exact Eventually.of_forall fun i =>
    (((h i).measurable.pow_const _).div measurable_id.abs).aestronglyMeasurable
 · refine Eventually.of_forall fun i => Eventually.of_forall fun r => ?_
   rw [Real.norm_of_nonneg (by positivity)]
   exact (h i).sq_le _
 · rw [e]
   exact (integrable_Lam I.pos _).abs
 · filter_upwards [hm] with r hr
   have hp:=I.pos.trans hr.1
   simpa [abs_of_pos hp,sq,hp.ne'] using ((ht r hr).pow 2).div_const |r|
end Collar
open SlopeLaw (density law)
private lemma integral_symm {g:ℝ → ℝ} (hg:Integrable g law):
  ∫ y,g y ∂law = ∫ y in Ioi 0,g y+g (-y) ∂law:=by
 have hn:Integrable (fun y => g (-y)) law:=
  (law.measurePreserving_neg.integrable_comp hg.1).mpr hg
 rw [integral_add hg.integrableOn hn.integrableOn, ← integral_add_compl
  (measurableSet_Ioi (a:=(0:ℝ))) hg,compl_Ioi]
 congr 1
 rw [SlopeLaw.setIntegral measurableSet_Iic,SlopeLaw.setIntegral measurableSet_Ioi]
 simpa using integral_comp_neg_Iic 0 (fun y => density y*g (-y))
private lemma gap_limit {g:ℝ → ℝ} (hg:IntegrableOn g (Ioi 0)) {k:ℝ} (hk:0<k):
  Tendsto (fun H => H*(∫ y in Ioi 0,g (H*y/k) ∂law))
   atTop (𝓝 (k*((1/2)*(∫ t in Ioi 0,g t)))):=by
 have h:Tendsto (fun H => ∫ t in Ioi 0,density (k*t/H)*g t)
   atTop (𝓝 ((1/2)*(∫ t in Ioi 0,g t))):=by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun H =>
     (SlopeLaw.density_cont.comp ((continuous_const.mul continuous_id').div_const H)).aestronglyMeasurable.mul hg.1
  · refine Eventually.of_forall fun _ => Eventually.of_forall fun t => ?_
    rw [norm_mul,Real.norm_of_nonneg (SlopeLaw.density_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) ((SlopeLaw.density_le _).trans (by norm_num))
  · refine Eventually.of_forall fun t => ?_
    rw [← SlopeLaw.density_zero]
    exact (SlopeLaw.density_cont.continuousAt.tendsto.comp
     (tendsto_const_nhds.div_atTop tendsto_id)).mul_const _
 refine (h.const_mul k).congr' ?_
 filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
 rw [SlopeLaw.setIntegral measurableSet_Ioi]
 have eq:=integral_comp_mul_left_Ioi (fun t => density (k*t/H)*g t) 0 (div_pos hH hk)
 simp only [show ∀ y,k*(H*y/k)/H=y from fun y => by field_simp,mul_zero,zero_div,smul_eq_mul,
  show ∀ y,H/k*y=H*y/k from fun y => by ring] at eq
 rw [eq]
 field_simp
lemma gap_expands {B c k:ℝ} {p:ℝ → ℝ → ℝ} {f g:ℝ → ℝ}
  (hk:0<k) (hf:IntegrableOn f (Ici 0)) (hg:IntegrableOn g (Ici 0))
  (hp : ∀ H,0<H → Integrable (p H) law)
  (h : ∀ H,0<H → ∀ y,0<y →
   p H y+p H (-y)=2*B*H*y+c+f (H*y/k)+g (H*y/k)):
  Expands B (k*area f g) (fun H => (∫ y,p H y ∂law)-c/2):=by
 have hl:=gap_limit (g:=fun t => f t+g t)
  ((hf.add hg).mono_set Ioi_subset_Ici_self) hk
 rw [← integral_Ici_eq_integral_Ioi,integral_add hf hg] at hl
 have he:k*area f g=4*(k*((1/2)*((∫ t in Ici 0,f t)+(∫ t in Ici 0,g t)))):=by
  unfold area; ring
 rw [he]
 refine (hl.const_mul 4).congr' ?_
 filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
 have hi:=hp H hH
 rw [integral_symm hi]
 have hn:Integrable (fun y => p H (-y)) law:=
  (law.measurePreserving_neg.integrable_comp hi.1).mpr hi
 have he' (y) (hy:y∈Ioi 0):f (H*y/k)+g (H*y/k) =
   p H y+p H (-y)-2*B*H*y-c:=by rw [h H hH y hy]; ring
 have ha:Integrable (fun y => p H y+p H (-y)) law:=hi.add hn
 have hb:=SlopeLaw.integrable.const_mul (2*B*H)
 rw [setIntegral_congr_fun measurableSet_Ioi he',integral_sub,integral_sub ha.integrableOn hb.integrableOn,
  integral_const_mul,SlopeLaw.integral_Ioi,setIntegral_const,SlopeLaw.mass_pos,SlopeLaw.root_zero,
  inv_one,smul_eq_mul]
 · ring
 · exact (ha.sub hb).integrableOn
 · exact integrable_const _
end CurveBSD.BSD.H.Model
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil}
open Finset Real
namespace Mirror
structure Pick (P:Pencil) where
 E:Ban
 u:Qbar
 y:P.Point
variable {F:Level} {S:Finset P.Point}
variable (m:P.Mirror F S)
def far:Filter (Pick P) where
 sets:={s | ∀ᶠ E:Ban in atTop, ∃ C:ℝ, ∀ u y,
  (∀ v:AbsPlace,v.base∈E → C≤v.abs u) → P.uVal y (m.form u)=0 →
   (⟨E,u,y⟩:Pick P)∈s}
 univ_sets:=Eventually.of_forall fun _ ↦ ⟨0,by simp⟩
 sets_of_superset:=fun h hst ↦ h.mono fun _ he ↦
  let ⟨C,hC⟩:=he
  ⟨C,fun u y hu hy ↦ hst (hC u y hu hy)⟩
 inter_sets:=fun h g ↦ (h.and g).mono fun _ he ↦
  let ⟨⟨C,hC⟩,⟨D,hD⟩⟩:=he
  ⟨max C D,fun u y hu hy ↦
   ⟨hC u y (fun v hv ↦ le_trans (le_max_left ..) (hu v hv)) hy,
    hD u y (fun v hv ↦ le_trans (le_max_right ..) (hu v hv)) hy⟩⟩
lemma far_iff (f:Pick P → Prop):(∀ᶠ a in m.far,f a) ↔ ∀ᶠ E:Ban in atTop, ∃ C:ℝ, ∀ u y,
  (∀ v:AbsPlace,v.base∈E → C≤v.abs u) → P.uVal y (m.form u)=0 →
   f ⟨E,u,y⟩:=Iff.rfl
lemma far_E {p:Ban → Prop} (h : ∀ᶠ E in atTop,p E) : ∀ᶠ a in m.far,p a.E:=
 (m.far_iff _).mpr (h.mono fun _ he ↦ ⟨0,fun _ _ _ _ ↦ he⟩)
lemma far_val : ∀ᶠ a in m.far,P.uVal a.y (m.form a.u)=0:=
 (m.far_iff _).mpr (.of_forall fun _ ↦ ⟨0,fun _ _ _ h ↦ h⟩)
lemma far_tiny (ε:Ban → ℝ) (he : ∀ E,0<ε E):
  ∀ᶠ a in m.far, ∀ v:AbsPlace,v.base∈a.E → v.abs (P.nVal v P.very a.y m.t)≤ε a.E:=by
 obtain ⟨C,hC,h⟩:=P.nVal_bdd m.clear.left
 rw [m.far_iff]
 refine .of_forall fun E ↦ ⟨C/ε E,fun u y hu hy v hv ↦ ?_⟩
 rw [← P.nVal_eq_zero v P.very,form,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hy
 have hp:=hu v hv
 apply le_of_mul_le_mul_left _ ((div_pos (zero_lt_one.trans_le hC) (he E)).trans_le hp)
 rw [← map_mul,← hy]
 exact (h _ _).trans ((div_le_iff₀ (he _)).mp hp)
lemma far_height (g:Ban → ℝ) : ∀ᶠ a in m.far,g a.E≤P.ht a.y:=by
 let T (E:Ban):=(P.very:ℝ)*(P.deg*g E)
 let e (E:Ban):=min 1 (exp (-T E))
 filter_upwards [m.far_tiny e (fun _ ↦ by unfold e; positivity),
  m.far_E (exclude (outside.nonarch.and (outside.whole m.t))),m.far_val]
  with a tiny regular v0
 have ne:=((m.val_iff ..).mp v0).1
 have pole:P.nLog a.y P.very m.t≤(-T a.E)•Pole.H:=by
  rintro (v|z)
  · rw [P.nLog_inl _ _ _ ne,Pole.smul_apply,Pole.H_inl,
     log_le_iff_le_exp (v.abs.pos (mt (P.nVal_eq_zero ..).mp ne))]
    by_cases hv:v.base∈a.E
    · refine (tiny v hv).trans ?_
      split
      · rw [mul_one]; exact min_le_right ..
      · rw [mul_zero,exp_zero]; exact min_le_left ..
    · obtain ⟨hn,hw⟩:=regular v hv
      rw [ite_eq_right hn,mul_zero,exp_zero]
      exact P.nVal_le_one v _ hn m.clear.right hw
  · rw [P.nLog_pin _ _ _ z]
    simp [Pole.H]
 have i:=Pole.width_le_width pole
 rw [nLog_width,Pole.width_smul,Pole.width_H,mul_one,neg_le_neg_iff] at i
 exact le_of_mul_le_mul_left (le_of_mul_le_mul_left i (Nat.cast_pos.mpr P.very_pos))
  (Nat.cast_pos.mpr P.deg_pos)
lemma far_point {p:P.Point → Prop} (h : ∀ᶠ x in cofinite,p x):
  ∀ᶠ a in m.far,p a.y:=by
 obtain ⟨C,hC⟩:=((eventually_cofinite.mp h).image P.ht).bddAbove
 filter_upwards [m.far_height (fun _ ↦ C+1)] with a ha
 by_contra hn
 exact (not_le.mpr ((lt_add_one C).trans_le ha))
  (hC ⟨a.y,hn,rfl⟩)
abbrev mark (c:Qbar):=P.uY-c•P.linearForm m.b
lemma mark_at (c):P.At 1 (m.mark c):=P.pure_uY.sub ((P.pure_linearForm _).smul _)
lemma mark_ne (c):m.mark c≠0:=by
 obtain ⟨x,hx⟩:=P.affineFiber_nonempty m.b
 have val:P.uVal x (m.mark c)=1:=by simp [mark,linearForm,hx.1,hx.2]
 intro hn
 exact zero_ne_one (by rw [hn,map_zero] at val; exact val)
lemma mark_zero {x} (hx:x∈S) : ∃ c,P.uVal x (m.mark c)=0:=by
 have ne:P.uVal x (P.linearForm m.b)≠0:=by
  intro h
  exact m.den x hx (by rw [denominator,map_pow,h,zero_pow P.very_pos.ne'])
 exact ⟨P.uVal x P.uY/P.uVal x (P.linearForm m.b),by
  rw [mark,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ne,sub_self]⟩
lemma far_mark (c:Qbar) : ∃ δ:ℝ,0<δ ∧ ∀ᶠ a in m.far, ∀ v:AbsPlace,
  v.base∈a.E → δ≤v.abs (P.nVal v 1 a.y (m.mark c)):=by
 obtain ⟨C,hC⟩:=(((AbsPlace.finite_range_abs m.b).union
  (AbsPlace.finite_range_abs (1+m.b*c))).union (AbsPlace.finite_range_abs c)).bddAbove
 let M:=max C 1
 have hp:0<M:=zero_lt_one.trans_le (le_max_right ..)
 let δ:=(1/2:ℝ)/M
 have hd:0<δ:=by unfold δ; positivity
 refine ⟨δ,hd,?_⟩
 filter_upwards [m.far_tiny (fun _ ↦ δ^P.very) (by intro; positivity)]
  with a ha v hv
 have hl:=ha v hv
 rw [t,denominator] at hl
 have leq:=P.nVal_pow v a.y 1 P.very (P.linearForm m.b)
 rw [mul_one] at leq
 rw [leq,map_pow] at hl
 let A:=P.nVal v 1 a.y (m.mark c)
 let B:=P.nVal v 1 a.y (P.linearForm m.b)
 have hb:v.abs B≤δ:=by
  by_contra! he
  exact (not_lt.mpr hl) (pow_lt_pow_left₀ he hd.le P.very_pos.ne')
 by_contra! hm
 have key (r s) (hr:v.abs r≤M) (hs:v.abs s≤M):v.abs (r*A+s*B)<1:=by
  have e:M*δ=1/2:=mul_div_cancel₀ _ hp.ne'
  refine (v.abs.add_le ..).trans_lt ?_
  rw [map_mul,map_mul]
  have hr':v.abs r*v.abs A<1/2:=
   (mul_le_mul_of_nonneg_right hr (v.abs.nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hm hp).trans_le e.le)
  have hs':=(mul_le_mul hs hb (v.abs.nonneg _) hp.le).trans e.le
  linarith
 rcases P.chart v a.y with hy | ⟨hx,-⟩
 · have eq:1*A+c*B=1:=by
    rw [one_mul,show A=P.nY v a.y-c*B by simp [A,B,nY],sub_add_cancel,hy]
   have hv:=key 1 c (by rw [map_one]; exact le_max_right ..)
    ((hC (.inr ⟨v,rfl⟩)).trans (le_max_left ..))
   simp only [eq,map_one,lt_self_iff_false] at hv
 · have eq:m.b*A+(1+m.b*c)*B=1:=by
    simp only [A,B,linearForm,map_sub,map_smul,smul_eq_mul,
     show P.nVal v 1 a.y P.uX=_ from hx]
    ring
   have hv:=key m.b (1+m.b*c)
    ((hC (.inl (.inl ⟨v,rfl⟩))).trans (le_max_left ..))
    ((hC (.inl (.inr ⟨v,rfl⟩))).trans (le_max_left ..))
   simp only [eq,map_one,lt_self_iff_false] at hv
private lemma log_ratio {s t:P.USec} {i j n:ℕ} {x:P.Point}
  (hs:P.At i s) (ns:s≠0) (ht:P.At j t) (nt:t≠0)
  (h : t.zeros ≤ s.zeros + Finsupp.single x n) (good : ∀ᶠ v in outside, P.Sound v)
  (δ:ℝ) (hd:0<δ)
  (low : ∀ᶠ a in m.far, ∀ v:AbsPlace,
   v.base∈a.E → δ≤v.abs (P.nVal v j a.y t)):
  ∃ C:ℝ, ∀ᶠ a in m.far,
   (j*P.deg-(i:ℝ)*P.deg)*P.ht a.y ≤
    n*(P.crop a.E a.y x).width+C*(wall a.E).width:=by
 obtain ⟨M,_,hM⟩:=P.nVal_bdd hs
 use log M-log δ
 filter_upwards [m.far_E (exclude (good.and
  ((outside.primitive hs ns).and (outside.primitive ht nt)))),low,
  m.far_point (hs.freq ns),m.far_point (ht.freq nt)]
  with a ha lo sy ty
 suffices P.nLog a.y i s-P.nLog a.y j t ≤
   (n:ℝ)•P.crop a.E a.y x+(log M-log δ)•wall a.E by
  have hw:=Pole.width_le_width this
  rw [Pole.width_sub,nLog_width,nLog_width,Pole.width_add,Pole.width_smul,Pole.width_smul] at hw
  convert hw using 1
  ring
 rintro (v|z)
 · rw [Pole.sub_apply,Pole.add_apply,Pole.smul_apply,crop_inl,Pole.smul_apply,wall_inl]
   split
   · rw [mul_zero,mul_one,zero_add,P.nLog_inl v _ _ sy,P.nLog_inl v _ _ ty]
     exact sub_le_sub (log_le_log (v.abs.pos (mt (P.nVal_eq_zero ..).mp sy)) (hM _ _))
      (log_le_log hd (lo _ ‹_›))
   · obtain ⟨hv,ps,pt⟩:=ha v ‹_›
     rw [mul_zero,add_zero,hv.log_value ps sy,hv.log_value pt ty,
      sub_neg_eq_add,neg_add_le_iff_le_add]
     let f (x) (i:ℕ):=i*P.contact v x a.y
     obtain ⟨d,e⟩:=exists_add_of_le h
     have q:(s.zeros+Finsupp.single x n).sum f=(t.zeros+d).sum f:=
      by rw [e]
     have zero (x):f x 0=0:=by simp [f]
     have add (x i j):f x (i+j)=f x i+f x j:=by simp [f,add_mul]
     rw [Finsupp.sum_add_index' zero add,Finsupp.sum_single_index (zero _),
      Finsupp.sum_add_index' zero add] at q
     exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (P.contact_nonneg ..))) q.ge
 · simp [P.nLog_pin _ _ _ z,crop_pin _ _ _ z,wall_pin _ z]
lemma far_width (good : ∀ᶠ v in outside,P.Sound v)
  {x} (hx:x∈S) {ε:ℝ} (he:0<ε):
  ∀ᶠ a in m.far,(1-ε)*P.ht a.y≤(P.crop a.E a.y x).width:=by
 obtain ⟨n,hn⟩:=exists_nat_gt ((P.supplyCost+1:ℝ)/ε)
 have np:(0:ℝ)<n:=lt_trans (by positivity) hn
 obtain ⟨c,hc⟩:=m.mark_zero hx
 let t:=m.mark c^n
 have ht:P.At n t:=(m.mark_at c).power_one n
 have tn:t≠0:=pow_ne_zero _ (m.mark_ne c)
 have lo:Finsupp.single x n≤t.zeros:=by
  rw [Finsupp.single_le_iff,← ENat.natCast_le_natCast,ht.zeros_eq tn,Sec.order_pow,nsmul_eq_mul]
  have h₁:=Order.one_le_iff_ne_zero.mpr ((P.order_ne_zero_iff ..).mpr hc)
  exact le_mul_of_one_le_right (by simp) h₁
 obtain ⟨d,hd⟩:=exists_add_of_le lo
 obtain ⟨i,s,hi,hs,ns,hds⟩:=P.supply d
 have h : t.zeros ≤ s.zeros + Finsupp.single x n := by
  rw [hd,add_comm]; exact add_le_add_left hds _
 obtain ⟨δ,hδ,low⟩:=m.far_mark c
 have lt : ∀ᶠ a in m.far, ∀ v:AbsPlace,
   v.base∈a.E → δ^n≤v.abs (P.nVal v n a.y t):=by
  filter_upwards [low] with a ha v hv
  have e:=P.nVal_pow v a.y 1 n (m.mark c)
  rw [mul_one] at e
  rw [e,map_pow]
  exact pow_le_pow_left₀ hδ.le (ha _ hv) _
 obtain ⟨C,hC⟩:=m.log_ratio hs ns ht tn h good _ (pow_pos hδ _) lt
 have weight:n*(1-ε)+1≤n*P.deg-(i:ℝ)*P.deg:=by
  have heq:=ht.zeros_sum tn
  rw [hd,Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index rfl] at heq
  have coef:n+(i:ℝ)*P.deg≤n*P.deg+P.supplyCost:=by
   exact_mod_cast (by omega:n+i*P.deg≤n*P.deg+P.supplyCost)
  linarith [(div_lt_iff₀ he).mp hn]
 filter_upwards [hC,m.far_height (fun E ↦ C*(wall E).width)] with a ha hh
 apply le_of_mul_le_mul_left _ np
 linarith [mul_le_mul_of_nonneg_right weight (P.ht_nonneg' a.y)]
lemma far_close (good : ∀ᶠ v in outside,P.Sound v) {x} (hx:x∈S):
  ∀ᶠ a in m.far, ∀ v:AbsPlace,
   P.crop a.E a.y x (.inl v)≠0 → v.abs (a.u-m.z x)<1:=by
 filter_upwards [m.far_val,m.far_E (exclude (good.and ((outside.whole m.t).and
  ((outside.unit x _ _ (m.den x hx)).and (outside.whole (m.form (m.z x)))))))]
  with a hy he v hn
 rw [crop_inl] at hn
 split at hn
 · exact (hn rfl).elim
 obtain ⟨snd,tw,tx,w⟩:=he v ‹_›
 have near:P.chord v x a.y<1:=by
  rw [chord]; split
  · exact zero_lt_one
  rw [exp_lt_one_iff,neg_lt_zero]
  exact lt_of_le_of_ne (P.contact_nonneg ..) hn.symm
 have ty:v.abs (P.nVal v P.very a.y m.t)=1:=
  (NA.eq snd.metric.nonarch
   (((snd.metric.lip m.clear.right tw x a.y).trans_lt near).trans_le tx.ge)).trans tx
 have close:=(snd.metric.lip (m.at_form _) w x a.y).trans_lt near
 rw [(P.nVal_eq_zero ..).mpr (m.hits hx),zero_sub,AbsoluteValue.map_neg] at close
 have eq:m.form (m.z x)=m.form a.u+(a.u-m.z x)•m.t:=by
  unfold form; rw [sub_smul]; abel
 rwa [eq,map_add,map_smul,(P.nVal_eq_zero ..).mpr hy,zero_add,smul_eq_mul,map_mul,ty,mul_one] at close
lemma finite_conjugates (b:Qbar):(Set.range (fun g:GQ ↦ g b)).Finite:=by
 obtain ⟨L,c,rfl⟩:=Level.exists_coe b
 refine (Set.finite_range (fun g:L.G ↦ (g c:Qbar))).subset ?_
 rintro _ ⟨g,rfl⟩
 exact ⟨_,Level.coe_res g c⟩
def ShiftOK (k:Qbar):Prop:=
 ∀ x∈S, ∀ g:GQ,P.Simple P.very (m.form (g (m.z x-k)+k))
lemma far_spread (good : ∀ᶠ v in outside,P.Sound v) {k} (hk:m.ShiftOK k):
  ∀ᶠ a in m.far, ∀ x∈S, ∀ v w:AbsPlace,
   (∃ q:ℚ,a.u=q+k) → P.crop a.E a.y x (.inl v)≠0 →
   v.base=w.base → P.Sound w∧P.Spread w P.very (m.form a.u):=by
 refine S.finite_toSet.eventually_all.mpr fun x hx ↦ ?_
 have spr : ∀ᶠ w in outside, ∀ g:GQ,P.Spread w P.very (m.form (g (m.z x-k)+k)):=by
  have : ∀ᶠ w in outside, ∀ r∈Set.range (fun g:GQ ↦ g (m.z x-k)),
    P.Spread w P.very (m.form (r+k)):=by
   refine (finite_conjugates _).eventually_all.mpr ?_
   rintro _ ⟨g,rfl⟩
   exact outside.spread (hk x hx g)
  exact this.mono fun _ h g ↦ h _ ⟨g,rfl⟩
 filter_upwards [m.far_close good hx,
  m.far_E (exclude (good.and ((outside.whole m.t).and spr)))]
 rintro a hc he v w ⟨q,hq⟩ hn hw
 have hout:w.base∉a.E:=by
  rw [← hw]; intro h
  exact hn (by rw [crop_inl,ite_eq_left h])
 obtain ⟨hs,ht,sp⟩:=he w hout
 obtain ⟨g,hg⟩:=AbsPlace.exists_smul_eq hw
 refine ⟨hs,m.tilt hs.metric hs.endpoint ht (sp g) ?_⟩
 have eq:a.u-(g (m.z x-k)+k)=g (a.u-m.z x):=by
  rw [hq,map_sub,map_sub,map_add,map_ratCast]; abel
 rw [eq, ← hg,AbsPlace.abs_smul_apply]
 exact hc v hn
private lemma huge_shift (k:Qbar) (E:Ban) (C:ℝ):
  ∃ q:ℚ, ∀ v:AbsPlace,v.base∈E → C≤v.abs (q+k):=by
 obtain ⟨B,hB⟩:=(AbsPlace.finite_range_abs k).bddAbove
 choose x hx using fun i:E ↦ NormedField.exists_lt_norm i.val.Completion (C+B+1)
 obtain ⟨q,hq⟩:=(Place.denseRange_pi (fun i:E ↦ i.val) Subtype.val_injective).exists_dist_lt
  x zero_lt_one
 refine ⟨q,fun v hv ↦ ?_⟩
 let i:E:=⟨v.base,hv⟩
 have large:C+B<v.abs q:=by
  rw [AbsPlace.abs_base]
  change C+B < ‖algebraMap ℚ i.val.Completion q‖
  have hi:=(dist_pi_lt_iff zero_lt_one).mp hq i
  rw [dist_eq_norm] at hi
  have hb:=(norm_sub_norm_le _ _).trans_lt hi
  linarith [hx i]
 have le:=v.abs.add_le (q+k) (-k)
 rw [add_neg_cancel_right,AbsoluteValue.map_neg] at le
 linarith [show v.abs k≤B from hB ⟨v,rfl⟩]
lemma far_exists (k:Qbar) {p:Pick P → Prop} (h : ∀ᶠ a in m.far,p a):
  ∃ a,(∃ q:ℚ,a.u=q+k)∧p a:=by
 obtain ⟨E,C,hc⟩:=((m.far_iff _).mp h).exists
 obtain ⟨q,hq⟩:=huge_shift k E C
 obtain ⟨y,hy⟩:=(m.at_form (q+k)).zero_val
 exact ⟨⟨E,q+k,y⟩,⟨q,rfl⟩,hc _ _ hq hy⟩
end Mirror
end CurveBSD.BSD.P2.Pencil
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
open BSD.P2.Count
namespace BSD.H2
variable {σ:Option Scale} {A B C D:Label σ} {X:Device (Label σ)}
open Label (Map)
namespace displacement
lemma add_le (x:X.pt A) (f g:Map A B) (y:X.pt B):
  displacement x (f+g) y≤displacement x f y+displacement x g y:=by
 have H:Label.S (f+g)=Label.S f ≪≫ Label.S g:=by
  refine Iso.ext (Label.hom_ext fun n z => Prod.ext rfl ?_)
  exact (add_assoc z.2 (f n z.1) (g n z.1)).symm
 simp only [displacement,H,Device.act_trans]
 convert dist_triangle _ ((Device.act _ (Label.S g) (((Device.ten _ x y))))) _ using 1
 rw [Device.dist_act]
@[simp] theorem neg (x:X.pt A) (f:Map A B) (y:X.pt B):
  displacement x (-f) y=displacement x f y:=by
 have H:Label.S (-f)=(Label.S f).symm:=Iso.ext (Label.hom_ext fun _ _ => rfl)
 rw [displacement,H, ← X.dist_act (Label.S f),Device.act_symm_act,dist_comm]
 rfl
lemma sub_le (x:X.pt A) (f g:Map A B) (y:X.pt B):
  displacement x (f-g) y≤displacement x f y+displacement x g y:=by
 simpa only [sub_eq_add_neg,neg] using add_le x f (-g) y
@[simp] theorem zero (x:X.pt A) (y:X.pt B):
  displacement x 0 y=0:=by
 have H:Label.S (0:Map A B)=Iso.refl _:=
  Iso.ext (Label.hom_ext fun _ z => Prod.ext rfl (add_zero z.2))
 rw [displacement,H,Device.act_refl,dist_self]
lemma le (x x':X.pt A) (f:Map A B) (y y':X.pt B):
  displacement x f y≤displacement x' f y'+2*(dist x x'+dist y y'):=by
 unfold displacement
 refine (dist_triangle4 _ ((Device.act _ (Label.S f) (((Device.ten _ x' y'))))) ((Device.ten _ x' y')) _).trans ?_
 rw [Device.dist_act,dist_comm ((Device.ten _ x' y')) ((Device.ten _ x y))]
 linarith [Device.dist_ten_le x x' y y']
lemma act_src (e:C ≅ A) (x:X.pt C) (f:Map A B) (y:X.pt B):
  displacement ((Device.act _ e x)) f y =
   displacement x (fun n => f n∘e.hom n) y:=by
 have h:(e ▷ᵢ B) ≪≫ Label.S f =
   Label.S (fun n => f n∘e.hom n) ≪≫ (e ▷ᵢ B):=
  Iso.ext (Label.hom_ext fun _ _ => rfl)
 rw [displacement, ← Device.act_whiskerRight, ← Device.act_trans,h,
   Device.act_trans,Device.dist_act]
 rfl
lemma act_tgt (e:B ≅ C)
  (he : ∀ n a b,e.hom n (a+b)=e.hom n a+e.hom n b)
  (x:X.pt A) (f:Map A B) (y:X.pt B):
  displacement x (fun n => e.hom n∘f n) ((Device.act _ e y)) =
   displacement x f y:=by
 have h:(A ◁ᵢ e) ≪≫ Label.S (fun n => e.hom n∘f n) =
   Label.S f ≪≫ (A ◁ᵢ e):=
  Iso.ext (Label.hom_ext fun n z => Prod.ext rfl (he n z.2 (f n z.1)).symm)
 rw [displacement, ← Device.act_whiskerLeft, ← Device.act_trans,h,
   Device.act_trans,Device.dist_act]
 rfl
lemma pre_le (x:X.pt A) (e:A ≅ A) (f:Map A B) (y:X.pt B):
  displacement x (fun n => f n∘e.hom n) y ≤
   displacement x f y+2*dist ((Device.act _ e x)) x:=by
 simpa [act_src] using le ((Device.act _ e x)) x f y y
lemma snd (x:X.pt A) (y:X.pt B) (f:Map B C) (z:X.pt C):
  displacement ((Device.ten _ x y)) (fun n a => f n a.2) z =
   displacement y f z:=by
 have h:Label.S (A:=A ⊗ B) (fun n a => f n a.2) ≪≫ α_ A B C =
   α_ A B C ≪≫ (A ◁ᵢ Label.S f):=Iso.ext (Label.hom_ext fun _ _ => rfl)
 rw [displacement, ← X.dist_act (α_ A B C), ← Device.act_trans,h,
   Device.act_trans,Device.act_assoc,Device.act_whiskerLeft,Device.dist_ten_left]
 rfl
lemma fst (x:X.pt A) (y:X.pt B) (f:Map A C) (z:X.pt C):
  displacement ((Device.ten _ x y)) (fun n a => f n a.1) z =
   displacement x f z:=by
 rw [← Device.act_braid,act_src]
 exact snd y x f z
lemma inl (x:X.pt A) (f:Map A B) (y:X.pt B) (z:X.pt C):
  displacement x (fun n a => (f n a,0)) ((Device.ten _ y z)) =
   displacement x f y:=by
 have h:Label.S (fun n a => (f n a,0)) ≪≫ (α_ A B C).symm =
   (α_ A B C).symm ≪≫ (Label.S f ▷ᵢ C):=
  Iso.ext (Label.hom_ext fun _ b => Prod.ext rfl (add_zero b.2.2))
 erw [displacement, ← X.dist_act (α_ A B C).symm, ← Device.act_trans,h,
   Device.act_trans,Device.act_assoc_symm,Device.act_whiskerRight,Device.dist_ten_right]
 rfl
lemma inr (x:X.pt A) (f:Map A C) (y:X.pt B) (z:X.pt C):
  displacement x (fun n a => (0,f n a)) ((Device.ten _ y z)) =
   displacement x f z:=by
 erw [← act_tgt (β_ B C) (fun _ _ _ => rfl),Device.act_braid]
 exact inl x f z y
end displacement
namespace Emit
variable {x:X.pt A} {y:X.pt B} {z:X.pt C} {f g:Map A B}
lemma disp_zero (h:Emit x f y):displacement x f y=0:=
 (displacement_eq_zero ..).mpr h
lemma zero (x:X.pt A) (y:X.pt B):Emit x 0 y:=
 (displacement_eq_zero ..).mp (displacement.zero ..)
lemma add (h:Emit x f y) (k:Emit x g y):Emit x (f+g) y:=by
 rw [← displacement_eq_zero]
 apply le_antisymm ((displacement.add_le ..).trans _) dist_nonneg
 rw [h.disp_zero,k.disp_zero,add_zero]
lemma neg (h:Emit x f y):Emit x (-f) y:=by
 rw [← displacement_eq_zero,displacement.neg,h.disp_zero]
lemma sub (h:Emit x f y) (k:Emit x g y):Emit x (f-g) y:=by
 simpa only [sub_eq_add_neg] using h.add k.neg
lemma congr (h:Emit x f y) (eq : ∀ n a,f n a=g n a):Emit x g y:=by
 rwa [← show f=g from funext fun n => funext (eq n)]
lemma act_src_iff (e:C ≅ A) (z:X.pt C) (f:Map A B) (y:X.pt B):
  Emit ((Device.act _ e z)) f y ↔ Emit z (fun n => f n∘e.hom n) y:=by
 simp only [← displacement_eq_zero,displacement.act_src]
lemma act_tgt_iff (e:B ≅ C)
  (he : ∀ n a b,e.hom n (a+b)=e.hom n a+e.hom n b)
  (x:X.pt A) (f:Map A B) (y:X.pt B):
  Emit x (fun n => e.hom n∘f n) ((Device.act _ e y)) ↔ Emit x f y:=by
 simp only [← displacement_eq_zero,displacement.act_tgt e he]
lemma fst_iff (x:X.pt A) (y:X.pt B) (f:Map A C) (z:X.pt C):
  Emit ((Device.ten _ x y)) (fun n a => f n a.1) z ↔ Emit x f z:=by
 simp only [← displacement_eq_zero,displacement.fst x y f]
lemma snd_iff (x:X.pt A) (y:X.pt B) (f:Map B C) (z:X.pt C):
  Emit ((Device.ten _ x y)) (fun n a => f n a.2) z ↔ Emit y f z:=by
 simp only [← displacement_eq_zero,displacement.snd x y f]
lemma inl_iff (x:X.pt A) (f:Map A B) (y:X.pt B) (z:X.pt C):
  Emit x (fun n a => (f n a,0)) ((Device.ten _ y z)) ↔ Emit x f y:=by
 erw [← displacement_eq_zero,displacement.inl x f y z,displacement_eq_zero]
lemma inr_iff (x:X.pt A) (f:Map A C) (y:X.pt B) (z:X.pt C):
  Emit x (fun n a => (0,f n a)) ((Device.ten _ y z)) ↔ Emit x f z:=by
 erw [← displacement_eq_zero,displacement.inr x f y z,displacement_eq_zero]
lemma fst (h:Emit x f y) (z:X.pt C):
  Emit ((Device.ten _ x z)) (fun n a => f n a.1) y:=(fst_iff ..).mpr h
lemma snd (h:Emit x f y) (z:X.pt C):
  Emit ((Device.ten _ z x)) (fun n a => f n a.2) y:=(snd_iff ..).mpr h
lemma inl (h:Emit x f y) (z:X.pt C):
  Emit x (fun n a => (f n a,0)) ((Device.ten _ y z)):=(inl_iff ..).mpr h
lemma inr (h:Emit x f y) (z:X.pt C):
  Emit x (fun n a => (0,f n a)) ((Device.ten _ z y)):=(inr_iff ..).mpr h
lemma row {g:Map C B} (h:Emit x f y) (k:Emit z g y):
  Emit ((Device.ten _ x z)) (fun n p => f n p.1+g n p.2) y:=
 (h.fst z).add (k.snd x)
lemma col {g:Map A C} (h:Emit x f y) (k:Emit x g z):
  Emit x (fun n a => (f n a,g n a)) ((Device.ten _ y z)):=
 ((h.inl z).add (k.inr y)).congr fun n a => Prod.ext (add_zero (f n a)) (zero_add (g n a))
lemma tensor {w:X.pt D} {g:Map C D} (h:Emit x f y) (k:Emit z g w):
  Emit ((Device.ten _ x z)) (fun n a => (f n a.1,g n a.2)) ((Device.ten _ y w)):=
 (h.fst z).col (k.snd x)
lemma difference {g:Map B C} (h:Emit x f y) (k:Emit y g z):
  Emit ((Device.ten _ x y)) (fun n p => g n (p.2+f n p.1)-g n p.2) z:=
 let s:=k.snd x
 have t:Emit ((Device.act _ (Label.S f) (((Device.ten _ x y))))) (fun n p => g n p.2) z:=by rw [h]; exact s
 ((act_src_iff ..).mp t).sub s
lemma comp {g:Map B C} (h:Emit x f y) (k:Emit y g z)
  (hg : ∀ n a b,g n (a+b)=g n a+g n b):
  Emit x (fun n => g n∘f n) z:=
 (fst_iff x y _ z).mp <|
  (h.difference k).congr fun n p => by rw [hg,add_sub_cancel_left]; rfl
lemma trans {z:X.pt B} (h:Emit x f y) (k:Emits y z):Emit x f z:=
 h.comp k (fun _ _ _ => rfl)
end Emit
abbrev Label.identity (A:Label σ):Map A A:=fun _ x => x
namespace Emits
variable {x x':X.pt A} {y y':X.pt B}
lemma tensor (h:Emits x x') (k:Emits y y'):
  Emits ((Device.ten _ x y)) ((Device.ten _ x' y')):=
 Emit.tensor h k
end Emits
section
variable {s:Scale} {T:Therm s}
variable {P Q R S:Label s}
variable {x:T.pt P} {y:T.pt Q} {a b t:ℝ}
lemma Therm.emit_tensor_iff (T:Therm s)
  (x:T.pt P) (y:T.pt Q) (z:T.pt R) (w:T.pt S)
  (f:Map P R) (g:Map Q S):
  Emit ((Device.ten _ x y)) (fun n p => (f n p.1,g n p.2)) ((Device.ten _ z w)) ↔
   Emit x f z∧Emit y g w:=by
 refine ⟨fun h => ?_,fun h => h.1.tensor h.2⟩
 have sh:Label.S (A:=P ⊗ Q) (fun n p => (f n p.1,g n p.2)) ≪≫ shuffle4 P Q R S =
   shuffle4 P Q R S ≪≫ (Label.S f ⊗ᵢ Label.S g):=
  Iso.ext (Label.hom_ext fun _ _ => rfl)
 apply T.ten_injective
 rw [← Device.act_tensor, ← Device.act_shuffle4 x y z w, ← Device.act_trans,
   ← sh,Device.act_trans,h]
namespace Therm
lemma emits_tensor_iff (T:Therm s) (x x':T.pt P) (y y':T.pt Q):
  Emits ((Device.ten _ x y)) ((Device.ten _ x' y')) ↔ Emits x x'∧Emits y y':=
 T.emit_tensor_iff x y x' y' P.identity Q.identity
lemma Low.mono (h:T.Low a x) (hle:b≤a):T.Low b x:=
 h.emits.trans (T.low_c hle)
lemma High.mono (h:T.High a x) (hle:a≤b):T.High b x:=
 (T.low_c hle).emits.trans h
lemma Bounds.mono (h:T.Bounds a b x) {a' b':ℝ} (ha:a'≤a) (hb:b≤b'):
  T.Bounds a' b' x:=⟨h.low.mono ha,h.high.mono hb⟩
lemma Low.emit (h:T.Low t x) (f:Map P Q):Emit x f (T.c t Q):=
 (T.ea t).emit h.emits f
lemma High.emit (h:T.High t y) (f:Map P Q):Emit (T.c t P) f y:=
 ((T.control le_rfl).emit f).trans h
@[simp] theorem low_tensor_iff:
  T.Low t ((Device.ten _ x y)) ↔ T.Low t x∧T.Low t y:=by
 simp only [Low,c_tensor,emits_tensor_iff]
@[simp] theorem high_tensor_iff:
  T.High t ((Device.ten _ x y)) ↔ T.High t x∧T.High t y:=by
 simp only [High,c_tensor,emits_tensor_iff]
lemma Low.tensor (h:T.Low t x) (k:T.Low t y):T.Low t ((Device.ten _ x y)):=
 low_tensor_iff.mpr ⟨h,k⟩
lemma High.tensor (h:T.High t x) (k:T.High t y):T.High t ((Device.ten _ x y)):=
 high_tensor_iff.mpr ⟨h,k⟩
lemma Bounds.tensor (h:T.Bounds a b x) (k:T.Bounds a b y):
  T.Bounds a b ((Device.ten _ x y)):=
 ⟨h.low.tensor k.low,h.high.tensor k.high⟩
@[simp] theorem bounds_tensor_iff:
  T.Bounds a b ((Device.ten _ x y)) ↔ T.Bounds a b x∧T.Bounds a b y:=by
 refine ⟨fun h => ?_,fun h => h.1.tensor h.2⟩
 have l:=low_tensor_iff.mp h.low
 have r:=high_tensor_iff.mp h.high
 exact ⟨⟨l.1,r.1⟩,⟨l.2,r.2⟩⟩
lemma Lower.tensor (h:T.Lower x) (k:T.Lower y):T.Lower ((Device.ten _ x y)):=
 let ⟨_,hx⟩:=h
 let ⟨_,hy⟩:=k
 ((hx.mono (min_le_left ..)).tensor (hy.mono (min_le_right ..))).lower
lemma Upper.tensor (h:T.Upper x) (k:T.Upper y):T.Upper ((Device.ten _ x y)):=
 let ⟨_,hx⟩:=h
 let ⟨_,hy⟩:=k
 ((hx.mono (le_max_left ..)).tensor (hy.mono (le_max_right ..))).upper
lemma Capped.tensor (h:T.Capped x) (k:T.Capped y):T.Capped ((Device.ten _ x y)):=
 ⟨h.lower.tensor k.lower,h.upper.tensor k.upper⟩
lemma Emitter.tensor (h:T.Emitter x) (k:T.Emitter y):T.Emitter ((Device.ten _ x y)):=
 ⟨h.capped.tensor k.capped,h.self_emit.tensor k.self_emit⟩
@[simp] theorem emitter_tensor_iff:
  T.Emitter ((Device.ten _ x y)) ↔ T.Emitter x∧T.Emitter y:=by
 refine ⟨fun h => ?_,fun h => h.1.tensor h.2⟩
 obtain ⟨_,_,b⟩:=h.exists_bounds
 obtain ⟨hx,hy⟩:=bounds_tensor_iff.mp b
 obtain ⟨ex,ey⟩:=(T.emits_tensor_iff ..).mp h.self_emit
 exact ⟨⟨hx.capped,ex⟩,⟨hy.capped,ey⟩⟩
lemma Low.act (h:T.Low t x) (e:P ≅ Q):T.Low t ((Device.act _ e x)):=
 (Emit.act_src_iff ..).mpr (h.emit _)
end Therm
end
private def rotate (f:Map A A):A ⊗ A ≅ A ⊗ A:=
 Label.S f ≪≫ β_ A A ≪≫ Label.S (-f) ≪≫ β_ A A ≪≫ Label.S f
private lemma rotate_fix {x y:X.pt A} {f:Map A A}
  (h:Emit x f y) (k:Emit y f x):
  (Device.act _ (rotate f) (((Device.ten _ x y))))=(Device.ten _ x y):=by
 simp only [rotate,Device.act_trans]
 rw [h,Device.act_braid,k.neg,Device.act_braid,h]
def Label.negation (A:Label σ):A ≅ A:=
 Label.iso (fun _ => Equiv.neg _)
private lemma rotate_id:
  rotate A.identity=β_ A A ≪≫ (A.negation ▷ᵢ A):=by
 refine Iso.ext (Label.hom_ext fun n z => Prod.ext ?_ ?_)
 · change z.1 + -(z.2+z.1) = -z.2
   simp
 · change z.2+z.1+(z.1 + -(z.2+z.1))=z.1
   rw [add_comm z.1, ← add_assoc,add_neg_cancel,zero_add]
namespace Therm
lemma antisymm {s:Scale} (T:Therm s) {P:Label s} {x y:T.pt P}
  (h:Emits x y) (k:Emits y x):x=y:=by
 have e:=rotate_fix (f:=P.identity) h k
 rw [rotate_id,Device.act_trans,Device.act_braid,Device.act_whiskerRight] at e
 exact (T.ten_injective e).2
end Therm
private abbrev onSnd (A B:Label σ):Map (A ⊗ B) (A ⊗ B):=fun _ p => (0,p.2)
private lemma rotate_snd:
  rotate (onSnd A B) =
   flipSnd A B ≪≫ ((A ◁ᵢ B.negation) ▷ᵢ (A ⊗ B)):=by
 refine Iso.ext (Label.hom_ext fun n z => ?_)
 let x:=z.1.1
 let u:=z.1.2
 let y:=z.2.1
 let v:=z.2.2
 change ((x + -0,u + -(v+u)),(y+0+0,v+u+(u + -(v+u)))) =
  ((x,-v),(y,u))
 have:u + -(v+u) = -v:=by simp
 rw [this,add_comm v u]
 simp
lemma Therm.swap_of_emit {s:Scale} (T:Therm s) {P Q:Label s}
  {z:T.pt (P ⊗ Q)} (h:Emit z (fun _ w => (0,w.2)) z):Device.Swap z:=by
 let e:=P ◁ᵢ Q.negation
 have h1:=rotate_fix (f:=onSnd P Q) h h
 have h2:(Device.act _ ((rotate (onSnd P Q) ≪≫ rotate (onSnd P Q))) (((Device.ten _ z z))))=(Device.ten _ z z):=by
  rw [Device.act_trans,h1,h1]
 rw [rotate_snd,Device.act_trans] at h1
 rw [show rotate (onSnd P Q) ≪≫ rotate (onSnd P Q)=e ⊗ᵢ e by
    rw [rotate_snd]
    exact Iso.ext (Label.hom_ext fun _ _ => rfl),
   Device.act_tensor] at h2
 apply T.toDevice.act_injective (e ▷ᵢ (P ⊗ Q))
 simpa [Device.act_whiskerRight,(T.ten_injective h2).1] using h1
lemma Emit.twist {x:X.pt A} {y:X.pt B} {f:Map A B} {i:Map B A}
  (h:Emit x f y) (hi:Emit y i x)
  (add : ∀ n a b,i n (a+b)=i n a+i n b)
  (hf : ∀ n a b,f n (a+i n b)=f n a)
  (e:A ≅ A) (he : ∀ n a,e.hom n a=a+i n (f n a)):
  (Device.act _ e x)=x:=by
 have comm:
   Label.S f ≪≫ β_ A B ≪≫ Label.S i ≪≫ β_ B A ≪≫
    Label.S (-f) ≪≫ β_ A B ≪≫ Label.S (-i) ≪≫ β_ B A =
   (e ▷ᵢ B):=by
  refine Iso.ext (Label.hom_ext fun n z => ?_)
  let a:=z.1
  let b:=z.2
  let b₁:=b+f n a
  let a₁:=a+i n b₁
  change (a₁ + -i n (b₁ + -f n a₁),b₁ + -f n a₁)=(e.hom n a,b)
  rw [show b₁ + -f n a₁=b by dsimp [a₁,b₁]; rw [hf]; simp]
  unfold a₁ b₁
  rw [he,add,add_comm (i n b), ← add_assoc]
  simp
 apply (Device.ten_right_inj _ _ y).mp
 simp only [← Device.act_whiskerRight]
 rw [← comm]
 simp only [Device.act_trans]
 rw [h,Device.act_braid,hi,Device.act_braid,h.neg,Device.act_braid,hi.neg,
   Device.act_braid]
end BSD.H2
end CurveBSD
end
end
