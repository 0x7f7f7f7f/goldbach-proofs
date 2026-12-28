import Conjectures.Goldbach.Bsd386Dispersion.Volume088
import Conjectures.Goldbach.Bsd386Dispersion.Volume089
import Mathlib.CategoryTheory.Abelian.Refinements
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
def doubleBack (U V X:A.C):U ⊗ V ⊗ X ≅ V ⊗ U ⊗ X:=
 (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) X ≪≫ α_ _ _ _
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good]
 [Neutral X] {s:Cut X}
lemma Core.Γ_second_swap (hs:T.Core F s) (w) (Y:A.C) [Neutral Y]:
  T.Γ w (H.cylR Y s) =
  pushCut (α_ _ _ _).hom (pushCut ((β_ Y (T.obj w)).hom ▷ X)
   (pushCut (α_ _ _ _).inv (H.cylR Y (T.Γ w s)))):=by
 have z:H.cylR Y s=pullCut (β_ _ _).hom (H.cylL s Y):=
  (pullCut_braiding ..).symm
 rw [z,(hs.cylL Y).Γ_pull,hs.Γ_cylL]
 have h:=pushCut_braiding (⊤:Cut Y) (T.Γ w s)
 rw [BraidedCategory.braiding_tensor_right_hom] at h
 simp only [pushCut_comp] at h
 unfold H.cylL H.cylR
 rw [← h, ← pushCut_comp,Iso.inv_hom_id,pushCut_id,pullCut_pushCut,
  pullCut_bot_of_mono,bot_sup_eq]
lemma reflect (hs:T.Core F s) {q:Profile} (h:q.Regular F) (w v:ℝ):
  pushCut (doubleBack _ _ _).hom (T.Γ v (cylL (T.kernel w q) X⊓T.Γ w s)) =
   T.Γ w ((BSD.P2.H.tensorCut (T.kernel v q.transpose) s)):=by
 have k:=T.core_kernel w h.nonneg h.atLevel
 have t:=T.core_kernel v h.transpose.nonneg h.transpose.atLevel
 have c:=T.core_clear F (hs.clear_Γ w)
 change pushCut ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ X ≫ (α_ _ _ _).hom) _=_
 rw [show (BSD.P2.H.tensorCut (T.kernel v q.transpose) s)=cylL _ _⊓cylR _ _ from tensorCut_eq_inf ..,
  (k.cylL X).Γ_inf c,(t.cylL X).Γ_inf (hs.cylR _),
  T.Γ_of_clear (hs.clear_Γ w),k.Γ_cylL,t.Γ_cylL,hs.Γ_second_swap,
  pushCut_comp,pushCut_comp,
  pushCut_inf (α_ _ _ _).inv, ← pushCut_comp (α_ _ _ _).hom,Iso.hom_inv_id,pushCut_id,
  pushCut_inf,cylL,pushCut_whiskerRight,pushCut_inf]
 have eq:=T.transpose_diag v w h.lsc
 unfold diag at eq
 rw [eq]
 rfl
lemma size_reflect (hs:T.Core F s) {q:Profile} (h:q.Regular F) (w v:ℝ):
  Hcut (cylL (T.kernel w q) X⊓T.Γ w s) v=Hcut ((BSD.P2.H.tensorCut (T.kernel v q.transpose) s)) w:=by
 have k:=T.core_kernel w h.nonneg h.atLevel
 have t:=T.core_kernel v h.transpose.nonneg h.transpose.atLevel
 have c:=T.core_clear F (hs.clear_Γ w)
 rw [← ((k.cylL X).inf c).size_Γ, ← (t.tensor hs).size_Γ,
  ← reflect hs h,size_pushCut_mono]
end BSD.P2.Tape
end CurveBSD
end
namespace CurveBSD.BSD.H.Bundles.ALimit
open SharedCat P2.H
universe v
lemma exists_receipt {I:Type v} (A:I → Arith.{v}) (u:Ultrafilter I)
  [CountablyIncomplete u] [∀ i,FrameCompat (A i)]:
  Nonempty (Receipt A u):=by
 exact Construction.exists_receipt A u
end CurveBSD.BSD.H.Bundles.ALimit
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Filter Topology MeasureTheory
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good] (F:Level)
variable {a b:ℝ} {p:Profile} {z:TimeAxis}
variable (r:Nat.Primes)
def stage:Stage A where
 F:=F
 T w:=⟨T.obj w⟩
 slot w p:=T.kernel w p
 tri a b p:=T.diag a b p
 rad {a b} h := @Drop.mk _ _ _ (T.radix r b a) (by exact T.mono_radix r h)
 Shift z x y := ∃ f,T.Orbit F (pr x) f∧y=du _ (f z)
omit [H.Good A] in
private lemma push_ker (h:b≤a) (hp:0≤p):
  pushCut (T.radix r b a) (T.kernel b p) =
   T.kernel a p⊓pushCut (T.radix r b a) ⊤:=by
 rw [← T.pull_radix_kernel r h hp,inf_comm]
 unfold pullCut pushCut
 rw [Subobject.push_pull,Subobject.push_top]
instance:(stage T F r).Laws where
 dim_T a:=by rw [dim_mass]; exact T.mass_obj a
 cod_slot a p hp:=by rw [cod_pr]; exact T.size_kernel a hp
 slot_sup a p q hp hq:=T.kernel_sup a hp hq
 free_tri a b p hp:=free_pr.mpr (T.clear_diag a b hp)
 tri_sup a b p q hp hq:=T.diag_sup a b hp hq
 cod_tri a b p hp:=by rw [cod_pr,put_top]; exact T.size_diag a b hp
 swap_tri_lsc a b p hp:=T.transpose_diag a b hp
 delete_lsc a b p f g hp hf hg:=by
  rw [cod_pr,cod_pr]
  exact T.size_diag_inf_tensor_kernel a b hp hf hg
 rect_le_tri a b p f g hp hf hg h:=T.diag_le_rect a b hp hf hg h
 tri_gen hp hpF _ h:=T.le_diag_of_packets hp hpF h
 rad_refl a:=Drop.ext (T.radix_self r a)
 rad_chain h g:=Drop.ext (T.radix_comp r g h)
 pre_slot h _ hp:=push_ker T r h hp
 shift_slot z a p hp:=⟨_,T.orbit_kernel a hp.nonneg hp.level,rfl⟩
 shift_free z U x hx:=⟨_,T.orbit_clear F (free_pr.mp hx),rfl⟩
 shift_sup:=by
  rintro z U x x' y y' ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  exact ⟨_,hf.inf hg,rfl⟩
 shift_inf:=by
  rintro z U x x' y y' ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  exact ⟨_,hf.sup hg,rfl⟩
 shift_plus:=by
  rintro z U V x x' y y' ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
  exact ⟨_,hf.tensor hg,rfl⟩
 shift_size:=by
  rintro z U x x' ⟨f,hf,rfl⟩
  rw [size_pr,size_pr]
  exact congrArg _ (hf.size z)
 shift_cost:=by
  rintro z U x x' ⟨f,hf,rfl⟩ hr
  obtain ⟨q,e⟩:=hf.degree hr z
  refine ⟨q,?_⟩
  rw [cost,cost,mul_neg]
  exact congrArg _ e
 shift_put:=by
  rintro z U x x' y y' ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ hy i d
  change betweenH (g z) (f z) _-cutChi (g z) _=_
  rw [(((T.translations _).translation _).optimize hg hf hy i d).1]
  rw [put,cutChi,cutChi,(hg.degree hy z).2,hg.size]
  ring
 shift_high:=by
  rintro z U x x' ⟨f,hf,rfl⟩ d
  rw [high,high, ← mul_neg]
  exact ⟨_,hf.betweenGE (-d),rfl⟩
private lemma via_eval (hp:T.Spoken p) (w:ℝ) (hw:p.mu≤w):
  -cutDeg (T.kernel w p)≤w*p.nu+deg (T.slot 0 p):=by
 rw [hp.slot_degree,zero_mul,zero_add,← hp.slot_degree,← deg_face]
 have:=hp.mono_toSlot w
 exact deg_le_of_mono (T.toSlot w p) ((hp.mass_face hw).trans (hp.mass_slot w).symm)
private lemma zero_fee (B:FreqBox) (g:F.G) (h:B.h=1):
  deg (T.slot 0 (B.pulse F g)) ≤
   (1 + |T.rates (some F)|)*Real.exp B.y-(B.pulse F g).mu*(B.pulse F g).nu:=by
 have hl:=B.len_pos
 have hl':B.len≤1:=B.len_le.trans (by norm_num)
 have hF:(1:ℝ)≤F.degree:=by exact_mod_cast F.degree_pos
 have e:B.μ=B.len:=by rw [FreqBox.μ,h,one_mul]
 have hm:(B.pulse F g).mu≤1:=by
  rw [FreqBox.mu_pulse,e]
  exact (div_le_self hl.le hF).trans hl'
 have hn:(B.pulse F g).nu≤B.len*Real.exp B.y:=by
  rw [FreqBox.nu_pulse,← e]
  exact (div_le_self B.ν_pos.le hF).trans B.ν_le_μ_mul_exp
 refine (T.deg_slot_pulse_le B F g 0).trans ?_
 rw [le_sub_iff_add_le',h,zero_add,mul_one,mul_comm _ (B.pulse F g).nu, ← mul_add]
 apply le_trans (mul_le_mul_of_nonneg_left
  (add_le_add hm (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  (B.nu_pulse_pos F g).le)
 apply le_trans (mul_le_mul_of_nonneg_right hn (by positivity))
 field_simp
 exact add_le_add_left hl' _
instance:(stage T F r).Short where
 bound:=by
  refine ⟨1 + |T.rates (some F)|, by positivity,fun B g h => ?_⟩
  have hp:=T.spoken_pulse B F g
  filter_upwards [eventually_ge_atTop (B.pulse F g).mu] with w hw
  refine ⟨hp.rational _,(via_eval T hp w hw).trans ?_⟩
  rw [add_comm]
  exact add_le_add_left (zero_fee T F B g h) _
omit [H.Good A] in
private lemma dev_pulse (w:ℝ) (B:FreqBox) (g:F.G) (d:ℝ):
  deviation (layer ⊥ ((stage T F r).slot w (B.pulse F g))) d =
   deviation (face (T.cut w (B.pole (.single F g)))) d:=by
 rw [← T.kernel_pulse,deviation,deviation]
 let e:=cutGradeTopIso (T.kernel w (B.pulse F g))
 exact congrArg₂ _ (H0_iso e _) (H1_iso e _)
lemma local_of_compare (h:(stage T F r).Compares):(stage T F r).Local where
 compares:=h
 focus N _ hw:=by
  let g:=F.res (1:TimeAxis).g
  have eq n:(N.B n).pulse F g=N.pulse n:=rfl
  simp only [← eq,dev_pulse]
  have lim:=T.tendsto_deviation_face_single F g N.thin hw
  simp only [show (1:TimeAxis).t=0 from rfl,Real.exp_zero,one_mul,FreqBox.width_pole_single,
   ← FreqBox.mu_pulse _ _ g,eq,N.mass] at lim
  exact lim
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Probe
open H SharedCat
variable {A:Arith}
open Film Tape.K10.Far
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F:Level} {z:TimeAxis} {a b:ℝ} {m:Mesh}
variable (r:Nat.Primes)
structure Axis (F:Level) (m:Mesh) (z:TimeAxis) (a:ℝ) where
 step:Step F m
 x:ℝ
 le:x≤a
 room:step.prof.mu<x
def Block.stripe (P:Block F z):=Stripe.ofBox P.B (F.res z.g)
def based (m:Mesh) (z:TimeAxis) (i:Index F):=(m.stripe i).lshift (F.resTime z)
namespace Axis
variable (U:Axis F m z a)
def f:=U.step.prof.left z
def drop:=a-U.x
lemma phase:U.f.Phase F:=by
 refine Profile.Phase.left
  ⟨U.step.prof_nonneg,U.step.prof_basic.compact,U.step.prof_level,?_⟩ z
 exact Profile.BV.sum fun i _ => (TimeCell.bv_profile _).smul _
lemma nonneg:0≤U.drop:=sub_nonneg.mpr U.le
def cut (s:TimeAxis):Cut (T.obj a):=
 T.kernel a (U.f.right s)⊓pushCut (T.radix r U.x a) ⊤
omit [H.Good A] in
lemma clear:Clear (pushCut (T.radix r U.x a) ⊤):=(clear_top _).push _
include r in
private lemma rat:Rational (T.kernel a U.f):=
 (Opp.stage T F r).rat_slot a U.phase
lemma rational (s):Rational (U.cut T r s):=
 ((T.orbit_kernel _ U.phase.nonneg U.phase.level).degree (U.rat T r) s).1.inf
  (U.clear T r).rational
lemma cheap:Tendsto (fun n => cutDeg (U.cut T r (low n))) atTop (𝓝 0):=by
 have l:=tendsto_low.mul_const (cutDeg (T.kernel a U.f))
 rw [zero_mul] at l
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
  (fun n => ?_) (fun n => cutDeg_nonpos _)
 obtain ⟨h,e⟩:=(T.orbit_kernel _ U.phase.nonneg U.phase.level).degree (U.rat T r) (low n)
 rw [← e]
 exact (U.clear T r).cutDeg_le_inf h
lemma orbit:T.Orbit F (U.cut T r 1) (U.cut T r):=by
 unfold cut
 rw [Profile.right_one]
 exact (T.orbit_kernel a U.phase.nonneg U.phase.level).inf
  (T.orbit_clear _ (U.clear T r))
variable (P:Block F z)
def radix_dur:ℝ:=P.base r U.drop
def cross_dur (i:Index F):=P.cross (U.step.h i)
lemma radix_fall (s):
  (sat (U.cut T r s)).push (P.evaluate T a) ≤
   (A.shiftP r (U.radix_dur r P)).down _:=by
 have h:=(U.rational T r s).sat_mono (U.clear T r).rational inf_le_right
 rw [(clear_top _).sat_push] at h
 refine (Subobject.push_mono _ h).trans ?_
 unfold Block.evaluate Block.M
 rw [← Subobject.push_comp, ← (P.spoken T).eval_slotRadix r U.le,
  Subobject.push_comp]
 exact (Subobject.push_le_image ..).trans (P.radix_down T r U.le)
lemma cross_fall {i} {W:Stripe F}
  (send:W.Sends (based m z i) P.stripe):
  ∀ᶠ n in atTop,(sat (U.cut T r (low n))).push (P.evaluate T a) ≤
   ((W.depth A (U.cross_dur P i) n)).down _:=by
 rcases le_total (U.step.h i) P.B.h with ht|ht
 · have:U.cross_dur P i=0:=
    posPart_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht))
   apply Eventually.of_forall
   intro n
   have e:=W.depth_add A le_rfl le_rfl n
   simp only [add_zero] at e
   rw [this]
   rw [show W.depth A 0 n=0 from ?_,Depth.zero_down]
   exact le_top
   exact add_left_cancel (e.symm.trans (add_zero _).symm)
 · have bound:U.cross_dur P i≤Real.exp P.stripe.x*(U.step.h i-P.B.h):=
    sup_le le_rfl (mul_nonneg (by positivity) (sub_nonneg.mpr ht))
   filter_upwards [T.eval_down_eventually _ _ _ P.B.pos send ht bound a] with n hn
   have hh:=U.step.nn i
   let J:=(based m z i).shift (F.resTime (low n))
   have h:U.cut T r (low n)≤T.K a J (U.step.h i):=by
    rw [← T.kernel_packet _ _ hh]
    refine inf_le_left.trans (T.kernel_antitone _ (J.packet_nonneg hh) ?_)
    unfold J based f
    rw [← Stripe.right_packet, ← Stripe.left_packet]
    intro y
    simp only [Profile.right_apply,Profile.left_apply]
    exact U.step.packet_le i _
   exact (Subobject.push_mono _ ((U.rational ..).sat_mono (T.K_rat _ _ hh) h)).trans hn
end Axis
def inset {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d) (i : Index F) : Stripe F where
 x := -(m.stripe i).y+δ
 y := -(m.stripe i).x-δ
 g:=(m.stripe i).g⁻¹
 xy:=by
  have:=m.stripe_len i
  unfold Stripe.len at this
  linarith
 len_le:=by linarith only [(m.stripe i).len_le,hd]
lemma inset_len {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d) (i : Index F) :
  (inset hd hm i).len=(m.stripe i).len-2*δ:=by
 simp only [Stripe.len,inset]; ring
lemma Block.Flight.sends (L:Block.Flight F z)
  {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d) :
  ∀ᶠ n in atTop, ∀ i,(inset hd hm i).Sends (based m z i) (L.b n).stripe:=by
 filter_upwards [L.thin.tendsto_x.eventually (le_mem_nhds (sub_lt_self _ hd)),
  L.thin.tendsto_y.eventually (ge_mem_nhds (lt_add_of_pos_right _ hd))]
  with n hx hy i θ hθ
 change ((-(m.stripe i).y+δ≤θ.t∧θ.t < -(m.stripe i).x-δ) ∧
  θ.g=(m.stripe i).g⁻¹) at hθ
 simp [Stripe.le_iff,Block.stripe,based,Stripe.ofBox,hθ.2]
 constructor <;> linarith only [hθ.1,hx,hy]
lemma based_one (i:Index F):based m 1 i=m.stripe i:=by
 apply Stripe.ext <;> simp [based]
end BSD.P2.Edges.Probe
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open CurveBSD
open H2
open CategoryTheory CategoryTheory MonoidalCategory
variable {P:H2.Places} {R:Rig} (S:HSystem P R)
open SharedCat Limits Opposite Functor.Monoidal
def SplitGenerates {G:Type} [SmallCategory G] [Abelian G] (E:Rᵒᵖ ⥤ G):Prop:=
 ∀ p:G → Prop,
  (∀ A:R,p (E.obj (op A))) →
  (∀ {X Y Z:G} (s:SumFrame X Y Z),
   (∀ u:Subobject Z,u.MapsTo (s.fst ≫ s.inl) u) → p X → p Y → p Z) →
  (∀ {X Y Z:G} (i:Y ⟶ X) (q:Y ⟶ Z),Mono i → Epi q → p X → p Z) →
  ∀ X,p X
structure Assembly where
 C:Type
 [catC:SmallCategory C]
 [preadd:Preadditive C]
 [sums:HasBinaryBiproducts C]
 [monC:MonoidalCategory C]
 [symC:SymmetricCategory C]
 [monAdd:MonoidalPreadditive C]
 ι:Rᵒᵖ ⥤ C
 [addι:ι.Additive]
 [braidι:ι.Braided]
 G:Type
 [catG:SmallCategory G]
 [ab:Abelian G]
 [lenG:Length G]
 [complete:Length.Complete G]
 [monG:MonoidalCategory G]
 [symG:SymmetricCategory G]
 [tex:TensorExact G]
 [mult:Length.Multiplicative G]
 F:C ⥤ G
 [addF:F.Additive]
 [braidF:F.Braided]
 generates:SplitGenerates (ι ⋙ F)
 D:Decoration C
 s:Scheme D F
 ready:Ready s
 mark {A}:Refs S A → D.Mark (ι.obj (op A))
 mark_zero (A:R):mark (0:Refs S A)=ready.base _
 shear {A B} (z:Refs S A) (w:Refs S B) (f:A ⟶ B) (h:(Refs.pred S).carry z f w):
  D.Structural (D.add (mark z) (mark w)) (D.add (mark z) (mark w))
   (Biprod.unipotentLower (ι.map f.op))
 tensor {A B} (z:Refs S A) (w:Refs S B):
  D.Structural (D.mul (mark z) (mark w)) (mark (z.ten w)) (μIso ι (op A) (op B))
 unit:D.Structural D.one (mark (0:Refs S (𝟙_ R))) (εIso ι)
 cut {A}:Inds (S.gen.pt A) ≃ Subobject (F.obj (ι.obj (op A)))
 carry_iff {A B} (x:Inds (S.gen.pt A)) (f:A ⟶ B) (y:Inds (S.gen.pt B)):
  Raw.Carry x.val f y.val ↔ (cut y).MapsTo (F.map (ι.map f.op)) (cut x)
 size_cut {A} (x:Inds (S.gen.pt A)):
  size (cut x)=wt A*(1-vol x.val)
 cut_left {A} (x:Inds (S.gen.pt A)) (B:R)
   (y:Inds (S.gen.pt (A ⊗ B))) (e:y.val=(BSD.H2.Device.ten _ x.val 0)):
  cut y=(leftCut F (ι.obj (op B)) (cut x)).push
   (F.map (μIso ι (op A) (op B)).hom)
 cut_right (A:R) {B} (x:Inds (S.gen.pt B))
   (y:Inds (S.gen.pt (A ⊗ B))) (e:y.val=(BSD.H2.Device.ten _ 0 x.val)):
  cut y=(rightCut F (ι.obj (op A)) (cut x)).push
   (F.map (μIso ι (op A) (op B)).hom)
 rat_cut {A} (z:Refs S A) (x:Inds (S.gen.pt A)):
  (s.degree (mark z)).Rat (cut x) ↔ S.h x.val≠⊤
 degree_cut {A} (z:Refs S A) (x:Inds (S.gen.pt A)) {r:ℝ} (hx:S.h x.val = ↑r):
  s.degree (mark z) (cut x) =
   ↑(wt A*(-r+z.charge x.val-z.volume))
namespace Assembly
noncomputable instance projection2528L102p1:BsdAux.TypeOf (@catC) := @catC
noncomputable instance projection2528L102p2:BsdAux.TypeOf (@preadd) := @preadd
noncomputable instance projection2528L102p3:BsdAux.TypeOf (@sums) := @sums
noncomputable instance projection2528L102p4:BsdAux.TypeOf (@monC) := @monC
noncomputable instance projection2528L102p5:BsdAux.TypeOf (@symC) := @symC
noncomputable instance projection2528L102p6:BsdAux.TypeOf (@monAdd) := @monAdd
noncomputable instance projection2528L102p7:BsdAux.TypeOf (@addι) := @addι
noncomputable instance projection2528L102p8:BsdAux.TypeOf (@braidι) := @braidι
noncomputable instance projection2528L102p9:BsdAux.TypeOf (@catG) := @catG
noncomputable instance projection2528L102p10:BsdAux.TypeOf (@ab) := @ab
noncomputable instance projection2528L102p11:BsdAux.TypeOf (@lenG) := @lenG
noncomputable instance projection2528L102p12:BsdAux.TypeOf (@complete) := @complete
noncomputable instance projection2528L102p13:BsdAux.TypeOf (@monG) := @monG
noncomputable instance projection2528L102p14:BsdAux.TypeOf (@symG) := @symG
noncomputable instance projection2528L102p15:BsdAux.TypeOf (@tex) := @tex
noncomputable instance projection2528L102p16:BsdAux.TypeOf (@mult) := @mult
noncomputable instance projection2528L102p17:BsdAux.TypeOf (@addF) := @addF
noncomputable instance projection2528L102p18:BsdAux.TypeOf (@braidF) := @braidF
variable {S} (a:Assembly S) {A B:R}
abbrev E:Rᵒᵖ ⥤ a.G:=a.ι ⋙ a.F
lemma cut_le_cut (x y:Inds (S.gen.pt A)):
  a.cut x≤a.cut y ↔ y.val≤x.val:=by
 rw [← Raw.carry_id,a.carry_iff y _ x]
 rw [op_id,a.ι.map_id,a.F.map_id,Subobject.MapsTo.id_iff]
lemma cut_zero (x:Inds (S.gen.pt A)) (e:x.val=0):a.cut x=⊤:=by
 refine eq_top_iff.mpr ?_
 obtain ⟨y,hy⟩:=(a.cut (A:=A)).surjective ⊤
 rw [← hy,cut_le_cut,e]
 exact y.isInd.nonneg
lemma cut_one (x:Inds (S.gen.pt A)) (e:x.val=shift 1 0):a.cut x=⊥:=by
 refine eq_bot_iff.mpr ?_
 obtain ⟨y,hy⟩:=(a.cut (A:=A)).surjective ⊥
 rw [← hy,cut_le_cut,e]
 exact y.isInd.le
lemma cut_inf (x y z:Inds (S.gen.pt A)) (e:z.val=x.val⊓y.val):
  a.cut z=a.cut x⊔a.cut y:=by
 apply eq_of_forall_ge_iff
 intro u
 obtain ⟨w,rfl⟩:=a.cut.surjective u
 rw [sup_le_iff,cut_le_cut,cut_le_cut,cut_le_cut,e,le_inf_iff]
lemma cut_sup (x y z:Inds (S.gen.pt A)) (e:z.val=x.val⊔y.val):
  a.cut z=a.cut x⊓a.cut y:=by
 apply eq_of_forall_le_iff
 intro u
 obtain ⟨w,rfl⟩:=a.cut.surjective u
 rw [le_inf_iff,cut_le_cut,cut_le_cut,cut_le_cut,e,sup_le_iff]
lemma cut_act (i:A ≅ B) (x:Inds (S.gen.pt A)) (y:Inds (S.gen.pt B))
  (e:y.val=(BSD.H2.Device.act _ i x.val)):
  a.cut y=(a.cut x).push (a.F.map (a.ι.map i.inv.op)):=by
 have hh:(a.cut y).MapsTo (a.F.map (a.ι.map i.hom.op)) (a.cut x):=
  (a.carry_iff ..).mp (by rw [e]; exact (Raw.trans ..).hom)
 apply le_antisymm
 · refine le_trans ?_ (Subobject.push_mono _ hh.push_le)
   rw [← Subobject.push_comp, ← a.F.map_comp, ← a.ι.map_comp, ← op_comp,
    i.inv_hom_id,op_id,a.ι.map_id,a.F.map_id,Subobject.push_id]
 · exact ((a.carry_iff y i.inv x).mp (by rw [e]; exact (Raw.trans ..).inv)).push_le
lemma cut_blk {T:R} (d:SumFrame A B T) (x:Inds (S.gen.pt A))
  (y:Inds (S.gen.pt B)) (z:Inds (S.gen.pt T)) (e:z.val=(BSD.H2.Raw.blk _ d x.val y.val)):
  a.cut z=(a.cut x).push (a.F.map (a.ι.map d.fst.op)) ⊔
   (a.cut y).push (a.F.map (a.ι.map d.snd.op)):=by
 have h:S.gen.pred.Split d x.val y.val z.val:=e.symm ▸ Raw.split ..
 refine le_antisymm ?_ (sup_le ((a.carry_iff z d.fst x).mp h.fst).push_le
  ((a.carry_iff z d.snd y).mp h.snd).push_le)
 rw [← Subobject.MapsTo.id_iff, ← a.F.map_id, ← a.ι.map_id, ← op_id, ← d.total,op_add,
  a.ι.map_add,a.F.map_add,op_comp,op_comp,a.ι.map_comp,a.ι.map_comp,
  a.F.map_comp,a.F.map_comp]
 exact (((a.carry_iff ..).mp h.inl).comp (show Subobject.MapsTo .. from le_sup_left)).add
  (((a.carry_iff ..).mp h.inr).comp (show Subobject.MapsTo .. from le_sup_right))
private lemma zero_ind:IsInd (0:S.gen.pt A):=
 ⟨le_rfl,le_shift_self zero_le_one _,by simp⟩
lemma len_F (A:R):len (a.F.obj (a.ι.obj (op A)))=wt A:=by
 let x:Inds (S.gen.pt A):=⟨0,zero_ind⟩
 have hx:x.val=0:=rfl
 rw [← size_top, ← a.cut_zero x hx,size_cut,hx,vol_zero,sub_zero,mul_one]
lemma degree_top (z:Refs S A):
  a.s.degree (a.mark z) ⊤ = ↑(wt A * -z.volume):=by
 let x:Inds (S.gen.pt A):=⟨0,zero_ind⟩
 have hx:x.val=0:=rfl
 rw [← a.cut_zero x hx,a.degree_cut (r:=0),hx,Refs.charge_zero]
 · simp
 · rw [hx,HSystem.h_zero,WithTop.coe_zero]
lemma degree_zero (x:Inds (S.gen.pt A)) {r:ℝ} (hx:S.h x.val = ↑r):
  a.s.degree (a.mark 0) (a.cut x) = ↑(wt A * -r):=by
 rw [degree_cut _ _ _ hx]
 simp
lemma degree_vs_zero (z:Refs S A) (x:Inds (S.gen.pt A)):
  a.s.degree (a.mark z) (a.cut x)=a.s.degree (a.mark 0) (a.cut x) +
   ↑(wt A*(z.charge x.val-z.volume)):=by
 cases e:S.h x.val with
 | top =>
   have h (u:Refs S A):a.s.degree (a.mark u) (a.cut x)=⊥:=
    not_ne_iff.mp (fun hu => (a.rat_cut u x).mp hu e)
   simp only [h,WithBot.bot_add]
 | coe r =>
   rw [a.degree_cut z x e,a.degree_zero x e, ← WithBot.coe_add]
   congr 1
   ring
end Assembly
end CurveBSD.BSD.H.Bundles
end
section
open Filter
namespace CurveBSD.BSD.H.Model
open Ink P2 Count Filter Topology MeasureTheory Set
variable {σ:Scale} {p:Nat.Primes} {D E:CountCat σ}
def normalizer (σ:Scale) (n:ℕ):ℝ:=σ.k n*σ.s n
lemma normalizer_pos (σ:Scale) (n:ℕ):0<normalizer σ n:=
 mul_pos (by exact_mod_cast σ.k_pos n) (σ.s_pos n)
lemma normalizer_limit (D:CountCat σ):
  Tendsto (fun n => Real.log (Nat.card (D n))*σ.k n/normalizer σ n)
   σ.f (𝓝 D.weight.toReal):=by
 refine (tendsto_rate_real (a:=fun n => Nat.card (D n)) D.bounded).congr fun n => ?_
 have h:(σ.k n:ℝ)≠0:=by exact_mod_cast (σ.k_pos n).ne'
 unfold normalizer
 field_simp
namespace Trace
variable (f g:Trace p D)
def cost:=limUnder σ.f (fun n => (f.val n).cost (σ.k n)/normalizer σ n)
lemma cost_limit:
  Tendsto (fun n => (f.val n).cost (σ.k n)/normalizer σ n) σ.f (𝓝 f.cost):=by
 obtain ⟨t,ht,h⟩:=f.exists_cap
 have hb:=((normalizer_limit D).mul_const t).eventually
  (ge_mem_nhds (lt_add_one (D.weight.toReal*t)))
 have he : ∀ᶠ n in σ.u,(f.val n).cost (σ.k n)/normalizer σ n∈Icc 0 (D.weight.toReal*t+1):=by
  filter_upwards [h,hb] with n hn hb
  refine ⟨div_nonneg (Profile.cost_nonneg ..) (normalizer_pos ..).le,le_trans ?_ hb⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hn.cost_le (f.dies n) (Nat.cast_nonneg _) ht) (normalizer_pos ..).le
 apply tendsto_nhds_limUnder
 obtain ⟨x,_,hx⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=D.weight.toReal*t+1)).ultrafilter_le_nhds
  (σ.u.map (fun n => (f.val n).cost (σ.k n)/normalizer σ n))
  (le_principal_iff.mpr he)
 exact ⟨x,hx⟩
lemma cost_comp_of_surj (h : ∀ n,Dies p (E n)) {e : ∀ n,E n →+ D n}
  (he : ∀ n,Function.Surjective (e n)):(f.comp h e).cost=f.cost:=
 tendsto_nhds_unique (f.comp h e).cost_limit (f.cost_limit.congr fun n =>
  congrArg (· / _) ((f.val n).cost_comp_of_surj _ (he n)).symm)
lemma cost_shift {t} (ht:0≤t):
  (f.shift t).cost=D.weight.toReal*t+f.cost:=by
 refine tendsto_nhds_unique (f.shift t).cost_limit
  ((((normalizer_limit D).mul_const _).add f.cost_limit).congr fun n => ?_)
 rw [div_mul_eq_mul_div, ← add_div]
 exact congrArg (· / _) ((f.val n).cost_shift (f.dies n) (Nat.cast_nonneg _) ht).symm
lemma cost_full (h : ∀ n,Dies p (D n)) {t} (ht:0≤t):
  (full h t).cost=D.weight.toReal*t:=by
 refine tendsto_nhds_unique (full h t).cost_limit
  (((normalizer_limit D).mul_const _).congr fun n => ?_)
 rw [div_mul_eq_mul_div]
 exact congrArg (· / _) (Profile.cost_full (h n) (Nat.cast_nonneg _) ht).symm
def Forces:Prop := ∀ᶠ n in σ.f, ∀ r∈belt p,f.ker n r≤g.ker n r
def Matches:Prop := ∀ᶠ n in σ.f, ∀ r∈belt p,f.ker n r=g.ker n r
section
variable {f g} {a b:Trace p D}
lemma Forces.cost_le (h:f.Forces g):g.cost≤f.cost:=
 le_of_tendsto_of_tendsto g.cost_limit f.cost_limit <|
  Eventually.mono h fun _ hn => div_le_div_of_nonneg_right
   (Profile.cost_le _ _ _ hn) (normalizer_pos ..).le
lemma Matches.refl (f:Trace p D):f.Matches f:=Eventually.of_forall fun _ _ _ => rfl
lemma Matches.symm (h:Matches f g):Matches g f:=
 Eventually.mono h fun _ hn r hr => (hn r hr).symm
lemma Matches.forces (h:Matches f g):f.Forces g:=
 Eventually.mono h fun _ hn r hr => (hn r hr).le
lemma Matches.cost_eq (h:Matches f g):f.cost=g.cost:=
 h.symm.forces.cost_le.antisymm h.forces.cost_le
lemma Cap.forces {t} (h:f.Cap t):(full f.dies t).Forces f:=by
 filter_upwards [h] with n hn r hr
 rw [ker_full _ _ _ hr]
 exact hn.slide (Nat.cast_nonneg _) hr
lemma Matches.concat (h:f.Matches a) (k:g.Matches b):
  Matches (f.concat g) (a.concat b):=by
 filter_upwards [h,k] with n hn kn r hr
 rw [ker_concat,ker_concat,hn r hr,kn r hr]
end
lemma concat_comm:(f.concat g).Matches (g.concat f):=
 Eventually.of_forall fun _ _ _ => by rw [ker_concat,ker_concat,inf_comm]
lemma shift_zero:(f.shift 0).Matches f:=
 Eventually.of_forall fun _ _ hr => by rw [ker_shift _ _ _ hr,mul_zero,slide_zero]
lemma shift_add {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
  (f.shift (s+t)).Matches ((f.shift t).shift s):=
 Eventually.of_forall fun n _ hr => by
  have hm:=mul_nonneg (Nat.cast_nonneg (σ.k n)) (belt_pos p hr).le
  rw [ker_shift _ _ _ hr,ker_shift _ _ _ hr,ker_shift _ _ _ hr,mul_add,
   slide_add (mul_nonneg hm hs) (mul_nonneg hm ht)]
lemma shift_concat (t):((f.shift t).concat (g.shift t)).Matches ((f.concat g).shift t):=
 Eventually.of_forall fun _ _ hr => by
  rw [ker_concat,ker_shift _ _ _ hr,ker_shift _ _ _ hr,ker_shift _ _ _ hr,
   ker_concat,slide_inf (Bits.regular (f.dies _) _)]
def damage:=(g.concat f).cost-g.cost
lemma damage_swap:f.damage g=g.damage f+(f.cost-g.cost):=by
 rw [damage,damage,(g.concat_comm f).cost_eq]
 ring
lemma damage_shift {t} (ht:0≤t):(f.shift t).damage (g.shift t)=f.damage g:=by
 rw [damage,(g.shift_concat f t).cost_eq,cost_shift _ ht,cost_shift _ ht,damage]
 ring
variable {f g} in
lemma Matches.damage_eq {a b} (h:f.Matches a) (k:g.Matches b):
  f.damage g=a.damage b:=by
 rw [damage,(k.concat h).cost_eq,k.cost_eq,damage]
def gap (t:ℝ):=f.damage (g.shift t)
lemma gap_zero:f.gap g 0=f.damage g:=(Matches.refl f).damage_eq g.shift_zero
variable {f g} in
lemma Forces.gap_zero (h:g.Forces f) (t:ℝ):f.gap g t=0:=by
 suffices Matches ((g.shift t).concat f) (g.shift t) by rw [gap,damage,this.cost_eq,sub_self]
 filter_upwards [h] with n hn r hr
 rw [ker_concat,ker_shift _ _ _ hr]
 exact inf_eq_left.mpr ((slide_le ..).trans (hn r hr))
lemma gap_limit (t:ℝ):
  Tendsto (fun n => (f.val n).gap (g.val n) (σ.k n) t/normalizer σ n)
   σ.f (𝓝 (f.gap g t)):=
 (((g.shift t).concat f).cost_limit.sub (g.shift t).cost_limit).congr fun n => by
  rw [← sub_div,Profile.gap_cost _ _ (f.dies n) (Nat.cast_nonneg _)]
  rfl
private lemma declines_stage (n:ℕ):
  Declines (Real.log (Nat.card (D n))*σ.k n/normalizer σ n)
   (fun t => (f.val n).gap (g.val n) (σ.k n) t/normalizer σ n):=by
 intro s t hs hst
 obtain ⟨a,b⟩:=Profile.declines (f.val n) (g.val n) (f.dies n) (Nat.cast_nonneg (σ.k n)) hs hst
 rw [div_mul_eq_mul_div, ← add_div]
 exact ⟨div_le_div_of_nonneg_right a (normalizer_pos ..).le,
  div_le_div_of_nonneg_right b (normalizer_pos ..).le⟩
lemma declines:Declines D.weight.toReal (f.gap g):=
 Declines.lim (normalizer_limit D) (Eventually.of_forall (declines_stage f g))
  (fun t _ => f.gap_limit g t)
variable {f} in
lemma Cap.gap_zero {s t : ℝ} (h : f.Cap s) (hs : 0 ≤ s) (ht : s ≤ t) : f.gap g t = 0 :=
 tendsto_nhds_unique_of_eventuallyEq (f.gap_limit g t) tendsto_const_nhds
  (Eventually.mono h fun _ hn => by
   dsimp only; rw [Profile.gap_vanish _ _ (Nat.cast_nonneg _) hn hs ht,zero_div])
lemma integrable:IntegrableOn (f.gap g) (Ici 0):=
 let ⟨_,hs,h⟩:=f.exists_cap
 (f.declines g).integrable hs fun _ ht => h.gap_zero g hs ht
private lemma integral_limit:
  Tendsto (fun n => ∫ t in Ici 0,(f.val n).gap (g.val n) (σ.k n) t/normalizer σ n)
   σ.f (𝓝 (∫ t in Ici 0,f.gap g t)):=
 let ⟨_,hs,h⟩:=f.exists_cap
 Declines.integral_lim (normalizer_limit D) (Eventually.of_forall (declines_stage f g))
  (fun t _ => f.gap_limit g t) hs (Eventually.mono h fun _ hn _ ht => by
   rw [Profile.gap_vanish _ _ (Nat.cast_nonneg _) hn hs ht,zero_div])
def energy:=area (f.gap g) (g.gap f)
lemma energy_limit:
  Tendsto (fun n => (f.val n).energy (g.val n) (σ.k n)/normalizer σ n)
   σ.f (𝓝 (f.energy g)):=by
 refine (((integral_limit f g).add (integral_limit g f)).const_mul 2).congr fun n => ?_
 rw [integral_div,integral_div,← add_div,← mul_div_assoc]
 rfl
variable {f g} in
lemma Matches.energy_zero (h:f.Matches g):f.energy g=0:=by
 simp [energy,area,h.forces.gap_zero,h.symm.forces.gap_zero]
@[simp] lemma energy_self:f.energy f=0:=(Matches.refl f).energy_zero
lemma energy_comm:f.energy g=g.energy f:=by simp [energy,area,add_comm]
lemma energy_shift {s : ℝ} (hs : 0 ≤ s) :
  (f.shift s).energy g =
   f.energy g+2*s*(f.cost-g.cost)+D.weight.toReal*s^2:=by
 apply area_shift (g.integrable f) ((f.shift s).integrable g) hs
 · intro t ht
   rw [gap,(Matches.refl _).damage_eq (g.shift_add hs ht),damage_shift _ _ hs,gap]
 · intro t ht
   rw [gap,gap,add_comm s t,(Matches.refl _).damage_eq (f.shift_add ht hs)]
 · intro t ht hts
   have h:(f.shift s).Matches ((f.shift t).shift (s-t)):=by
    simpa using f.shift_add (sub_nonneg.mpr hts) ht
   rw [gap,gap,h.damage_eq (.refl _),damage_shift _ _ (sub_nonneg.mpr hts),
    damage_swap,cost_shift _ ht]
   ring
lemma energy_shift_both {s : ℝ} (hs : 0 ≤ s) :
  (f.shift s).energy (g.shift s)=f.energy g:=by
 rw [energy_shift _ _ hs,energy_comm f,energy_shift _ _ hs,energy_comm g,
  cost_shift _ hs]
 ring
lemma graph {S:CountCat σ}
  (h:g.Forces f) (hE : ∀ n,Dies p (E n)) (hS : ∀ n,Dies p (S n))
  (e : ∀ n,E n →+ D n) (d : ∀ n,S n →+ E n) (u : ∀ n,S n →+ D n):
  (((f.comp hE e).comp hS d).concat (g.comp hS u)).Matches
   ((f.comp hS (fun n => (e n).comp (d n)+u n)).concat (g.comp hS u)):=by
 filter_upwards [h] with n h r hr
 ext
 simp only [ker_comp,ker_concat,Bits.map_add_hom,Bits.map_comp,Submodule.mem_inf,
  Submodule.mem_comap,LinearMap.add_apply,LinearMap.comp_apply]
 exact and_congr_left fun hx => (Submodule.add_mem_iff_left _ (h r hr hx)).symm
end CurveBSD.BSD.H.Model.Trace
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry
variable {K:Type} [Field K]
namespace Sch
variable {X Y Z:Sch K}
namespace ClosedCondition
variable {P:X.PtPred} (h:ClosedCondition P)
include h
variable [AlgebraicGeometry.IsIntegral X.scheme.left]
lemma of_eta (he:P X.eta) {S:Type} [CommRing S] {f:K →+* S} (x:X.pt f):P x:=by
 obtain ⟨w,hw⟩:=(h.range_app _).mpr he
 have:=sd_of_comp (h.locus.ofPt w) h.ι (by
  rw [ofPt_comp,hw]
  exact (prop_probe_iff (@IsSchemeTheoreticallyDominant) _).mp
   (IsSchemeTheoreticallyDominant.of_isDominant _))
 have:=isIso_of_sd h.ι
 apply (h.range_app _).mp
 exact ⟨(inv h.ι).app f x,congrArg (fun u => u.app f x) (IsIso.inv_hom_id h.ι)⟩
lemma of_infinitesimal [LocallyOfFiniteType X.scheme.hom] (o:X.Const)
  (hinf : ∀ (S:Test K) (y:X.pt S.ι) (I:Ideal S),IsNilpotent I →
   X.map (Ideal.Quotient.mk I) rfl y=o.app ((Ideal.Quotient.mk I).comp S.ι) → P y)
  {T:Type} [CommRing T] {f:K →+* T} (x:X.pt f):P x:=by
 obtain ⟨c,hc⟩:=X.exists_affChart_contains o.value
 let e:=c.lift hc
 have:=e.domain_nontrivial
 have:IsNoetherianRing c.S:=by
  let:=c.a.toAlgebra
  have:Algebra.FiniteType K c.S:=c.finiteType
  exact Algebra.FiniteType.isNoetherianRing K _
 obtain ⟨J,w⟩:=h c.pt
 let m:=RingHom.ker e
 apply h.of_eta _ x
 suffices j:J ≤ ⨅ n:ℕ,m^n by
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top e)] at j
  have p:=(w (.id c.S)).mpr (j.trans bot_le)
  rw [map_id] at p
  rw [← c.map_toFF]
  exact h.map p _ _
 refine le_iInf fun n => ?_
 let a:=Ideal.Quotient.mk (m^n)
 let I:=m.map a
 suffices hy:P (X.map a rfl c.pt) by
  simpa [a,Ideal.mk_ker] using (w a).mp hy
 refine hinf (.of (a.comp c.a)) _ I ⟨n,?_⟩ ?_
 · exact (Ideal.map_pow ..).symm.trans (Ideal.map_quotient_self _)
 · let b:=Ideal.Quotient.mk I
   let g:=b.comp (a.comp c.a)
   have q:b.comp a=g.comp e:=RingHom.ext fun r => by
    change b (a r)=b (a (c.a (e r)))
    rw [← sub_eq_zero,← map_sub,← map_sub]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem a (show _∈m from ?_))
    exact RingHom.mem_ker.mpr (by rw [map_sub,sub_eq_zero]; exact
     (DFunLike.congr_fun (c.lift_a hc) (e r)).symm)
   refine Eq.trans ?_ ((congrArg (X.map (f:=.id K) (g:=g) g rfl) (c.map_lift hc)).trans (o.naturality g rfl))
   rw [X.map_map,X.map_map]
   congr 1
end ClosedCondition
lemma SeeSaw.cube
  [AlgebraicGeometry.IsIntegral (Y.prod Z).scheme.left]
  [LocallyOfFiniteType (Y.prod Z).scheme.hom]
  (hx:X.SeeSaw) (hy:Y.OnlyScalars)
  (p:(X.prod (Y.prod Z)).Pics)
  (a:X.Const) (b:Y.Const) (c:Z.Const)
  (ha:(a.left (Y.prod Z)).pullCls p=0)
  (hb:(cross (𝟙 X) (b.left Z)).pullCls p=0)
  (hc:(cross (𝟙 X) (c.right Y)).pullCls p=0):p=0:=by
 have:=hx.proper
 obtain ⟨H⟩:=SingleCover.nonempty X
 let o:(Y.prod Z).Const:=⟨fun f => (b.app f,c.app f),
  fun i e => Prod.ext (b.naturality i e) (c.naturality i e)⟩
 induction p using Pics.induction with
 | _ M =>
 refine (hx.trivial_iff ha).mpr (fun t => ClosedCondition.of_infinitesimal
  (X:=Y.prod Z) (P:=fun t => X.sliceCls t M.cl=0) (hx.closed ha) o ?_ t)
 rintro S ⟨y,z⟩ I hI e
 let C:=Const.ofPoint z
 let N:=(M.bc S.ι).pull (cross (𝟙 (X.bc S.ι)) (C.right (Y.bc S.ι)))
 refine nilFamily H hx.scalars (hy.bc S.ι) hI (p:=N.cl) ?_ (o:=b.bc S.ι) ?_
  (Const.ofPoint y)
 · let q:=Ideal.Quotient.mk I
   let f:=q.comp S.ι
   have r:C.bc q=c.bc f:=Const.ext (congrArg Prod.snd e)
   change ((M.bc f).pull (cross (𝟙 (X.bc f)) ((C.bc q).right (Y.bc f)))).cl=0
   rw [r]
   exact (congrArg ((X.prod Y).bcCls f) hc).trans (map_zero _)
 · exact (congrArg (C.right (X.bc S.ι)).pullCls
    ((congrArg ((X.prod Z).bcCls S.ι) hb).trans (map_zero _))).trans (map_zero _)
end Sch
namespace GS
def originConst {R:Type} [CommRing R] (G:GS R):G.space.Const:=
 ⟨fun f => (0:G.pt f),fun i e => (G.map i e).map_zero⟩
open Var Rows
variable {G H:GS K}
lemma hPrimitive_of_normalized
  [AlgebraicGeometry.IsIntegral (G.space.prod H.space).scheme.left]
  [LocallyOfFiniteType (G.space.prod H.space).scheme.hom]
  (h:G.space.SeeSaw) (p:(G.space.prod H.space).Pics)
  (l : ∀ {X:Sch K} (c:H.Var X),pairCls (0:G.Var X) c p=0)
  (r : ∀ {X:Sch K} (a:G.Var X),pairCls a (0:H.Var X) p=0):
  G.HPrimitive H p:=by
 apply HPrimitive.of_rows
 rw [← sub_eq_zero]
 apply h.cube h.scalars _ G.originConst G.originConst H.originConst
 · rw [show G.originConst.left _=lift 0 (Var.fst G H.space) (Var.snd _ H) from rfl]
   simp [l]
 · rw [show Sch.cross (𝟙 _) (G.originConst.left _) =
    lift (Var.fst G H.space) 0 (Var.snd _ H) from rfl]
   simp [l]
 · rw [show Sch.cross (𝟙 _) (H.originConst.right _) =
    lift (Var.fst G G.space) (Var.snd _ G) (0:H.Var _) from rfl]
   simp [r]
end GS
namespace AV
open GS Var
variable (A B:AV K)
lemma hPrimitive_of_normalized_saw
  (h:A.space.SeeSaw) (p:(A.space.prod B.space).Pics)
  (l : ∀ {X:Sch K} (c:B.Var X),pairCls (0:A.Var X) c p=0)
  (r : ∀ {X:Sch K} (a:A.Var X),pairCls a (0:B.Var X) p=0):
  A.HPrimitive B.toGS p:=by
 have gm := @GS.IsAV.onModel K _ (A.prod B).toGS (A.prod B).isAV (A.prod B).model
 haveI:GeometricallyIntegral (A.prod B).scheme.hom:=gm.2.2
 haveI:IsProper (A.prod B).scheme.hom:=gm.2.1
 have:AlgebraicGeometry.IsIntegral (A.space.prod B.space).scheme.left:=
  (GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (A.prod B).scheme.hom:AlgebraicGeometry.IsIntegral (A.prod B).scheme.left)
 have:LocallyOfFiniteType (A.space.prod B.space).scheme.hom:=
  inferInstanceAs (LocallyOfFiniteType (A.prod B).scheme.hom)
 exact hPrimitive_of_normalized h p l r
lemma cubical_saw (h:A.space.SeeSaw) (p:A.space.Pics):A.Cubical p:=
 A.hPrimitive_of_normalized_saw A h _
  (fun c => by rw [pair_cross_symm,pair_cross_zero])
  (fun a => pair_cross_zero _ a)
end AV
variable {R S:Type} [CommRing R] [CommRing S]
namespace GS
variable {G H:GS R} {p:(G.space.prod H.space).Pics}
open Var
def atCls (G H:GS R) (y:H.pts R):=pairCls (gen G) (const y)
def BiPrimitive.eval (h:G.BiPrimitive H p):H.pts R →+ G.space.Pics:=
 AddMonoidHom.mk' (fun y => G.atCls H y p)
  (fun _ _ => by simp only [atCls,map_add,h.right_add])
end GS
open GS Var
namespace GS
variable [IsLocalRing R] {G:GS R} {X:Sch R} {p:G.space.Pics}
lemma const_pullCls (y:G.pts R):
  (const (X:=X) y).pullCls p=0:=by
 induction p using Sch.Pics.induction with
 | _ M =>
 let u:X ⟶ Sch.spec (.id R):=⟨fun f _ => ⟨f,rfl⟩,fun _ h _ => Subtype.ext h.symm⟩
 exact ((M.trivializeOfPt y Classical.ofNonempty).pull u).cl
lemma zero_pullCls_local:
  (0:G.Var X).pullCls p=0:=by simpa using const_pullCls (X:=X) (p:=p) 0
lemma at_cross_local (y:G.pts R):
  G.atCls G y (G.crossCls p)=(G.translate y).pullCls p-p:=by
 rw [atCls,pair_cross,gen_pullCls,const_pullCls,zero_pullCls_local,sub_zero,add_zero]
 rfl
lemma Cubical.translate_add_neg (h:G.Cubical p) (y:G.pts R):
  (G.translate y).pullCls p+(G.translate (-y)).pullCls p=p+p:=by
 have e:G.atCls G (-y) (G.crossCls p) = -G.atCls G y (G.crossCls p):=
  map_neg h.biPrimitive.eval y
 rw [at_cross_local,at_cross_local] at e
 linear_combination (norm:=abel) e
lemma Cubical.diagonal_cross (h:G.Cubical p):
  pairCls (gen G) (gen G) (G.crossCls p) =
   p+(-𝟙 G).space.pullCls p:=by
 rw [h.diagonal,gen_pullCls,zero_pullCls_local,smul_zero,sub_zero]
 rfl
end GS
end CurveBSD.BSD.Common
end
end
namespace CurveBSD.BSD.P7
open SharedCat
universe u
def TransportBound (p:Plan) (n:ℕ) (h ε:ℝ):Prop:=
 ∀ {Y Z:Type} [Fintype Y] [Fintype Z]
  {X:Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {s:Source p n Y}
  {g:Bip (Fin p.N) (Fin 2) Y Z (p.farErr n)}
  (_:Far s g)
  (D:Diagram g X)
  (A:Arena X (p.Strings n) (p.score n)) (t:ℝ), |t| ≤ h →
  |cost h t (A.bySide h D.S (fun y => (s.initial y).fst)) -
   cost h t (A.bySide h D.S (fun y => (s.finish y).fst))| ≤ ε
noncomputable section
variable {X:Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Ω:Type} {n:ℝ}
variable {I J Y Z:Type} [Fintype Y] [Fintype Z] {δ:ℝ} {g:Bip I J Y Z δ}
def Diagram.edges (D:Diagram g X) (i:I) (j:J) (x:Y×Z):=
 D.E (i,x.1) (j,x.2)
def Arena.edgeCost [Fintype I] (A:Arena X Ω n) (h t:ℝ) (D:Diagram g X) (j:J)
  (o:I×Y → Obs Ω):=
 cost h t (A.bySide h (fun y:I×(Y×Z) => D.edges y.1 j y.2) (fun y => o (y.1,y.2.1)))
end
def ShearBound (p:Plan) (n:ℕ) (h ε:ℝ):Prop:=
 ∀ {Y Z:Type} [Fintype Y] [Fintype Z]
  {X:Type u} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {s:Source p n Y}
  {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
  (G:Near s g)
  (D:Diagram g X)
  (A:Arena X (p.Strings n) (p.score n)) (t:ℝ), |t| ≤ h →
  |cost h t (A.bySide h D.S (fun y => (s.finish y).fst)) -
   cost h t (A.bySide h D.S (fun y => (s.reference y).fst))| ≤ ε ∧
  |A.edgeCost h t D 0 (fun y => (s.reference y).fst) -
   A.edgeCost h t D 0 (fun y => (G.ideal y).fst)| ≤ ε
end CurveBSD.BSD.P7
noncomputable section
namespace CurveBSD
section
namespace BSD.H.Restrict
open Real SharedCat P2 Primary
variable {ι:Type} [Fintype ι] {r:Round ι}
namespace Round.Ready
variable (hr:r.Ready)
include hr
lemma four_L:4≤r.L:=(by norm_num:(4:ℝ)≤1000).trans hr.thousand_L
lemma D_L:(r.D:ℝ)≤r.L:=(le_add_of_nonneg_right (by norm_num:(0:ℝ)≤2)).trans hr.D_up
lemma floor_pos:0<1/(r.N:ℝ):=one_div_pos.mpr hr.N_pos
lemma floor_small:1/(r.N:ℝ)≤(1000:ℝ)⁻¹:=
 hr.one_div_fee.trans (hr.fee_le.trans hr.ε_small)
lemma floor_W:1/(r.N:ℝ)≤r.W:=
 (one_div_le_one_div_of_le hr.L_pos hr.L_N').trans hr.W_lo
lemma wide_floor:1/(r.N:ℝ)^4≤1/r.N:=
 one_div_le_one_div_of_le hr.N_pos (le_self_pow₀ hr.one_le_N (by decide))
lemma wide_half:1/(r.N:ℝ)^4≤(1/r.N)/2:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.toOk.positiveRound
 have a:=hr.two_le_L
 have b:=hr.L_N'
 have c:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c ⊢
 linear_combination a+b+2*c
lemma room:r.L^10/r.N≤r.fee:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.toOk.positiveRound
 have:=hr.fee_pos
 have a:=hr.asym
 have b:=hr.L_N
 have c:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c ⊢
 linarith only [a,b,c]
lemma slope_small:r.L*(1/(r.N:ℝ))≤1 / √r.N:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.toOk.positiveRound
 have a:=hr.L_N
 have b:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b ⊢
 linarith only [a,b]
lemma quarter:r.L/r.N≤r.fee/4:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.toOk.positiveRound
 have:=hr.fee_pos
 have a:=hr.four_L
 have b:=hr.room
 have c:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c ⊢
 linarith only [a,b,c]
lemma quarter_floor:1/(r.N:ℝ)≤r.fee/4:=
 (div_le_div_of_nonneg_right hr.one_le_L hr.N_pos.le).trans hr.quarter
lemma qpos:0<1-r.fee/4:=by linarith only [hr.less_fee]
variable (s:Stage r)
lemma zone_len:2*s.ℓ≤1/r.N:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have a:=hr.ℓ_hi s
 have b:=hr.L_N
 have c:=hr.one_le_L
 have d:=hr.two_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d ⊢
 linarith only [a,b,c,d]
lemma zone_loss:4*s.ℓ≤(r.fee/4)*(1/r.N):=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have:=hr.fee_pos
 have a:=hr.ℓ_hi s
 have b:=hr.room
 have d:=hr.four_L
 have e:=hr.one_le_L
 have f:=hr.L_N
 have g:=hr.asym
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 have f:=Real.log_le_log (by with_reducible_and_instances positivity) f
 have g:=Real.log_le_log (by with_reducible_and_instances positivity) g
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b d e f g ⊢
 linarith only [a,b,d,e,f,g]
lemma age_floor:s.h≤1/r.N:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have a:=hr.h_hi s
 have b:=hr.L_N
 have c:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c ⊢
 linarith only [a,b,c]
lemma box_thin : s.h ≤ s.ℓ / √r.N := hr.thin s
lemma wide_age : 1/(r.N:ℝ)^4 ≤ s.h := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have a:=hr.h_lo s
 have b:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b ⊢
 linarith only [a,b]
lemma wide_len : 1/(r.N:ℝ)^4 ≤ s.ℓ := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have a:=hr.ℓ_lo s
 have b:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b ⊢
 linarith only [a,b]
lemma steep (i:ι) : √r.N≤(s.v i)⁻¹:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have:=hr.v_pos s i
 have a:=hr.v_coe_hi s i
 have b:=hr.L_N
 have c:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c ⊢
 linarith only [a,b,c]
lemma small (i:ι):(s.v i)⁻¹*s.h≤1 / √r.N:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have:=hr.v_pos s i
 have a:=hr.v_coe_lo s i
 have b:=hr.h_hi s
 have c:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c ⊢
 linear_combination a+b+c/2
lemma v_tiny (i:ι):s.v i≤r.fee/4:=(hr.v_coe_hi s i).trans hr.quarter
lemma zone_width:s.ℓ≤1/r.N:=
 (le_mul_of_one_le_left s.ℓ_pos.le (by norm_num:(1:ℝ)≤2)).trans (hr.zone_len s)
lemma fits:2*s.ℓ≤0.54:=
 (hr.zone_len s).trans (hr.floor_small.trans (by norm_num))
lemma period:s.ℓ≤0.54:=
 (hr.zone_width s).trans (hr.floor_small.trans (by norm_num))
lemma zone_usable:(1/(r.N:ℝ))*(2*s.ℓ)≤r.W:=
 (mul_le_of_le_one_right hr.floor_pos.le ((hr.fits s).trans (by norm_num))).trans hr.floor_W
lemma width_fee {k:ι → ℝ} (hk : ∀ i,k i≤r.L):
  s.h/(1/r.N) + ∑ i,k i*s.v i≤r.fee:=by
 calc
  _≤(r.L*(r.L/r.N)) + ∑ _i:ι,r.L*(r.L/r.N):=by
   apply add_le_add
   · obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
     have a:=hr.h_hi s
     have b:=hr.one_le_L
     refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
     have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
     have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
     simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b ⊢
     linear_combination a+2*b
   · exact Finset.sum_le_sum fun i _ => mul_le_mul (hk i) (hr.v_coe_hi s i)
      (hr.v_pos s i).le hr.L_pos.le
  _=r.D*(r.L*(r.L/r.N)):=by
   simp [D,Nat.card_eq_fintype_card,add_mul,add_comm]
  _≤_:=by
   apply le_trans _ hr.room
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.toOk.positiveRound
   have:(0:ℝ)<r.D:=by exact_mod_cast hr.D_lo
   have a:=hr.D_L
   have b:=hr.one_le_L
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
   have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b ⊢
   linear_combination a+7*b
lemma window_len:1/(r.N:ℝ)^4≤(1-r.ε)*s.ℓ:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have h:1/2≤1-r.ε:=by linarith only [r.ε_le]
 apply le_trans _ (mul_le_mul_of_nonneg_right h s.ℓ_pos.le)
 have b:=hr.two_le_L
 have c:=hr.ℓ_lo s
 have d:=hr.L_N'
 have e:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at b c d e ⊢
 linear_combination b+c+d+e
lemma q_prize : s.q * r.L ≤ s.prize := by
 apply le_trans _ (hr.prize_lb s)
 rw [mul_comm]
 apply mul_le_mul_of_nonneg_right _ (hr.q_pos s).le
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have a:=hr.T_ten s
 have b:=hr.thousand_L
 have c:=hr.L_N'
 have d:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d ⊢
 linarith only [a,b,c,d]
lemma range_big:1000≤Showcase.range ι r.N:=
 hr.thousand_N.trans (le_self_pow₀ hr.one_le_N (by change 500*r.D≠0; have:=hr.D_lo; omega))
lemma band_small:8*(r.A ⊥:ℝ)≤Showcase.range ι r.N:=by
 change 8*((r.N^(200*r.D+4):ℕ):ℝ)≤(r.N:ℝ)^(500*r.D)
 rw [Nat.cast_pow]
 apply (mul_le_mul_of_nonneg_right (le_trans (by norm_num) hr.thousand_N)
  (pow_nonneg hr.N_pos.le _)).trans
 rw [← pow_succ']
 exact pow_le_pow_right₀ hr.one_le_N (by have:=hr.D_lo; omega)
lemma night_bounds (a:r.Band) (y:ℝ) (hy : |y| ≤ s.ℓ):
  let x:=r.nominal a+y
  |x| ≤ Showcase.range ι r.N∧x ≤ -(Showcase.range ι r.N/2):=by
 have ha:(a:ℝ)≤r.A ⊥:=by exact_mod_cast a.isLt.le
 rw [nominal,show (r.N:ℝ)^(500*r.D)=Showcase.range ι r.N from rfl]
 dsimp only
 rw [abs_le]
 constructor
 · constructor <;>
    linarith only [ha,show (0:ℝ)≤a by positivity,abs_le.mp hy,s.ℓ_pos,
     hr.period s,hr.range_big,hr.band_small]
 · linarith only [ha,abs_le.mp hy,s.ℓ_pos,hr.period s,hr.range_big,hr.band_small]
end Round.Ready
end BSD.H.Restrict
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
variable {V:Type} {e:Effects X V} {η:ℝ}
structure Court (r:Round ι) (g:P2.Primary.Layout I X) (w:Showcase I)
  (e:Effects X V) (η:ℝ):Prop extends r.Ready where
 layout:g.Good r.W
 mass:size (⊤:X)=r.W
 tint:I.frac w.star=r.tint
 good:w.Good g e r.W r.N η
 rel:Showcase.rel r.N η≤r.fee/4
namespace Court
variable (hp:Court r g w e η) (s:Stage r)
def zoneBox (hp:Court r g w e η) (s:Stage r):FreqBox:=
 .ofLen (w.zone-s.ℓ) (2*s.ℓ) (1/r.N)
  (mul_pos (by norm_num) s.ℓ_pos) (hp.fits s) hp.floor_pos
@[simp] lemma zone_x:(hp.zoneBox s).x=w.zone-s.ℓ:=rfl
@[simp] lemma zone_len:(hp.zoneBox s).len=2*s.ℓ:=by simp [zoneBox]
@[simp] lemma zone_h:(hp.zoneBox s).h=1/r.N:=rfl
@[simp] lemma zone_y:(hp.zoneBox s).y=w.zone+s.ℓ:=by simp [zoneBox]; ring
lemma zone_fit:(hp.zoneBox s).μ≤r.W:=by
 rw [FreqBox.μ,zone_len,zone_h]; exact hp.zone_usable s
open scoped Classical
def bases (r:Round ι) (w:Showcase I) (S:Finset (P2.Primary.Axis ι)):Finset ℝ:=
 if ⊥∈S then univ.image (fun b => r.nominal b) else {w.zone}
def colors (w:Showcase I) (S:Finset (P2.Primary.Axis ι)) (i:ι):Finset (I.Paint i):=
 if (i:P2.Primary.Axis ι)∈S then w.low i else {w.high i}
def seed (hp:Court r g w e η) (s:Stage r) (p:I.Pattern) (x:ℝ)
  (b:r.Bin) (c:r.Cell):Blob I where
 B := .ofLen (x+(r.center b c-1/2)*s.ℓ) s.ℓ s.h s.ℓ_pos (hp.period s) s.h_pos
 tint:=w.star
 paint:=p
 k:=fun i => (s.v i)⁻¹
def bank (hp:Court r g w e η) (s:Stage r) (S:Finset (P2.Primary.Axis ι)):Bank X where
 set:=
  ((bases r w S ×ˢ Fintype.piFinset (colors w S)) ×ˢ (univ ×ˢ univ)).image
   fun ((x,p),b,c) => g.simplex (hp.seed s p x b c)
 target:=s.prize * ∏ i∈S,s.K i
structure Member (hp:Court r g w e η) (s:Stage r)
  (S:Finset (P2.Primary.Axis ι)) (a:Blob I):Prop extends s.Shape a where
 star:a.tint=w.star
 color : ∀ i,a.paint i∈colors w S i
 center : ∃ x∈bases r w S, ∃ b c,a.B.x=x+(r.center b c-1/2)*s.ℓ
lemma seed_shape (p x b c):s.Shape (hp.seed s p x b c):=
 ⟨rfl,by simp [seed],hp.tint,rfl⟩
variable {S:Finset (P2.Primary.Axis ι)} {a:Blob I}
lemma seed_eq (ha:s.Shape a) (ht:a.tint=w.star) {x b c}
  (hc:a.B.x=x+(r.center b c-1/2)*s.ℓ):
  hp.seed s a.paint x b c=a:=by
 refine Blob.ext ?_ ht.symm rfl ha.slope.symm
 refine FreqBox.ext hc.symm ?_ ha.height.symm
 simp only [seed,FreqBox.ofLen_y, ← hc]
 rw [← ha.len,FreqBox.len,add_sub_cancel]
lemma of_mem {F} (h:F∈(hp.bank s S).set):
  ∃ a,hp.Member s S a∧g.simplex a=F:=by
 obtain ⟨⟨⟨x,p⟩,b,c⟩,hm,rfl⟩:=mem_image.mp h
 obtain ⟨hx,hp'⟩:=mem_product.mp (mem_product.mp hm).1
 exact ⟨hp.seed s p x b c,⟨hp.seed_shape .., rfl,Fintype.mem_piFinset.mp hp',
  x,hx,b,c,rfl⟩,rfl⟩
lemma Member.mem {hp:Court r g w e η} {s:Stage r}
  (ha:hp.Member s S a):g.simplex a∈(hp.bank s S).set:=by
 obtain ⟨x,hx,b,c,hc⟩:=ha.center
 exact mem_image.mpr ⟨((x,a.paint),b,c),mem_product.mpr
  ⟨mem_product.mpr ⟨hx,Fintype.mem_piFinset.mpr ha.color⟩,
   mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,
  congrArg g.simplex (hp.seed_eq s ha.toShape ha.star hc)⟩
lemma target_eq (S):
  (hp.bank s S).target=s.prize * ∏ i∈S,s.K i:=rfl
lemma target_lo (S):s.q*r.L≤(hp.bank s S).target:=by
 rw [target_eq]
 apply (hp.q_prize s).trans
 exact le_mul_of_one_le_right ((mul_pos (hp.q_pos s) hp.L_pos).le.trans (hp.q_prize s))
  (one_le_prod₀ (fun i _ => hp.K_one s i))
lemma target_pos (S):0<(hp.bank s S).target:=
 (mul_pos (hp.q_pos s) hp.L_pos).trans_le (hp.target_lo s S)
lemma target_start:(hp.bank s univ).target=s.advance:=by
 rw [target_eq,Stage.advance]
lemma target_ratio {i} (hi:i∈S):
  (hp.bank s S).target=s.K i*(hp.bank s (S.erase i)).target:=by
 rw [target_eq,target_eq,← mul_prod_erase S _ hi,mul_left_comm]
include hp in
lemma count_lists (S):
  ((bases r w S).card:ℝ) * ∏ i,((colors w S i).card:ℝ) ≤
   (r.L^23)^r.D * ∏ i∈S,s.K i:=by
 let f (i:P2.Primary.Axis ι):ℝ:=r.L^23*(if i∈S then s.K i else 1)
 have yes (i) (h:i∈S):2*(r.A i:ℝ)≤f i:=by
  simp only [f,h,ite_true]
  have h1:(r.A i:ℝ)≤r.L^22*s.K i:=
   (div_le_iff₀' (pow_pos hp.L_pos _)).mp (hp.K_lo s i)
  rw [pow_succ',mul_assoc]
  exact mul_le_mul hp.two_le_L h1 (by positivity) hp.L_pos.le
 have no (i) (h:i∉S):1≤f i:=by
  simpa [f,h] using one_le_pow₀ (n:=23) hp.one_le_L
 have base:((bases r w S).card:ℝ)≤f ⊥:=by
  rw [bases]
  split
  · rename_i h
    apply le_trans _ (yes ⊥ h)
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
    norm_cast
    exact card_image_le.trans (by simp [Round.Band])
  · rename_i h; simpa using no ⊥ h
 have color (i:ι):((colors w S i).card:ℝ)≤f i:=by
  rw [colors]
  split
  · rename_i h
    apply le_trans _ (yes i h)
    change _≤2*(Showcase.qty ι r.N:ℝ)
    exact_mod_cast hp.good.qty_hi i
  · rename_i h; simpa using no i h
 have card:Fintype.card (P2.Primary.Axis ι)=r.D:=by
  change Fintype.card (Option ι)=_
  simp [Round.D,Nat.card_eq_fintype_card]
 calc
  _≤f ⊥ * ∏ i:ι,f i:=
   mul_le_mul base (prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => color i))
    (prod_nonneg (fun _ _ => by positivity)) (le_trans (by positivity) base)
  _ = ∏ i,f i:=(Fintype.prod_option (α:=ι) f).symm
  _=_:=by simp only [f,prod_mul_distrib,prod_const,card_univ,card,
   prod_ite_mem,univ_inter]
lemma count (S):
  (hp.bank s S).reserve s≤r.overhead*(hp.bank s S).target:=by
 let t:=23*r.D+28
 have tar:=hp.target_pos s S
 have pos:=mul_pos (hp.q_pos s) hp.L_pos
 have one:s.q*r.L≤r.L^t*(hp.bank s S).target:=
  (hp.target_lo s S).trans (le_mul_of_one_le_left tar.le (one_le_pow₀ hp.one_le_L))
 have count':(hp.bank s S).set.card*(s.q*r.L)≤r.L^t*(hp.bank s S).target:=by
  rw [target_eq]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) pos.le).trans
  rw [card_product,card_product,Fintype.card_piFinset,card_product,card_univ,
   card_univ,Fintype.card_fin,Fintype.card_fin]
  push_cast
  rw [mul_assoc,mul_assoc (r.k:ℝ), ← mul_assoc _ s.q]
  have hL:=hp.L_pos
  have hq:=hp.q_pos s
  have grid:=mul_le_mul hp.k_L
   (mul_le_mul_of_nonneg_right (hp.M_le_prize s) hL.le) (by positivity) hL.le
  have lists:=hp.count_lists s S
  apply (mul_le_mul lists grid (by positivity)
   ((mul_nonneg (by positivity) (prod_nonneg (fun _ _ => by positivity))).trans lists)).trans
  dsimp only [t]
  rw [pow_add,pow_mul]
  exact le_of_eq (by ring)
 rw [Bank.reserve,add_mul,one_mul]
 apply (add_le_add count' one).trans
 rw [← two_mul, ← mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_ tar.le
 apply (mul_le_mul_of_nonneg_right hp.two_le_L (pow_nonneg hp.L_pos.le _)).trans
 rw [← pow_succ',Round.overhead,Real.rpow_natCast]
 exact pow_le_pow_right₀ hp.one_le_L (by dsimp only [t]; omega)
include hp in
lemma standard [CompleteSpace X] (ha:s.Shape a):
  s.Standard (g.simplex a):=by
 refine ⟨g.simplex_nonneg a,g.simplex_le_one a, ?_, ?_⟩
 · rw [ha.trace hp.toOk hp.layout,hp.mass]
 · rw [ha.inner_self hp.toOk hp.layout,hp.mass]
lemma bank_good [CompleteSpace X] (S):(hp.bank s S).Good s:=by
 refine ⟨hp.target_pos s S, ?_,hp.count s S⟩
 intro F hF
 obtain ⟨a,ha,rfl⟩:=hp.of_mem s hF
 exact hp.standard s ha.toShape
include hp in
lemma tinyBox (ha:s.Shape a):a.TinyBox r.W r.N where
 toOK:=ha.ok hp.toOk
 height:=ha.height.symm ▸ hp.wide_age s
 length:=ha.len.symm ▸ hp.wide_len s
 short:=ha.len.symm ▸ hp.zone_width s
 thin:=by rw [ha.height,ha.len]; exact hp.box_thin s
 steep:=by rw [ha.slope]; exact hp.steep s
omit [Fintype ι] [LinearOrder ι] in
lemma center_abs (b c) : |(r.center b c-1/2)*s.ℓ| ≤ s.ℓ:=by
 rw [abs_mul,abs_of_pos s.ℓ_pos]
 exact mul_le_of_le_one_left s.ℓ_pos.le
  (abs_le.mpr (by constructor <;> linarith only [r.ε_pos,abs_le.mp (r.center_bound b c)]))
namespace Member
variable {hp s} (ha:hp.Member s S a)
include ha
lemma tinyBox:a.TinyBox r.W r.N:=hp.tinyBox s ha.toShape
lemma low {i:ι} (hi:(i:P2.Primary.Axis ι)∈S):a.paint i∈w.low i:=by
 simpa [colors,hi] using ha.color i
lemma high {i:ι} (hi:(i:P2.Primary.Axis ι)∉S):a.paint i=w.high i:=by
 simpa [colors,hi] using ha.color i
lemma all_low (h : ∀ i:ι,(i:P2.Primary.Axis ι)∈S):w.Low a:=
 ⟨ha.star,fun i => ha.low (h i)⟩
lemma night (h:⊥∈S):
  Showcase.Launch r.N a∧a.B.x ≤ -(Showcase.range ι r.N/2):=by
 obtain ⟨x,hx,b,c,hc⟩:=ha.center
 rw [bases,ite_eq_left h] at hx
 obtain ⟨a',_,rfl⟩:=mem_image.mp hx
 rw [Showcase.Launch,hc]
 exact hp.night_bounds s a' _ (center_abs s b c)
lemma zone_center (h:⊥∉S):
  ∃ b c,a.B.x=w.zone+(r.center b c-1/2)*s.ℓ:=by
 obtain ⟨x,hx,b,c,hc⟩:=ha.center
 have:x=w.zone:=by simpa [bases,h] using hx
 exact ⟨b,c,this ▸ hc⟩
lemma zone_dist (h:⊥∉S) : |a.B.x-w.zone| ≤ s.ℓ:=by
 obtain ⟨b,c,hc⟩:=ha.zone_center h
 rw [hc,add_sub_cancel_left]
 exact center_abs s b c
lemma zone (h:⊥∉S):w.AtZone r.N a:=
 (ha.zone_dist h).trans (hp.zone_width s)
lemma in_zone (h:⊥∉S):a.B≤hp.zoneBox s:=by
 rw [FreqBox.le_iff,FreqBox.band_subset,zone_x,zone_y,zone_h,ha.height]
 refine ⟨?_,hp.age_floor s⟩
 have len:a.B.y-a.B.x=s.ℓ:=ha.len
 obtain ⟨b,c,hc⟩:=ha.zone_center h
 have hm:(r.center b c-1/2)*s.ℓ≤0:=
  mul_nonpos_of_nonpos_of_nonneg
   (by linarith only [abs_le.mp (r.center_bound b c),r.ε_pos]) s.ℓ_pos.le
 constructor <;> linarith only [abs_le.mp (ha.zone_dist h),len,hc,hm]
end Member
lemma midnight {F} (h:F∈(hp.bank s univ).set):e.cheap F r.tiny:=by
 obtain ⟨a,ha,rfl⟩:=hp.of_mem s h
 rw [Round.tiny]
 exact hp.good.midnight ha.tinyBox (ha.night (mem_univ _)).2
  (ha.all_low (fun _ => mem_univ _))
lemma start {a:Blob I} (d b c)
  (ha:s.Shape a) (hl:w.Low a)
  (hx:a.B.x=r.nominal d+(r.center b c-1/2)*s.ℓ):
  g.simplex a∈(hp.bank s univ).set:=by
 apply Member.mem
 refine ⟨ha,hl.tint,?_,(r.nominal d), ?_,b,c,?_⟩
 · simpa [colors] using hl.labels
 · rw [bases,ite_eq_left (mem_univ _)]
   exact mem_image_of_mem _ (mem_univ d)
 · exact hx
def finish (hp:Court r g w e η) (s:Stage r):=
 hp.seed s w.high w.zone
lemma end_mem {F} (h:F∈(hp.bank s ∅).set):
  ∃ b c,g.simplex (hp.finish s b c)=F:=by
 obtain ⟨a,ha,rfl⟩:=hp.of_mem s h
 obtain ⟨b,c,hc⟩:=ha.zone_center (by simp)
 have hp':a.paint=w.high:=funext fun _ => ha.high (by simp)
 exact ⟨b,c,congrArg g.simplex (by rw [finish,← hp',hp.seed_eq s ha.toShape ha.star hc])⟩
end Court
end BSD.H.Restrict.Move
end
section
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
variable {V:Type} {e:Effects X V} {η:ℝ}
namespace Court
variable (hp:Court r g w e η) (s:Stage r)
open MeasureTheory
variable {a b:Blob I}
omit [LinearOrder ι] in
lemma pred_disjoint [CompleteSpace X]
  (h:Disjoint ((g.simplex a).strict 0) ((g.simplex b).strict 0)):
  s.pred (g.simplex a) (g.simplex b)=0:=by
 suffices (g.simplex a).inner (g.simplex b)=0 by rw [Stage.pred,this,zero_div]
 rw [simplex_inner_integral]
 refine (setIntegral_congr_fun measurableSet_Ioc (g:=fun _ => 0) ?_).trans (by simp)
 intro v hv
 refine (setIntegral_congr_fun measurableSet_Ioc (g:=fun _ => 0) ?_).trans (by simp)
 intro u hu
 dsimp only
 rw [(h.mono ((g.simplex a).level_le_strict hu.1)
  ((g.simplex b).level_le_strict hv.1)).eq_bot,size_bot]
include hp
lemma pred_level [CompleteSpace X] (ha:s.Shape a) {z}
  (h:(g.simplex a).strict 0≤(g.simplex b).level z):
  z ≤ s.pred (g.simplex a) (g.simplex b) := by
 have hs:=hp.standard s ha
 have hb:=simplex_L2 g b
 rw [Stage.pred,le_div_iff₀ (mul_pos hp.W_pos (hp.m_pos s)), ← hs.trace,
   ← Score.const_inner,Score.inner_comm (g.simplex a)]
 have hc:(Score.const z:Score X).L2 := .const z
 rw [Score.inner_interval hc zero_le_one hs.lo hs.hi,
   Score.inner_interval hb zero_le_one hs.lo hs.hi,zero_mul,zero_mul]
 refine add_le_add le_rfl (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
  (hc.intervalIntegrable_deg zero_le_one hs.lo hs.hi)
  (hb.intervalIntegrable_deg zero_le_one hs.lo hs.hi) ?_)
 intro t ht
 rw [Score.deg_const,Score.deg]
 have hl:Score.const z≤(g.simplex b).restrict ((g.simplex a).level t):=by
  rw [Score.const_le_iff,Score.level_restrict]
  exact Subtype.ext (inf_eq_right.mpr (((g.simplex a).level_le_strict ht.1).trans h))
 simpa [size_Iic] using Score.trace_mono (.const z) (hb.l1.restrict _) hl
omit hp [LinearOrder ι] in
lemma aperture (ha:a.OK r.W) (p:a.Piece) (hv:0<p.val)
  (i:ι) {z} (hz:0<z) (hk:a.k i=z⁻¹):p.y i≤z:=by
 calc
  _=z*(a.k i*p.y i):=by rw [hk,mul_inv_cancel_left₀ hz.ne']
  _≤_:=by
   apply mul_le_of_le_one_right hz.le
   apply (single_le_sum (f:=fun j => a.k j*p.y j)
    (fun j _ => mul_nonneg (ha.nn j) (p.cube.1 j)) (mem_univ i)).trans
   exact (sub_pos.mp hv).le.trans (sub_le_self _ (div_nonneg p.B.pos.le a.B.pos.le))
lemma band_disjoint (ha:a.OK r.W) (hb:b.OK r.W)
  (hd:Disjoint a.B.band b.B.band) (h:a.B.μ+b.B.μ≤r.W):
  Disjoint ((g.simplex a).strict 0) ((g.simplex b).strict 0):=by
 have le_pad {x:Blob I} (hx:x.OK r.W):(g.simplex x).strict 0≤g.pad x.tint x.B:=by
  rw [g.simplex_strict hx le_rfl]
  exact iSup₂_le fun p _ => le_iSup₂_of_le p.c p.mem
   (hp.layout.rect_le_col p.c p.sub hx.usable _ p.cube)
 refine (hp.layout.pad_disjoint ha.usable hb.usable hd ?_).mono (le_pad ha) (le_pad hb)
 exact (add_le_add
  (mul_le_of_le_one_right a.B.μ_pos.le (I.frac_le_one _))
  (mul_le_of_le_one_right b.B.μ_pos.le (I.frac_le_one _))).trans h
def stripe (i:ι) (z:ℝ) (j:ι):=if j=i then z else 1
omit hp [Fintype ι] in
lemma stripe_cube (i:ι) {z} (h:0≤z) (h':z≤1):Cube (stripe i z):=by
 constructor
 · intro j; by_cases e:j=i <;> simp [stripe,e,h]
 · intro j; by_cases e:j=i <;> simp [stripe,e,h']
lemma stripe_support (ha:a.OK r.W) {B:FreqBox} (hu:B.μ≤r.W) (h:a.B≤B)
  (i:ι) {z} (hz:0<z) (hz':z≤1) (hk:a.k i=z⁻¹):
  (g.simplex a).strict 0≤g.patch a.tint B a.paint (stripe i z):=by
 rw [g.simplex_strict ha le_rfl]
 refine iSup₂_le fun p hv => le_iSup₂_of_le p.c p.mem (hp.layout.rect_le p.c (p.sub.trans h)
  hu p.cube.1 ?_ (stripe_cube i hz.le hz').2 (by intros; rfl))
 intro j; obtain rfl|ne:=eq_or_ne j i
 · simpa [stripe] using aperture ha p hv j hz hk
 · simpa [stripe,ne] using p.cube.2 j
lemma stripe_disjoint (ha:a.OK r.W) (hb:b.OK r.W)
  {B:FreqBox} (hu:B.μ≤r.W) (haB:a.B≤B) (hbB:b.B≤B)
  (ht:a.tint=b.tint) (i:ι) (hd : ∀ c∈a.tint,a.paint i c≠b.paint i c)
  {z y} (hz:0<z) (hy:0<y) (hs:z+y≤1)
  (ka:a.k i=z⁻¹) (kb:b.k i=y⁻¹):
  Disjoint ((g.simplex a).strict 0) ((g.simplex b).strict 0):=by
 have hz':z≤1:=(le_add_of_nonneg_right hy.le).trans hs
 have hy':y≤1:=(le_add_of_nonneg_left hz.le).trans hs
 apply Disjoint.mono (hp.stripe_support ha hu haB i hz hz' ka)
  (hp.stripe_support hb hu hbB i hy hy' kb)
 rw [← ht]
 let p c:=bif c then a.paint else b.paint
 let d c:=stripe i (bif c then z else y)
 apply Layout.Good.disjoint_of_bool (fun c => g.patch a.tint B (p c) (d c))
 apply hp.layout.patch_axis_indep _ hu i
 · rintro (_|_) _
   · exact stripe_cube i hy.le hy'
   · exact stripe_cube i hz.le hz'
 · intros _ _ _ h; simp [d,stripe,h]
 · rintro c hc (_|_) _ (_|_) _ e
   · rfl
   · exact (hd c hc e.symm).elim
   · exact (hd c hc e).elim
   · rfl
 · rw [Fintype.sum_bool]
   simpa [d,stripe]
lemma cover [CompleteSpace X] (ha:s.Shape a) (hb:b.OK r.W)
  (hab:a.B≤b.B) (ht:a.tint⊆b.tint)
  (match_ : ∀ i,0<b.k i → a.paint i=b.paint i)
  (hh:1/(r.N:ℝ)≤b.B.h) (hk : ∀ i,b.k i≤r.L):
  1-r.fee ≤ s.pred (g.simplex a) (g.simplex b) := by
 apply hp.pred_level s ha
 rw [g.simplex_strict (ha.ok hp.toOk) le_rfl]
 refine iSup₂_le fun p hv => ?_
 let d i:=if 0<b.k i then s.v i else 1
 have py:p.y≤d:=by
  intro i
  unfold d; split
  · exact aperture (ha.ok hp.toOk) p hv i (hp.v_pos s i) (congrFun ha.slope i)
  · exact p.cube.2 i
 have d1:d≤1:=by
  intro i
  unfold d; split
  · exact hp.v_one s i
  · exact le_rfl
 let q:b.Piece:=⟨p.c,a.B,d,ht p.mem,hab,⟨p.cube.1.trans py,d1⟩⟩
 have h:g.piece p≤g.piece q:=by
  refine hp.layout.rect_le p.c p.sub (ha.usable hp.toOk) p.cube.1 py d1 ?_
  intro i hi
  change d i<1 at hi
  exact congrFun (match_ i (by by_contra hn; simp [d,hn] at hi)) p.c
 apply h.trans (g.piece_le hb q _)
 change 1-r.fee≤1-a.B.h/b.B.h-∑ i,b.k i*d i
 rw [sub_sub,sub_le_sub_iff_left,ha.height]
 apply le_trans _ (hp.width_fee s hk)
 refine add_le_add (div_le_div_of_nonneg_left s.h_pos.le hp.floor_pos hh) (sum_le_sum ?_)
 intro i _
 unfold d; split
 · exact le_rfl
 · rename_i hi
   rw [(not_lt.mp hi).antisymm (hb.nn i),zero_mul,zero_mul]
namespace Member
variable {hp s} {S : Finset (P2.Primary.Axis ι)}
lemma predict [CompleteSpace X] (ha:hp.Member s S a) (hb:b.OK r.W) (h:⊥∉S)
  (hab:hp.zoneBox s≤b.B) (ht:w.star⊆b.tint)
  (match_ : ∀ i,0<b.k i → a.paint i=b.paint i)
  (hk : ∀ i,b.k i≤r.L):
  1-r.fee ≤ s.pred (g.simplex a) (g.simplex b) :=
 hp.cover s ha.toShape hb ((ha.in_zone h).trans hab) (ha.star.symm ▸ ht) match_ hab.2 hk
end Member
end Court
end BSD.H.Restrict.Move
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
variable {V:Type} {e:Effects X V} {η:ℝ}
abbrev Near (s:Stage r) (Q:Bank X) (F a b:Score X):Prop:=
 b=F∧s.Standard a ∧
  ∃ F'∈Q.set,r.W*s.σ^2*(1-r.spacing)≤a.inner F'
abbrev Above (f g a b:Score X):Prop:=
 a=f∧g≤b∧b≤Score.const 1
abbrev Auxiliary (s:Stage r) (e:Effects X V) (M:ℝ) (Q:Bank X):Prop:=
 ∃ a:Score X,0≤a∧a≤Score.const 1∧e.cheap a (M*r.tiny) ∧
  (∀ F∈Q.set,s.pred F a≤0) ∧
  Offer r e (M*(1-r.fee)) (fun a' b =>
   a' = a ∧ 0 ≤ b ∧ b ≤ Score.const 1 ∧ ∀ F ∈ Q.set, 1-r.fee ≤ s.pred F b)
namespace Court
variable (hp:Court r g w e η) (s:Stage r)
include hp
lemma relax {M} (hm:0<M) {a:Blob I}
  (h:e.cheap (g.simplex a) (M*(1+Showcase.rel r.N η))):
  e.cheap (g.simplex a) (M*(1+r.fee)):=
 e.cheap_mono (g.simplex_nonneg _) (mul_le_mul_of_nonneg_left (add_le_add le_rfl
  (hp.rel.trans (div_le_self hp.fee_pos.le (by norm_num)))) hm.le) h
variable {a:Blob I} {q:ℝ} {R:Score X → Score X → Prop}
lemma offer {f:ℝ} {P:V → Blob I → Prop}
  (h:Showcase.Echo g e r.N η a f P)
  (rate:q≤(1-r.fee/4)*f) (nn:0≤q)
  (rel : ∀ v b,P v b →
   R (g.simplex a) (g.simplex b)∨R (g.simplex b) (g.simplex a)):
  Offer r e q R:=by
 obtain ⟨S,α,hS,hα⟩:=h
 refine ⟨S,α,?_,?_⟩
 · have pos:=nonneg_of_mul_nonneg_right (nn.trans rate) hp.qpos
   apply (rate.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hp.rel _) pos)).trans
   linarith only [(abs_le.mp hα).1]
 · intro v hv
   obtain ⟨pos,b,hb,sim⟩:=hS v hv
   rw [Round.tiny]
   rcases rel v b hb with r'|r'
   · exact ⟨pos,_,_,r',.inl sim⟩
   · exact ⟨pos,_,_,r',.inr sim⟩
end Court
namespace Discount
lemma pair {x y:ℝ} (hx:0≤x) (hy:0≤y):
  1-(x+y)≤(1-x)*(1-y):=by
 linear_combination (mul_nonneg hx hy)
lemma four {x:ℝ} (hx:0≤x) (hx':x≤1):
  1-4*x≤(1-x)*((1-x)*((1-x)*(1-x))):=by
 have xn:=sub_nonneg.mpr hx'
 rw [show 4*x=x+(x+(x+x)) by ring]
 apply (pair hx (by positivity)).trans
 apply mul_le_mul_of_nonneg_left _ xn
 exact (pair hx (by positivity)).trans (mul_le_mul_of_nonneg_left (pair hx hx) xn)
end Discount
end BSD.H.Restrict.Move
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
variable {V:Type} {e:Effects X V} {η:ℝ}
structure OpenBand (r:Round ι) (w:Showcase I) (a:Blob I):Prop
  extends a.OK r.W,w.Test a where
 launch:Showcase.Launch r.N a
 age:1/(r.N:ℝ)≤a.B.h
 len:1/(r.N:ℝ)≤a.B.len
structure Visit (r:Round ι) (w:Showcase I) (a:Blob I):Prop
  extends OpenBand r w a where
 color:0<I.frac a.tint
 lo : ∀ i,1/(r.N:ℝ)≤a.k i
 hi : ∀ i,a.k i≤r.L
def yieldBand (r:Round ι) (a:Blob I):=
 bandRate a.B.len*(a.B.μ/r.W*I.frac a.tint)
def slope (r:Round ι) (a:Blob I):P2.Primary.Axis ι → ℝ:=
 WithBot.recBotCoe (yieldBand r a)⁻¹ a.k
variable {a:Blob I}
omit [LinearOrder ι] in
lemma OpenBand.wide (hr:r.Ready) (h:OpenBand r w a):a.Wide r.W r.N:=
 ⟨h.toOK,hr.wide_floor.trans h.age,hr.wide_floor.trans h.len⟩
namespace Visit
omit [LinearOrder ι]
variable (hr:r.Ready) (h:Visit r w a)
include hr h
lemma yield_pos:0<yieldBand r a:=
 mul_pos (bandRate_pos a.B.len_pos) (mul_pos (div_pos a.B.μ_pos hr.W_pos) h.color)
lemma yield_le:yieldBand r a≤1:=
 (mul_le_of_le_one_left
  (mul_nonneg (div_nonneg a.B.μ_pos.le hr.W_pos.le) h.color.le)
  (bandRate_le a.B.len_pos)).trans
  (le_trans (mul_le_of_le_one_left h.color.le ((div_le_one hr.W_pos).mpr h.usable)) (I.frac_le_one _))
lemma band_one : 1 ≤ slope r a ⊥ :=
 (one_le_inv₀ (h.yield_pos hr)).mpr (h.yield_le hr)
lemma positive (i):0<a.k i:=hr.floor_pos.trans_le (h.lo i)
end Visit
namespace Court
variable (hp:Court r g w e η) (s:Stage r)
def test (hp:Court r g w e η) (s:Stage r) (a:Blob I)
  (S:Finset (P2.Primary.Axis ι)):Blob I where
 B:=hp.zoneBox s
 tint:=w.star
 paint i:=if (i:P2.Primary.Axis ι)∈S then a.paint i else w.high i
 k:=a.k
variable (h:Visit r w a)
lemma wide_zone (p:I.Pattern) {k:ι → ℝ} (hk:0≤k):
  (Blob.mk (hp.zoneBox s) w.star p k).Wide r.W r.N:=by
 refine ⟨⟨hp.zone_fit s,hk⟩,hp.wide_floor,?_⟩
 simp only [zone_len]
 exact (hp.wide_len s).trans (le_mul_of_one_le_left s.ℓ_pos.le (by norm_num))
lemma at_zone (p:I.Pattern) (k:ι → ℝ):
  w.AtZone r.N (Blob.mk (hp.zoneBox s) w.star p k):=by
 simp only [Showcase.AtZone,zone_x,sub_right_comm w.zone,sub_self,zero_sub,abs_neg,
  abs_of_pos s.ℓ_pos]
 exact hp.zone_width s
lemma test_zone (a:Blob I) (S):
  w.AtZone r.N (hp.test s a S):=hp.at_zone ..
lemma test_swap (a:Blob I) (S:Finset (P2.Primary.Axis ι)) (i:ι):
  w.swap i (hp.test s a S)=hp.test s a (S.erase i):=by
 refine Blob.ext rfl rfl ?_ rfl
 funext j
 obtain rfl|hne:=eq_or_ne j i
 · simp [test,Showcase.swap]
 · simp [test,Showcase.swap,hne]
include h
lemma test_wide (S):(hp.test s a S).Wide r.W r.N:=
 hp.wide_zone s _ h.nn
lemma test_comp [CompleteSpace X] (S) (t):
  IsComplemented ((g.simplex (hp.test s a S)).strict t):=
 hp.layout.simplex_strict_comp (hp.test_wide s h S).toOK t
lemma terminal [CompleteSpace X] {F} (hF:F∈(hp.bank s ∅).set):
  1-r.fee ≤ s.pred F (g.simplex (hp.test s a ∅)) := by
 obtain ⟨b,hb,rfl⟩:=hp.of_mem s hF
 refine hb.predict (hp.test_wide s h ∅).toOK (by simp) le_rfl (by rfl) ?_ h.hi
 intro i _
 simpa [test] using hb.high (i:=i) (by simp)
end Court
end BSD.H.Restrict.Move
end
section
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
variable {V:Type} {e:Effects X V} {η:ℝ}
def day (ι:Type) [Fintype ι] [LinearOrder ι]:Finset (P2.Primary.Axis ι):=univ.erase ⊥
@[simp] lemma mem_day (i:ι):(i:P2.Primary.Axis ι)∈day ι:=by simp [day]
@[simp] lemma notMem_day:⊥∉day ι:=by simp [day]
lemma exp_window {x y z:ℝ} (hx:z≤exp x) (hy:x≤y):
  z*(y-x)≤exp y-exp x:=by
 apply (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hy)).trans
 have h:=mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
 rw [← exp_add,add_sub_cancel,mul_add,mul_one] at h
 exact le_sub_iff_add_le.mpr h
namespace Window
omit [Fintype ι] [LinearOrder ι]
variable (s:Stage r)
def left:=(r.ε/2-1)*s.ℓ
def right:=(-r.ε/2)*s.ℓ
lemma width:right s-left s=(1-r.ε)*s.ℓ:=by
 unfold right left; ring
lemma sides : -s.ℓ≤left s∧right s≤0:=by
 have:=s.ℓ_pos
 constructor
 · unfold left; linear_combination (s.ℓ/2)*r.ε_pos.le
 · exact mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [r.ε_pos]) s.ℓ_pos.le
def interval:=Set.Ioc (left s) (right s)
lemma cover {x} (hx : |x| ≤ (1-r.ε)/2):
  ∃ i c, |x-r.center i c| ≤ r.spacing/2:=by
 let y:=(x+(1-r.ε)/2)/r.pitch
 have y0:0≤y:=div_nonneg (by linarith only [(abs_le.mp hx).1]) r.pitch_pos.le
 have y1:y≤r.k:=by
  apply (div_le_iff₀ r.pitch_pos).mpr
  linarith only [(abs_le.mp hx).2,r.pitch_mul]
 let i:r.Bin:=⟨min ⌊y⌋₊ (r.k-1),by have:=r.k_pos; omega⟩
 have lo:(i:ℝ)≤y:=
  le_trans (by exact_mod_cast (min_le_left ⌊y⌋₊ (r.k-1))) (Nat.floor_le y0)
 have hi:y≤(i:ℝ)+1:=by
  change _≤((min ⌊y⌋₊ (r.k-1):ℕ):ℝ)+1
  rw [Nat.cast_min,Nat.cast_sub r.k_pos,Nat.cast_one, ← min_add_add_right]
  exact le_min (Nat.lt_floor_add_one _).le (by linarith only [y1])
 refine ⟨i,r.center_cover i (abs_le.mpr ?_)⟩
 have l:=(le_div_iff₀ r.pitch_pos).mp lo
 have h:=(div_le_iff₀ r.pitch_pos).mp hi
 unfold Round.mid
 exact ⟨by linear_combination l,by linear_combination h⟩
lemma nearest {x} (h:x∈interval s):
  ∃ i c, |x-(r.center i c-1/2)*s.ℓ| ≤ r.spacing/2*s.ℓ:=by
 have l:r.ε/2-1≤x/s.ℓ:=(le_div_iff₀ s.ℓ_pos).mpr h.1.le
 have u:x/s.ℓ ≤ -r.ε/2:=(div_le_iff₀ s.ℓ_pos).mpr h.2
 obtain ⟨i,c,hc⟩:=cover (r:=r) (x:=x/s.ℓ+1/2)
  (abs_le.mpr (by constructor <;> linarith only [l,u]))
 rw [← sub_sub_eq_add_sub] at hc
 have hb:=mul_le_mul_of_nonneg_right hc (abs_nonneg s.ℓ)
 rw [← abs_mul,sub_mul,div_mul_cancel₀ _ s.ℓ_pos.ne',abs_of_pos s.ℓ_pos] at hb
 exact ⟨i,c,hb⟩
end Window
open Window
omit [LinearOrder ι] in
lemma window (hr:r.Ready) (s:Stage r):
  (1-4*r.ε)*s.ℓ ≤
   (1-r.fee/4)*(exp (right s)-exp (left s)):=by
 have one:
   (1-r.ε)*((1-r.ε)*s.ℓ)≤exp (right s)-exp (left s):=by
  rw [← width]
  refine exp_window (le_trans ?_ (add_one_le_exp _)) (sub_nonneg.mp ?_)
  · linarith only [(sides s).1,hr.zone_width s,hr.one_div_fee,hr.fee_le]
  · rw [width]; exact mul_nonneg r.one_sub_pos.le s.ℓ_pos.le
 have nn:=mul_nonneg r.one_sub_pos.le (mul_nonneg r.one_sub_pos.le s.ℓ_pos.le)
 apply (mul_le_mul_of_nonneg_right (Discount.four r.ε_pos.le r.ε_lt.le) s.ℓ_pos.le).trans
 simp only [mul_assoc]
 exact (mul_le_of_le_one_left (mul_nonneg r.one_sub_pos.le nn) r.one_sub_le).trans
  (mul_le_mul (by linarith only [hr.fee_le,r.ε_pos]) one nn hr.qpos.le)
namespace Court
variable (hp:Court r g w e η) (s:Stage r)
variable [CompleteSpace X]
lemma near_zone (F:Score X) {a:Blob I} (ha:s.Shape a) (hl:w.Low a)
  (hz:a.B.x-w.zone∈interval s):
  Near s (hp.bank s (day ι)) F (g.simplex a) F:=by
 obtain ⟨b,c,hc⟩:=nearest s hz
 let p:=hp.seed s a.paint w.zone b c
 have hm:hp.Member s (day ι) p:=by
  refine ⟨hp.seed_shape .., rfl,?_,w.zone,by simp [bases],b,c,rfl⟩
  intro i
  simpa [p,seed,colors] using hl.labels i
 have dist : |a.B.x-p.B.x| ≤ r.spacing/2*s.ℓ:=by
  rw [show p.B.x=w.zone+(r.center b c-1/2)*s.ℓ from rfl, ← sub_sub]
  exact hc
 have sp:r.spacing≤1:=
  r.spacing_le.trans (div_le_self zero_le_one (by exact_mod_cast r.M_pos))
 have lt:=dist.trans_lt (mul_lt_of_lt_one_left s.ℓ_pos (by linarith only [sp]))
 refine ⟨rfl,hp.standard s ha,_,hm.mem,?_⟩
 rw [ha.overlap hm.toShape hp.toOk hp.layout hl.tint rfl lt,hp.mass]
 exact mul_le_mul_of_nonneg_left (sub_le_sub_left
  (((div_le_iff₀ s.ℓ_pos).mpr dist).trans (half_le_self r.spacing_pos.le)) _)
  (mul_nonneg hp.W_pos.le (sq_nonneg _))
lemma band_near {F} (h:F∈(hp.bank s univ).set):
  Offer r e (w.bandM*((1-4*r.ε)*s.v ⊥))
   (Near s (hp.bank s (day ι)) F):=by
 obtain ⟨a,ha,rfl⟩:=hp.of_mem s h
 have he:=hp.good.echo_low ha.tinyBox.toWide (ha.night (mem_univ _)).1
  (ha.all_low (fun _ => mem_univ _))
 have small:=(hp.period s).trans (by norm_num:(0.54:ℝ)≤1)
 refine hp.offer (he (left s) (right s)
  ((neg_le_neg small).trans (sides s).1) ((sides s).2.trans zero_le_one)
  (by rw [width]; exact hp.window_len s)) ?_ ?_ ?_
 · rw [mul_left_comm _ w.bandM,ha.height,ha.tint,s.v_bot,
    mul_left_comm _ (s.h/r.W*r.tint)]
   apply mul_le_mul_of_nonneg_left _ hp.good.bandM_pos.le
   apply le_trans _ (mul_le_mul_of_nonneg_left (window hp.toReady s)
    (mul_nonneg (div_nonneg s.h_pos.le hp.W_pos.le) hp.tint_pos.le))
   exact le_of_eq (by ring)
 · exact mul_nonneg hp.good.bandM_pos.le (mul_nonneg hp.ε4.le (hp.v_pos s ⊥).le)
 · rintro v u ⟨e,hz,k,l⟩
   refine .inr (hp.near_zone s _ ?_ l hz)
   exact ⟨by rw [e,FreqBox.trans_h,ha.height],
    by rw [e,FreqBox.trans_len,ha.len],by rw [l.tint,hp.tint],k.trans ha.slope⟩
end Court
end BSD.H.Restrict.Move
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
variable {V:Type} {e:Effects X V} {η:ℝ}
namespace Court
variable (hp:Court r g w e η) (s:Stage r)
variable {a:Blob I}
lemma exp_gate {b ℓ δ:ℝ} (hb:0≤b) (hb':b≤1) (hℓ:0≤ℓ)
  (hδ:0≤δ) (h:ℓ≤b) (hloss:4*ℓ≤δ*b):
  (1-δ)*(1-exp (-b))≤exp (-ℓ)-exp (ℓ-b):=by
 have half:b≤2*(1-exp (-b)):=by
  have a:=mul_le_mul_of_nonneg_right (add_one_le_exp b) (exp_pos (-b)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at a
  have nn:=sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hb))
  linear_combination a+(1-exp (-b))*hb'
 have e:=exp_le_one_iff.mpr (sub_nonpos.mpr h)
 have a:=mul_le_mul_of_nonneg_right (add_one_le_exp (-ℓ)) (exp_pos (ℓ-b)).le
 rw [← exp_add, ← add_sub_assoc,neg_add_cancel,zero_sub] at a
 linear_combination (δ/2)*half+hloss/2+a+ℓ*e+add_one_le_exp (-ℓ)
lemma band_offer (h:OpenBand r w a)
  {q:ℝ} {R:Score X → Score X → Prop}
  (rate:q≤(1-r.fee/4)*((1-r.fee/4)*yieldBand r a))
  (hq:0≤q)
  (rel : ∀ b:Blob I,b.OK r.W → b.k=a.k → b.paint=a.paint →
   w.star⊆b.tint → hp.zoneBox s≤b.B → R (g.simplex a) (g.simplex b)):
  Offer r e (w.bandM*q) R:=by
 have he:=hp.good.echo_test (h.wide hp.toReady) h.launch h.toTest
 let l:=s.ℓ-a.B.len
 let u := -s.ℓ
 let c:=1-r.fee/4
 have ll : -a.B.len≤l:=by dsimp [l]; linarith only [s.ℓ_pos]
 have low : -1≤l:=(neg_le_neg (a.B.len_le'.trans (by norm_num))).trans ll
 have high:u≤1:=(neg_nonpos.mpr s.ℓ_pos.le).trans zero_le_one
 have hδ:=div_nonneg hp.fee_pos.le (by norm_num:(0:ℝ)≤4)
 have hl:=(hp.zone_loss s).trans (mul_le_mul_of_nonneg_left h.len hδ)
 have width:c*a.B.len≤u-l:=by
  dsimp [c,u,l]; linarith only [hl,s.ℓ_pos]
 have wide:1/(r.N:ℝ)^4≤u-l:=by
  apply hp.wide_half.trans
  rw [← mul_one_div,mul_comm]
  exact (mul_le_mul (by linarith only [hp.less_fee]) h.len hp.floor_pos.le
   hp.qpos.le).trans width
 refine hp.offer (he l u low high wide) ?_ (mul_nonneg hp.good.bandM_pos.le hq) ?_
 · rw [mul_left_comm _ w.bandM]
   apply mul_le_mul_of_nonneg_left _ hp.good.bandM_pos.le
   apply rate.trans
   apply mul_le_mul_of_nonneg_left _ hp.qpos.le
   have hw:=exp_gate a.B.len_pos.le (a.B.len_le'.trans (by norm_num)) s.ℓ_pos.le hδ
    ((hp.zone_width s).trans h.len) hl
   apply le_trans _ (mul_le_mul_of_nonneg_left hw
    (mul_nonneg (div_nonneg a.B.pos.le hp.W_pos.le) (I.frac_nonneg a.tint)))
   rw [yieldBand,bandRate,FreqBox.μ]
   apply le_of_eq
   have:=a.B.len_pos
   have:=hp.W_pos
   field_simp
 · rintro v b ⟨he',hx,k,p,t⟩
   refine .inl (rel b ⟨?_,?_⟩ k p t ?_)
   · rw [he',FreqBox.trans_μ]; exact h.usable
   · rw [k]; exact h.nn
   · have len:b.B.y-b.B.x=a.B.len:=by
      rw [← FreqBox.len,he',FreqBox.trans_len]
     rw [FreqBox.le_iff,FreqBox.band_subset,zone_x,zone_y,zone_h]
     refine ⟨?_,by rw [he',FreqBox.trans_h]; exact h.age⟩
     dsimp [l,u] at hx
     constructor <;> linarith only [hx.1,hx.2,len]
lemma band_aux [CompleteSpace X]:
  Auxiliary s e w.bandM (hp.bank s (day ι)):=by
 let c:=1-r.fee/4
 let x:=1/(r.N:ℝ)
 have x1:x≤0.54:=hp.floor_small.trans (by norm_num)
 have cx:c≤1-x:=sub_le_sub_left hp.quarter_floor _
 have xp:0<1-x:=hp.qpos.trans_le cx
 choose p hl using hp.good.tests
 let B:=FreqBox.ofLen 0 x (r.W*(1-x)/x) hp.floor_pos x1
  (div_pos (mul_pos hp.W_pos xp) hp.floor_pos)
 have len:B.len=x:=FreqBox.ofLen_len ..
 have mass:B.μ=r.W*(1-x):=by
  rw [FreqBox.μ,len]
  exact div_mul_cancel₀ _ hp.floor_pos.ne'
 let a:=Blob.mk B univ p 0
 have h:OpenBand r w a:=by
  refine ⟨⟨?_,le_rfl⟩,⟨hp.good.all,hl⟩, ?_, ?_,len.ge⟩
  · exact mass.le.trans (mul_le_of_le_one_right hp.W_pos.le
     (sub_le_self _ hp.floor_pos.le))
  · change |(0:ℝ)| ≤ _
    exact le_trans (by norm_num) hp.range_big
  · change x≤_/x
    have:x≤(1000:ℝ)⁻¹:=hp.floor_small
    rw [le_div_iff₀ hp.floor_pos]
    exact mul_le_mul hp.floor_W (by linarith only [this]) hp.floor_pos.le hp.W_pos.le
 refine ⟨g.simplex a,g.simplex_nonneg _,g.simplex_le_one _,?_,?_,?_⟩
 · rw [Round.tiny]
   exact hp.good.launch (h.wide hp.toReady) h.launch (.inr h.toTest)
 · intro F hF
   obtain ⟨b,hb,rfl⟩:=hp.of_mem s hF
   apply le_of_eq
   apply pred_disjoint
   apply hp.band_disjoint hb.tinyBox.toOK h.toOK
   · apply FreqBox.band_disjoint.mpr
     right
     change 0+x≤_
     apply le_trans _ (FreqBox.band_subset.mp (hb.in_zone notMem_day).1).1
     rw [zone_x]
     linarith only [hp.good.zone,x1,hp.period s]
   · have small:(hp.zoneBox s).μ≤x*r.W:=by
      rw [FreqBox.μ,zone_len,zone_h]
      exact mul_le_mul_of_nonneg_left ((hp.toReady.zone_len s).trans hp.floor_W) hp.floor_pos.le
     exact (add_le_add
      ((FreqBox.μ_mono (hb.in_zone notMem_day)).trans small) mass.le).trans
      (le_of_eq (by ring))
 · refine hp.band_offer s h ?_ hp.less_fee.le ?_
   · have yy:c*c≤yieldBand r a:=by
      change _≤bandRate B.len*(B.μ/r.W*I.frac univ)
      rw [len,mass,mul_div_cancel_left₀ _ hp.W_pos.ne',I.frac_univ,mul_one]
      have hb:1-x≤bandRate x:=le_trans
       (by linarith only [add_one_le_exp (-x)]) (le_bandRate hp.floor_pos)
      exact mul_le_mul (cx.trans hb) cx hp.qpos.le (xp.le.trans hb)
     calc
      _=1-4*(r.fee/4):=by ring
      _≤c*(c*(c*c)):=
       Discount.four (div_nonneg hp.fee_pos.le (by norm_num)) (sub_nonneg.mp hp.qpos.le)
      _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left yy hp.qpos.le) hp.qpos.le
   · intro b hb k _ t hz
     refine ⟨rfl,g.simplex_nonneg _,g.simplex_le_one _,?_⟩
     intro F hF
     obtain ⟨b',hb',rfl⟩:=hp.of_mem s hF
     apply hb'.predict hb notMem_day hz t
     · simp [k,a]
     · rw [k]; exact fun _ => hp.L_pos.le
lemma band_test (h:Visit r w a):
  Offer r e (w.bandM*((1-r.fee)/slope r a ⊥))
   (Above (g.simplex a) (g.simplex (hp.test s a (day ι)))):=by
 refine hp.band_offer s h.toOpenBand ?_
  (div_nonneg hp.less_fee.le (zero_le_one.trans (h.band_one hp.toReady))) ?_
 · change _/(yieldBand r a)⁻¹≤_
   rw [div_inv_eq_mul, ← mul_assoc]
   exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg r.fee,hp.fee_pos])
    (h.yield_pos hp.toReady).le
 · intro b hb k p t hz
   refine ⟨rfl,hp.layout.simplex_mono (hp.test_wide s h _).toOK hb t hz k.le ?_,
    g.simplex_le_one _⟩
   simp [test,p]
lemma dawn [CompleteSpace X] (h:Visit r w a):
  Switch s e w.bandM ⊥ (slope r a ⊥)
   (hp.bank s univ) (hp.bank s (day ι))
   (g.simplex a) (g.simplex (hp.test s a (day ι))) where
 pos:=hp.good.bandM_pos
 ratio:=hp.target_ratio s (mem_univ _)
 old:=hp.bank_good s _
 new:=hp.bank_good s _
 old_price _ hF:=by
  obtain ⟨b,hb,rfl⟩:=hp.of_mem s hF
  rw [Round.tiny]
  exact hp.good.launch hb.tinyBox.toWide (hb.night (mem_univ _)).1
   (.inl (hb.all_low (fun _ => mem_univ _)))
 new_price _ hF:=by
  obtain ⟨b,hb,rfl⟩:=hp.of_mem s hF
  exact hp.relax hp.good.bandM_pos (hp.good.fresh hb.tinyBox
   (hb.zone notMem_day) (hb.all_low mem_day))
 raise _:=hp.band_near s
 aux:=hp.band_aux s
 d_lo:=hp.one_div_fee.trans ((sub_nonneg.mp hp.less_fee.le).trans (h.band_one hp.toReady))
 old_test:=⟨g.simplex_nonneg _,g.simplex_le_one _,by
  rw [Round.tiny]
  exact hp.good.launch (h.wide hp.toReady) h.launch (.inr h.toTest)⟩
 nonneg:=g.simplex_nonneg _
 comp:=hp.test_comp s h _
 test:=hp.band_test s h
end Court
end BSD.H.Restrict.Move
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
variable {V:Type} {e:Effects X V} {η:ℝ}
namespace Court
variable (hp:Court r g w e η) (s:Stage r)
variable {S : Finset (P2.Primary.Axis ι)} {i : ι}
omit [Fintype ι] in
structure Turn (S : Finset (P2.Primary.Axis ι)) (i : ι) : Prop where
  daytime:⊥∉S
  mem : (i : P2.Primary.Axis ι) ∈ S
  early (j : ι) : (j : P2.Primary.Axis ι) ∉ S → j < i
omit [Fintype ι] in
lemma Turn.day_after (h:Turn S i):⊥∉S.erase i:=
 fun h' => h.daytime (mem_of_mem_erase h')
namespace Member
variable {hp s} {a:Blob I}
lemma old (ha:hp.Member s S a) (t:Turn S i):w.Old i a:=by
 refine ⟨ha.star,fun j => ?_⟩
 by_cases h:(j:P2.Primary.Axis ι)∈S
 · exact .inl (ha.low h)
 · exact .inr (.inr ⟨t.early j h,ha.high h⟩)
lemma new (ha:hp.Member s (S.erase i) a) (t:Turn S i):w.New i a:=by
 refine ⟨ha.star,fun j => ?_⟩
 by_cases h:(j:P2.Primary.Axis ι)∈S.erase i
 · exact .inl (ha.low h)
 · refine .inr ⟨?_,ha.high h⟩
   obtain rfl|hne:=eq_or_ne j i
   · exact le_rfl
   exact (t.early j (by simpa [hne] using h)).le
lemma swapped (ha:hp.Member s S a) (t:Turn S i):
  hp.Member s (S.erase i) (w.swap i a):=by
 refine ⟨⟨ha.height,ha.len,ha.tint,ha.slope⟩,ha.star, ?_, ?_⟩
 · intro j
   obtain rfl|hne:=eq_or_ne j i
   · simp [Showcase.swap,colors]
   · simpa [Showcase.swap,colors,hne] using ha.color j
 · rw [bases,ite_eq_right t.day_after]
   exact ⟨_,mem_singleton.mpr rfl,ha.zone_center t.daytime⟩
end Member
include hp in
lemma swap_offer (i) {a:Blob I} (hw:a.Wide r.W r.N)
  (hz:w.AtZone r.N a) (ho:w.Old i a)
  (hk:0<a.k i) (hs:a.k i*a.B.h≤1/√r.N)
  {q} {R:Score X → Score X → Prop} (hr:q≤(1-r.fee/4)/a.k i) (hq:0≤q)
  (h:R (g.simplex a) (g.simplex (w.swap i a)) ∨
   R (g.simplex (w.swap i a)) (g.simplex a)):
  Offer r e (w.M i*q) R:=by
 apply hp.offer (hp.good.echo_swap i hw hz ho hk hs) _
  (mul_nonneg (hp.good.M_pos i).le hq)
 · rintro v b rfl
   exact h
 · rw [mul_div_assoc',mul_comm _ (w.M i),mul_div_assoc]
   exact mul_le_mul_of_nonneg_left hr (hp.good.M_pos i).le
lemma swap_near [CompleteSpace X] (t:Turn S i) {F}
  (h:F∈(hp.bank s S).set):
  Offer r e (w.M i*((1-4*r.ε)*s.v i))
   (Near s (hp.bank s (S.erase i)) F):=by
 obtain ⟨a,ha,rfl⟩:=hp.of_mem s h
 refine hp.swap_offer i ha.tinyBox.toWide (ha.zone t.daytime) (ha.old t)
  (zero_lt_one.trans_le (ha.toShape.one_le hp.toOk i)) ?_ ?_
  (mul_nonneg hp.ε4.le (hp.v_pos s i).le) ?_
 · rw [ha.slope,ha.height]
   exact hp.small s i
 · rw [ha.slope,div_inv_eq_mul]
   exact mul_le_mul_of_nonneg_right (by linarith only [hp.fee_le,r.ε_pos]) (hp.v_pos s i).le
 · have hm:=(ha.swapped t).mem
   have hs:=(hp.bank_good s _).std hm
   refine .inr ⟨rfl,hs,_,hm,?_⟩
   rw [← hs.inner]
   exact mul_le_of_le_one_right (Score.inner_self_nonneg _) (sub_le_self _ r.spacing_pos.le)
include hp in
lemma has_palette : ∃ p:I.Pattern, ∀ j,p j∈w.low j:=by
 have h (i:ι) : ∃ c,c∈w.low i:=
  card_pos.mp ((hp.A_pos i).trans_le (hp.good.qty_lo i))
 exact Classical.skolem.mp h
lemma east_aux [CompleteSpace X] (t:Turn S i):
  Auxiliary s e (w.M i) (hp.bank s (S.erase i)):=by
 obtain ⟨p,hl⟩:=hp.has_palette
 let z:=1-s.v i
 let k j:=if j=i then z⁻¹ else 0
 let a:=Blob.mk (hp.zoneBox s) w.star p k
 have lb:1-r.fee/4≤z:=sub_le_sub_left (hp.v_tiny s i) _
 have zz:=hp.qpos.trans_le lb
 have zp:0<z⁻¹:=inv_pos.mpr zz
 have zb:z⁻¹≤r.L:=by
  apply le_trans _ hp.two_le_L
  rw [← one_div,div_le_iff₀ zz]
  linarith only [hp.less_fee,lb]
 have kh (j):k j≤r.L:=by unfold k; split; exact zb; exact hp.L_pos.le
 have kn:0≤k:=fun j => by change 0≤k j; unfold k; split; exact zp.le; exact le_rfl
 have ka:a.k i=z⁻¹:=ite_eq_left rfl
 have hw:=hp.wide_zone s p kn
 have ho:w.Old i a:=⟨rfl,fun j => .inl (hl j)⟩
 have hz:=hp.at_zone s p k
 refine ⟨g.simplex a,g.simplex_nonneg _,g.simplex_le_one _,?_,?_,?_⟩
 · rw [Round.tiny]; exact hp.good.old i hw hz ho
 · intro F hF
   obtain ⟨b,hb,rfl⟩:=hp.of_mem s hF
   apply le_of_eq
   apply pred_disjoint
   refine hp.stripe_disjoint hb.tinyBox.toOK hw.toOK (hp.zone_fit s)
    (hb.in_zone t.day_after) le_rfl hb.star i ?_
    (hp.v_pos s i) zz (by simp [z]) (congrFun hb.slope i) ka
   · rw [hb.star,hb.high (notMem_erase _ _)]
     exact fun _ hc => hp.good.high_low hc i _ (hl i)
 · refine hp.swap_offer i (a:=a) hw hz ho (ka.symm ▸ zp) ?_ ?_ hp.less_fee.le ?_
   · exact (mul_le_mul_of_nonneg_right (kh i) hp.floor_pos.le).trans hp.slope_small
   · rw [ka,div_inv_eq_mul]
     apply le_trans _ (mul_le_mul_of_nonneg_left lb hp.qpos.le)
     linarith only [hp.fee_pos,sq_nonneg r.fee]
   · refine .inl ⟨rfl,g.simplex_nonneg _,g.simplex_le_one _,?_⟩
     intro F hF
     obtain ⟨b,hb,rfl⟩:=hp.of_mem s hF
     refine hb.predict ⟨hw.usable,kn⟩ t.day_after le_rfl (by rfl) ?_ kh
     intro j hj
     change 0<k j at hj
     have he:j=i:=by by_contra hn; simp [k,hn] at hj
     subst j
     simpa [Showcase.swap] using hb.high (notMem_erase _ _)
lemma east [CompleteSpace X] (t:Turn S i) {a} (h:Visit r w a):
  Switch s e (w.M i) i (slope r a i) (hp.bank s S) (hp.bank s (S.erase i))
   (g.simplex (hp.test s a S)) (g.simplex (hp.test s a (S.erase i))):=by
 have hw:=hp.test_wide s h S
 have hz:=hp.test_zone s a S
 have ho:w.Old i (hp.test s a S):=by
  refine ⟨rfl,fun j => .inr ?_⟩
  simp only [test]
  split
  · exact .inl (h.labels j)
  · rename_i hj; exact .inr ⟨t.early j hj,rfl⟩
 refine {
  pos:=hp.good.M_pos i
  ratio:=hp.target_ratio s t.mem
  old:=hp.bank_good s S
  new:=hp.bank_good s _
  old_price := ?_
  new_price := ?_
  raise:=fun _ => hp.swap_near s t
  aux:=hp.east_aux s t
  d_lo:=h.lo i
  old_test:=⟨g.simplex_nonneg _,g.simplex_le_one _,by
   rw [Round.tiny]
   exact hp.good.old i hw hz ho⟩
  nonneg:=g.simplex_nonneg _
  comp:=hp.test_comp s h _
  test := ?_
 }
 · intro F hF
   obtain ⟨b,hb,rfl⟩:=hp.of_mem s hF
   rw [Round.tiny]
   exact hp.good.old i hb.tinyBox.toWide (hb.zone t.daytime) (hb.old t)
 · intro F hF
   obtain ⟨b,hb,rfl⟩:=hp.of_mem s hF
   exact hp.relax (hp.good.M_pos i) (hp.good.new i hb.tinyBox (hb.zone t.day_after) (hb.new t))
 · have hk:=h.positive hp.toReady i
   refine hp.swap_offer i hw hz ho hk ?_ ?_ (div_nonneg hp.less_fee.le hk.le) ?_
   · exact (mul_le_mul_of_nonneg_right (h.hi i) hp.floor_pos.le).trans hp.slope_small
   · exact div_le_div_of_nonneg_right (by linarith only [hp.fee_pos]) hk.le
   · rw [test_swap]
     exact .inl ⟨rfl,le_rfl,g.simplex_le_one _⟩
end Court
end BSD.H.Restrict.Move
namespace BSD.H.Restrict.Move
open Real SharedCat P2 Primary Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
variable {V:Type} {e:Effects X V} {η:ℝ}
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {G:Score X → Score Y}
namespace Court
variable (hp:Court r g w e η) (s:Stage r)
def Endgame (hp:Court r g w e η) (s:Stage r) (G:Score X → Score Y):=
 ∀ b z, |z| ≤ log r.L →
  size (⨆ c,s.hi G (g.simplex (hp.finish s b c)) z)≤exp (-z)*(1+r.ε)*s.purse
def cut (hp:Court r g w e η) (s:Stage r) (G:Score X → Score Y)
  (j:ℝ):Y:=(hp.bank s univ).join s G j
variable (he:hp.Endgame s G)
include he
lemma mass_end (f z) (hz : |z| ≤ log r.L):
  ((hp.bank s ∅).profile s G f).m z≤(1+r.ε)*exp (-z):=by
 let grp j b := ⨆ c,s.hi G (g.simplex (hp.finish s b c)) j
 have one (j):size ((hp.bank s ∅).join s G j) ≤ ∑ b,size (grp j b):=by
  apply le_trans _ (size_finset_sup_le univ (grp j))
  apply size_mono
  rw [Bank.join]
  refine iSup₂_le fun F hF => ?_
  obtain ⟨b,c,rfl⟩:=hp.end_mem s hF
  apply le_trans _ (le_sup (f:=grp j) (mem_univ b))
  exact le_iSup_of_le c le_rfl
 simp only [Bank.profile,div_le_iff₀ (hp.target_pos s _)]
 rw [target_eq,prod_empty,mul_one,Stage.prize]
 apply ((one z).trans (sum_le_sum (fun b _ => he b z hz))).trans
 simp [Round.Bin]
 exact le_of_eq (by ring)
variable [CompleteSpace X] [CompleteSpace Y] {a:Blob I}
def path (hp:Court r g w e η) (s:Stage r) (G:Score X → Score Y)
  (a:Blob I) (S:Finset (P2.Primary.Axis ι)):Profile:=
 (hp.bank s S).profile s G (g.simplex (if ⊥∈S then a else hp.test s a S))
lemma route (ht:Trusted s e G) (h:Visit r w a):
  Profile.Run r.ε (log r.L) (slope r a) (hp.path s G a):=by
 unfold path
 constructor
 · simp only [notMem_empty, ↓reduceIte]
   have b:=hp.bank_good s ∅
   exact ⟨b.sound hp.toReady G _,hp.mass_end s he _,
    b.terminal hp.toReady ht.tails (g.simplex_nonneg _)
     (g.simplex_le_one _) (fun _ => hp.terminal s h)⟩
 intro S i up hi low
 induction i using WithBot.recBotCoe with
 | bot =>
   rw [ite_eq_left hi,ite_eq_right (notMem_erase _ _),
    eq_univ_of_forall (fun j => up ⊥ hi j bot_le)]
   exact (hp.dawn s h).step hp.toReady ht
 | coe i =>
   have t:Turn S i:=⟨fun k => (WithBot.bot_lt_coe i).not_ge (low ⊥ k),hi,
    fun j hj => lt_of_not_ge (fun k => hj (up _ hi _ (WithBot.coe_le_coe.mpr k)))⟩
   rw [ite_eq_right t.daytime,ite_eq_right t.day_after]
   exact (hp.east s t h).step hp.toReady ht
end Court
end BSD.H.Restrict.Move
end
end CurveBSD
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
namespace BSD.P2.Gauss
open CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat
def stroke {C:Type*} [Category* C] [MonoidalCategory C] (X:C):ℕ → C
 | 0 => 𝟙_ C
 | n+1 => stroke X n ⊗ X
variable {d:Type} {p:SVal d} {T:Test d}
variable {C:Type*} [Category* C] [Abelian C] [Linear ℚ C]
namespace Amplify
open scoped Classical
private lemma direct {I:Type} [Fintype I] {W Y Z:I → C} {g : ∀ i,Y i ⟶ Z i}
  (h : ∀ i,T.Factors (W i) (g i)):T.Factors (⨁ W) (biproduct.map g):=by
 choose a b e using h
 refine ⟨fun j => biproduct.map (a · j),fun j => biproduct.map (b · j),fun k => ?_⟩
 apply biproduct.hom_ext'
 intro i
 simpa [Preadditive.comp_sum,Preadditive.sum_comp] using
  congrArg (· ≫ biproduct.ι Z i) (e i k)
variable [Length C] {X A B Y Z:C}
private lemma ambient (hx:Safe p X)
  (u:B ⟶ X) [Mono u] (v:B ⟶ A) [Epi v]
  {g:Y ⟶ Z} (h:T.Factors A g):
  T.price p*rk g≤T.budget p*len X:=by
 obtain ⟨_,_,e,h'⟩:=h.of_epi v
 obtain ⟨_,_,e',hf⟩:=h'.of_mono u
 rw [← e, ← e']
 exact hx T _ hf
private def Achieve (p:SVal d) (T:Test d) (A:C) (c:ℝ):Prop:=
 ∃ (Y Z:C) (g:Y ⟶ Z),T.Factors A g ∧
  T.price p*rk g=T.budget p*(c*len A)
variable {c:ℝ}
private lemma Achieve.direct {I:Type} [Fintype I] {W:I → C}
  (h : ∀ i,Achieve p T (W i) c):Achieve p T (⨁ W) c:=by
 choose Y Z g hf e using h
 refine ⟨_,_,_,Amplify.direct hf,?_⟩
 simp [rk_biproduct_map,len_biproduct,Finset.mul_sum,e]
variable [MonoidalCategory C] [Length.Multiplicative C] [TensorExact C]
private lemma Achieve.whisker (h:Achieve p T A c):Achieve p T (A ⊗ B) c:=by
 obtain ⟨_,_,_,hf,e⟩:=h
 exact ⟨_,_,_,hf.whiskerRight _,by rw [rk_whiskerRight, ← mul_assoc,e,len_tensor_obj]; ring⟩
private lemma Achieve.prod {U:Test d} {r:ℝ} (hp:Scalar p)
  (h:Achieve p T A c) (h':Achieve p U B r):
  Achieve p (T.prod U) (A ⊗ B) (c*r):=by
 obtain ⟨_,_,_,hf,e⟩:=h
 obtain ⟨_,_,_,hf',e'⟩:=h'
 refine ⟨_,_,_,hf.tensor hf',?_⟩
 rw [Test.prod_price _ _ hp,rk_tensorHom,mul_mul_mul_comm,e,e',
  Test.prod_budget _ _ hp,len_tensor_obj]
 ring
private def first:Test d where
 I:=Unit
 F:=Format.leg 0 Unit
 n:=Unit
 m:=Unit
 s _:=1
 t _:=1
private def repeatTest (T:Test d):ℕ → Test d
 | 0 => first
 | n+1 => (repeatTest T n).prod T
private lemma first_budget (hp:Scalar p):first.budget p=1:=
 by dsimp [Test.budget,first]; apply hp.one
omit [MonoidalCategory C] [Length.Multiplicative C] [TensorExact C] in
private lemma achieve_first (hp:Scalar p):Achieve p first A 1:=by
 have e:first.price p=1:=by dsimp [Test.price,first]; apply hp.one
 refine ⟨_,_,𝟙 A,⟨fun _ => 𝟙 A,fun _ => 𝟙 A, ?_⟩,
  by rw [e,rk_id,first_budget hp,one_mul,one_mul]⟩
 intro
 change (1:ℚ)•𝟙 A = ∑ _:Unit×Unit,(1:ℚ)•(𝟙 A ≫ 𝟙 A)
 simp
private lemma budget_pos (hp:Scalar p) (h:0<T.budget p) (n):
  0<(repeatTest T n).budget p:=by
 induction n with
 | zero => rw [repeatTest,first_budget hp]; norm_num
 | succ _ ih => rw [repeatTest,Test.prod_budget _ _ hp]; exact mul_pos ih h
private lemma trials
  (u:B ⟶ X) [Mono u] (v:B ⟶ A) [Epi v]
  (hp:Scalar p) (h:Achieve p T A c)
  (q:ℝ) (hq:len A=q*len X)
  {m : ℕ} (hm : 1 < m) (k : ℕ) (hk : k < m) :
  ∃ a:Book (stroke X k),
   (∀ i,(a.gen i).wt≤k*m∧(a.gen i).wt % m≤k ∧
    Achieve p (repeatTest T ((a.gen i).wt % m)) (a.gen i).part (c^((a.gen i).wt % m))) ∧
   ∑ i,((a.gen i).wt % m:ℕ)*len (a.gen i).part =
    k*q*len (stroke X k):=by
 induction k with
 | zero =>
   refine ⟨unit _,fun i => ?_, ?_⟩
   · simpa [unit,repeatTest] using achieve_first (A:=stroke X 0) hp
   · simp [unit]
 | succ k ih =>
   obtain ⟨a,go,s⟩:=ih (by omega)
   have inc (i):((a.gen i).wt+1) % m=(a.gen i).wt % m+1:=by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt]
    have:=(go i).2.1; omega
   rw [stroke]
   refine ⟨a.prod (basicBook u v hm), ?_, ?_⟩
   · rintro ⟨i,j⟩
     obtain ⟨hw,hc,ha⟩:=go i
     rw [Nat.succ_mul]
     rcases j with _|(_|_) <;>
      simp only [Book.prod,basicBook,Seed.prod,basicSeeds,add_zero,Nat.add_mod_right,
       inc] <;>
      refine ⟨by omega,by omega, ?_⟩
     · exact ha.whisker
     · exact ha.whisker
     · rw [pow_succ,repeatTest]
       exact Achieve.prod hp ha h
   · change (∑ i:a.I×Option Bool,
       (((a.gen i.1).wt+(basicSeeds u v m i.2).wt) % m:ℕ) *
       len ((a.gen i.1).part ⊗ (basicSeeds u v m i.2).part))=_
     simp only [Fintype.sum_prod_type,
      Fintype.sum_option,Fintype.sum_bool,basicSeeds,len_tensor_obj, add_zero,Nat.add_mod_right,inc,Nat.cast_add,Nat.cast_one]

     trans ∑ i,((((a.gen i).wt % m:ℕ):ℝ)*len (a.gen i).part*len X +
      len (a.gen i).part*len A)
     · apply Finset.sum_congr rfl
       intro i _
       rw [len_kernel,rk_of_epi,len_cokernel,rk_of_mono]
       ring
     rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,s,a.total,hq]
     ring
open Filter Finset
private lemma large {q:ℝ} (hq:0<q) (hc:1<c):
  ∃ k:ℕ,0<k∧3*(k:ℝ)^2<c^(q/2*k)*(q/2):=by
 have h:=(tendsto_pow_const_div_const_pow_of_one_lt 2
  (Real.one_lt_rpow hc (half_pos hq))).eventually
  (gt_mem_nhds (by positivity:0<q/6))
 obtain ⟨k,hk,h⟩:=((eventually_gt_atTop 0).and h).exists
 have:0<c:=zero_lt_one.trans hc
 refine ⟨k,hk,?_⟩
 rw [Real.rpow_mul_natCast this.le]
 linarith only [(div_lt_iff₀ (by positivity)).mp h]
private lemma choose_page {N:ℕ} (hN:0<N) {q L k:ℝ} (hq:0<q) (hL:0<L) (hk:0<k)
  {hits mass : ℕ → ℝ} (bound : ∀ n, hits n ≤ k) (pos : ∀ n, 0 ≤ mass n)
  (tot : ∑ n∈range N,mass n=L)
  (mean : ∑ n∈range N,hits n*mass n=k*q*L):
  ∃ n<N,q/2*k≤hits n∧q/2*L≤N*mass n:=by
 have le : ∑ _n∈range N,q/2*k*L ≤
   ∑ n∈range N,N*((hits n-q/2*k)*mass n):=by
  rw [← Finset.mul_sum]
  simp only [sub_mul,sum_sub_distrib,mean, ← Finset.mul_sum,tot,sum_const,
   card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)
 obtain ⟨n,hn,h⟩:=exists_le_of_sum_le ⟨0,mem_range.mpr hN⟩ le
 refine ⟨n,mem_range.mp hn, ?_, ?_⟩
 · have hp:=(by positivity:0<q/2*k*L).trans_le h
   exact sub_nonneg.mp (pos_of_mul_pos_left
    (pos_of_mul_pos_right hp (by positivity)) (pos n)).le
 · have small:hits n-q/2*k≤k:=(sub_le_self _ (by positivity)).trans (bound n)
   apply le_of_mul_le_mul_left _ hk
   calc
    _=q/2*k*L:=by ring
    _≤N*(k*mass n):=h.trans (by gcongr; exact pos n)
    _=_:=by ring
private lemma no_gain
  (u:B ⟶ X) [Mono u] (v:B ⟶ A) [Epi v]
  (hp:Scalar p) (hs : ∀ k:ℕ,0<k → Safe p (stroke X k))
  (hl:0<len A)
  (ht:0<T.budget p) (h:Achieve p T A c):c≤1:=by
 by_contra! hc
 have c0:=zero_lt_one.trans hc
 have hx:=(hl.trans_le (len_le_of_epi v)).trans_le (len_le_of_mono u)
 let q:=len A/len X
 have q0:0<q:=div_pos hl hx
 have hq:len A=q*len X:=(div_mul_cancel₀ _ hx.ne').symm
 obtain ⟨k,hk,hbig⟩:=large q0 hc
 let m:=k+1
 let N:=3*k^2
 obtain ⟨a,go,s⟩:=trials u v hp h q hq (m:=m) (by omega) k (by omega)
 have hN (i):(a.gen i).wt<N:=by
  apply (go i).1.trans_lt
  unfold N m
  nlinarith
 have hL (j):0<len (stroke X j):=by
  induction j with
  | zero => rw [stroke,Length.Multiplicative.len_unit]; norm_num
  | succ j ih => rw [stroke,len_tensor_obj]; exact mul_pos ih hx
 let hits (n:ℕ):ℝ:=(n % m:ℕ)
 let mass (n:ℕ):ℝ:=len (a.page n)
 obtain ⟨n,hn,high,heavy⟩:=choose_page (N:=N) (by unfold N; positivity)
  q0 (hL k) (Nat.cast_pos.mpr hk) (hits:=hits) (mass:=mass)
  (fun n => Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.mod_lt n (Nat.succ_pos k))))
  (fun _ => len_nonneg _) (by
   simp only [mass,Book.page,len_biproduct]
   rw [a.total_pages hN (fun i => len (a.gen i).part),a.total])
  (by
   rw [← s, ← a.total_pages hN]
   simp only [mass,Book.page,len_biproduct,Finset.mul_sum,hits]
   exact sum_congr rfl fun n _ => sum_congr rfl fun i _ => by rw [i.property])
 have ah:Achieve p (repeatTest T (n % m)) (a.page n) (c^(n % m)):=
  Achieve.direct fun i => by simpa only [i.property] using (go i).2.2
 have ub:c^(n % m)*mass n≤len (stroke X k):=by
  obtain ⟨π,_⟩:=a.onto_page hN hn
  obtain ⟨_,_,_,hf,e⟩:=ah
  have b:=ambient (hs k hk) (image.ι _) π hf
  rw [e] at b
  exact le_of_mul_le_mul_left b (budget_pos hp ht _)
 have big:(N:ℝ)<c^(n % m)*(q/2):=by
  unfold N; push_cast
  apply hbig.trans_le
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hc.le high
 apply lt_irrefl ((N:ℝ)*len (stroke X k))
 calc
  _<c^(n % m)*(q/2*len (stroke X k)):=by
   rw [← mul_assoc]
   exact mul_lt_mul_of_pos_right big (hL k)
  _≤c^(n % m)*(N*mass n):=mul_le_mul_of_nonneg_left heavy (by positivity)
  _≤_:=by rw [mul_left_comm]; gcongr
end Amplify
end BSD.P2.Gauss
namespace BSD.P2.Gauss
open CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat
lemma Safe.safe_subquot
  {d:Type} {p:SVal d} (hp:Scalar p)
  {C:Type*} [Category* C] [Abelian C] [Linear ℚ C] [Length C]
  [MonoidalCategory C] [Length.Multiplicative C] [TensorExact C]
  {X A B:C} (u:B ⟶ X) [Mono u] (v:B ⟶ A) [Epi v]
  (hs : ∀ k:ℕ,0<k → Safe p (stroke X k)):Safe p A:=by
 intro T Y Z g hf
 rcases (len_nonneg A).eq_or_lt with ha|ha
 · rw [← ha,mul_zero]
   by_cases he:T.t=0
   · simp [Test.price,he,hp.zero]
   obtain ⟨i,hi⟩:=Function.ne_iff.mp he
   obtain ⟨a,b,e⟩:=hf
   have z:=Length.faithful ha.symm
   have g0:T.t i•g=0:=by
    rw [e]
    exact Finset.sum_eq_zero fun j _ => by rw [z.eq_of_tgt (a j.1) 0,zero_comp,smul_zero]
   rw [(smul_eq_zero.mp g0).resolve_left hi,rk_zero,mul_zero]
 have hb:0≤T.budget p:=hp.nonneg _ _
 rcases hb.eq_or_lt with ht|ht
 · have x:Safe p X:=(hs 1 (by decide)).iso (λ_ X)
   simpa only [← ht,zero_mul] using Amplify.ambient x u v hf
 apply (div_le_one (mul_pos ht ha)).mp
 exact Amplify.no_gain u v hp hs ha ht
  ⟨_,_,_,hf,by rw [mul_left_comm,div_mul_cancel₀ _ (mul_pos ht ha).ne']⟩
end BSD.P2.Gauss
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Gauss
open CurveBSD
open CategoryTheory CategoryTheory Limits BSD.SharedCat
variable {C:Type*} [Category* C] [Abelian C]
 {X Y Z A B:C}
namespace Hetero
def Apart (X Y:C):Prop:=
 ∀ ⦃A B:C⦄ (a:A ⟶ X) (b:X ⟶ B) (c:A ⟶ Y) (d:Y ⟶ B),
  a ≫ b=c ≫ d → c ≫ d=0
lemma Apart.symm (h:Apart X Y):Apart Y X:=
 fun _ _ c d a b e => e.symm.trans (h a b c d e.symm)
lemma apart_of_split (s:SumFrame X Y Z)
  (h : ∀ u:Subobject Z,u.MapsTo (s.fst ≫ s.inl) u):
  Apart X Y:=by
 intro A B a b c d e
 let f:A ⟶ Z:=s.bin.lift a c
 let g:Z ⟶ B:=s.bin.desc b (-d)
 have he:imageSubobject f≤kernelSubobject g:=by
  rw [Subobject.image_le_kernel_iff]
  simp [f,g,e]
 have hp:=(h _).push_le.trans he
 rw [← Subobject.image_comp,Subobject.image_le_kernel_iff] at hp
 simpa [f,g,e] using hp
lemma Apart.sum (h:Apart X Y) {ι:Type} (s:Finset ι)
  (a:ι → (A ⟶ X)) (b:ι → (X ⟶ B)) (c:A ⟶ Y) (d:Y ⟶ B)
  (e : ∑ i∈s,a i ≫ b i=c ≫ d):c ≫ d=0:=by
 classical
 induction s using Finset.induction_on generalizing B with
 | empty => rw [← e,Finset.sum_empty]
 | @insert j t hj ih =>
   let q:=cokernel.π (b j)
   rw [Finset.sum_insert hj] at e
   have eq:(c ≫ d) ≫ q=0:=by
    rw [Category.assoc]
    apply ih (fun i => b i ≫ q)
    simpa [q,Preadditive.sum_comp] using congrArg (· ≫ q) e
   obtain ⟨A',p,_,f,hf⟩:=
    (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
     (cokernelIsCokernel (b j)) _).mp eq
   rw [← cancel_epi p,comp_zero, ← Category.assoc]
   exact h f (b j) _ _ (by rw [Category.assoc,hf])
lemma Apart.copies (h:Apart X Y) (ι:Type) [Fintype ι]:
  Apart (⨁ fun _:ι => X) Y:=by
 intro A B a b c d e
 refine h.sum Finset.univ (fun i => a ≫ biproduct.π _ i)
  (fun i => biproduct.ι (fun _:ι => X) i ≫ b) c d ?_
 simpa [Preadditive.sum_comp,Preadditive.comp_sum,e, -biproduct.total] using
  congrArg (fun f => a ≫ f ≫ b) biproduct.total
variable [Linear ℚ C] {d:Type}
def block (T:Test d) (a:T.n → (A ⟶ X)) (b:T.m → (X ⟶ B))
  (i:T.I):A ⟶ B:=
 ∑ z,T.s (i,z)•(a z.1 ≫ b z.2)
lemma block_eq (T:Test d) (a:T.n → (A ⟶ X)) (b:T.m → (X ⟶ B)) (i:T.I):
  block T a b i=(biproduct.lift (f:=fun _:T.n×T.m => X) (fun z => a z.1)) ≫
   biproduct.desc (fun z => T.s (i,z)•b z.2):=by
 rw [biproduct.lift_desc]
 simp [block]
lemma Apart.factor (h:Apart X Y) (T:Test d)
  (a:T.n → (A ⟶ X)) (b:T.m → (X ⟶ B))
  (c:T.n → (A ⟶ Y)) (d':T.m → (Y ⟶ B))
  (g:A ⟶ B) (e : ∀ i,T.t i•g=block T a b i+block T c d' i)
  (j:T.I) (hj:T.t j≠0):
  T.Factors Y ((T.t j)⁻¹•block T c d' j):=by
 refine ⟨c,d',fun i => ?_⟩
 apply sub_eq_zero.mp
 change _-block T c d' i=0
 have comm:
   block T a b i-T.t i•(T.t j)⁻¹•block T a b j =
   T.t i•(T.t j)⁻¹•block T c d' j-block T c d' i:=by
  rw [sub_eq_sub_iff_add_eq_add, ← e,add_comm, ← smul_add, ← smul_add, ← e,inv_smul_smul₀ hj]
 simp only [block_eq, ← Linear.comp_smul, ← Preadditive.comp_sub] at comm ⊢
 exact ((h.symm.copies _).symm.copies _) _ _ _ _ comm
lemma factor_split (s:SumFrame X Y Z)
  (h : ∀ u:Subobject Z,u.MapsTo (s.fst ≫ s.inl) u)
  {T:Test d} {g:A ⟶ B} (ht:T.t≠0) (hf:T.Factors Z g):
  ∃ g₁ g₂:A ⟶ B,g=g₁+g₂∧T.Factors X g₁∧T.Factors Y g₂:=by
 have hd:=apart_of_split s h
 obtain ⟨j,hj⟩ : ∃ j,T.t j≠0:=by simpa [funext_iff] using ht
 obtain ⟨a,b,e⟩:=hf
 have e' (i:T.I):
   T.t i•g=block T (fun t => a t ≫ s.fst) (fun t => s.inl ≫ b t) i +
    block T (fun t => a t ≫ s.snd) (fun t => s.inr ≫ b t) i:=by
  simp only [e,block, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← smul_add]
  congr 1
  simpa only [Preadditive.add_comp,Preadditive.comp_add,Category.id_comp,
   Category.assoc] using congrArg (fun f => a z.1 ≫ f ≫ b z.2) s.total.symm
 refine ⟨_,_,?_,
  hd.symm.factor _ _ _ _ _ g (fun i => (e' i).trans (add_comm ..)) j hj,
  hd.factor _ _ _ _ _ g e' j hj⟩
 rw [← smul_add, ← e',inv_smul_smul₀ hj]
end Hetero
variable [Linear ℚ C] {d:Type} {p:SVal d} [Length C]
lemma Safe.of_sum (hp:Scalar p)
  (s:SumFrame X Y Z)
  (h : ∀ u:Subobject Z,u.MapsTo (s.fst ≫ s.inl) u)
  (hx:Safe p X) (hy:Safe p Y):
  Safe p Z:=by
 intro T A B g hf
 by_cases ht:T.t=0
 · rw [Test.price,ht,hp.zero,zero_mul]
   exact mul_nonneg (hp.nonneg ..) (len_nonneg _)
 obtain ⟨g₁,g₂,rfl,h₁,h₂⟩:=Hetero.factor_split s h ht hf
 refine (mul_le_mul_of_nonneg_left (rk_add_le g₁ g₂) (hp.nonneg ..)).trans ?_
 rw [show len Z=len X+len Y from
  (len_iso (s.bin.iso (.std ..))).trans (len_biprod ..)]
 rw [mul_add,mul_add]
 exact add_le_add (hx _ _ h₁) (hy _ _ h₂)
end CurveBSD.BSD.P2.Gauss
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Gauss
open CurveBSD
open CategoryTheory CategoryTheory Limits Opposite Preadditive
variable {C:Type*} [Category* C] [Abelian C] {X Y Z T:C}
namespace Hetero
def Split (s:SumFrame X Y Z):Prop:=
 ∀ u:Subobject Z,u.MapsTo (s.fst ≫ s.inl) u
lemma Split.swap {s:SumFrame X Y Z} (h:Split s):Split s.swap:=by
 intro u
 have e:s.swap.fst ≫ s.swap.inl=𝟙 Z-s.fst ≫ s.inl:=by
  rw [eq_sub_iff_add_eq,add_comm]; exact s.total
 rw [e]
 exact (Subobject.MapsTo.id u).sub (h u)
private lemma corner (s:SumFrame X Y Z) (h:Split s) (i:T ⟶ Z) [Mono i]:
  ∃ A, ∃ j:A ⟶ X,Mono j ∧
   ∃ a:T ⟶ A, ∃ b:A ⟶ T,a ≫ j=i ≫ s.fst∧b ≫ i=j ≫ s.inl:=by
 let f:=i ≫ s.fst
 have k:(image.ι f ≫ s.inl) ≫ cokernel.π i=0:=by
  have hu:imageSubobject i≤kernelSubobject (cokernel.π i):=
   Subobject.image_le_kernel_iff.mpr (cokernel.condition i)
  have hk:=(h _).push_le.trans hu
  rw [← Subobject.image_comp,Subobject.image_le_kernel_iff] at hk
  rw [← cancel_epi (factorThruImage f)]
  simpa [f] using hk
 exact ⟨_,image.ι f,inferInstance,factorThruImage f,
  Abelian.monoLift _ _ k,image.fac f,Abelian.monoLift_comp ..⟩
lemma via_mono (s:SumFrame X Y Z) (h:Split s) (i:T ⟶ Z) [Mono i]:
  ∃ A B, ∃ j:A ⟶ X, ∃ k:B ⟶ Y,Mono j∧Mono k ∧
   ∃ t:SumFrame A B T,Split t:=by
 obtain ⟨A,j,_,a,b,ha,hb⟩:=corner s h i
 obtain ⟨B,k,_,c,d,hc,hd⟩:=corner s.swap h.swap i
 change c ≫ k=i ≫ s.snd at hc
 change d ≫ i=k ≫ s.inr at hd
 have hl:(a ≫ b) ≫ i=i ≫ s.fst ≫ s.inl:=by
  rw [Category.assoc,hb, ← Category.assoc,ha,Category.assoc]
 have hr:(c ≫ d) ≫ i=i ≫ s.snd ≫ s.inr:=by
  rw [Category.assoc,hd, ← Category.assoc,hc,Category.assoc]
 let t:SumFrame A B T:={
  fst:=a
  snd:=c
  inl:=b
  inr:=d
  inl_fst:=by rw [← cancel_mono j,Category.assoc,ha, ← Category.assoc,hb]; simp
  inl_snd:=by rw [← cancel_mono k,Category.assoc,hc, ← Category.assoc,hb]; simp
  inr_fst:=by rw [← cancel_mono j,Category.assoc,ha, ← Category.assoc,hd]; simp
  inr_snd:=by rw [← cancel_mono k,Category.assoc,hc, ← Category.assoc,hd]; simp
  total:=by
   rw [← cancel_mono i,add_comp,hl,hr, ← comp_add,s.total]
   simp
 }
 refine ⟨_,_,j,k,inferInstance,inferInstance,t,fun u => ?_⟩
 change u.push (a ≫ b)≤u
 rw [← Subobject.push_le_push_iff i, ← Subobject.push_comp,hl,Subobject.push_comp]
 exact h _
private def dual (s:SumFrame X Y Z):SumFrame (op X) (op Y) (op Z) where
 fst:=s.inl.op
 snd:=s.inr.op
 inl:=s.fst.op
 inr:=s.snd.op
 inl_fst:=by rw [← op_comp,s.inl_fst]; rfl
 inl_snd:=by rw [← op_comp,s.inr_fst]; rfl
 inr_fst:=by rw [← op_comp,s.inl_snd]; rfl
 inr_snd:=by rw [← op_comp,s.inr_snd]; rfl
 total:=by rw [← op_comp, ← op_comp, ← op_add,s.total]; rfl
private def undual {X Y Z:Cᵒᵖ} (s:SumFrame X Y Z):SumFrame (unop X) (unop Y) (unop Z) where
 fst:=s.inl.unop
 snd:=s.inr.unop
 inl:=s.fst.unop
 inr:=s.snd.unop
 inl_fst:=by rw [← unop_comp,s.inl_fst]; rfl
 inl_snd:=by rw [← unop_comp,s.inr_fst]; rfl
 inr_fst:=by rw [← unop_comp,s.inl_snd]; rfl
 inr_snd:=by rw [← unop_comp,s.inr_snd]; rfl
 total:=by rw [← unop_comp, ← unop_comp, ← unop_add,s.total]; rfl
lemma via_epi (s:SumFrame X Y Z) (h:Split s) (i:Z ⟶ T) [Epi i]:
  ∃ A B, ∃ j:X ⟶ A, ∃ k:Y ⟶ B,Epi j∧Epi k ∧
   ∃ t:SumFrame A B T,Split t:=by
 have hd:Split (dual s):=by
  intro u
  rw [Subobject.MapsTo, ← Subobject.unopp_le_unopp,Subobject.unopp_push,
   ← Subobject.push_le_iff_le_pull]
  exact h _
 obtain ⟨A,B,j,k,_,_,t,ht⟩:=via_mono _ hd i.op
 refine ⟨_,_,j.unop,k.unop,inferInstance,inferInstance,undual t,fun u => ?_⟩
 rw [Subobject.MapsTo, ← Subobject.opp_le_opp,Subobject.opp_push,
  ← Subobject.push_le_iff_le_pull]
 exact ht _
end Hetero
open SharedCat
variable [Linear ℚ C] [Length C] {d:Type} {p:SVal d}
def Hereditary (p:SVal d) (X:C):Prop:=
 ∀ {T U:C} (i:T ⟶ X) (q:T ⟶ U),Mono i → Epi q → Safe p U
namespace Hereditary
lemma safe (h:Hereditary p X):Safe p X:=
 h (𝟙 X) (𝟙 X) inferInstance inferInstance
lemma subquot (h:Hereditary p X) (i:Y ⟶ X) (q:Y ⟶ Z) [Mono i] [Epi q]:
  Hereditary p Z:=
 fun j r _ _ => h (pullback.fst q j ≫ i) (pullback.snd _ _ ≫ r) inferInstance inferInstance
lemma sum (hp:Scalar p) (s:SumFrame X Y Z) (hs:Hetero.Split s)
  (hx:Hereditary p X) (hy:Hereditary p Y):Hereditary p Z:=by
 intro T U i q _ _
 obtain ⟨A,B,a,b,ha,hb,t,ht⟩:=Hetero.via_mono s hs i
 obtain ⟨D,E,c,f,hc,hf,u,hu⟩:=Hetero.via_epi t ht q
 exact Safe.of_sum hp u hu (hx a c ha hc) (hy b f hb hf)
end Hereditary
end CurveBSD.BSD.P2.Gauss
end
namespace CurveBSD.BSD.P7.Transport
open SharedCat MeasureTheory
open scoped BigOperators
structure Cut where
 h:ℝ
 t:ℝ
 abs_le : |t| ≤ h
abbrev Test (ι X:Type*) [Preorder X]:=ι → (ℝᵒᵈ →o X)
variable {ι X:Type*} [Lattice X]
def readTest (K:Test ι X) (i:ι) (s:ℝ):=K i (OrderDual.toDual s)
lemma readTest_inf (K L:Test ι X) (i:ι) (s:ℝ):
  readTest (K⊓L) i s=readTest K i s⊓readTest L i s:=rfl
lemma readTest_anti (K:Test ι X) (i:ι):Antitone (readTest K i):=
 fun _ _ h => (K i).monotone h
lemma test_ext {K L:Test ι X} (h : ∀ i s,readTest K i s=readTest L i s):K=L:=by
 ext i s
 exact h i s
lemma test_le {K L:Test ι X}:
  K≤L ↔ ∀ i s,readTest K i s≤readTest L i s:=Iff.rfl
variable [BoundedOrder X]
lemma readTest_top (i:ι) (s:ℝ):
  readTest (⊤:Test ι X) i s=⊤:=rfl
lemma readTest_finset_inf {α:Type*} (I:Finset α) (f:α → Test ι X) (i:ι) (s:ℝ):
  readTest (I.inf f) i s=I.inf fun a => readTest (f a) i s:=by
 classical
 induction I using Finset.induction with
 | empty => simp only [Finset.inf_empty,readTest_top]
 | insert a I ha ih => simp only [Finset.inf_insert,readTest_inf,ih]
def fixed {ι:Type*} (a:X):Test ι X:=fun _ => OrderHom.const _ a
omit [BoundedOrder X] in
lemma readTest_fixed (a:X) (i:ι) (s:ℝ):
  readTest (fixed a) i s=a:=rfl
variable [MetricSpace X] [LengthLattice X] [Fintype ι]
lemma dirInt {P Q:ℝ → X} (hP:Antitone P) (hQ:Antitone Q) (a b:ℝ):
  IntervalIntegrable (fun s => dirDist (P s) (Q s)) volume a b:=
 (size_mono.comp_antitone hP).intervalIntegrable.sub
  (size_mono.comp_antitone (hP.inf hQ)).intervalIntegrable
lemma distInt {P Q:ℝ → X} (hP:Antitone P) (hQ:Antitone Q) (a b:ℝ):
  IntervalIntegrable (fun s => dist (P s) (Q s)) volume a b:=by
 simp only [dist_eq_dirDist_add]
 exact (dirInt hP hQ a b).add (dirInt hQ hP a b)
namespace Cut
variable (q:Cut)
lemma nonneg:0≤q.h:=(abs_nonneg _).trans q.abs_le
lemma lo : -q.h≤q.h:=neg_le_self q.nonneg
lemma weight_nonneg:0≤q.h-q.t:=sub_nonneg.mpr ((le_abs_self _).trans q.abs_le)
lemma weight_le:q.h-q.t≤2*q.h:=by linarith only [neg_le_abs q.t,q.abs_le]
def gap (K L:Test ι X):=
 𝔼 i, ∫ s in -q.h..q.h,dirDist (readTest K i s) (readTest L i s)
def value (K:Test ι X):=cost q.h q.t (readTest K)
def fee (U:X):=(q.h-q.t)*dirDist ⊤ U
lemma value_eq (K:Test ι X):
  q.value K = ⨅ U,q.fee U+q.gap (fixed U) K:=rfl
open intervalIntegral
omit [Fintype ι] in
lemma intTest (K L:Test ι X) (i:ι):
  IntervalIntegrable (fun s => dirDist (readTest K i s) (readTest L i s)) volume (-q.h) q.h:=
 dirInt (readTest_anti ..) (readTest_anti ..) _ _
lemma gap_nonneg (K L:Test ι X):0≤q.gap K L:=
 Finset.expect_nonneg (fun _ _ => integral_nonneg q.lo (fun _ _ => dirDist_nonneg ..))
lemma gap_eq_zero {K L:Test ι X} (h:K≤L):q.gap K L=0:=by
 have h0 (i:ι) (s:ℝ):dirDist (readTest K i s) (readTest L i s)=0:=
  dirDist_eq_zero.mpr (test_le.mp h i s)
 simp [gap,h0]
lemma pair_le_pair {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {K L K' L':Test ι X} {M N M' N':Test ι Y}
  (h : ∀ i s,
   dirDist (readTest K i s) (readTest L i s)+dirDist (readTest M i s) (readTest N i s) ≤
   dirDist (readTest K' i s) (readTest L' i s)+dirDist (readTest M' i s) (readTest N' i s)):
  q.gap K L+q.gap M N≤q.gap K' L'+q.gap M' N':=by
 unfold gap
 rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
 refine Finset.expect_le_expect (fun i _ => ?_)
 rw [← integral_add (q.intTest K L i) (q.intTest M N i),
  ← integral_add (q.intTest K' L' i) (q.intTest M' N' i)]
 exact integral_mono q.lo ((q.intTest ..).add (q.intTest ..))
  ((q.intTest ..).add (q.intTest ..)) (h i)
private lemma gap_le_pair {K L K' L' M' N':Test ι X}
  (h : ∀ i s,dirDist (readTest K i s) (readTest L i s) ≤
   dirDist (readTest K' i s) (readTest L' i s)+dirDist (readTest M' i s) (readTest N' i s)):
  q.gap K L≤q.gap K' L'+q.gap M' N':=by
 refine (le_add_of_nonneg_right (q.gap_nonneg K K)).trans (q.pair_le_pair (fun i s => ?_))
 rw [dirDist_eq_zero.mpr le_rfl,add_zero]
 exact h i s
lemma gap_triangle (K L M:Test ι X):
  q.gap K M≤q.gap K L+q.gap L M:=
 q.gap_le_pair (fun _ _ => dirDist_triangle ..)
lemma gap_inf (K L M N:Test ι X):
  q.gap (K⊓M) (L⊓N)≤q.gap K L+q.gap M N:=by
 refine q.gap_le_pair (fun i s => ?_)
 rw [readTest_inf,readTest_inf]
 exact (dirDist_triangle _ _ _).trans
  (add_le_add (dirDist_inf_right_le ..) (dirDist_inf_left_le ..))
lemma gap_inf_right (K L M:Test ι X):
  q.gap (K⊓M) (L⊓M)≤q.gap K L:=
 (q.gap_inf ..).trans (by rw [q.gap_eq_zero le_rfl,add_zero])
lemma gap_finset_inf {α:Type*} (I:Finset α) (K L:α → Test ι X):
  q.gap (I.inf K) (I.inf L) ≤ ∑ a∈I,q.gap (K a) (L a):=by
 classical
 induction I using Finset.induction with
 | empty => rw [Finset.inf_empty,Finset.inf_empty,q.gap_eq_zero le_rfl,Finset.sum_empty]
 | insert a I ha ih =>
   rw [Finset.inf_insert,Finset.inf_insert,Finset.sum_insert ha]
   exact (q.gap_inf ..).trans (add_le_add le_rfl ih)
lemma fee_def (U:X):q.fee U=(q.h-q.t)*codim U:=by
 rw [fee,dirDist_top_eq_codim]
lemma fee_top:q.fee (⊤:X)=0:=by rw [fee_def,codim_top,mul_zero]
lemma fee_nonneg (U:X):0≤q.fee U:=
 mul_nonneg q.weight_nonneg (dirDist_nonneg ..)
lemma value_le (K:Test ι X) (U:X):
  q.value K≤q.fee U+q.gap (fixed U) K:=by
 rw [value_eq]
 apply ciInf_le
 exact ⟨0,by rintro _ ⟨V,rfl⟩; exact add_nonneg (q.fee_nonneg V) (q.gap_nonneg ..)⟩
lemma le_value (K:Test ι X) {a:ℝ} (h : ∀ U,a≤q.fee U+q.gap (fixed U) K):
  a≤q.value K:=by
 rw [value_eq]
 exact le_ciInf h
lemma value_nonneg (K:Test ι X):0≤q.value K:=
 q.le_value _ (fun U => add_nonneg (q.fee_nonneg U) (q.gap_nonneg ..))
lemma value_top:q.value (⊤:Test ι X)=0:=
 le_antisymm ((q.value_le ⊤ ⊤).trans (by rw [q.gap_eq_zero le_top,q.fee_top,add_zero]))
  (q.value_nonneg _)
lemma value_compare (K L:Test ι X):q.value K-q.value L≤q.gap L K:=by
 rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
 refine q.le_value _ (fun U => ?_)
 linarith only [q.value_le K U,q.gap_triangle (fixed U) L K]
lemma value_anti:Antitone (q.value:Test ι X → ℝ):=by
 intro K L h
 rw [← sub_nonpos]
 exact (q.value_compare ..).trans (q.gap_eq_zero h).le
lemma value_inf_compare (K L M:Test ι X):
  q.value (K⊓M)-q.value (L⊓M)≤q.gap L K:=
 (q.value_compare ..).trans (q.gap_inf_right ..)
lemma value_equiv (e:X ≃o X) (he : ∀ x,size (e x)=size x)
  (K L:Test ι X) (h : ∀ i s,e (readTest K i s)=readTest L i s):
  q.value K=q.value L:=by
 rw [value_eq,value_eq]
 refine e.toEquiv.iInf_congr (fun U => ?_)
 change q.fee (e U)+q.gap (fixed (e U)) L=_
 simp only [fee_def,codim,he,gap,readTest_fixed, ← h,dirDist, ← map_inf]
end Cut
end CurveBSD.BSD.P7.Transport
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P7.Transport
open SharedCat CategoryTheory CategoryTheory Limits Subobject
variable {ι:Type*} {C:Type*} [Category* C] [Abelian C]
  {X Y:C} (f:X ⟶ Y)
abbrev ExchangeTest (ι:Type*) (X:C):=Test ι (Subobject X)
def pullTest (K:ExchangeTest ι Y):ExchangeTest ι X:=fun i =>
 ⟨fun s => pull f (K i s),fun _ _ h => pull_mono _ ((K i).monotone h)⟩
lemma read_pullTest (K:ExchangeTest ι Y) (i:ι) (s:ℝ):
  readTest (pullTest f K) i s=pull f (readTest K i s):=rfl
lemma pullTest_id (K:ExchangeTest ι X):pullTest (𝟙 _) K=K:=
 test_ext (fun _ _ => pull_id _)
lemma pullTest_top:pullTest f (⊤:ExchangeTest ι Y)=⊤:=
 test_ext (fun _ _ => pull_top _)
namespace Cut
variable [Length C] [Fintype ι] (q:Cut)
private lemma switch_size (U:Subobject X) (V:Subobject Y):
  size (U⊓pull f V)+size (push f U⊔V)=size U+size V:=by
 have h:=dirDist_push f U V
 rw [dirDist_eq_size_sup_sub,dirDist] at h
 linarith only [h]
private lemma switch_fee (U:Subobject X) (V:Subobject Y):
  q.fee (U⊓pull f V)+q.fee (push f U⊔V)=q.fee U+q.fee V:=by
 simp only [fee_def,codim, ← mul_add,sub_add_sub_comm,switch_size]
private lemma switch_detect (U x:Subobject X) (V y z:Subobject Y) (h:x≤pull f y):
  dirDist (U⊓pull f V) (pull f z⊓x)+dirDist (push f U⊔V) y ≤
  dirDist U x+dirDist V (z⊓y):=by
 have h₁:(U⊓x)⊓pull f (V⊓(z⊓y)) ≤
   (U⊓pull f V)⊓(pull f z⊓x):=
  le_inf (inf_le_inf inf_le_left (pull_mono _ inf_le_left))
   (le_inf (inf_le_right.trans <| pull_mono _ (inf_le_right.trans inf_le_left))
    (inf_le_left.trans inf_le_right))
 have h₂:push f (U⊓x)⊔(V⊓(z⊓y))≤(push f U⊔V)⊓y:=
  le_inf (sup_le_sup (push_mono _ inf_le_left) inf_le_left)
   (sup_le (push_le_iff_le_pull.mpr (inf_le_right.trans h)) (inf_le_right.trans inf_le_right))
 simp only [dirDist,sub_add_sub_comm,switch_size]
 exact sub_le_sub_left ((switch_size ..).ge.trans (add_le_add (size_mono h₁) (size_mono h₂))) _
lemma transfer_exact {K:ExchangeTest ι X} {L:ExchangeTest ι Y}
  (h:K≤pullTest f L) (M:ExchangeTest ι Y):
  q.value (pullTest f M⊓K)-q.value K≤q.value (M⊓L)-q.value L:=by
 rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
 refine q.le_value _ (fun U => ?_)
 rw [sub_sub_eq_add_sub,sub_le_iff_le_add', ← sub_le_iff_le_add]
 refine q.le_value _ (fun V => ?_)
 have h₁:q.gap (fixed (U⊓pull f V)) (pullTest f M⊓K) +
   q.gap (fixed (push f U⊔V)) L≤q.gap (fixed U) K+q.gap (fixed V) (M⊓L):=
  q.pair_le_pair (fun i s => switch_detect f U _ V _ _ (test_le.mp h i s))
 linarith only [q.value_le (pullTest f M⊓K) (U⊓pull f V),q.value_le L (push f U⊔V),
  h₁,q.switch_fee f U V]
lemma transfer {K:ExchangeTest ι X} {L:ExchangeTest ι Y}
  (h:K≤pullTest f L) (J:ExchangeTest ι X) (M:ExchangeTest ι Y):
  q.value (J⊓K)-q.value K ≤
   q.value (M⊓L)-q.value L+q.gap (pullTest f M) J:=by
 linarith only [q.transfer_exact f h M,q.value_inf_compare J (pullTest f M) K]
lemma value_pull_le (M:ExchangeTest ι Y):
  q.value (pullTest f M)≤q.value M:=by
 simpa [q.value_top] using q.transfer_exact f (pullTest_top f).ge M
lemma value_pull_ge (M:ExchangeTest ι Y):
  q.value M≤q.value (pullTest f M)+q.fee (push f ⊤):=by
 rw [← sub_le_iff_le_add]
 refine q.le_value _ (fun U => ?_)
 have hfee:q.fee (push f U)≤q.fee (push f ⊤)+q.fee U:=by
  rw [fee,fee,fee, ← mul_add]
  exact mul_le_mul_of_nonneg_left
   ((dirDist_triangle ..).trans (add_le_add le_rfl (dirDist_push_le ..))) q.weight_nonneg
 have hgap:q.gap (fixed (push f U)) M=q.gap (fixed U) (pullTest f M):=by
  simp only [gap,readTest_fixed,read_pullTest,dirDist_push]
 linarith only [q.value_le M (push f U),hfee,hgap]
lemma value_pull_epi [Epi f] (M:ExchangeTest ι Y):
  q.value (pullTest f M)=q.value M:=by
 have:push f ⊤=⊤:=by rw [push_top,image_eq_top_iff]; infer_instance
 refine le_antisymm (q.value_pull_le ..) ?_
 simpa only [this,q.fee_top,add_zero] using q.value_pull_ge f M
lemma exchange {Z:Type*} [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z]
  (rich:Rich Z) {K L:Test ι Z} (h:K≤L) (M:Test ι Z):
  q.value (M⊓K)-q.value K≤q.value (M⊓L)-q.value L:=by
 cases rich
 simpa only [pullTest_id] using q.transfer_exact (𝟙 _) (h.trans (pullTest_id L).ge) M
end Cut
end CurveBSD.BSD.P7.Transport
end
end
