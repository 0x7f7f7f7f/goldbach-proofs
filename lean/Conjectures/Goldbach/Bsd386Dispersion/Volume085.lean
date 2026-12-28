import Conjectures.Goldbach.Bsd386Dispersion.Volume077
import Conjectures.Goldbach.Bsd386Dispersion.Volume078
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp
open SharedCat
variable {O:H.Arith}
namespace Stage
variable {S:Stage O} {w a c:ℝ}
abbrev Split (w a c:ℝ):=Spread 1 w a c
namespace Split
lemma eq (s:Split w a c):w=a+c:=by simpa using s.total
lemma make (e:w=a+c) (ha:0<a) (hc:0<c):Split w a c:=
 ⟨ha,hc,by simpa⟩
end Split
variable (S) [S.Laws] [S.Local] [Gigs O]
def Fan (s:Split w a c)
  (x:Cut (S.T w)) (y:Cut (S.T a)) (z:Cut (S.T c)):Prop:=
 ∀ N:S.Needle 1,(N.dup s).chart x ≤
  (N.frame a c).cap (fun _=> y) (fun _=> z)
abbrev Family (S:Stage O):=(w:ℝ) → Cut (S.T w)
structure Stable (X:S.Family):Prop where
 sync {w:ℝ} (hw:0<w):S.Sync (X w)
 left {w a c:ℝ} (s:Split w a c):S.Fan s (X w) (X a) ⊥
 right {w a c:ℝ} (s:Split w a c):S.Fan s (X w) ⊥ (X c)
 bound : ∃ M:ℝ, ∀ w,0<w → size (X w)≤M
def slots (S:Stage O) (p:Profile):S.Family:=fun w=> S.slot w p
def above (S:Stage O) (p:Profile) (d:ℝ):S.Family:=
 fun w=> high (S.slot w p) d
variable {S}
namespace Fan
variable {s:Split w a c}
variable {x x':Cut (S.T w)} {y y':Cut (S.T a)} {z z':Cut (S.T c)}
variable (h:S.Fan s x y z)
include h
lemma mono (hx:x'≤x) (hy:y≤y') (hz:z≤z'):S.Fan s x' y' z':=
 fun N=> ((N.dup s).chart.mono hx).trans ((h N).trans
  (Frame.cap_mono _ (Eventually.of_forall fun _=> ⟨hy,hz⟩)))
lemma inf_left (g:S.Fan s x' y' z):S.Fan s (x⊓x') (y⊓y') z:=by
 intro N
 simpa only [Lens.inf,Frame.cap,inf_plus,res_inf] using inf_le_inf (h N) (g N)
lemma inf_right (g:S.Fan s x' y z'):S.Fan s (x⊓x') y (z⊓z'):=by
 intro N
 simpa only [Lens.inf,Frame.cap,plus_inf,res_inf] using inf_le_inf (h N) (g N)
lemma sup (g:S.Fan s x' y' z'):S.Fan s (x⊔x') (y⊔y') (z⊔z'):=by
 intro N
 rw [Lens.sup]
 exact sup_le (h.mono le_rfl le_sup_left le_sup_left N)
  (g.mono le_rfl le_sup_right le_sup_right N)
end Fan
namespace Sync
variable {x y:Cut (S.T w)}
lemma inf (hx:S.Sync x) (hy:S.Sync y):S.Sync (x⊓y):=
 fun N=> (hx N).inf (hy N)
lemma sup (hx:S.Sync x) (hy:S.Sync y) (hw:0<w):
  S.Sync (x⊔y):=
 fun N=> (N.twin hw).sup (hx N) (hy N)
end Sync
namespace Stable
variable {X Y:S.Family} (hx:S.Stable X) (hy:S.Stable Y)
include hx hy
lemma inf:S.Stable (X⊓Y) where
 sync hw:=(hx.sync hw).inf (hy.sync hw)
 left s:=(hx.left s).inf_left (hy.left s)
 right s:=(hx.right s).inf_right (hy.right s)
 bound:=
  let ⟨M,hM⟩:=hx.bound
  ⟨M,fun w hw=> (size_mono inf_le_left).trans (hM w hw)⟩
lemma sup:S.Stable (X⊔Y) where
 sync hw:=(hx.sync hw).sup (hy.sync hw) hw
 left s:=by simpa only [sup_idem] using! (hx.left s).sup (hy.left s)
 right s:=by simpa only [sup_idem] using! (hx.right s).sup (hy.right s)
 bound:=
  let ⟨M,hM⟩:=hx.bound
  let ⟨N,hN⟩:=hy.bound
  ⟨M+N,fun w hw=> (size_sup_le ..).trans (add_le_add (hM w hw) (hN w hw))⟩
end Stable
section Slot
variable (S)
variable {p:Profile} (hp:p.Phase S.F)
include hp
lemma slot_left (s:Split w a c):S.Fan s (S.slot w p) (S.slot a p) ⊥:=by
 exact fun N=> N.chart_left s hp
lemma slot_right (s:Split w a c):S.Fan s (S.slot w p) ⊥ (S.slot c p):=by
 exact fun N=> N.chart_right s hp
lemma stable_slots:S.Stable (S.slots p) where
 sync:=S.sync_slot hp
 left:=S.slot_left hp
 right:=S.slot_right hp
 bound:=⟨p.mu,fun w _=> (S.size_slot w hp.nonneg).trans_le (min_le_right ..)⟩
end Slot
section High
private lemma tangent {f:ℝ → ℝ} (conc : ∀ d, ∃ m, ∀ a,f a≤f d+(a-d)*m)
  {d r} (h:HasDerivWithinAt f r (Set.Ioi d) d) (a):
  f a≤f d+(a-d)*r:=by
 rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi] at h
 change Tendsto (fun t=> slope f d t) _ _ at h
 simp_rw [slope_def_field] at h
 apply ge_of_tendsto ((h.const_mul (a-d)).const_add (f d))
 rcases le_or_gt a d with e|e
 · obtain ⟨m,g⟩:=conc d
   filter_upwards [self_mem_nhdsWithin] with t ht
   have s : (f t - f d)/(t-d) ≤ m :=
    (div_le_iff₀' (sub_pos.mpr ht)).mpr (sub_le_iff_le_add'.mpr (g t))
   exact (g a).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left s (sub_nonpos.mpr e)))
 · filter_upwards [Ioo_mem_nhdsGT e] with t ht
   obtain ⟨m,g⟩:=conc t
   rw [← sub_le_iff_le_add', ← mul_div_assoc,le_div_iff₀ (sub_pos.mpr ht.1)]
   have:0<t-d:=sub_pos.mpr ht.1
   have:0<a-t:=sub_pos.mpr ht.2
   linear_combination (t-d)*g a+(a-t)*g d
variable (S)
def num (p:Profile) (b a:ℝ):=a*b-cod (S.tri a b p)
omit [S.Local] [Gigs O] in
lemma num_size (p:Profile) {b:ℝ} (hb:0≤b) (ha:0≤a):
  S.num p b a=size (S.tri a b p):=by simp [num,cod,ha,hb]
variable {p:Profile} {d:ℝ} (hp:p.Phase S.F)
include hp
omit [Gigs O] in
lemma deriv (hw:0≤w) (d:ℝ):
  HasDerivWithinAt (S.num p w) (size (S.above p d w)) (Set.Ioi d) d:=by
 unfold num
 simp only [S.cod_tri _ _ hp.nonneg]
 have hx:=S.rat_slot w hp
 have h:=(((hasDerivAt_id d).hasDerivWithinAt).mul_const w).sub (hx.band_top.deriv d)
 rw [one_mul,high_tail hx,cod,S.dim_T,posPart_of_nonneg hw,sub_sub_cancel] at h
 exact h
omit [Gigs O] in
lemma above_support (d a:ℝ) (hw:0≤w):
  S.num p w a≤S.num p w d+(a-d)*size (S.above p d w):=by
 refine tangent ?_ (S.deriv hp hw d) a
 intro d
 obtain ⟨r,g⟩:=S.ξ_support hp.nonneg w d
 unfold ξ at g
 refine ⟨r+p.mu,fun x=> ?_⟩
 unfold num
 linear_combination g x
omit [Gigs O] in
lemma size_above (hd:p.nu<d) (hw:0≤w):
  size (S.above p d w)≤p.mu+S.E p/(d-p.nu):=by
 rcases lt_or_ge p.mu w with e | h
 · rw [← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hd)]
   have g:=high_markov (S.rat_slot w hp) p.nu d (S.put_slot_nu w hp)
   rw [S.size_slot_of_le hp.nonneg e.le,S.cod_slot w hp.nonneg,
     posPart_of_nonneg (sub_nonneg.mpr e.le)] at g
   have h:=S.fee_le hp e
   unfold fee at h
   unfold above
   linear_combination g+h
 · have hs:size (S.above p d w)≤dim (S.T w):=size_le _
   rw [S.dim_T,posPart_of_nonneg hw] at hs
   exact (hs.trans h).trans
    (le_add_of_nonneg_right (div_nonneg (S.E_nonneg hp) (sub_nonneg.mpr hd.le)))
lemma stable_above [H.TensorSlope O] (hd:p.nu<d):S.Stable (S.above p d):=by
 have rat (w):=S.rat_slot w hp
 refine ⟨?_,?_,?_,⟨_,fun _ hw=> S.size_above hp hd hw.le⟩⟩
 · intro w hw N
   exact (N.twin hw).high (S.sync_slot hp hw N) (rat _) d
 · intro w a c s N
   exact ceiling_res _ _ (fun _=> (ceiling_high (S.slot a p) d).plus free_bot)
    ((N.dup s).pure.upper (upper_high (rat _) d))
    ((S.slot_left hp s).mono le_rfl (le_high ..) le_rfl N)
 · intro w a c s N
   exact ceiling_res _ _ (fun _=> (ceiling_high (S.slot c p) d).plus' free_bot)
    ((N.dup s).pure.upper (upper_high (rat _) d))
    ((S.slot_right hp s).mono le_rfl le_rfl (le_high ..) N)
end High
namespace Needle
variable (N:S.Needle 1)
variable {v b e:ℝ}
abbrev double (w v c e:ℝ):=
 (N.frame w c).pair (N.frame v e)
abbrev rr (c e:ℝ):=pairPlus (N.k c) (N.k e)
lemma double_twin (hc:0<c) (he:0<e):
  (N.double c e c e).Twin (N.rr c e):=
 (N.twin hc).pair (N.twin he)
lemma double_compat_rect (hc:0<c) (he:0<e)
  {x:Cut (S.T c)} {y:Cut (S.T e)} (hx:S.Sync x) (hy:S.Sync y):
  (N.double c e c e).Compatible (N.rr c e) ((rect x y)):=
 ((hx N).pair (N.twin he).bot).inf
  ((N.twin hc).bot.pair (hy N))
lemma double_compat_tri (hc:0<c) (he:0<e)
  {p:Profile} (hp:p.Phase S.F):
  (N.double c e c e).Compatible (N.rr c e) (S.tri c e p):=by
 rw [← S.panel_gen hp hc]
 apply (N.double_twin hc he).iSup
 exact fun i=> N.double_compat_rect hc he (S.sync_slot i.hf hc) (S.sync_slot i.hg he)
end Needle
end Stage
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
variable {O:H.Arith}
variable (S:Stage O) [S.Laws] [S.Local] [Gigs O]
structure Horizontal (c:ℝ) where
 N:S.Needle 1
 k:Series (S.T c)
 fill (w):(N.frame w c).LFill k
structure Two (c e:ℝ) where
 N:S.Needle 1
 k:Series ((pair (S.T c) (S.T e)))
 cheap:Cheap (N.m*N.m) k
 fill (w v):(N.double w v c e).LFill k
variable {w v a b c e w' v' a' b':ℝ} {S}
def Horizontal.Through (H:S.Horizontal c) (x:Cut (S.T c)):=
 ∀ᶠ n in ultra,x≤H.k n
private lemma big_nat (w:ℝ) : ∀ᶠ n:ℕ in ultra,w≤n:=
 ultra_le (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop w))
variable {p q:Profile}
namespace Horizontal
lemma exists_through (hc:0<c) {x:Cut (S.T c)}
  (hx:S.Sync x) (hp:0<cod x):
  ∃ H:S.Horizontal c,H.Through x:=by
 obtain ⟨j,hj,k,hk,-,R⟩:=(S.tests hc).diagonal (S.horizSeq.small.mono_left ultra_le)
  S.ratio_test (fun n=> S.fillers n c) (hx _) hp
  (fun _=> Flexible.trivial) (fun _=> isClosed_univ) (fun _=> trivial)
 let N:=S.horizSeq.subseq hj
 refine ⟨⟨N,k,fun w=> ?_⟩,Eventually.of_forall hk⟩
 apply R.fill (fun _=> rfl)
 filter_upwards [big_nat w] with n hn
 exact ⟨_,le_sup_left.trans (N.onto hn c n).ge⟩
lemma Through.mono {H:S.Horizontal c} {x x':Cut (S.T c)}
  (h:H.Through x) (i:x'≤x):H.Through x':=
 Eventually.mono h fun _=> le_trans i
variable (H:S.Horizontal c) (s:Split w a c)
abbrev L:=(H.N.dup s).link (H.fill a)
abbrev W (P:Glass O):=((H.N.dup s).watch P).link ((H.fill a).watch P)
lemma spect (P:Glass O):(H.L s).Spectator (H.W s P):=
 (H.N.dup s).spectator (H.fill a) P
lemma sends_of {x y z} (h:S.Fan s x y z) (hz:H.Through z):(H.L s).Sends x y:=
 (H.N.dup s).sends_of _ (h H.N) hz
lemma sends {x y} (h:S.Fan s x y ⊥):(H.L s).Sends x y:=
 H.sends_of s h (Eventually.of_forall fun _=> bot_le)
lemma sends_slot (hp:p.Phase S.F):(H.L s).Sends (S.slot w p) (S.slot a p):=
 H.sends s (S.slot_left hp s)
lemma kill (hp:p.Phase S.F) (hz:H.Through (S.slot c p)):
  (H.L s).Sends (S.slot w p) ⊥:=
 H.sends_of s (S.slot_right hp s) hz
lemma square (s':Split w' a' c) (hw:w≤w') (ha:a≤a'):
  (H.L s).Square (H.L s') (S.rad hw) (S.rad ha):=
 (H.N.dup s).square _ (H.N.dup s') _ _ _ (by simp) (H.N.onto _ _)
lemma sends_tri {v} (hv:0<v) (hp:p.Phase S.F):
  (H.W s (S.T v)).Sends (S.tri v w p) (S.tri v a p):=by
 rw [← S.panel_gen hp hv, ← S.panel_gen hp hv]
 exact Link.sends_iSup _ _ _ (fun i=> (H.spect s _).rect_sends _ (H.sends_slot s i.hg))
lemma slot_kernel (hp:p.Phase S.F) (he:p.mu=c):
  ∃ H:S.Horizontal c,(H.L s).Back (S.slot w p) ⊥:=by
 let N:=S.horizSeq
 let r:Modulator:=⟨fun n=> (c-N.m n)⁺/c,
  fun _=> div_nonneg (posPart_nonneg _) s.right.le,
  by simpa [posPart_def,s.right.le,s.right.ne'] using
    ((N.small.const_sub c).max (tendsto_const_nhds (x:=(0:ℝ)))).div_const c⟩
 let q n:=r.r n•p
 let k n:=S.slot c (q n)
 have mass : ∀ᶠ n in atTop,c-(q n).mu=N.m n:=by
  filter_upwards [N.small.eventually (ge_mem_nhds s.right)] with n hn
  simp [q,r,he,posPart_of_nonneg (sub_nonneg.mpr hn),div_mul_cancel₀ _ s.right.ne']
 have phase n:=hp.smul (r.nonneg n)
 have fill v:(N.frame v c).LFill k:=by
  refine (N.frame v c).fill_of (N.m.goes_self.congr (ultra_le (mass.mono fun n h=> ?_)))
   (N.m.goes_zero.congr (ultra_le (mass.mono fun n h=> ?_)))
  · beta_reduce
    rw [show k n=S.slot c (q n) from rfl,S.cod_slot _ (phase n).nonneg,h,
     posPart_of_nonneg (N.m.pos n).le]
  · change 0=cod (S.tri v c _⊔(plus ⊥ (S.slot c _)))
    rw [← S.slot_zero,S.delete _ _ (N.phase n)
     (Profile.Phase.zero (F:=S.F)).basic (phase n).basic,h,
     S.tri_top_of_mu _ (N.phase n).nonneg (N.mass n).ge,cod_top]
 refine ⟨⟨N,k,fill⟩,?_⟩
 change (N.dup s).chart _=(N.frame a c).Lc k ⊥
 simpa [Frame.Lc,k,q] using N.chart_scaled s .zero hp r (by simpa using s.left)
  he.le (mass.mono fun _ h=> h.ge)
lemma joint_slot (hp:p.Phase S.F) (hq:q.Phase S.F)
  (he:p.mu=c) (g:(H.L s).Back (S.slot w p) ⊥) (hd:p⊓q=0):
  (H.L s).Back (S.slot w p⊔S.slot w q) (S.slot a q):=by
 apply Link.Sends.back
 · simpa using g.sends.sup (H.sends_slot s hq)
 have h:=mu_mod p q
 rw [hd,Profile.mu_zero,add_zero,he] at h
 rw [← S.slot_sup _ hp.nonneg hq.nonneg,S.cod_slot _ (hp.sup hq).nonneg,
  S.cod_slot _ hq.nonneg,h]
 congr 1
 linarith only [s.eq]
lemma back_tri {f:Profile} (hf:f.Phase S.F) (he:f.mu=c)
  (g:(H.L s).Back (S.slot w f) ⊥)
  (hv:0<v) (hp:p.Phase S.F):
  (H.W s (S.T v)).Back (S.tri v w p⊔rc _ (S.slot w f)) (S.tri v a p):=by
 apply Link.Sends.back
 · simpa using (H.sends_tri s hv hp).sup ((H.spect s _).rc_kernel g).sends
 · rw [rc,← S.slot_zero,
    S.delete v w hp (Profile.Phase.zero (F:=S.F)).basic hf.basic,
    he,Profile.mu_zero,sub_zero,sub_eq_iff_eq_add.mpr s.eq]
lemma onto_tri_slot {f:Profile} (hf:f.Phase S.F) (he:f.mu=c)
  (g:(H.L s).Back (S.slot w f) ⊥)
  (hv:0<v) (hp:p.Phase S.F):
  (H.W s (S.T v)).Onto (S.tri v w p) (S.tri v a p):=by
 rw [Link.Onto,Link.lift,Link.ker,← ((H.spect s _).rc_kernel g).eq, ← Lens.sup]
 exact H.back_tri s hf he g hv hp
end Horizontal
section PairBuild
variable (S)
def tests₂ (c e:ℝ) (n:ℕ) (t:ℝ×ℝ):=
 (rect (S.testSlot c n t.1) (S.testSlot e n t.2))
abbrev rows:Filter (ℝ×ℝ):=atBot.curry atBot
lemma pair_tests (hc:0<c) (he:0<e):
  Tests (S.twinSeq.double c e c e) (S.twinSeq.rr c e) rows
   (S.testMass*S.testMass) (S.tests₂ c e) where
 twin:=S.twinSeq.double_twin hc he
 small:=by
  simpa only [Scale.mul_apply,mul_zero] using! (S.tests hc).small.mul (S.tests he).small
 enough:=⟨_,by norm_num,S.lim_test.mul S.lim_test⟩
 spans n:=((S.tests hc).spans n).pair ((S.tests he).spans n)
 compat n t:=S.twinSeq.double_compat_rect hc he
  (S.test_sync hc _ _) (S.test_sync he _ _)
 valid:=by
  filter_upwards [(S.tests hc).valid,(S.tests he).valid] with n h g t
  specialize h t.1
  specialize g t.2
  simp only [tests₂,Needle.rr,pairPlus]
  refine ⟨by rw [size_rect,h.1,g.1,Scale.mul_apply], ?_,Frame.pair_rect h.2.2 g.2.2⟩
  rw [rect_inf_plus,h.2.1,g.2.1,bot_rect,rect_bot,sup_idem]
omit [Gigs O] in
lemma pair_flexible (c e:ℝ) {δ:ℝ} (hδ:0<δ):
  Flexible rows (S.tests₂ c e) (Light δ):=by
 apply Light.flexible hδ.le
 refine Eventually.of_forall fun n=> eventually_curry_iff.mpr ?_
 have hp:=half_pos (half_pos hδ)
 exact (S.light_test c hp n).mono fun _ h=> (S.light_test e hp n).mono fun _ g=> h.rect g
end PairBuild
namespace Two
lemma through_tri (hc:0<c) (he:0<e) (hp:p.Phase S.F)
  (hpos:0<cod (S.tri c e p)):
  ∃ H:S.Two c e, ∀ n,S.tri c e p≤H.k n:=by
 have free:=S.free_tri c e hp.nonneg
 let m:=S.horizSeq.m
 have spos n:=pow_pos ((m*m).pos n) 2
 have:rows.NeBot:=by
  refine ⟨fun heq=> ?_⟩
  have h : ∀ᶠ _ in rows,False:=by rw [heq]; simp
  obtain ⟨_,h⟩:=(eventually_curry_iff.mp h).exists
  exact h.exists.choose_spec
 have small (N:S.Needle 1):Tendsto (N.m*N.m:Scale) ultra (𝓝 0):=by
  simpa only [mul_zero] using! (N.small.mul N.small).mono_left ultra_le
 obtain ⟨j,hj,k,hk,g,R⟩:=(S.pair_tests hc he).diagonal (small S.horizSeq)
  (by simpa only [one_mul] using! S.ratio_test.mul S.ratio_test)
  (fun n=> (S.fillers n c).pair (S.fillers n e))
  (S.twinSeq.double_compat_tri hc he hp)
  hpos (fun n=> S.pair_flexible c e (spos n))
  (fun _=> Light.closed) (fun n=> free.light (spos n).le)
 let N:=S.horizSeq.subseq hj
 have fill w v:(N.double w v c e).LFill k:=by
  apply R.fill (fun _=> rfl)
  filter_upwards [big_nat w,big_nat v] with n h g
  exact ⟨_,le_sup_left.trans (((N.onto h c).pair (N.onto g e)) n).ge⟩
 exact ⟨⟨N,k,Light.negligible (small N) g,fill⟩,hk⟩
variable (H:S.Two c e) (s:Split w a c) (t:Split v b e)
abbrev L:=((H.N.dup s).pair (H.N.dup t)).link (H.fill a b)
lemma integral:(H.L s t).Integral:=
 Dup.integral _ _ H.cheap
lemma square (s':Split w' a' c) (t':Split v' b' e)
  (hw:w≤w') (hv:v≤v') (ha:a≤a') (hb:b≤b'):
  (H.L s t).Square (H.L s' t')
   ((pairDrop (S.rad hw) (S.rad hv))) ((pairDrop (S.rad ha) (S.rad hb))):=
 ((H.N.dup s).pair (H.N.dup t)).square _ _ _ _ _ (by simp [chain_pair])
  ((H.N.onto _ _).pair (H.N.onto _ _))
private lemma sends_rect {x y f g} (hf:S.Fan s x f ⊥) (hg:S.Fan t y g ⊥):
  (H.L s t).Sends ((rect x y)) ((rect f g)):=by
 have h:=(H.N.dup s).pair_rect_le (H.N.dup t) (hf H.N) (hg H.N)
 refine Dup.sends_of _ _ (z:=⊥) ?_ (Eventually.of_forall fun _=> bot_le)
 rw [Frame.cap]
 refine le_trans h (le_of_eq ?_)
 simp only [← lc.eq_def, ← rect_top,zip_rect]
 simp [lc]
lemma left (hp:p.Phase S.F):
  (H.L s t).Sends (lc (S.slot w p) _) (lc (S.slot a p) _):=by
 rw [← rect_top,← rect_top]
 exact H.sends_rect s t (S.slot_left hp s) (fun _=> by simp [Frame.cap,res_top])
lemma right (hp:p.Phase S.F):
  (H.L s t).Sends (rc _ (S.slot v p)) (rc _ (S.slot b p)):=by
 rw [← top_rect,← top_rect]
 exact H.sends_rect s t (fun _=> by simp [Frame.cap,res_top]) (S.slot_left hp t)
lemma kill (hp:p.Phase S.F) (hk : ∀ n,S.tri c e p≤H.k n):
  (H.L s t).Sends (S.tri w v p) ⊥:=by
 rw [← S.panel_gen hp s.pos]
 refine Link.sends_iSup_left _ _ (fun i=> ?_)
 have h:=(H.N.dup s).pair_rect_le (H.N.dup t)
  (H.N.chart_right s i.hf) (H.N.chart_right t i.hg)
 refine Dup.sends_of _ _ ?_ (Eventually.of_forall fun n=> (i.le c e).trans (hk n))
 rw [Frame.cap]
 refine le_trans h (le_of_eq ?_)
 simp only [← rc.eq_def, ← top_rect,zip_rect]
 simp [rc]
end Two
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
namespace CurveBSD.BSD.H.Row.Pinboard
section
open Pulse Mat
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
 {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
open Sheet Strip
abbrev edge {x:I → Mat A B K} (h:r.Sound F G x):Sheet r I 1:=
 ⟨F,G,fun s => x (s.color ()),⟨fun _ => h.at_i _⟩⟩
lemma edge_one {x:I → Mat A B K} (h:r.Sound F G x):
  (supply r I).deg (edge h).cl=1:=by change Fintype.card (1:Slot)=1; simp
namespace Score
variable (q:Score r I)
def price (F:Col m A) (G:Col m B) (x:I → Mat A B K):=
 if h:r.Sound F G x then q (edge h).cl else 0
lemma price_eq {x} (h:r.Sound F G x):q.price F G x=q (edge h).cl:=
 dite_eq_left h
def tune:r.Tune I where
 price:=q.price
 nonneg _ _ _:=by unfold price; split; exact q.nn _; exact le_rfl
 mono h a b:=by
  rw [q.price_eq h,q.price_eq ((h.right b).left a)]
  exact q.mono (cut.mpr (.plain a b (fun _ => rfl)))
 bidi h k:=by
  rw [q.price_eq h,q.price_eq k,q.price_eq (h.bidi k)]
  exact q.stair_eq (.of (edge h) (edge k))
 cross:=by
  intro _ _ _ _ _ _ _ _ _ _ h k
  rw [q.price_eq k,q.price_eq (h.cross k)]
  change q (withOld h (edge k)).cl=_
  rw [withOld_cl,q.mul,q.old (.get h)]
 tri h a b c d e:=by
  rw [q.price_eq h,q.price_eq ((h.right b).left a),q.price_eq ((h.right d).left c),add_comm]
  let y:Tile (edge h):=⟨_,_,_,_,c,d⟩
  let z:Tile (edge h):=⟨_,_,_,_,a,b⟩
  exact q.triangle (show Tile.gap y z from fun _ => e _)
lemma tune_price {x} (h:r.Sound F G x):
  q.tune.price F G x=q (edge h).cl:=q.price_eq h
end Score
def Opens (F:Col m A) (G:Col m B) (x:I → Mat A B K):=
 ∀ i:I, ∃ u v t,(root m).Free F u∧G.Free (root m) v ∧
  ∀ j,(Mat.mm u ((Mat.mm (x j) v)))=if j=i then m.cash t•1 else 0
private lemma stitch_eq (s:Stitch I 1) (i:I):
  s=Stitch.line (fun _ => i) ↔ s.color ()=i:=by
 constructor
 · rintro rfl; rfl
 intro h
 refine Stitch.ext (Equiv.ext ?_) (funext ?_) <;> intro a
 · exact Subsingleton.elim ..
 · cases a; exact h
lemma opens_make [Finite I] {x:I → Mat A B K} (hx:r.Sound F G x)
  (o:Opens F G x) (s:Strip r I):Make (edge hx).cl s:=by
 refine make (g:=(edge hx).cl) (edge_one hx) ?_ s
 intro i
 obtain ⟨u,v,t,a,b,e⟩:=o i
 let w:=edge ((hx.right b).left a)
 have hw:Make (edge hx).cl w.cl:=
  ((supply r I).reach_gen (edge_one hx)).mono (cut.mpr (.plain a b (fun _ => rfl)))
 have c:=r.finite_unit.smul (m.pays_cash t).inv
 have:(withOld c w).cl=(leaf r i).cl:=by
  refine perm _ _ (.refl _) (.refl _) _ _ (Col.free_unitL _ _) (Col.free_unitL _ _) ?_
  intro s
  simp [w,e,stitch_eq]
  split
  · rw [kron_smul,mm_smul,← mul_smul,(m.pays_cash _).inv_mul]
    simp
  · simp
 rw [← this,withOld_cl]
 exact ((supply r I).reach_price (Priced.get c)).mul hw
end
section
open Pulse Mat
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
 {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
private lemma recode (y:Sheet r I P)
  (a:P ≃ Q) (e:Reindex y.a A) (f:Reindex y.b B)
  (he:F.Free y.F (e.mat K)) (hf:G.Free y.G (f.mat K))
  (x:Stitch I Q → Mat A B K)
  (h : ∀ s j u v,y (s.via a a) j u v=x s j (e j u) (f j v)):
  ∃ k:r.Sound F G x,y.cl=(Sheet.mk F G x k).cl:=by
 have z (s):x s=(Mat.mm (e.mat K) ((Mat.mm (y (s.via a a)) ((f.mat K).tr)))):=by
  apply Mat.ext; intro j a b; simp [h]
 have k:r.Sound F G x:=
  ⟨fun s => by rw [z]; exact ((y.sound.at_i _).right hf.tr).left he⟩
 exact ⟨k,Sheet.align _ _ a a he hf (by simp) (by simp) z⟩
abbrev lanes (n:ℕ):Slot:=⟨Fin n⟩
abbrev words (n:ℕ) (A:Shape J):=Shape.of fun j => Fin n → A j
variable {n:ℕ}
def repeats (x:I → Mat A B K) (n:ℕ) (c:Fin n → I):Mat (words n A) (words n B) K:=
 fun j => Matrix.of fun a b => ∏ p,x (c p) j (a p) (b p)
def straight (x:I → Mat A B K) (n:ℕ) (s:Stitch I (lanes n)):=
 if s.wire=Equiv.refl _ then repeats x n s.color else 0
private def prepend (n):(1+lanes n:Slot) ≃ lanes (n+1) where
 toFun:=Sum.elim (fun _ => 0) Fin.succ
 invFun:=Fin.cases (.inl ()) Sum.inr
 left_inv:=by rintro (_|_); rfl; apply Fin.cases_succ
 right_inv:=Fin.cases rfl (fun _ => by simp)
private def cons (n) (A:Shape J):Reindex (A*words n A) (words (n+1) A):=
 fun j => Fin.consEquiv (fun _:Fin (n+1) => A j)
private lemma free_cons (n) (m:Hub J K) (A:Shape J):
  (m.here (words (n+1) A)).Free ((m.here A).prod (m.here (words n A))) ((cons n A).mat K):=by
 simpa using (m.ok_mat (cons n A)).free.mm (m.free_prod_here ..).tr
private lemma line_succ (c:Fin (n+1) → I):
  (Stitch.line (P:=lanes (n+1)) c).via (prepend n) (prepend n) =
   (Stitch.line (P:=1) (fun _ => c 0)).cat
    (Stitch.line (P:=lanes n) (fun i:Fin n => c i.succ)):=by
 refine Stitch.ext (Equiv.ext ?_) (funext ?_) <;> intro i
 · exact ((prepend n).symm_apply_apply i).trans (by cases i <;> rfl)
 · cases i <;> rfl
variable {x:I → Mat A B K}
private lemma not_line (t:Stitch I 1) (s:Stitch I (lanes n))
  (v:Stitch I (lanes (n+1)))
  (e:t.cat s=v.via (prepend n) (prepend n))
  (h:v.wire≠Equiv.refl _):s.wire≠Equiv.refl _:=by
 intro k
 have w (i):(t.cat s).wire i=i:=by
  rcases i with a|b
  · exact congrArg Sum.inl (Subsingleton.elim (t.wire a) a)
  · exact congrArg Sum.inr (by rw [k]; rfl)
 apply h; apply Equiv.ext; intro j
 obtain ⟨i,rfl⟩:=(prepend n).surjective j
 have wi:=w i; rw [e] at wi
 exact (prepend n).symm_apply_eq.mp wi
lemma roll_aux (hx:r.Sound (m.here A) (m.here B) x) (n:ℕ):
  ∃ k:r.Sound (m.here _) (m.here _) (straight x n),
   (edge hx).cl^n=(Sheet.mk _ _ _ k).cl:=by
 induction n with
 | zero =>
   let e (A:Shape J):Reindex 1 (words 0 A):=fun _ => Equiv.ofUnique _ _
   rw [pow_zero, ← Sheet.cl_one]
   refine recode (1:Sheet r I 0) (Equiv.equivOfIsEmpty _ _) (e A) (e B)
    (m.ok_mat (e A)).free (m.ok_mat (e B)).free _ ?_
   intro s j a b
   rw [straight,ite_eq_left (by ext i; exact Fin.elim0 i)]
   change (1:Mat (1:Shape J) 1 K) j a b=_
   cases a; cases b; simp [repeats]
 | succ n ih =>
   obtain ⟨k,h⟩:=ih
   let y:=Sheet.mk _ _ _ k
   rw [pow_succ',h,← Sheet.cl_join]
   refine recode ((edge hx).join y) (prepend n) (cons n A) (cons n B)
    (free_cons ..) (free_cons ..) _ ?_
   intro s j a b
   by_cases e:s.wire=Equiv.refl _
   · have sc:s = .line s.color:=Stitch.ext e rfl
     rw [sc,line_succ,Sheet.join_cat]
     simp [y,straight,repeats,Stitch.line,Fin.prod_univ_succ,cons,Fin.consEquiv]
   · have:(edge hx).join y (s.via (prepend n) (prepend n))=0:=by
      by_contra w
      obtain ⟨t,u,z,-,w⟩:=Sheet.support _ _ w
      exact w (ite_eq_right (not_line t u s z e))
     rw [this,straight,ite_eq_right e]; rfl
abbrev roll (hx:r.Sound (m.here A) (m.here B) x) (n:ℕ):=
 Sheet.mk _ _ _ (roll_aux hx n).choose
@[simp] theorem roll_cl (hx:r.Sound (m.here A) (m.here B) x) (n:ℕ):
  (roll hx n).cl=(edge hx).cl^n:=
 (roll_aux hx n).choose_spec.symm
end
end CurveBSD.BSD.H.Row.Pinboard
section
open CategoryTheory Filter


namespace CurveBSD
open Limits MonoidalCategory Filter
namespace BSD.H.Mat
open P2 P2.H
universe u
open Category BSD.SharedCat
variable {σ:Speed} {F:Level} {a b:ℕ → F} {r:Rate} {M N:Family F r}
 {A:Arith.{u}} {p q:Pole}
def widen (M:Family F r):Box r:=
 fun n=> (M n).map (fun x=> (x:Qbar))
lemma widen_inj {n:ℕ} (h:widen M n=widen N n):M n=N n:=by
 ext i j
 exact congrArg (fun m=> m i j) h
lemma widen_mul (M N:Family F r):widen (M*N)=widen M*widen N:=by
 ext n i j
 simp [widen,Matrix.mul_apply]
lemma widen_one:widen (1:Family F r)=1:=by
 ext n i j
 by_cases h:i=j
 · subst j; simp [widen]
 · simp [widen,Matrix.one_apply_ne h]
def narrow (F:Level) (M:Box r):Family F r:=
 fun n=> (M n).map (Count.toLevel F)
structure MB (σ:Speed) (p:Pole) (M:Family F r):Prop where
 valid:p.Valid F
 bound:Count.MatBound σ.scale F p (widen M)
structure SB (σ:Speed) (p:Pole) (a:ℕ → F):Prop where
 valid:p.Valid F
 bound:Count.ScalarBound σ.scale F p (fun n=> a n)
lemma MB.mul (h:MB σ p M) (k:MB σ q N):MB σ (p+q) (M*N):=
 ⟨h.valid.add k.valid,by rw [widen_mul]; exact h.bound.mul k.bound (r.slow _)⟩
lemma SB.times (h:SB σ p a) (r:Rate):MB σ p (times r a):=by
 refine ⟨h.valid,h.bound.of_range ?_⟩
 apply Eventually.of_forall
 rintro n ⟨i,j⟩
 by_cases e:i=j <;> simp [widen,e]
lemma SB.mono (h:SB σ p a) (k:q.Valid F) (le:p≤q):
  SB σ q a:=
 ⟨k,h.bound.mono le⟩
lemma SB.mul (h:SB σ p a) (k:SB σ q b):SB σ (p+q) (a*b):=
 ⟨h.valid.add k.valid,h.bound.mul k.bound⟩
lemma MB.vanish (h:MB σ p M) (k:p.width<0):
  ∀ᶠ n in σ.u.toFilter,M n=0:=by
 refine (Count.Bound.eventually_zero h.bound h.valid k).mono ?_
 intro n e
 ext i j
 exact congrFun e (i,j)
lemma MB.arch (h:MB σ p M) {t:ℝ}
  (k : ∀ v:IPlace F,p.down F (.infinite v)<t):
  ∀ᶠ n in σ.u.toFilter,
   ∀ v:NumberField.InfinitePlace F, ∀ i j,v (M n i j)≤radial n t:=by
 rw [eventually_all]
 intro v
 obtain ⟨w,rfl⟩:=IPlace.equivInfinite.surjective v
 refine (Count.Bound.loc h.bound (.infinite w) _ (sub_pos.mpr (k w))).mono ?_
 intro n hn i j
 specialize hn (i,j)
 dsimp only [widen,Matrix.map_apply] at hn
 rw [Count.localize_coe,add_sub_cancel] at hn
 exact (w.norm_eq _).ge.trans hn
lemma MB.eligible (h:MB σ p M)
  (k : ∀ᶠ n in σ.u.toFilter, ∀ i j,IsIntegral ℤ (M n i j)):
  Eligible σ M:=by
 obtain ⟨t,ht⟩:=(Set.finite_range (fun v:IPlace F=> p.down F (.infinite v))).bddAbove
 refine ⟨t+1, ?_⟩
 have l (v:IPlace F):p.down F (.infinite v)<t+1:=
  (ht ⟨v,rfl⟩).trans_lt (by linarith)
 filter_upwards [k,h.arch l] with n hn en i j
 exact ⟨hn i j,fun v=> en v i j⟩
lemma SB.tag (h:SB σ p a) (k : ∀ n,IsIntegral ℤ (a n)):
  Tag σ a:=by
 apply (h.times 1).eligible
 apply Eventually.of_forall
 intro n i j
 rw [times_apply]; split
 · exact k _
 · exact isIntegral_zero
lemma SB.deep (h:SB σ p a) {v:FPlace F} {t:ℝ}
  (k:p.down F (.finite v) < -t):
  Deep σ a v t:=by
 refine (Count.Bound.loc h.bound (.finite v) _ (sub_pos.mpr k)).mono ?_
 intro n hn
 specialize hn ()
 dsimp only at hn
 rw [Count.localize_coe,add_sub_cancel] at hn
 exact hn
lemma times_mul_apply (a:ℕ → F) (M:Family F r) (n i j):
  (times r a*M) n i j=a n*M n i j:=by
 change (Matrix.scalar (Fin (r.dim n)) (a n)*M n) i j=_
 simp [Matrix.scalar]
def pocket (F:Level) (d:ℕ → ℕ) (n:ℕ):F:=d n
lemma sb_pocket {d:ℕ → ℕ} (hp:p.Valid F)
  (k:Count.ScalarBound σ.scale F p (fun n=> d n)):
  SB σ p (pocket F d):=by
 refine ⟨hp,?_⟩
 simpa [pocket]
lemma SB.den {d:ℕ → ℕ} (h:SB σ p (pocket F d)) (k : ∀ n,0<d n):
  Den σ (pocket F d):=
 ⟨h.tag fun _=> isIntegral_natCast (R:=ℤ) _,fun n=> ⟨_,k n,rfl⟩⟩
lemma integral_coe (x:F):IsIntegral ℤ (x:Qbar) ↔ IsIntegral ℤ x:=
 isIntegral_algHom_iff (F.toIntermediateField.val.restrictScalars ℤ) Subtype.val_injective
private lemma clear_pocket {d:ℕ → ℕ} (hd:MB σ p (times r (pocket F d)*M))
  (hi : ∀ᶠ n in σ.scale.f, ∀ ij:Fin (r.dim n)×Fin (r.dim n),
   IsIntegral ℤ ((d n:Qbar)*widen M n ij.1 ij.2)):
  Eligible σ (times r (pocket F d)*M):=by
 apply hd.eligible
 exact hi.mono fun n hn i j=> (integral_coe _).mp (by
  simpa [times_mul_apply,pocket,widen] using hn (i,j))
lemma MB.paid (h:MB σ p M):Paid σ M:=by
 obtain ⟨w,d,hd,sb,_,hi⟩:=Count.Bound.clear_large h.bound h.valid
 have hb:=sb_pocket (σ:=σ) (.smul .H w) sb
 exact ⟨pocket F d,hb.den hd,clear_pocket ((hb.times r).mul h) hi⟩
lemma MB.small {w:ℝ} (h:MB σ (w•Pole.H) M):
  ∃ a,SB σ 0 a∧Den σ a∧Eligible σ (times r a*M):=by
 obtain ⟨d,hd,_,sb,_,hi⟩:=Count.Bound.clear_small h.bound
 have hb:=sb_pocket (σ:=σ) .zero sb
 exact ⟨pocket F d,hb,hb.den hd,clear_pocket ((hb.times r).mul h) hi⟩
structure Balanced (σ:Speed) (p:Pole) (a b:ℕ → F):Prop where
 fore:SB σ p a
 back:SB σ (-p) b
 cancel:a*b=1
lemma exists_balanced (σ:Speed) (hp:p.Valid F) (w:p.width=0):
  ∃ a b:ℕ → F,Balanced σ p a b ∧
   ∀ t:ℝ,p≤t•Pole.H → Tag σ a:=by
 have h:=Count.balance_spec hp w
 let a (n):F:=⟨Count.balance F p (n+1),h.mem _⟩
 have sb:SB σ p a:=⟨hp,h.scalarBound σ.scale⟩
 refine ⟨a,a⁻¹,⟨sb,⟨hp.neg,?_⟩,?_⟩,fun t ht =>
  sb.tag fun _=> (integral_coe _).mp (h.integral ht _)⟩
 · exact h.scalarBound_inv σ.scale
 · funext n
   exact mul_inv_cancel₀ (fun e=> h.nonzero _ (congrArg Subtype.val e))
lemma Balanced.rent_cancel (i:Input A F) (h:Balanced i.speed p a b) (r:Rate):
  i.rent (times r b) ≫ i.rent (times r a)=𝟙 _ ∧
  i.rent (times r a) ≫ i.rent (times r b)=𝟙 _:=by
 rw [← i.rent_mul (h.fore.times r).paid (h.back.times r).paid,
  ← i.rent_mul (h.back.times r).paid (h.fore.times r).paid,
  ← map_mul,← map_mul,mul_comm b,h.cancel,map_one,i.rent_one]
 exact ⟨rfl,rfl⟩
private lemma sb_narrow {x:ℕ → Unit → Qbar}
  (hp:p.Valid F) (h:Count.Bound σ.scale F p x):
  SB σ p (fun n=> Count.toLevel F (x n ())):=by
 refine ⟨hp,h.congr (h.mem.mono ?_)⟩
 intro n hn; funext u
 exact (Count.coe_toLevel F (hn u)).symm
lemma split_one (σ:Speed) (hp:p.Valid F) (hq:q.Valid F)
  (le:0≤p⊔q) (w:0≤(p⊓q).width):
  ∃ a b:ℕ → F,SB σ p a∧SB σ q b∧a+b=1:=by
 have h:Count.Bound σ.scale (I:=fun _=> Unit) F (p⊔q) 1:=
  Count.Bound.one.mono le
 obtain ⟨x,y,hx,hy,e⟩:=h.split_sup hp hq w
 refine ⟨_,_,sb_narrow hp hx,sb_narrow hq hy,?_⟩
 funext n
 rw [Pi.add_apply, ← map_add,show x n ()+y n ()=1 from congrFun (congrFun e n) ()]
 exact Count.toLevel_coe F 1
lemma widen_narrow {M:Box r} (h:Count.MatBound σ.scale F p M):
  ∀ᶠ n in σ.u.toFilter,widen (narrow F M) n=M n:=by
 refine h.mem.mono ?_
 intro n hn
 ext i j; exact Count.coe_toLevel F (hn (i,j))
lemma mb_narrow {M:Box r} (σ:Speed) (h:Budget F p M) (hp:p.Valid F):
  MB σ p (narrow F M):=
 ⟨hp,(h σ).congr ((widen_narrow (h σ)).mono fun _ e=> e.symm)⟩
lemma Allowed.widen_narrow {M:Box r} (h:Allowed F M) (σ:Speed):
  ∀ᶠ n in σ.u.toFilter,widen (narrow F M) n=M n:=
 let ⟨_,_,k⟩:=h; Mat.widen_narrow (k σ)
lemma Allowed.paid {M:Box r} (h:Allowed F M) (σ:Speed):Paid σ (narrow F M):=
 let ⟨_,hp,k⟩:=h; (mb_narrow σ k hp).paid
namespace Input
variable (i:Input A F)
def CostLaw (d:Pole → Depth A):Prop:=
 ∀ {p q},Effective F p → Effective F q → ∀ {r} {M:Family F r},
  MB i.speed (p-q) M → Carries (d p) (d q) (i.rent M)
lemma action_of_costLaw {d:Pole → Depth A} (h:i.CostLaw d) (r:Rate):
    Nonempty (Action d F r):=
  ⟨{ obj:=i.obj r
     rank:=i.rank r
     act M:=i.rent (narrow F M)
     one:=by
       rw [← i.rent_one]
       apply i.rent_congr (Allowed.one.paid _)
       filter_upwards [(Allowed.one (F:=F) (r:=r)).widen_narrow i.speed] with n hn
       exact widen_inj (by rw [hn,widen_one])
     zero:=by
       rw [← i.rent_zero]
       congr 1
       ext n i j
       simp [narrow]
     congr h eq:=i.rent_congr (h.paid _) (by
       filter_upwards [eq.filter_mono i.speed.cofinal] with n e
       simp [narrow,e])
     add h k:=by
       rw [← i.rent_add (h.paid _) (k.paid _)]
       congr 1
       ext n i j
       simp [narrow]
     mul h k:=by
       rw [← i.rent_mul (h.paid _) (k.paid _)]
       apply i.rent_congr ((h.mul k).paid _)
       filter_upwards [(h.mul k).widen_narrow i.speed,
         h.widen_narrow i.speed,k.widen_narrow i.speed] with n en hn kn
       exact widen_inj (by rw [widen_mul,en,Pi.mul_apply,Pi.mul_apply,hn,kn])
     carries hp hq b:=h hp hq (mb_narrow _ b (hp.valid.sub hq.valid)) }⟩
end Input
end BSD.H.Mat
end CurveBSD
end
section
open CategoryTheory Filter


namespace CurveBSD
open Limits MonoidalCategory Filter
namespace BSD.H.Mat
open P2 P2.H
universe u
open Category BSD.SharedCat
variable {σ:Speed} {F:Level} {a b:ℕ → F} {r:Rate} {M N:Family F r}
 {A:Arith.{u}} {p q:Pole}
def two:Nat.Primes:=⟨2,Nat.prime_two⟩
def dyad:Pole:=Pole.atBase (.finite (ratPlace two))
@[simp] lemma width_dyad:dyad.width=1:=Pole.width_atBase _
lemma eff_dyad:Effective F dyad:=
 ⟨⟨Pole.isPin_atBase _,Pole.atLevel_atBase _ _⟩,Pole.atBase_nonneg _⟩
lemma finite_overTwo (F:Level):
  Set.Finite {v:FPlace F | v.below ℚ=ratPlace two}:=
 Set.finite_coe_iff.mp (inferInstance:Finite {v:FPlace F // v.below ℚ=ratPlace two})
def overTwo (F:Level):Finset (FPlace F):=(finite_overTwo F).toFinset
lemma mem_overTwo {v:FPlace F}:v∈overTwo F ↔ v.below ℚ=ratPlace two:=by
 simp [overTwo]
lemma mass_overTwo (F:Level) : ∑ v∈overTwo F,F.mass (.finite v)=1:=by
 have e : ∑ v∈overTwo F,(Cell.place F (.finite v)).pole=dyad:=by
  classical
  apply Pole.ext'
  · intro x
    simp only [dyad,Pole.atBase_inl,Pole.sum_apply,Cell.pole_apply,Cell.inl_mem_place]
    rw [← x.below F]
    cases (x.res F) <;> simp [Place.below,mem_overTwo]
  · intro z
    simp [Pole.sum_apply,dyad]
 simpa using congrArg Pole.width e
def Input.dyadCoin (i:Input A F):Shift A where
 weight:=1
 weight_pos:=one_pos
 toFun t := ∑ v∈overTwo F,i.place v t
 map_add' _ _ h k:=by simp [Shift.map_add _ h k,Finset.sum_add_distrib]
 of_nonpos' _ h:=by simp [Shift.of_nonpos _ h]
 cost_apply' t:=by rw [Depth.cost_sum]; simp [Shift.cost_apply',i.weight,← Finset.sum_mul,mass_overTwo]
lemma Input.cost_dyadCoin (i:Input A F) {t:ℝ} (h:0≤t):
  (i.dyadCoin t).cost=t:=by rw [Shift.cost_apply _ h]; exact one_mul _
variable {t:ℝ}
lemma Input.dyad_lands (i:Input A F) (h:Tag i.speed a)
  (k:SB i.speed (t•Pole.H-t•dyad) a) (r:Rate):
  Lands (i.act (times r a)) (i.dyadCoin t):=by
 intro Z x y e
 change _≤(∑ v∈overTwo F,i.place v t).down _
 rw [Depth.down_finset_sum,Finset.le_inf_iff]
 · intro v hv
   refine i.lands h r (fun s hs=> k.deep ?_) x y e
   rw [Pole.down_sub,Pole.down_smul,Pole.down_smul,
    dyad,Pole.H,Pole.down_atBase,Pole.down_atBase]
   simp [Place.below,mem_overTwo.mp hv,hs]
 · exact fun v _ w _ ne=> i.separated ne _ _
private lemma arch_size (M:Family F r) (t:ℝ) (n:ℕ):
  ∃ z : ℝ, ∀ s, z ≤ s ↔ radial n t ≤ s ∧
   ∀ v : NumberField.InfinitePlace F, ∀ i j, v (M n i j) ≤ s := by
 let V:=NumberField.InfinitePlace F
 let I:=Fin (r.dim n)
 let g:V×I×I → ℝ:=fun p=> p.1 (M n p.2.1 p.2.2)
 let S:=insert (radial n t) (Set.range g)
 exact ⟨sSup S,fun s=> by
  rw [csSup_le_iff ((Set.finite_range g).insert _).bddAbove (Set.insert_nonempty ..)]
  simp only [Set.forall_mem_insert,Set.forall_mem_range,Prod.forall,g]
  rfl⟩
lemma arch_H (v:IPlace F):Pole.H.down F (.infinite v)=1:=by
 rw [Pole.H,Pole.down_atBase,ite_eq_left]
 exact congrArg Place.infinite (Subsingleton.elim _ _)
private lemma sb_of_dyad {j:ℕ → ℕ}
  (lower : ∀ n,radial n t≤(2:ℝ)^(j n))
  (upper : ∀ s>t, ∀ᶠ n in σ.u.toFilter,(2:ℝ)^(j n)≤radial n s):
  SB σ (t•Pole.H-t•dyad) (F:=F) (fun n=> 2^j n):=by
 classical
 have norm2 (v:FPlace F) : ‖(2:v.Completion)‖ ≤ 1:=by
  simpa using IsUltrametricDist.norm_natCast_le_one v.Completion 2
 refine ⟨(.smul .H t:(t•Pole.H).Valid F).sub (eff_dyad.valid.smul t),
  ⟨Eventually.of_forall fun _ _=> Subtype.property _,?_,?_⟩⟩
 · intro x ε hε
   refine (upper (t+ε) (by linarith)).mono ?_
   intro n hn u
   change x.abs ((2^(j n):F):Qbar)≤radial n _
   rw [x.abs_coe,Pole.sub_apply,Pole.smul_apply,Pole.smul_apply,
    Pole.H,dyad,Pole.atBase_inl,Pole.atBase_inl,← x.below F]
   cases x.res F with
   | infinite v =>
     change ‖algebraMap F v.Completion _‖ ≤ _
     rw [v.norm_eq,map_pow,ite_eq_left,ite_eq_right]
     · have:v.toInfinite 2=2:=by simpa using v.toInfinite.map_natCast 2
       simpa [this]
     · exact nofun
     · exact congrArg Place.infinite (Subsingleton.elim _ _)
   | finite v =>
     change ‖algebraMap F v.Completion _‖ ≤ _
     rw [map_pow,map_ofNat,norm_pow,ite_eq_right (by exact nofun)]
     split
     · rename_i eq
       have hp:v.p=two:=v.below_rat.symm.trans (Place.finite.inj eq)
       have : ‖(2:v.Completion)‖ = (2:ℝ)⁻¹:=by
        simpa [two] using prime_norm v two hp
       rw [this,inv_pow,← one_div]
       apply (one_div_le_one_div_of_le (radial_pos ..) (lower n)).trans
       have e:(radial n t)⁻¹=radial n (-t):=by simp [radial,Real.exp_neg]
       rw [one_div,e]
       exact radial_mono n (by linarith)
     · apply (pow_le_one₀ (norm_nonneg _) (norm2 v)).trans
       rw [← radial_zero n]
       exact radial_mono n (by linarith)
 · refine ⟨{.infinite ratInf},Eventually.of_forall fun n u x=> ?_⟩
   change _ → x.abs ((2^(j n):F):Qbar)≤1
   rw [Finset.mem_singleton,x.abs_coe,← x.below F,map_pow,map_ofNat,norm_pow]
   cases x.res F with
   | infinite=> exact fun h=> (h (congrArg Place.infinite (Subsingleton.elim ..))).elim
   | finite v=> exact fun _=> pow_le_one₀ (norm_nonneg _) (norm2 v)
lemma exists_dyad_lead (h:MB σ (t•Pole.H) M) (ht:0≤t):
  ∃ a,Den σ a∧SB σ (t•Pole.H-t•dyad) a ∧
   ∀ s>t,Lead σ a M s:=by
 choose z hz using arch_size M t
 have lo n:=(hz n (z n)).mp le_rfl
 have one n:1≤z n:=by
  rw [← radial_zero n]
  exact (radial_mono n ht).trans (lo n).1
 choose k hk upper using fun n=> exists_nat_pow_near (one n) (show (1:ℝ)<2 by norm_num)
 let j n:=k n+1
 have hj n:z n≤2^(j n):=(upper n).le
 have small (s) (hs:t<s):
   ∀ᶠ n in σ.u.toFilter,(2:ℝ)^(j n)≤radial n s:=by
  obtain ⟨u,tu,us⟩:=exists_between hs
  have arch (v:IPlace F):(t•Pole.H).down F (.infinite v)<u:=by
   simpa [arch_H]
  refine ((h.arch arch).and (σ.scale.mul_rad_le us 2)).mono ?_
  intro n hn
  apply le_trans _ hn.2
  rw [show j n=k n+1 from rfl,pow_succ']
  exact mul_le_mul_of_nonneg_left ((hk n).trans
   ((hz n _).mpr ⟨radial_mono n tu.le,hn.1⟩)) (by norm_num)
 have sb:=sb_of_dyad (F:=F) (fun n=> (lo n).1.trans (hj n)) small
 refine ⟨_,⟨sb.tag (fun n=> ?_),fun n=> ?_⟩,sb,?_⟩
 · exact (show IsIntegral ℤ (2:F) by exact_mod_cast isIntegral_natCast (R:=ℤ) (B:=F) 2).pow _
 · exact ⟨2^(j n),by positivity,by simp⟩
 · intro s hs
   refine (small s hs).mono fun n hn=> ⟨⟨_,rfl⟩,fun v=> ?_⟩
   rw [map_pow,show v 2=2 by simpa using v.map_natCast 2]
   exact ⟨(one n).trans (hj n),hn,fun a b=> ((lo n).2 v a b).trans (hj n)⟩
namespace Input
variable (i:Input A F)
lemma rent_iso_den (h:Den i.speed a) (r:Rate):
  IsIso (i.rent (times r a)):=by
 rw [i.rent_act (h.tag.times r)]; exact i.iso_den r h
private lemma carries_row (ht:0≤t) (e:Eligible i.speed M)
  (h:Den i.speed a) (s:SB i.speed (t•Pole.H-t•dyad) a)
  (l : ∀ x>t,Lead i.speed a M x) [IsIso (i.rent (times r a))]:
  Carries (i.dyadCoin t) 0 (inv (i.rent (times r a))) ∧
  Carries (i.dyadCoin t) 0 (i.rent M ≫ inv (i.rent (times r a))):=by
 refine carr_row (i.rank _) ?_ ?_
 · rw [i.rent_act (h.tag.times r)]
   exact i.dyad_lands h.tag s r
 · rw [i.cost_dyadCoin ht,i.rent_act (h.tag.times r),i.rent_act e]
   by_contra! lt
   obtain ⟨x,hx,kx⟩:=exists_between lt
   lift x to ℝ using (bot_lt_of_lt hx).ne'
   have xt:t < -x:=by linarith [WithBot.coe_lt_coe.mp kx]
   have:=i.price e h.tag (ht.trans_lt xt) (l _ xt)
   rw [neg_neg] at this
   exact hx.not_ge this
private lemma carries_zero' (h:MB i.speed 0 M) (e:Eligible i.speed M):
  Carries 0 0 (i.rent M):=by
 rw [← zero_smul ℝ Pole.H] at h
 obtain ⟨a,d,s,l⟩:=exists_dyad_lead h le_rfl
 have:=i.rent_iso_den d r
 obtain ⟨u,v⟩:=i.carries_row le_rfl e d s l
 rw [Shift.map_zero] at u v
 have:=v.comp (carries_inv u rfl)
 rwa [IsIso.inv_inv,assoc,IsIso.inv_hom_id,comp_id] at this
private lemma clear (f:GenHom (i.obj r) (i.obj r))
  (he : ∀ {M:Family F r},MB i.speed (t•Pole.H) M → Eligible i.speed M →
   Carries (i.dyadCoin t) 0 (i.rent M ≫ f))
  (h:MB i.speed (t•Pole.H) M):
  Carries (i.dyadCoin t) 0 (i.rent M ≫ f):=by
 obtain ⟨d,s,w,e⟩:=h.small
 have:=i.rent_iso_den w r
 have g:=he (by simpa using (s.times r).mul h) e
 have k:=carries_inv (i.carries_zero' (s.times r) (w.tag.times r)) rfl
 rw [i.rent_mul (s.times r).paid h.paid,i.rent_act (w.tag.times r),assoc,
  i.act_times_comm w.tag,← i.rent_act (w.tag.times r)] at g
 simpa using g.comp k
lemma carries_zero (h:MB i.speed 0 M):Carries 0 0 (i.rent M):=by
 rw [← zero_smul ℝ Pole.H] at h
 simpa using i.clear (𝟙 _) (fun h e=> by
  rw [zero_smul] at h
  simpa using i.carries_zero' h e) h
private lemma carries_arch (ht:0≤t) (h:MB i.speed (t•Pole.H) M)
  (k:SB i.speed (-(t•Pole.H-t•dyad)) b):
  Carries (i.dyadCoin t) 0 (i.rent M ≫ i.rent (times r b)):=by
 refine i.clear _ ?_ h
 intro N g e
 obtain ⟨a,d,s,l⟩:=exists_dyad_lead g ht
 have:=i.rent_iso_den d r
 have w:=(i.carries_row ht e d s l).2
 have c:=(k.times r).mul (s.times r)
 rw [neg_add_cancel] at c
 have:=w.comp (i.carries_zero c)
 rwa [i.rent_mul (k.times r).paid (s.times r).paid,assoc,IsIso.inv_hom_id_assoc] at this
lemma carries_dyad (ht:0≤t) (h:MB i.speed (t•dyad) M):
  Carries (i.dyadCoin t) 0 (i.rent M):=by
 have v:(t•Pole.H-t•dyad).Valid F:=
  (Pole.Valid.H.smul t).sub (eff_dyad.valid.smul t)
 obtain ⟨a,b,k,_⟩:=exists_balanced i.speed v (by simp)
 have m:=(k.fore.times r).mul h
 rw [sub_add_cancel] at m
 have:=i.carries_arch ht m k.back
 rwa [i.rent_mul (k.fore.times r).paid h.paid,assoc,(k.rent_cancel i r).2,comp_id] at this
lemma carries_change {s : ℝ} (hs : 0 ≤ s)
  (h:MB i.speed (t•dyad-s•dyad) M):
  Carries (i.dyadCoin t) (i.dyadCoin s) (i.rent M):=by
 rcases le_or_gt s t with le | lt
 · rw [← sub_smul] at h
   have:=(Carries.shift_iff (i.dyadCoin s)).mpr (i.carries_dyad (by linarith) h)
   rwa [zero_add,← Shift.map_add _ (by linarith) hs,sub_add_cancel] at this
 · rw [i.rent_congr h.paid (N:=0) (h.vanish (by simpa)),i.rent_zero]
   exact Carries.zero
end Input
end BSD.H.Mat
end CurveBSD
end
section
open CategoryTheory

namespace CurveBSD
open MonoidalCategory MeasureTheory ProbabilityTheory
namespace BSD.P2.H.BitDeck
open Obs SharedCat Score
variable {A:Arith} (D:BitDeck A)
variable {α β:Type} [FinAlphabet α] [FinAlphabet β] (o p:Obs α)
lemma read_l2:(D.read o).L2:=by
 rw [L2,read_law]
 exact memLp_id_gaussianReal' _ (by norm_num)
@[simp] theorem trace_read:(D.read o).trace=0:=by
 simp [Score.trace,read_law]
@[simp] theorem inner_read_self:(D.read o).inner (D.read o)=o.entropy:=by
 rw [inner_self,read_law]
 have h:=variance_id_gaussianReal (μ:=0) (v:=o.entropy.toNNReal)
 rw [variance_eq_integral measurable_id.aemeasurable] at h
 simpa [Real.coe_toNNReal _ o.entropy_nonneg] using h
lemma read_comap (e:β ≃ α) (o:Obs α):
  D.read (o.comap e)=(BSD.P2.Score.slideIso (D.move e.symm) (D.read o)):=
 (D.move_read e.symm o).symm
lemma read_prod (o:Obs α) (p:Obs β):
  D.read (o.prod p)=(BSD.P2.Score.slideIso (D.pair α β) (((BSD.P2.Score.boxtimes (D.read o) (D.read p))))):=
 (D.pair_read o p).symm
@[simp] theorem read_blank:D.read (blank (α:=α))=0:=
 eq_of_inner (D.read_l2 _) L2.zero (by simp)
lemma read_fst (o:Obs α):
  D.read (o.fst (β:=β))=(BSD.P2.Score.slideIso (D.pair α β) ((D.read o).leftCy (D.obj β))):=by
 rw [← prod_blank,read_prod,read_blank,boxtimes_zero]
lemma read_full_prod (α β:Type) [FinAlphabet α] [FinAlphabet β]:
  D.read (full (α:=α×β))=(BSD.P2.Score.slideIso (D.pair α β) (((BSD.P2.Score.boxtimes (D.read full) (D.read full))))):=by
 rw [pair_read]; congr 1; apply Obs.ext; funext u v; apply propext; simp [Prod.ext_iff]
lemma move_full (e:α ≃ β):
  (BSD.P2.Score.slideIso (D.move e) (D.read full))=D.read full:=by
 rw [move_read]; congr 1; apply Obs.ext; funext u v; apply propext; simp
lemma minus_l2 (α:Type) [FinAlphabet α]:(D.minus α).L2:=by
 rw [L2,minus_law]
 exact memLp_id_gaussianReal' _ (by norm_num)
private lemma full_cancel (α:Type) [FinAlphabet α]:
  let f:=D.read (full (α:=α))
  f+f+D.minus α=f:=by
 intro f
 rw [add_eq_iff']
 intro a b
 have h:a/2+a/2=a:=by ring
 have hff:(f+f).level a=f.level (a/2):=
  le_antisymm ((level_add_le_sup h.le).trans (sup_le le_rfl le_rfl))
   ((le_inf le_rfl le_rfl).trans (inf_le_level_add h.ge))
 rw [hff]
 have k:=add_eq_iff'.mp (show f+D.minus α=0 from D.full_add_minus _) (a/2) b
 rw [level_zero] at k
 split at k
 · exact ⟨inf_le_left.trans (f.antitone (by linarith)),le_top.trans k.2⟩
 · exact ⟨k.1.trans bot_le,(f.antitone (by linarith)).trans le_sup_left⟩
lemma add_full_cancel:
  D.read o+D.read full+D.minus α=D.read o:=by
 obtain ⟨U,V,_,_,e,rfl⟩:=o.exists_split
 rw [read_comap, ← move_full D e.symm, ← move_minus D e.symm,
  ← slideIso_add, ← slideIso_add,read_fst, ← boxtimes_zero,read_full_prod,
  ← pair_minus, ← slideIso_add, ← slideIso_add,
  ← boxtimes_add_add, ← boxtimes_add_add,
  D.full_cancel,zero_add,full_add_minus]
end BSD.P2.H.BitDeck
namespace BSD.Obs
open scoped Classical
variable {α β γ δ:Type}
def watch (f:α → β):Obs α:=
 if h : ∃ o:Obs α, ∀ x y,o x y ↔ f x=f y then h.choose else blank
lemma watch_eq {f:α → β} (o:Obs α) (h : ∀ x y,o x y ↔ f x=f y):
  watch f=o:=by
 unfold watch; split
 · rename_i he; apply Obs.ext; funext x y; apply propext; rw [he.choose_spec,h]
 · rename_i he; exact (he ⟨o,h⟩).elim
lemma watch_equiv (e:β ≃ α) (f:α → γ):
  watch (fun x=> f (e x))=(watch f).comap e:=by
 unfold watch
 split
 · rename_i h
   have k : ∃ o:Obs α, ∀ x y,o x y ↔ f x=f y:=
    ⟨h.choose.comap e.symm,fun x y=> by simp [h.choose_spec]⟩
   rw [dite_eq_left k]
   apply Obs.ext; funext x y; apply propext; rw [comap_rel,h.choose_spec,k.choose_spec]
 · rename_i h
   split
   · rename_i k; exact (h ⟨k.choose.comap e,fun x y=> k.choose_spec ..⟩).elim
   · apply Obs.ext; funext u v; apply propext; simp
def Slice (f:α → β):Prop:=
 ∃ (γ:Type) (_:FinAlphabet γ) (e:α ≃ β×γ), ∀ x,f x=(e x).1
lemma Slice.equiv (e:α ≃ β):Slice e:=
 ⟨Unit,inferInstance,e.trans (Equiv.prodPUnit _).symm,fun _=> rfl⟩
lemma Slice.fst (α β:Type) [FinAlphabet β]:Slice (fun x:α×β=> x.1):=
 ⟨β,inferInstance,Equiv.refl _,fun _=> rfl⟩
lemma Slice.snd (α β:Type) [FinAlphabet α]:Slice (fun x:α×β=> x.2):=
 ⟨α,inferInstance,Equiv.prodComm _ _,fun _=> rfl⟩
lemma Slice.comp {f:α → β} {g:β → γ} (hg:Slice g) (hf:Slice f):
  Slice (fun x=> g (f x)):=by
 obtain ⟨U,_,e,h⟩:=hf
 obtain ⟨V,_,d,k⟩:=hg
 exact ⟨V×U,inferInstance,(e.trans (d.prodCongr (.refl U))).trans (Equiv.prodAssoc _ _ _),
  fun _=> by rw [funext h,funext k]; rfl⟩
lemma watch_projection (e:α ≃ β×γ):
  watch (fun x=> (e x).1)=full.fst.comap e:=
 watch_eq _ (fun _ _=> Iff.rfl)
lemma Slice.watch_rel {f:α → β} (hf:Slice f) (x y):
  watch f x y ↔ f x=f y:=by
 obtain ⟨_,_,e,h⟩:=hf
 rw [funext h,watch_projection]
 rfl
lemma Slice.prod {f:α → β} {g:γ → δ} (hf:Slice f) (hg:Slice g):
  Slice (fun x:α×γ=> (f x.1,g x.2)):=by
 obtain ⟨U,_,e,h⟩:=hf
 obtain ⟨V,_,d,k⟩:=hg
 rw [funext h,funext k]
 exact ⟨U×V,inferInstance,(e.prodCongr d).trans (Equiv.prodProdProdComm _ _ _ _),fun _=> rfl⟩
lemma Slice.watch_prod {f:α → β} {g:γ → δ} (hf:Slice f) (hg:Slice g):
  watch (fun x:α×γ=> (f x.1,g x.2))=(watch f).prod (watch g):=
 watch_eq _ (by simp [hf.watch_rel,hg.watch_rel])
lemma Slice.entropy_watch [FinAlphabet α] [FinAlphabet β] {f:α → β} (hf:Slice f):
  (watch f).entropy=Real.log (Nat.card β):=by
 obtain ⟨_,_,e,h⟩:=hf
 rw [funext h,watch_projection]
 simp [entropy_full]
end BSD.Obs
namespace BSD.P2.H.BitDeck
open Obs SharedCat Score
variable {A:Arith} (D:BitDeck A)
variable {α β γ δ:Type} [FinAlphabet α]
def peek (f:α → β):Score (Cut (D.obj α)):=D.read (watch f)
lemma peek_l2 (f:α → β):(D.peek f).L2:=D.read_l2 _
lemma peek_equiv [FinAlphabet γ] (e:γ ≃ α) (f:α → β):
  D.peek (fun x=> f (e x))=(BSD.P2.Score.slideIso (D.move e.symm) (D.peek f)):=by
 rw [peek,watch_equiv,read_comap]
 rfl
lemma peek_same {f:α → β} (hf:Slice f) (g:α → γ)
  (h : ∀ x y,g x=g y ↔ f x=f y):D.peek g=D.peek f:=by
 rw [peek,watch_eq (watch f) (by simp [hf.watch_rel,h])]
 rfl
lemma peek_of_injective (f:α → β) (hf:Function.Injective f):
  D.peek f=D.read full:=by
 rw [peek,watch_eq full (by simp [hf.eq_iff])]
lemma peek_prod [FinAlphabet γ] {f:α → β} {g:γ → δ} (hf:Slice f) (hg:Slice g):
  D.peek (fun x:α×γ=> (f x.1,g x.2)) =
   (BSD.P2.Score.slideIso (D.pair α γ) (((BSD.P2.Score.boxtimes (D.peek f) (D.peek g))))):=by
 rw [peek,hf.watch_prod hg,read_prod]
 rfl
lemma peek_fst (γ:Type) [FinAlphabet γ] {f:α → β} (hf:Slice f):
  D.peek (fun x:α×γ=> f x.1) =
   (BSD.P2.Score.slideIso (D.pair α γ) ((D.peek f).leftCy (D.obj γ))):=by
 rw [peek,watch_eq (watch f).fst (by simp [hf.watch_rel]),read_fst]
 rfl
lemma peek_snd (γ:Type) [FinAlphabet γ] {f:α → β} (hf:Slice f):
  D.peek (fun x:γ×α=> f x.2) =
   (BSD.P2.Score.slideIso (D.pair γ α) ((D.peek f).rightCy (D.obj γ))):=by
 rw [peek,watch_eq (blank.prod (watch f)) (by simp [hf.watch_rel]),read_prod,read_blank,
  zero_boxtimes]
 rfl
@[simp] theorem trace_peek (f:α → β):(D.peek f).trace=0:=D.trace_read _
lemma d₂_peek_fst (δ:Type) [FinAlphabet δ] {f:α → β} {g:α → γ}
  (hf:Slice f) (hg:Slice g):
  (D.peek (fun x:α×δ=> f x.1)).d₂ (D.peek (fun x=> g x.1)) =
   (D.peek f).d₂ (D.peek g):=by
 rw [D.peek_fst _ hf,D.peek_fst _ hg,d₂_slideIso,d₂_leftCy]
 simp
lemma d₂_peek_slice [FinAlphabet β] {r:α → β} {f:β → γ} {g:β → δ}
  (hr:Slice r) (hf:Slice f) (hg:Slice g):
  (D.peek (fun x=> f (r x))).d₂ (D.peek (fun x=> g (r x))) =
   (D.peek f).d₂ (D.peek g):=by
 obtain ⟨U,_,e,h⟩:=hr
 rw [funext h]
 exact (congrArg₂ d₂ (D.peek_equiv e (fun y=> f y.1)) (D.peek_equiv e (fun y=> g y.1))).trans
  ((d₂_slideIso ..).trans (D.d₂_peek_fst _ hf hg))
private lemma peek_e (e:α ≃ β×γ) [FinAlphabet β] [FinAlphabet γ]
  {f:β → δ} (hf:Slice f):
  D.peek (fun x=> f (e x).1) =
   (BSD.P2.Score.slideIso (D.move e.symm) ((BSD.P2.Score.slideIso (D.pair β γ) ((D.peek f).leftCy (D.obj γ))))):=by
 exact (D.peek_equiv e (fun y=> f y.1)).trans (congrArg _ (D.peek_fst _ hf))
private lemma peek_pair [FinAlphabet β] [FinAlphabet γ]
  {r:α → β×γ} (hr:Slice r):
  D.peek (fun x=> (r x).1)+D.peek (fun x=> (r x).2)=D.peek r:=by
 obtain ⟨U,_,e,h⟩:=hr
 have e0:=D.peek_e e (Slice.equiv (Equiv.refl _))
 change D.peek (fun x=> (e x).1) =
  (BSD.P2.Score.slideIso (D.move e.symm) ((BSD.P2.Score.slideIso (D.pair (β×γ) U) ((D.peek id).leftCy (D.obj U))))) at e0
 have e1:D.peek (@Prod.fst β γ) =
   (BSD.P2.Score.slideIso (D.pair β γ) ((D.peek id).leftCy (D.obj γ))):=
  D.peek_fst _ (Slice.equiv (Equiv.refl _))
 have e2:D.peek (@Prod.snd β γ) =
   (BSD.P2.Score.slideIso (D.pair β γ) ((D.peek id).rightCy (D.obj β))):=
  D.peek_snd _ (Slice.equiv (Equiv.refl _))
 rw [funext h]
 simp only
 rw [D.peek_e e (Slice.fst β γ),D.peek_e e (Slice.snd β γ),e1,e2,e0,
  ← slideIso_add, ← slideIso_add, ← leftCy_add, ← slideIso_add,
  peek_of_injective _ _ Function.injective_id,
  peek_of_injective _ _ Function.injective_id,
  peek_of_injective _ _ Function.injective_id,
  read_full_prod,boxtimes]
lemma peek_add [FinAlphabet β] [FinAlphabet γ] {f:α → β} {g:α → γ}
  (h:Slice fun x=> (f x,g x)):
  D.peek f+D.peek g=D.peek (fun x=> (f x,g x)):=
 D.peek_pair (r:=fun x=> (f x,g x)) h
end BSD.P2.H.BitDeck
end CurveBSD
end
namespace CurveBSD
section
namespace BSD.Obs
open Real
open scoped Classical BigOperators
variable {α β:Type} [Fintype α]
lemma prob_count (P:α → Prop) [DecidablePred P]:
  (𝔼 x,if P x then (1:ℝ) else 0)=Nat.card (Subtype P)/(Nat.card α:ℝ):=by
 simp [Fintype.expect_eq_sum_div_card,Nat.card_eq_fintype_card,
  Fintype.card_subtype]
variable (o p:Obs α)
def cell (x:α):Finset α:={y | o x y∧p x y}
@[simp] lemma mem_cell (x y):y∈o.cell p x ↔ o x y∧p x y:=Finset.mem_filter.trans (by simp)
lemma cell_ne (x):(o.cell p x).Nonempty:=⟨x,by simp [refl]⟩
lemma count_pos (x):(0:ℝ)<(o.cell p x).card:=by
 exact_mod_cast Finset.card_pos.mpr (o.cell_ne p x)
lemma cell_eq {x y} (h:y∈o.cell p x):o.cell p x=o.cell p y:=by
 obtain ⟨h,g⟩:=(o.mem_cell ..).mp h
 ext
 simp only [mem_cell]
 exact ⟨fun ⟨i,j⟩ => ⟨o.trans (o.symm h) i,p.trans (p.symm g) j⟩,
  fun ⟨i,j⟩ => ⟨o.trans h i,p.trans g j⟩⟩
lemma resample (f:α → ℝ):
  𝔼 x,𝔼 y∈o.cell p x,f y=𝔼 x,f x:=by
 simp only [Finset.expect_eq_sum_div_card]
 congr 1
 simp only [div_eq_mul_inv,Finset.sum_mul]
 have h (x y):x∈(Finset.univ:Finset α)∧y∈o.cell p x ↔ x∈o.cell p y∧y∈Finset.univ:=by
  simp only [Finset.mem_univ,true_and,and_true,mem_cell]
  exact ⟨fun ⟨i,j⟩ => ⟨o.symm i,p.symm j⟩,fun ⟨i,j⟩ => ⟨o.symm i,p.symm j⟩⟩
 rw [Finset.sum_comm' h]
 refine Finset.sum_congr rfl fun y _ => ?_
 rw [Finset.sum_congr (g:=fun _ => f y*((o.cell p y).card:ℝ)⁻¹)
  rfl (fun x hx => by rw [o.cell_eq p hx]),Finset.sum_const,nsmul_eq_mul]
 field_simp [(o.count_pos p y).ne']
def info (x):=log (Nat.card α)-log (o.cell p x).card
def joint:=𝔼 x,o.info p x
lemma joint_comm:o.joint p=p.joint o:=by
 simp [joint,info,cell,and_comm]
variable [FinAlphabet α]
lemma info_self (x):o.info o x=o.entropy:=by
 have e:(o.cell o x).card=Nat.card {y // o x y}:=by
  simp [cell,Nat.card_eq_fintype_card,Fintype.card_subtype]
 rw [info,o.card_output x, ← e,Nat.cast_mul,
  log_mul (by exact_mod_cast o.output_pos.ne') (o.count_pos o x).ne',add_sub_cancel_right]
 rfl
noncomputable local instance projection2794L80p1:BsdAux.TypeOf (@FinAlphabet.nonempty) := @FinAlphabet.nonempty
lemma le_joint:p.entropy≤o.joint p:=by
 apply Finset.le_expect Finset.univ_nonempty
 intro x _
 rw [← p.info_self x]
 apply sub_le_sub_left
 apply Real.log_le_log (o.count_pos p x)
 apply Nat.cast_le.mpr
 apply Finset.card_le_card
 simp [Finset.subset_iff]
private def surprise (x):=exp (o.info p x-p.entropy)
private lemma surprise_bound (P:α → Prop) [DecidablePred P] (d:ℕ)
    (h : ∀ x, ∃ s:Finset α,s.card≤d ∧
      ∀ y,p x y → P y → ∃ z∈s,o y z):
    𝔼 x,(if P x then o.surprise p x else 0)≤(d:ℝ):=by
  rw [← resample p p]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  obtain ⟨s,hs,h⟩:=h x
  calc _≤𝔼 y∈p.cell p x, ∑ z∈s,if o y z then o.surprise p y else 0:=by
          refine Finset.expect_le_expect fun y hy => ?_
          have hp:0≤o.surprise p y:=(exp_pos _).le
          split
          · obtain ⟨z,hz,e⟩:=h y ((mem_cell ..).mp hy).1 ‹_›
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split <;> positivity) hz)
            exact (ite_eq_left e).ge
          · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
       _ ≤ ∑ _z∈s,(1:ℝ):=by
          rw [Finset.expect_sum_comm]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [Finset.expect_eq_sum_div_card,div_le_iff₀ (p.count_pos ..),one_mul, ← Finset.sum_filter]
          set F:=(p.cell p x).filter fun y => o y z
          rcases Finset.eq_empty_or_nonempty F with e | hne
          · simp [e]
          have val y (hy:y∈F):o.surprise p y=(p.cell p x).card/(F.card:ℝ):=by
            obtain ⟨hp,ho⟩:=Finset.mem_filter.mp hy
            have eq:F=o.cell p y:=by
              unfold F
              rw [p.cell_eq p hp]
              ext w; simp only [Finset.mem_filter,mem_cell,and_self]
              exact ⟨fun ⟨h,g⟩ => ⟨o.trans ho (o.symm g),h⟩,fun ⟨h,g⟩ => ⟨g,o.trans (o.symm h) ho⟩⟩
            rw [surprise, ← p.info_self x,info,info,sub_sub_sub_cancel_left,exp_sub,
              exp_log (o.count_pos ..),exp_log (p.count_pos ..),eq]
          rw [Finset.sum_congr rfl val,Finset.sum_const,nsmul_eq_mul,
            mul_div_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr hne).ne')]
       _≤_:=by simpa
private lemma tail_le {d:ℕ} (h:o.ListBound p d):
  𝔼 x,exp (o.info p x-p.entropy-log d)≤1:=by
 have hd:0<(d:ℝ):=by exact_mod_cast h.pos
 have k:=surprise_bound o p (fun _ => True) d (by simpa [ListBound] using h)
 simp only [exp_sub (_-_) _,exp_log hd,div_eq_mul_inv, ← Finset.expect_mul]
 apply (mul_inv_le_iff₀ hd).mpr
 simpa [surprise] using k
lemma joint_list {d:ℕ} (h:o.ListBound p d):
  o.joint p-p.entropy≤log d:=by
 have k:(𝔼 x,(o.info p x-p.entropy-log d+1))≤1:=
  le_trans (Finset.expect_le_expect fun _ _ => add_one_le_exp _) (tail_le o p h)
 simpa [joint,Finset.expect_add_distrib,Finset.expect_sub_distrib] using k
omit [FinAlphabet α] in
private lemma triv:o.ListBound p (Nat.card o.Output):=by
 apply listBound_of_cover _ _ _ o.out (by simp)
 exact fun _ => ⟨Finset.univ,by simp,by simp⟩
lemma joint_le:o.joint p≤o.entropy+p.entropy:=
 sub_le_iff_le_add.mp (joint_list o p (triv o p))
def chernoff (r t:ℝ):=𝔼 x,exp (t*(o.info p x-r))
omit [FinAlphabet α] in
lemma chernoff_nonneg (r t):0≤o.chernoff p r t:=
 Finset.expect_nonneg fun _ _ => (exp_pos _).le
lemma exists_chernoff {r} (hr:o.joint p<r):
  ∃ t∈Set.Ioc 0 1,o.chernoff p r t<1:=by
 have hd:HasDerivAt (o.chernoff p r) (o.joint p-r) 0:=by
  have e:o.joint p-r=𝔼 x,(o.info p x-r):=by simp [joint,Finset.expect_sub_distrib]
  rw [e]
  unfold chernoff
  simp only [Fintype.expect_eq_sum_div_card]
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro x _
  simpa using ((hasDerivAt_id' 0).mul_const (o.info p x-r)).exp
 obtain ⟨t,h,ht⟩:=((hd.tendsto_slope_zero_right.eventually
  (gt_mem_nhds (sub_neg.mpr hr))).and (Ioc_mem_nhdsGT zero_lt_one)).exists
 have:o.chernoff p r 0=1:=by simp [chernoff]
 simp [this] at h
 exact ⟨_,ht,sub_neg.mp (neg_of_mul_neg_right h (inv_nonneg_of_nonneg ht.1.le))⟩
variable [Fintype β] [FinAlphabet β]
lemma info_prod (o' p':Obs β) (x y):
  (o.prod o').info (p.prod p') (x,y)=o.info p x+o'.info p' y:=by
 have e:(o.prod o').cell (p.prod p') (x,y) =
   o.cell p x ×ˢ o'.cell p' y:=by
  ext
  simp; tauto
 unfold info
 rw [e,Finset.card_product,Nat.card_prod,Nat.cast_mul,Nat.cast_mul,
  log_mul (by exact_mod_cast (FinAlphabet.card_pos α).ne')
   (by exact_mod_cast (FinAlphabet.card_pos β).ne'),
  log_mul (o.count_pos ..).ne' (o'.count_pos ..).ne']
 ring
lemma chernoff_prod (o' p':Obs β) (r s t):
  (o.prod o').chernoff (p.prod p') (r+s) t=o.chernoff p r t*o'.chernoff p' s t:=by
 unfold chernoff
 rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_mul]
 refine Finset.expect_congr rfl fun _ _ => ?_
 rw [Finset.mul_expect]
 refine Finset.expect_congr rfl fun _ _ => ?_
 rw [info_prod, ← exp_add]
 congr 1; ring
lemma chernoff_blank (t):(blank (α:=α)).chernoff blank 0 t=1:=by
 simp [chernoff,info_self]
end BSD.Obs
namespace BSD.Obs
def Finer {α:Type} (o p:Obs α):Prop:=
 ∀ x y,o x y → p x y
variable {α β:Type} [FinAlphabet α] [Fintype α] [FinAlphabet β]
noncomputable local instance projection2794L259p1:BsdAux.TypeOf (@FinAlphabet.finite) := @FinAlphabet.finite
noncomputable local instance projection2794L259p2:BsdAux.TypeOf (@FinAlphabet.nonempty) := @FinAlphabet.nonempty
open scoped Classical
private def Bin (o:Obs α) (f:α → β):Prop:=
 Slice f ∧ ∀ x y,f x=f y → o x y
omit [Fintype α] in
private lemma bin_exists (o:Obs α) (h:Nat.card o.Output∣Nat.card β)
  (k:Nat.card β∣Nat.card α) : ∃ f:α → β,Bin o f:=by
 obtain ⟨U,V,_,_,e,rfl⟩:=o.exists_split
 rw [((digits_iff ..).mp (((digits_full (pow_one (Nat.card U)).symm).fst).comap e)),pow_one] at h
 obtain ⟨m,h⟩:=h
 obtain ⟨n,k⟩:=k
 have kv:Nat.card V=m*n:=by
  rw [Nat.card_congr e,Nat.card_prod,h,mul_assoc] at k
  exact Nat.eq_of_mul_eq_mul_left (FinAlphabet.card_pos _) k
 obtain ⟨v⟩:=Finite.card_eq.mp
  (show Nat.card V=Nat.card (Fin m×Fin n) by rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,kv])
 obtain ⟨u⟩:=Finite.card_eq.mp
  (show Nat.card (U×Fin m)=Nat.card β by rw [Nat.card_prod,Nat.card_fin,h])
 let d:=((e.trans ((Equiv.refl _).prodCongr v)).trans
  (Equiv.prodAssoc ..).symm).trans (u.prodCongr (.refl _))
 refine ⟨fun x => (d x).1,⟨Fin n,FinAlphabet.of_dvd (α:=α)
  (by rw [Nat.card_fin,k]; exact dvd_mul_left ..),d,fun _ => rfl⟩, ?_⟩
 exact fun _ _ h => congrArg (@Prod.fst U (Fin m)) (u.injective h)
omit [FinAlphabet α] in
private lemma move_part (P:α → Prop) (s t:Finset α)
  (hs : ∀ x∈s,P x) (ht : ∀ x∈t,P x) (e:s.card=t.card):
  ∃ σ:Equiv.Perm α,(∀ x,P x → P (σ x))∧(∀ x, ¬P x → σ x=x) ∧
   (∀ x,x∈s ↔ σ x∈t):=by
 obtain ⟨k⟩:=Finite.card_eq.mp (show Nat.card s=Nat.card t by simpa using e)
 obtain ⟨π,h⟩:=Equiv.Perm.exists_extending_pair
  (fun x:s => (⟨x,hs x x.2⟩:Subtype P)) (fun x => ⟨k x,ht _ (k x).2⟩)
  (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  (fun _ _ h => k.injective (Subtype.ext (Subtype.mk.inj h)))
 let σ:=Equiv.Perm.ofSubtype π
 refine ⟨σ, ?_,fun x => Equiv.Perm.ofSubtype_apply_of_not_mem π, ?_⟩
 · intro x hx
   rw [Equiv.Perm.ofSubtype_apply_of_mem π hx]; exact Subtype.property _
 have eq (x:s):σ x=k x:=by
  rw [Equiv.Perm.ofSubtype_apply_of_mem π (hs x x.2),h]
 intro x
 refine ⟨fun hx => by rw [eq ⟨x,hx⟩]; exact (k _).2, ?_⟩
 intro hx
 obtain ⟨y,hy⟩:=k.surjective ⟨σ x,hx⟩
 have:(y:α)=x:=σ.injective (by rw [eq,hy])
 rw [← this]; exact y.2
private lemma bin_take (o:Obs α) (f:α → β) (hf:Bin o f)
  (good:Finset β) (s:Finset α) (hs:s.card*Nat.card β=Nat.card α)
  (free : ∀ y∈s,f y∉good) (same : ∀ x∈s, ∀ y∈s,o x y)
  (b:β) (hb:b∉good):
  ∃ f':α → β,Bin o f'∧(∀ y,f' y=b ↔ y∈s) ∧
   (∀ c∈good, ∀ y,f' y=c ↔ f y=c):=by
 obtain ⟨x,hx⟩:=Finset.card_pos.mp
  (Nat.pos_of_dvd_of_pos ⟨_,hs.symm⟩ (FinAlphabet.card_pos α))
 let t:Finset α:={y | f y=f x}
 have ht (y):y∈t ↔ f y=f x:=by simp [t]
 have e:s.card=t.card:=by
  apply Nat.eq_of_mul_eq_mul_right (FinAlphabet.card_pos β)
  rw [hs]
  obtain ⟨V,_,v,h⟩:=hf.1
  have dh:(watch f).Digits (Nat.card β) 1:=by
   rw [funext h,watch_projection]
   exact ((digits_full (pow_one _).symm).fst).comap v
  have H:=dh x
  simpa [hf.1.watch_rel,eq_comm,t,Fintype.card_subtype] using H.symm
 let P y:=o x y∧f y∉good
 obtain ⟨σ,hp,id,hσ⟩:=move_part P s t
  (fun y hy => ⟨same _ hx _ hy,free _ hy⟩) (fun y hy => by
   have e:=(ht y).mp hy
   exact ⟨hf.2 _ _ e.symm,by rw [e]; exact free x hx⟩) e
 have eq (y):o y (σ y):=by
  by_cases h:P y
  · exact o.trans (o.symm h.1) (hp y h).1
  · simpa only [id y h] using o.refl y
 let k:=Equiv.swap (f x) b
 refine ⟨fun y => k (f (σ y)),⟨(Slice.equiv k).comp (hf.1.comp (Slice.equiv σ)), ?_⟩, ?_, ?_⟩
 · exact fun y z h => o.trans (eq y) (o.trans (hf.2 _ _ (k.injective h)) (o.symm (eq z)))
 · intro y
   rw [hσ,ht]
   simpa [k] using k.injective.eq_iff (a:=f (σ y)) (b:=f x)
 intro c hc y
 have ek:k c=c:=Equiv.swap_apply_of_ne_of_ne
  (by rintro rfl; exact free x hx hc)
  (by rintro rfl; exact hb hc)
 have et : ∀ z,k z=c ↔ z=c:=fun z => by nth_rw 1 [← ek]; exact k.injective.eq_iff
 rw [et]
 by_cases h:P y
 · exact iff_of_false (by rintro rfl; exact (hp y h).2 hc) (by rintro rfl; exact h.2 hc)
 · rw [id y h]
private lemma pack (o p:Obs α) (ho:Nat.card o.Output∣Nat.card β)
  (hp:Nat.card p.Output∣Nat.card β) (k:Nat.card β∣Nat.card α):
  ∃ f g:α → β,Bin o f∧Bin p g ∧ ∀ x,
   ((o.cell p x).filter (fun y => f y≠g y)).card*Nat.card β<Nat.card α:=by
 let:=Fintype.ofFinite β
 let doable (good:Finset β) := ∃ f g:α → β,Bin o f∧Bin p g ∧
  (∀ c∈good, ∀ y,f y=c ↔ g y=c)
 have:Nonempty (Subtype doable):=by
  obtain ⟨f,hf⟩:=bin_exists o ho k
  obtain ⟨g,hg⟩:=bin_exists p hp k
  exact ⟨∅, f,g,hf,hg,by simp⟩
 obtain ⟨⟨good,f,g,hf,hg,e⟩,hmax⟩:=Finite.exists_max fun v:Subtype doable => v.1.card
 refine ⟨f,g,hf,hg,fun x => ?_⟩
 by_contra! hbad
 obtain ⟨n,hn⟩:=k
 rw [hn,mul_comm (Nat.card β)] at hbad
 obtain ⟨s,hs,he⟩:=Finset.le_card_iff_exists_subset_card.mp
  (Nat.le_of_mul_le_mul_right hbad (FinAlphabet.card_pos β))
 have hs' (y) (hy:y∈s):o x y∧p x y∧f y∉good∧g y∉good:=by
  obtain ⟨h,ne⟩:=Finset.mem_filter.mp (hs hy)
  obtain ⟨ho,hp⟩:=(mem_cell ..).mp h
  exact ⟨ho,hp,fun m => ne ((e _ m _).mp rfl).symm,fun m => ne ((e _ m _).mpr rfl)⟩
 have card:s.card*Nat.card β=Nat.card α:=by rw [he,hn,mul_comm]
 obtain ⟨y,hy⟩:=Finset.card_pos.mp
  (Nat.pos_of_dvd_of_pos ⟨_,card.symm⟩ (FinAlphabet.card_pos α))
 have hb:=(hs' y hy).2.2.1
 obtain ⟨f',hf',fs,fg⟩:=bin_take o f hf good s card
  (fun y hy => (hs' y hy).2.2.1)
  (fun _ hu _ hv => o.trans (o.symm (hs' _ hu).1) (hs' _ hv).1) _ hb
 obtain ⟨g',hg',gs,gg⟩:=bin_take p g hg good s card
  (fun y hy => (hs' y hy).2.2.2)
  (fun _ hu _ hv => p.trans (p.symm (hs' _ hu).2.1) (hs' _ hv).2.1) _ hb
 have new:doable (insert (f y) good):=by
  refine ⟨f',g',hf',hg',fun c hc z => ?_⟩
  rcases Finset.mem_insert.mp hc with rfl | hc
  · rw [fs,gs]
  · rw [fg c hc,gg c hc,e c hc]
 simpa [hb] using hmax ⟨_,new⟩
open Real
lemma binning (o p:Obs α) (ho:Nat.card o.Output∣Nat.card β)
  (hp:Nat.card p.Output∣Nat.card β) (k:Nat.card β∣Nat.card α)
  (r t:ℝ) (hr:r≤log (Nat.card β)) (ht:t∈Set.Ioc 0 1):
  ∃ f g:α → β,Slice f∧Slice g∧Finer (watch f) o∧Finer (watch g) p ∧
   (Nat.card {x // f x≠g x}:ℝ)/Nat.card α≤o.chernoff p r t:=by
 obtain ⟨f,g,hf,hg,h⟩:=pack o p ho hp k
 refine ⟨f,g,hf.1,hg.1,fun _ _ h => hf.2 _ _ ((hf.1.watch_rel ..).mp h),
  fun _ _ h => hg.2 _ _ ((hg.1.watch_rel ..).mp h), ?_⟩
 rw [← prob_count, ← resample o p]
 refine Finset.expect_le_expect fun x _ => ?_
 rcases le_total r (o.info p x) with hi | hi
 · apply le_trans _ (one_le_exp (mul_nonneg ht.1.le (sub_nonneg.mpr hi)))
   exact Finset.expect_le (o.cell_ne ..) fun _ _ => by split <;> norm_num
 refine le_trans ?_ (exp_le_exp.mpr (show o.info p x-log (Nat.card β)≤_ by nlinarith [ht.2]))
 have ha:(0:ℝ)<Nat.card α:=by exact_mod_cast FinAlphabet.card_pos α
 have hb:(0:ℝ)<Nat.card β:=by exact_mod_cast FinAlphabet.card_pos β
 rw [Finset.expect_eq_sum_div_card, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
  info,exp_sub,exp_sub,exp_log ha,exp_log (o.count_pos ..),exp_log hb,div_right_comm]
 exact div_le_div_of_nonneg_right ((le_div_iff₀ hb).mpr (by exact_mod_cast (h x).le))
  (by positivity)
end BSD.Obs
end
section
namespace BSD.P2.H.BitDeck
open Obs Real Score
variable {A:Arith} (D:BitDeck A)
variable {α β γ:Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ]
lemma inner_prod (o p:Obs α) (o' p':Obs β):
  (D.read (o.prod o')).inner (D.read (p.prod p')) =
   (D.read o).inner (D.read p)+(D.read o').inner (D.read p'):=by
 rw [read_prod,read_prod,inner_slideIso,
  inner_boxtimes (D.read_l2 _) (D.read_l2 _) (D.read_l2 _) (D.read_l2 _)]
 simp
lemma inner_full (p:Obs α):
  (D.read p).inner (D.read full)=p.entropy:=by
 obtain ⟨U,V,_,_,e,rfl⟩:=p.exists_split
 have h:full=((full (α:=U)).prod full).comap e:=by apply Obs.ext; funext u v; apply propext; simp [← Prod.ext_iff]
 rw [h,read_comap,read_comap,inner_slideIso, ← prod_blank,inner_prod]
 simp
lemma inner_finer {o p:Obs α} (h:Finer p o):
  (D.read o).inner (D.read p)=o.entropy:=by
 obtain ⟨U,V,_,_,e,rfl⟩:=p.exists_split
 obtain ⟨o',he⟩:=exists_fst (o.comap e.symm)
  (fun _ _ k => h _ _ (by simpa using k))
 have:o=o'.fst.comap e:=by rw [← he]; apply Obs.ext; funext u v; apply propext; simp
 rw [this,read_comap,read_comap,inner_slideIso, ← prod_blank, ← prod_blank,inner_prod]
 simp [inner_full]
lemma dist_finer {o p:Obs α} (h:Finer p o):
  (D.read o).d₂ (D.read p) = √(p.entropy-o.entropy):=by
 rw [← sqrt_sq (d₂_nonneg ..),d₂_sq_inner (D.read_l2 _) (D.read_l2 _),
  inner_finer D h,inner_read_self,inner_read_self]
 congr 1; ring
private lemma double {X:A.C} (f:Score (Cut X)):f+f=f.scale 2:=by
 refine Score.ext fun a => ?_
 rw [level_scale _ (by norm_num)]
 have h:a/2+a/2=a:=by ring
 exact le_antisymm ((level_add_le_sup h.le).trans (sup_le le_rfl le_rfl))
  ((le_inf le_rfl le_rfl).trans (inf_le_level_add h.ge))
def swing (o:Obs α):=D.read o+D.read o+D.minus α
lemma swing_full:D.swing full=D.read (full (α:=α)):=
 D.add_full_cancel _
lemma swing_blank:D.swing blank=D.minus α:=by simp [swing]
lemma swing_prod (o:Obs α) (p:Obs β):
  D.swing (o.prod p)=(BSD.P2.Score.slideIso (D.pair α β) (((BSD.P2.Score.boxtimes (D.swing o) (D.swing p))))):=by
 unfold swing
 rw [read_prod, ← pair_minus, ← slideIso_add, ← slideIso_add,
  ← boxtimes_add_add, ← boxtimes_add_add]
lemma swing_comap (e:β ≃ α) (o:Obs α):
  D.swing (o.comap e)=(BSD.P2.Score.slideIso (D.move e.symm) (D.swing o)):=by
 simp only [swing,slideIso_add,read_comap,move_minus]
lemma swing_l2 (o:Obs α):(D.swing o).L2:=
 ((D.read_l2 _).add (D.read_l2 _)).add (D.minus_l2 _)
lemma swing_shift {o p:Obs α} (h:Finer p o):
  (D.swing o).d₂ (D.swing p)≤2 * √(p.entropy-o.entropy):=by
 unfold swing
 rw [double,double]
 apply (d₂_add ((D.read_l2 o).scale 2) ((D.read_l2 p).scale 2) (D.minus_l2 _)).trans
 rw [d₂_scale (D.read_l2 _) (D.read_l2 _) (by norm_num),dist_finer D h]
lemma swing_fst (o p:Obs α):
  (D.swing (o.fst (β:=β))).d₂ (D.swing p.fst) =
   (D.swing o).d₂ (D.swing p):=by
 apply (sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..)).mp
 rw [← prod_blank, ← prod_blank,swing_prod,swing_prod,d₂_slideIso,
  d₂_boxtimes_sq (D.swing_l2 _) (D.swing_l2 _) (D.swing_l2 _) (D.swing_l2 _)]
 simp
variable [AddCommGroup γ]
abbrev mask (w:α → γ) (x:α×γ):=w x.1+x.2
def shear (w:α → γ):α×γ ≃ α×γ:=
 Equiv.prodShear (Equiv.refl α) fun a => Equiv.addLeft (w a)
omit [FinAlphabet γ] in
lemma slice_mask (w:α → γ):Slice (mask w):=
 (Slice.snd ..).comp (Slice.equiv (shear w))
def jam (w:α → γ):ℝ:=
 (D.peek Prod.snd).d₂ (D.peek (mask w))
lemma jam_slice (w:α → γ) {r:β → α} (h:Slice r):
  D.jam (fun x => w (r x))=D.jam w :=by
 have e:Slice (fun x:β×γ => (r x.1,x.2)):=h.prod (Slice.equiv (Equiv.refl γ))
 simpa only [jam,mask] using D.d₂_peek_slice e (Slice.snd α γ) (slice_mask w)
private lemma mask_add {f:α → γ} (h:Slice f):
  D.peek (mask f)+D.peek Prod.snd =
   (BSD.P2.Score.slideIso (D.pair α γ) (((BSD.P2.Score.boxtimes (D.peek f) (D.peek id))))):=by
 let e:γ×γ ≃ γ×γ:=
  ⟨fun p => (p.1+p.2,p.2),fun p => (p.1-p.2,p.2),by intro; simp,by intro; simp⟩
 have hi:Slice (@id γ):=Slice.equiv (Equiv.refl _)
 have h':Slice (fun x => (mask f x,x.2)):=(Slice.equiv e).comp (h.prod hi)
 rw [D.peek_add (f:=mask f) (g:=Prod.snd) h']
 exact (D.peek_same (h.prod hi) _ (fun _ _ => e.injective.eq_iff)).trans (D.peek_prod h hi)
lemma d₂_le_jam {f g:α → γ} (hf:Slice f) (hg:Slice g):
  (D.peek f).d₂ (D.peek g)≤D.jam (fun x => g x-f x):=by
 have k:=pow_le_pow_left₀ (d₂_nonneg ..)
  (d₂_add (D.peek_l2 (mask f)) (D.peek_l2 (mask g)) (D.peek_l2 Prod.snd)) 2
 rw [mask_add D hf,mask_add D hg,d₂_slideIso,
  d₂_boxtimes_sq (D.peek_l2 _) (D.peek_l2 _) (D.peek_l2 _) (D.peek_l2 _)] at k
 simp at k
 apply (le_of_sq_le_sq k (d₂_nonneg ..)).trans
 apply le_of_eq
 unfold jam
 rw [← d₂_slideIso (D.peek Prod.snd) _ (D.move (shear f).symm),
  ← peek_equiv, ← peek_equiv]
 simp [mask,shear,Equiv.prodShear_apply, ← add_assoc]
lemma jam_zero:D.jam (0:α → γ)=0:=by
 unfold jam
 rw [show mask (0:α → γ)=Prod.snd from funext fun _ => zero_add _,d₂_self]
lemma jam_add (w v:α → γ):D.jam (w+v)≤D.jam w+D.jam v:=by
 apply (d₂_triangle (D.peek_l2 _) (D.peek_l2 (mask w)) (D.peek_l2 _)).trans
 refine add_le_add le_rfl (le_of_eq ?_)
 unfold jam
 rw [← d₂_slideIso (D.peek Prod.snd) _ (D.move (shear w).symm),
  ← peek_equiv, ← peek_equiv]
 rw [add_comm w v]
 simp [mask,shear,Equiv.prodShear_apply, ← add_assoc]
 rfl
private lemma twice (o m p A₁ A₂:Obs α)
  (h₁:Finer A₁ o) (h₂:Finer A₁ m) (h₃:Finer A₂ m) (h₄:Finer A₂ p)
  (H L:ℝ) (e:o.entropy=H) (f:m.entropy=H) (g:p.entropy=H)
  (a:A₁.entropy=H+L) (b:A₂.entropy=H+L):
  (D.swing o).d₂ (D.swing p)≤8 * √L:=by
 have tr (x y z:Obs α):=
  d₂_triangle (D.swing_l2 x) (D.swing_l2 y) (D.swing_l2 z)
 have k₁:=D.swing_shift h₁
 have k₂:=D.swing_shift h₂
 have k₃:=D.swing_shift h₃
 have k₄:=D.swing_shift h₄
 rw [d₂_comm] at k₂ k₄
 simp [a,b,e,f,g] at k₁ k₂ k₃ k₄
 linarith [tr o A₁ m,tr m A₂ p,tr o m p]
variable (q:ℕ) [NeZero q] [Module (ZMod q) γ]
local instance:FinAlphabet (ZMod q):=FinAlphabet.of _
private lemma row_fee (o:Obs α) (w v:α → γ)
  (hv : ∀ x y,o x y → v x=v y)
  (hw : ∀ x,w x=0∨w x=v x):
  (D.swing (o.prod full)).d₂ (D.swing ((o.prod full).comap (shear w))) ≤
   8 * √(log q):=by
 classical
 rw [← swing_fst (β:=ZMod q)]
 let d (x):ZMod q:=if w x=0 then 0 else 1
 have dv (x):d x•v x=w x:=by
  by_cases hx:w x=0
  · simp [d,hx]
  · rw [show d x=1 from ite_eq_right hx,one_smul]
    exact ((hw x).resolve_left hx).symm
 let σ:Equiv.Perm ((α×γ)×ZMod q):=
  ⟨fun ((x,z),e) => ((x,z-e•v x),e),
   fun ((x,z),e) => ((x,z+e•v x),e),
   by intro; simp,by intro; simp⟩
 let τ:=Equiv.prodShear (shear w) (fun x => Equiv.addRight (d x.1))
 let s:=o.prod (full (α:=γ))
 let r:=s.prod (full (α:=ZMod q))
 have step x z e:z-e•v x=(w x+z)-(e+d x)•v x:=by
  rw [add_smul,dv]; abel
 refine twice D _ (s.fst.comap σ) _ r (r.comap τ)
  (fun _ _ h => h.1) ?_ ?_ (fun _ _ h => h.1)
  s.entropy _ (entropy_fst _) ?_ ?_ ?_ ?_
 · rintro ⟨⟨x,z⟩,e⟩ ⟨⟨x',z'⟩,e'⟩ h
   have hx:o x x':=h.1.1
   have hz:z=z':=h.1.2
   have he:e=e':=h.2
   exact ⟨hx,show z-e•v x=z'-e'•v x' by rw [hv x x' hx,hz,he]⟩
 · rintro ⟨⟨x,z⟩,e⟩ ⟨⟨x',z'⟩,e'⟩ h
   have hx:o x x':=h.1.1
   have hz:w x+z=w x'+z':=h.1.2
   have he:e+d x=e'+d x':=h.2
   refine ⟨hx,show z-e•v x=z'-e'•v x' from ?_⟩
   rw [step x,step x',hz,he,hv x x' hx]
 all_goals simp [r,s,entropy_full,ZMod.card]
private def row:Obs (α×β):=full.prod blank
private def col:Obs (α×β):=blank.prod full
omit [AddCommGroup γ] in
private lemma midpoint:
  D.swing ((row (α:=α) (β:=β)).prod (full (α:=γ)))+D.swing (col.prod full) =
   D.read (blank.prod full)+D.read (blank.prod full):=by
 have h:D.swing (row (α:=α) (β:=β))+D.swing col=0:=by
  rw [row,col,swing_prod,swing_prod,swing_blank,swing_blank,swing_full,swing_full,
   ← slideIso_add, ← boxtimes_add_add,full_add_minus,add_comm (D.minus _),full_add_minus]
  simp
 rw [swing_prod,swing_prod,swing_full, ← slideIso_add, ← boxtimes_add_add,h,
  read_prod, ← slideIso_add, ← boxtimes_add_add,read_blank,zero_add]
lemma matrix (w:α×β → γ) (f:α → γ) (g:β → γ)
  (hf : ∀ x,w x=0∨w x=f x.1) (hg : ∀ x,w x=0∨w x=g x.2):
  D.jam w≤8 * √(log q):=by
 let s:=(row (α:=α) (β:=β)).prod (full (α:=γ))
 let t:=(col (α:=α) (β:=β)).prod (full (α:=γ))
 let s':=s.comap (shear w)
 let t':=t.comap (shear w)
 have S:=D.row_fee q row w (fun x => f x.1) (fun _ _ h => congrArg f h.1) hf
 have T:=D.row_fee q col w (fun x => g x.2) (fun _ _ h => congrArg g h.2) hg
 have h:(D.swing s+D.swing t).d₂ (D.swing s'+D.swing t')≤2*(8 * √(log q)):=by
  have u:=D.swing_l2 s
  have v:=D.swing_l2 t
  have u':=D.swing_l2 s'
  have v':=D.swing_l2 t'
  rw [two_mul]
  apply (d₂_triangle (u.add v) (u'.add v) (u'.add v')).trans
  refine add_le_add ((d₂_add u u' v).trans S) ?_
  rw [add_comm,add_comm (D.swing s')]
  exact (d₂_add v v' u').trans T
 dsimp only [s,t,s',t'] at h
 rw [swing_comap,swing_comap, ← slideIso_add,midpoint,
  slideIso_add, ← read_comap,double,double,d₂_scale (D.read_l2 _) (D.read_l2 _) (by norm_num)] at h
 rw [jam,peek,peek,watch_eq (blank.prod full) (by simp),
  watch_eq ((blank.prod full).comap (shear w)) (by simp [mask,shear,Equiv.prodShear_apply])]
 exact le_of_mul_le_mul_left h (by norm_num)
end BSD.P2.H.BitDeck
namespace BSD.P2.H.BitDeck
open Obs Real Score
open scoped Classical
noncomputable local instance projection2795L259p1:BsdAux.TypeOf (@FinAlphabet.finite) := @FinAlphabet.finite
noncomputable local instance projection2795L259p2:BsdAux.TypeOf (@FinAlphabet.nonempty) := @FinAlphabet.nonempty
variable {A:Arith} (D:BitDeck A)
variable {α β γ:Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ]
variable (q:ℕ) [NeZero q]
lemma placement [AddCommGroup γ] [Module (ZMod q) γ] (P:α → Prop)
  (h:Nat.card (Subtype P)*Nat.card β^2≤Nat.card α)
  (v:α → β) (w:β → γ) (hv : ∀ x, ¬ P x → w (v x)=0):
  D.jam (fun x => w (v x))≤8 * √(log q):=by
 let X:=α×β
 let S:=Subtype P×β×X
 have hS:Nat.card S≤Nat.card (α×α):=by
  simp only [X,S,Nat.card_prod]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ h)
  ring
 obtain ⟨u⟩:Nonempty (S ↪ α×α):=by
  let:=Fintype.ofFinite α
  let:=Fintype.ofFinite S
  exact Function.Embedding.nonempty_of_card_le (by simpa using hS)
 let old (s:S):X×X:=((s.1,s.2.1),s.2.2)
 let new (s:S):X×X:=(((u s).1,v s.1),((u s).2,v s.1))
 have inew:Function.Injective new:=by
  intro s t h
  simp only [new,X,Prod.mk.injEq] at h
  exact u.injective (Prod.ext h.1.1 h.2.1)
 have iold:Function.Injective old:=by
  intro s t h
  simp only [old,X,Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1.1) (Prod.ext h.1.2 h.2)
 obtain ⟨e,he⟩:=Equiv.Perm.exists_extending_pair new old inew iold
 have coords (x:X×X) (hx:P (e x).1.1):
   v (e x).1.1=x.1.2∧v (e x).1.1=x.2.2:=by
  let s:S:=(⟨_,hx⟩,(e x).1.2,(e x).2)
  have:x=new s:=e.injective (by rw [he])
  rw [this,he]
  exact ⟨rfl,rfl⟩
 rw [← jam_slice D _ ((Slice.fst α β).comp ((Slice.fst X X).comp (Slice.equiv e)))]
 refine D.matrix q _ (fun x => w x.2) (fun x => w x.2) ?_ ?_ <;>
  (intro x; by_cases hx:P (e x).1.1; swap; exact .inl (hv _ hx))
 · exact .inr (congrArg w (coords x hx).1)
 · exact .inr (congrArg w (coords x hx).2)
private lemma jam_sum [AddCommGroup γ] {ι:Type} (s:Finset ι) (w:ι → α → γ):
  D.jam (∑ i∈s,w i) ≤ ∑ i∈s,D.jam (w i):=by
 induction s using Finset.induction with
 | empty => simp [jam_zero]
 | insert _ _ hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   exact (jam_add ..).trans (add_le_add le_rfl ih)
local instance (m:ℕ):FinAlphabet (Fin m → β):=FinAlphabet.of _
lemma block [AddCommGroup β] [Module (ZMod q) β] {m:ℕ}
  {f g:α → Fin m → β} (hf:Slice f) (hg:Slice g)
  (h:Nat.card {x // f x≠g x}*Nat.card β^2≤Nat.card α):
  (D.peek f).d₂ (D.peek g) ≤ m * (8 * √(log q)) := by
 refine (d₂_le_jam D hf hg).trans ?_
 let v i x:=g x i-f x i
 let w i x:Fin m → β:=Pi.single i (v i x)
 have e:(∑ i,w i)=fun x => g x-f x:=by
  ext x i
  simp [w,Pi.single_apply,v]
 rw [← e]
 have u (i):D.jam (w i)≤8 * √(log q):=
  placement D q _ h (v i) (fun x => (Pi.single i x:Fin m → β)) (fun x hx => by push Not at hx; simp [v,hx])
 simpa using (D.jam_sum Finset.univ w).trans (Finset.sum_le_sum fun i _ => u i)
local instance:FinAlphabet (ZMod q):=FinAlphabet.of _
lemma exists_refinements [Fintype α] (o p:Obs α) (m n:ℕ)
  (ho:Nat.card o.Output∣q^(m*n)) (hp:Nat.card p.Output∣q^(m*n))
  (k:q^(m*n)∣Nat.card α) (r t:ℝ) (hr:r≤(m*n:ℕ)*log q)
  (ht:t∈Set.Ioc 0 1) (hs:o.chernoff p r t*((q:ℝ)^n)^2≤1):
  ∃ u v:Obs α,Finer u o∧Finer v p ∧
   u.entropy=(m*n:ℕ)*log q∧v.entropy=(m*n:ℕ)*log q ∧
   (D.read u).d₂ (D.read v) ≤ m * (8 * √(log q)) := by
 have b:Nat.card (Fin n → ZMod q)=q^n:=by simp [ZMod.card]
 have e:Nat.card (Fin m → Fin n → ZMod q)=q^(m*n):=by
  rw [Nat.card_fun,b,Nat.card_fin,mul_comm,pow_mul]
 have e':log (Nat.card (Fin m → Fin n → ZMod q))=(m*n:ℕ)*log q:=by
  rw [e,Nat.cast_pow,log_pow]
 rw [← e] at ho hp k
 obtain ⟨f,g,hf,hg,fo,gp,h⟩:=binning o p ho hp k r t (hr.trans e'.ge) ht
 refine ⟨_,_,fo,gp,hf.entropy_watch.trans e',hg.entropy_watch.trans e',block D q hf hg ?_⟩
 have H:=(mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hs
 rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast FinAlphabet.card_pos α),one_mul] at H
 rw [b]; exact_mod_cast H
end BSD.P2.H.BitDeck
end
end CurveBSD
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open Limits MonoidalCategory Filter Topology
open BSD.H.Bundles BSD.SharedCat
universe u
namespace BSD.H.Bundles
variable {a:ℝ}
def Tilt.boost {X:Type*} (p:Tilt X) (a:ℝ):Tilt X:=
 p.map (fun z=> (z.1,a.toNNReal*z.2))
lemma Tilt.boost_pair {X Y Z:Type*} (p:Tilt X) (q:Tilt Y)
  (l:X → Z) (r:Y → Z) (a:ℝ):
  Tilt.boost (p.via l ++ q.via r) a=(p.boost a).via l ++ (q.boost a).via r:=by
 simp [boost,via,Function.comp_def]
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X]
 {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y]
 {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z]
structure Degree.Rescale (D D₀:Degree X) (a:ℝ):Prop where
 pos:0<a
 rat (x):D.Rat x ↔ D₀.Rat x
 val (x):D.Rat x → D.val x=D₀.val x/a
variable {D D₀:Degree X} {E E₀:Degree Y} {P P₀:Degree Z}
 [LengthLattice X] [LengthLattice Y] [LengthLattice Z] {l:X → Z} {r:Y → Z}
lemma Tilt.score_boost (p:Tilt X) (ha:0≤a) (x):
  (p.boost a).score x=a*p.score x:=by
 induction p with
 | nil=> simp [boost]
 | cons i p ih =>
   change score ((_,_) :: boost p a) x=_
   rw [score_cons,ih,score_cons]
   rw [NNReal.coe_mul,Real.coe_toNNReal _ ha]
   ring
namespace Degree.Rescale
lemma tilt (h:D.Rescale D₀ a) (p:Tilt X):
  (D.tilt p).Rescale (D₀.tilt (p.boost a)) a where
 pos:=h.pos
 rat x:=by simp [h.rat]
 val x hx:=by
  rw [tilt_rat] at hx
  rw [tilt_val _ _ hx,tilt_val _ _ ((h.rat x).mp hx),Tilt.score_boost _ h.pos.le,
   h.val _ hx,add_div,mul_div_cancel_left₀ _ h.pos.ne']
lemma call (h:D.Rescale D₀ a) (s):D.call s=D₀.call (a*s)/a:=by
 rw [eq_div_iff h.pos.ne']
 apply le_antisymm
 · rw [← le_div_iff₀ h.pos]
   apply call_le
   intro x hx
   rw [h.val x hx,le_div_iff₀ h.pos,sub_mul,div_mul_cancel₀ _ h.pos.ne']
   rw [mul_comm _ a, ← mul_assoc]
   exact le_call ((h.rat x).mp hx) _
 · apply call_le
   intro x hx
   rw [← div_le_iff₀ h.pos,sub_div,mul_assoc,mul_div_cancel_left₀ _ h.pos.ne']
   rw [← h.val x ((h.rat x).mpr hx)]
   exact le_call ((h.rat x).mpr hx) _
open MeasureTheory
lemma law [CompleteSpace X] (h:D.Rescale D₀ a):
  D.law=D₀.law.map (· / a):=by
 apply Degree.law_eq
 · exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr (D₀.integrable.div_const a)
 intro s
 rw [integral_map (by fun_prop) (by fun_prop),h.call, ← D₀.integral_call, ← integral_div]
 apply integral_congr_ae
 filter_upwards with t
 change max (t-a*s) 0/a=max (t/a-s) 0
 rw [← max_div_div_right h.pos.le,zero_div,sub_div,mul_div_cancel_left₀ _ h.pos.ne']
lemma conv [CompleteSpace Y] (h:D.Rescale D₀ a) (k:E.Rescale E₀ a) (s):
  D.conv E s=D₀.conv E₀ (a*s)/a:=by
 have c:=D.call_lipschitz.continuous
 rw [Degree.conv,k.law,integral_map (by fun_prop) (by fun_prop),Degree.conv,← integral_div]
 apply integral_congr_ae
 filter_upwards with t
 rw [h.call,mul_sub,mul_div_cancel₀ _ h.pos.ne']
end Degree.Rescale
lemma Frame.rescale [CompleteSpace Y] (f:Frame D₀ E₀ P₀ l r)
  (h:D.Rescale D₀ a) (k:E.Rescale E₀ a) (m:P.Rescale P₀ a):
  Frame D E P l r where
 toFrameOps:=f.toFrameOps
 lower_l x hx:=by
  obtain ⟨hx',lb⟩:=Degree.coe_le_iff.mp (f.lower_l x ((h.rat x).mp hx))
  have hx'':=(m.rat _).mpr hx'
  rw [hx''.le_iff,m.val _ hx'',h.val _ hx,k.val _ E.rat_top,div_mul_eq_mul_div,
   ← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right lb h.pos.le
 lower_r y hy:=by
  obtain ⟨hy',lb⟩:=Degree.coe_le_iff.mp (f.lower_r y ((k.rat y).mp hy))
  have hy'':=(m.rat _).mpr hy'
  rw [hy''.le_iff,m.val _ hy'',h.val _ D.rat_top,k.val _ hy,div_mul_eq_mul_div,
   ← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right lb h.pos.le
 upper p q s:=by
  rw [(m.tilt _).call,Tilt.boost_pair,(h.tilt p).conv (k.tilt q)]
  exact div_le_div_of_nonneg_right (f.upper ..) h.pos.le
end BSD.H.Bundles
namespace BSD.P2.H
variable {A:Arith.{u}} {a:ℝ} (ha:0<a)
lemma rescale_neutral_aux (X:A.C) (ha:0<a):
  ArithAux.neutral A.η (fun Y=> A.degFn Y/a) X ↔ ArithAux.neutral A.η A.degFn X:=by
 simp [ArithAux.neutral,ha.ne',div_le_iff₀ ha]
def Arith.rescale (A:Arith.{u}) (ha:0<a):Arith.{u} where
 __:=A
 degFn X:=A.degFn X/a
 deg_shortExact h:=by rw [A.deg_shortExact h,add_div]
 deg_pos_torsion X h k:=div_pos (A.deg_pos_torsion X h k) ha
 deg_tensor X Y h:=by rw [A.deg_tensor X Y h]; ring
 deg_bounded X h:=by
  obtain ⟨r,hr⟩:=A.deg_bounded X h
  exact ⟨r/a,fun S=> div_le_div_of_nonneg_right (hr S) ha.le⟩
 degree_usc X h r:=by
  simp only [le_div_iff₀ ha]
  exact A.degree_usc X h _
 tensor_neutral X Y h k:=
  (rescale_neutral_aux _ ha).mpr (A.tensor_neutral X Y ((rescale_neutral_aux _ ha).mp h) ((rescale_neutral_aux _ ha).mp k))
 neutral_unit:=(rescale_neutral_aux _ ha).mpr A.neutral_unit
 torsionSize X h:=by
  have H:=A.torsionSize X h
  exact ⟨by rw [H.bot,zero_div],
   fun _ _ h=> (div_lt_div_iff_of_pos_right ha).mpr (H.strictMono h),
   fun x y=> by rw [← add_div,← add_div,H.modular]⟩
namespace Rescale
def obj (X:A.C):(A.rescale ha).C:=X
def sub {X:A.C} (S:Subobject X):Subobject (obj ha X):=S
def cut {X:A.C} (U:Cut X):Cut (obj ha X):=U
variable {X:A.C}
lemma bundle:Bundle (obj ha X) ↔ Bundle X:=by rw [bundle_iff,bundle_iff]; rfl
lemma neutral:Neutral (obj ha X) ↔ Neutral X:=by
 rw [neutral_iff,neutral_iff]; exact rescale_neutral_aux X ha
instance [h:Bundle X]:Bundle (obj ha X):=(bundle ha).mpr h
instance [h:Neutral X]:Neutral (obj ha X):=(neutral ha).mpr h
lemma rational (U:Cut X):Rational (cut ha U) ↔ Rational U := .rfl
lemma saturated (S:Subobject X):Saturated (sub ha S) ↔ Saturated S:=
 bundle ha (X:=S.quot)
lemma sat (U:Cut X):sat (cut ha U)=sub ha (sat U):=by
 unfold H.sat
 have eq : @Saturated (A.rescale ha) (obj ha X) = @Saturated A X:=
  funext fun S=> propext (saturated (X:=X) ha S)
 rw [eq]
 rfl
lemma cutDeg (U:Cut X):cutDeg (cut ha U)=cutDeg U/a:=by
 rw [H.cutDeg,sat]
 rfl
lemma degree (X:A.C) [Bundle X]:
  (cutD (obj ha X)).Rescale (cutD X) a where
 pos:=ha
 rat U:=(cutD_rat _).trans ((rational (X:=X) ha U).trans (cutD_rat _).symm)
 val U h:=by
  rw [cutD_rat] at h
  exact (cutD_val h).trans ((cutDeg (X:=X) ha U).trans
   (congrArg (· / a) (cutD_val ((rational (X:=X) ha U).mp h)).symm))
instance [FrameCompat A]:FrameCompat (A.rescale ha) where
 frame X Y hx hy:=by
  let X':A.C:=X
  let Y':A.C:=Y
  have:Bundle X':=(bundle ha).mp hx
  have:Bundle Y':=(bundle ha).mp hy
  exact (FrameCompat.frame X' Y').rescale (degree ha X') (degree ha Y') (degree ha (X' ⊗ Y'))
def depth (d:Depth A):Depth (A.rescale ha):=⟨d.sub,d.isEquivalence,d.full⟩
lemma depth_cost (d:Depth A):(depth ha d).cost=d.cost/a:=by
 rw [Depth.cost,Depth.cost,neg_div]; rfl
lemma spec (d:Depth A) (U:Cut X):
  (depth ha d).spec (cut ha U)=sub ha (d.spec U):=by
 rw [Depth.spec,sat]
 rfl
end Rescale
end BSD.P2.H
namespace BSD.H.Mat
open P2 P2.H
variable {A:Arith.{u}} {F:Level} {p:Pole} {r:Rate} {a:ℝ}
def adj (a:ℝ) (n:ℕ):ℕ := ⌊a*↑(n+1:ℕ)⌋₊
lemma adj_top (ha:0<a):Tendsto (adj a) atTop atTop:=
 tendsto_nat_floor_atTop.comp
  ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)).const_mul_atTop ha)
lemma adj_ratio (ha:0<a):
  Tendsto (fun n=> (↑(adj a n+1:ℕ):ℝ) / ↑(n+1:ℕ)) atTop (𝓝 a):=by
 have T:Tendsto (fun n:ℕ=> a+1 / ↑(n+1:ℕ)) atTop (𝓝 a):=by
  simpa using tendsto_const_nhds (x:=a) |>.add
   (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T (fun n=> ?_) (fun n=> ?_)
 · rw [le_div_iff₀ (by positivity),Nat.cast_add (adj a n),Nat.cast_one]
   exact (Nat.lt_floor_add_one _).le
 · rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),Nat.cast_add,Nat.cast_one]
   exact add_le_add_left (Nat.floor_le (by positivity)) _
def Rate.adjust (r:Rate) (ha:0<a):Rate where
 dim n:=r.dim (adj a n)
 pos n:=r.pos _
 poly:=by
  obtain ⟨C,j,b⟩:=r.poly
  obtain ⟨k,k'⟩:=exists_nat_gt a
  refine ⟨C*(k+1)^j,j,fun n=> (b _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  rw [add_mul,one_mul]
  gcongr
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right k'.le (by positivity))
  · omega
def adjust (ha:0<a) (M:Box r):Box (r.adjust ha):=fun n=> M (adj a n)
lemma Budget.adjust {M:Box r} (b:Budget F p M) (ha:0<a):
  Budget F (a•p) (adjust ha M):=by
 intro σ
 let τ:Speed:=⟨σ.u.map (adj a),(adj_top ha).mono_left σ.cofinal⟩
 refine ⟨(b τ).mem, ?_,(b τ).outside⟩
 intro v ε hε
 let t:=p (.inl v)
 let δ:=ε/2/a
 have le:(t+δ)*a<a*t+ε:=by
  rw [add_mul,mul_comm t]
  unfold δ
  rw [div_mul_cancel₀ _ ha.ne']
  linarith
 have h₁ : ∀ᶠ n in σ.scale.f, ∀ i j,v.abs ((Mat.adjust ha M) n i j) ≤
   τ.scale.rad (adj a n) (t+δ):=by
  have h : ∀ᶠ m in τ.scale.f, ∀ i j,v.abs (M m i j)≤τ.scale.rad m (t+δ):=
   ((b τ).point v δ (by unfold δ; positivity)).mono fun m hm i j=> hm (i,j)
  exact h
 have h₂:=((adj_ratio ha).const_mul (t+δ)).mono_left σ.cofinal
 filter_upwards [h₁,h₂.eventually (gt_mem_nhds le)] with n hn kn i
 apply (hn _ _).trans
 apply Real.exp_le_exp.mpr
 change (adj a n+1:ℕ)*(t+δ)≤(n+1:ℕ)*(a*t+ε)
 rw [mul_comm _ (t+δ),mul_comm _ (a*t+ε),← div_le_iff₀ (by positivity),mul_div_assoc]
 exact kn.le
lemma Allowed.adjust {M:Box r} (b:Allowed F M) (ha:0<a):
  Allowed F (adjust ha M):=
 let ⟨_,v,c⟩:=b
 ⟨_,v.smul a,c.adjust ha⟩
lemma Data.rescale {d:Pole → Depth A} (h:Data d F) (ha:0<a):
  Data (fun p=> Rescale.depth ha (d (a•p))) F where
 zero:=by rw [smul_zero,h.zero]; rfl
 add hp hq:=by
  rw [smul_add,h.add (hp.smul ha.le) (hq.smul ha.le)]
  rfl
 cost hp:=by
  rw [Rescale.depth_cost,h.cost (hp.smul ha.le),Pole.width_smul,
   mul_div_cancel_left₀ _ ha.ne']
 coprm {p q} hp hq e:=by
  refine h.coprm (hp.smul ha.le) (hq.smul ha.le) ?_
  apply Pole.ext; intro x
  simpa [mul_min_of_nonneg _ _ ha.le] using congrArg (fun t=> a•Pole.toFun t x) e
 action r:=by
  obtain ⟨M⟩:=h.action (r.adjust ha)
  exact ⟨{
   obj:=Rescale.obj ha M.obj
   rank:=M.rank
   act U:=M.act (adjust ha U)
   one:=M.one
   zero:=M.zero
   add i j:=M.add (i.adjust ha) (j.adjust ha)
   mul i j:=M.mul (i.adjust ha) (j.adjust ha)
   congr i e:=M.congr (i.adjust ha) ((adj_top ha).eventually e)
   carries hp hq b:=M.carries (hp.smul ha.le) (hq.smul ha.le)
    (by simpa only [smul_sub] using b.adjust ha)
  }⟩
end BSD.H.Mat
namespace BSD.P2.H
variable {A:Arith.{u}} {a:ℝ}
lemma Rescale.clear (ha:0<a) {X:A.C} {U:Cut X} (h:Clear U):
  Clear (cut ha U):=
 ⟨(rational ha U).mpr h.1,by rw [cutDeg,h.2,zero_div]⟩
def BitRack.rescale (D:BitRack A) (ha:0<a):BitRack (A.rescale ha) where
 __:=D
 obj α:=Rescale.obj ha (D.obj α)
 neutral _:=inferInstance
def BitDeck.rescale (D:BitDeck A) (ha:0<a):BitDeck (A.rescale ha) where
 __:=D
 toBitRack:=D.toBitRack.rescale ha
 read_hyaline o x:=Rescale.clear ha (D.read_hyaline o x)
 minus_hyaline α _ x:=Rescale.clear ha (D.minus_hyaline α x)
end BSD.P2.H
end CurveBSD
end
section
open CategoryTheory
open CurveBSD Filter
namespace CurveBSD.BSD.H2.Recenter
open CurveBSD
open CAT Filter Topology CategoryTheory MonoidalCategory
section
variable {X:Type*} [MetricSpace X] (D:Direction X)
def Track (x:ℝ → X):Prop:=
 ∀ᶠ s in atTop, ∀ t,s≤t → D.flow (x s) (t-s)=x t
variable [CAT0 X]
lemma track (a:ℝ) (x:X):Track D (fun t=> D.flow x (t+a)):=by
 filter_upwards [eventually_ge_atTop (-a)] with s hs t ht
 rw [← D.flow_add x (by linarith) (by linarith)]
 congr 1
 abel
omit [CAT0 X] in
lemma region_of_charge (o:X) {z:UL transverseFilter (D.flow o)}
  {x:ℝ → X} (hz:z.Rep x) {E:ℝ → ℝ} (he : ∀ t,0≤E t)
  (h : ∀ᶠ s in atTop, ∀ t,s≤t →
   dist (x t) (D.flow (x s) (t-s))^2+E t≤E s):
  z∈D.region o:=by
 obtain ⟨r,hr⟩:=eventually_atTop.1 h
 let S:=E '' Set.Ici r
 have bs:BddBelow S:=⟨0,by rintro _ ⟨t,-,rfl⟩; exact he _⟩
 rw [Direction.region,Metric.mem_closure_iff]
 intro ε hε
 obtain ⟨_,⟨s,hs,rfl⟩,lt⟩:=exists_lt_of_csInf_lt
  ((Set.nonempty_Ici (a:=r)).image E)
  (show sInf S<sInf S+ε^2 by simp [hε])
 refine ⟨(D.enterBack o (-s) (x s)).val,⟨(-s,x s),rfl⟩,?_⟩
 apply lt_of_pow_lt_pow_left₀ 2 hε.le
 refine lt_of_le_of_lt ?_ (show E s-sInf S<ε^2 by linarith)
 apply le_of_tendsto ((hz.dist_lim (D.rep_enterBack o (-s) (x s))).pow 2)
 apply transverse_le
 filter_upwards [eventually_ge_atTop s] with t ht
 exact le_sub_iff_add_le.mpr ((add_le_add (le_refl _) (csInf_le bs ⟨t,le_trans hs ht,rfl⟩)).trans
  (hr s hs t ht))
variable [Lattice X] [Shifted X] [Loose X]
lemma flow_mono (t:ℝ):Monotone (fun x=> D.flow x t):=
 fun x _ h=> D.flow_rel D (r:=(· ≤ ·)) (isClosed_le continuous_fst continuous_snd) (fun t=> mix_mono t) x x (fun _ _=> le_rfl) h t
structure Spread (x y:ℝ → X):Prop where
 gap : ∀ t,x t≤y t
 run : ∀ᶠ s in atTop, ∀ t,s≤t →
  D.flow (x s) (t-s)≤x t∧y t≤D.flow (y s) (t-s)
lemma spread_sort {x y:ℝ → X} (hx:Track D x) (hy:Track D y):
  Spread D (fun t=> x t⊓y t) (fun t=> x t⊔y t) where
 gap _:=inf_le_left.trans le_sup_left
 run:=by
  filter_upwards [hx,hy] with s h k t ht
  rw [← h _ ht, ← k _ ht]
  exact ⟨le_inf (flow_mono D _ inf_le_left) (flow_mono D _ inf_le_right),
   sup_le (flow_mono D _ le_sup_left) (flow_mono D _ le_sup_right)⟩
omit [CAT0 X] in
lemma Spread.region {D:Direction X} {x y} (h:Spread D x y)
  {o:X} {z w:UL transverseFilter (D.flow o)} (hx:z.Rep x) (hy:w.Rep y):
  z∈D.region o∧w∈D.region o:=by
 let E t:=dist (x t) (y t)^2
 have he t:0≤E t:=sq_nonneg _
 refine ⟨region_of_charge _ _ hx he ?_,region_of_charge _ _ hy he ?_⟩
 · filter_upwards [h.run] with s hs t ht
   rw [dist_comm]
   refine le_trans (dist_sq_add_of_le (hs t ht).1 (h.gap t)) ?_
   refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg (D.short _ _ (t-s)) 2)
   exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (dist_sq_add_of_le ((hs t ht).1.trans (h.gap t)) (hs t ht).2)
 · filter_upwards [h.run] with s hs t ht
   rw [add_comm]
   refine le_trans (dist_sq_add_of_le (h.gap t) (hs t ht).2) ?_
   refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg (D.short _ _ (t-s)) 2)
   exact (le_add_of_nonneg_left (sq_nonneg _)).trans
    (dist_sq_add_of_le (hs t ht).1 ((h.gap t).trans (hs t ht).2))
lemma flow_shift (x:X) (a s:ℝ):
  D.flow (shift a x) s=shift a (D.flow x s):=by
 rcases le_total s 0 with hs | hs
 · rw [D.start _ hs,D.start _ hs]
 apply tendsto_nhds_unique (D.project _ x hs)
 have ht:Tendsto (fun t=> (1-s/t)*a) atTop (𝓝 a):=by
  have h:Tendsto (fun t=> s/t) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  simpa using (h.const_sub 1).mul_const a
 apply ((D.project x x hs).h2Shift ht).congr'
 filter_upwards [eventually_ge_atTop s] with t h
 rw [mix_shift_left (in_div hs h)]
lemma flow_shift_dir (D':Direction X) (a:ℝ) (o:X)
  (h : ∀ t≥0,D'.flow o t=shift (t*a) (D.flow o t))
  (x : X) {s : ℝ} (hs : 0 ≤ s) : D'.flow x s = shift (s*a) (D.flow x s) := by
 apply tendsto_nhds_unique (D'.project x o hs)
 apply ((D.project x o hs).h2Shift (tendsto_const_nhds (x:=s*a))).congr'
 filter_upwards [eventually_gt_atTop s] with t ht
 rw [h _ (hs.trans ht.le),mix_shift_right (in_div hs ht.le), ← mul_assoc,
  div_mul_cancel₀ _ (hs.trans_lt ht).ne']
end
variable {G:Rig} {X:Raw G} {A B T:G}
section
variable [X.Geo]
lemma flowing_act (e:A ≅ B)
  {D:Direction (X.pt A)} {E:Direction (X.pt B)}
  (h : ∀ t,(Device.act _ e (D.flow 0 t))=E.flow 0 t) (x:X.pt A) (t):
  (Device.act _ e (D.flow x t))=E.flow ((Device.act _ e x)) t:=
 Direction.map_flow _ _ _ (X.continuous_act _) (Raw.act_mix _) 0
  (fun _ _=> by rw [h,X.act_zero]) _ _
lemma flowing_ten {D:Direction (X.pt A)} {E:Direction (X.pt B)}
  {F:Direction (X.pt (A ⊗ B))}
  (h : ∀ t,(Device.ten _ (D.flow 0 t) (E.flow 0 t))=F.flow 0 t)
  (x:X.pt A) (y:X.pt B) (t):
  (Device.ten _ (D.flow x t) (E.flow y t))=F.flow ((Device.ten _ x y)) t:=
 Direction.map₂_flow _ _ _ _ (X.continuous_ten _ _) Raw.ten_mix 0 0
  (fun _ _=> by rw [h,X.ten_zero_zero]) _ _ _
lemma flowing_blk (s:SumFrame A B T)
  {D:Direction (X.pt A)} {E:Direction (X.pt B)}
  {F:Direction (X.pt T)}
  (h : ∀ t,(Raw.blk _ s (D.flow 0 t) (E.flow 0 t))=F.flow 0 t)
  (x:X.pt A) (y:X.pt B) (t):
  (Raw.blk _ s (D.flow x t) (E.flow y t))=F.flow (Raw.blk _ s x y) t:=
 Direction.map₂_flow _ _ _ _ (X.continuous_blk _) (Raw.blk_mix _) 0 0
  (fun _ _=> by rw [h,X.blk_zero]) _ _ _
end
structure Wind (X:Raw G) where
 dir (A:G):Direction (X.pt A)
 act {A B:G} (e:A ≅ B) (t:ℝ):(Device.act _ e ((dir A).flow 0 t))=(dir B).flow 0 t
 ten (A B:G) (t:ℝ):
  (Device.ten _ ((dir A).flow 0 t) ((dir B).flow 0 t))=(dir (A ⊗ B)).flow 0 t
 blk {A B T:G} (s:SumFrame A B T) (t:ℝ):
  (Raw.blk _ s ((dir A).flow 0 t) ((dir B).flow 0 t))=(dir T).flow 0 t
 centered (A:G) (t):Centered ((dir A).flow 0 t)
namespace Wind
variable (W:Wind X)
abbrev flow (x:X.pt A) (t:ℝ):=(W.dir A).flow x t
abbrev origin (t:ℝ):X.Origin where
 pt A:=(W.dir A).flow 0 t
 act e:=W.act e t
 ten A B:=W.ten A B t
 blk s:=W.blk s t
abbrev wide:=Raw.ulAt transverseFilter (fun _=> X) W.origin
variable [X.Geo]
lemma act_flow (e:A ≅ B) (x:X.pt A) (t):
  (Device.act _ e (W.flow x t))=W.flow ((Device.act _ e x)) t:=flowing_act e (W.act e) ..
lemma ten_flow (x:X.pt A) (y:X.pt B) (t):
  (Device.ten _ (W.flow x t) (W.flow y t))=W.flow ((Device.ten _ x y)) t:=
 flowing_ten (W.ten A B) ..
lemma blk_flow (s:SumFrame A B T) (x:X.pt A) (y:X.pt B) (t):
  (Raw.blk _ s (W.flow x t) (W.flow y t))=W.flow (Raw.blk _ s x y) t:=flowing_blk s (W.blk s) ..
lemma centered_flow {x:X.pt A} (hx:Centered x) (t):
  Centered (W.flow x t):=
 Direction.flow_mem _ isClosed_centered (fun t _ _ h k=> Centered.mix h k t) 0
  (fun t _=> W.centered _ t) hx t
lemma mono (t):Monotone (fun x:X.pt A=> W.flow x t):=flow_mono _ _
lemma proj_flow (s:SumFrame A B T) (z:X.pt T) (t):
  (Raw.proj _) s (W.flow z t)≤W.flow ((Raw.proj _) s z) t:=by
 have h:W.flow z t≤W.flow _ t:=W.mono t (X.le_upper s z)
 rw [← W.blk_flow] at h
 exact Raw.proj_le_of s h
lemma restr_flow (s:SumFrame A B T) (z:X.pt T) (t):
  W.flow ((Raw.restr _) s z) t≤(Raw.restr _) s (W.flow z t):=by
 have h:W.flow _ t≤W.flow z t:=W.mono t (X.lower_le s z)
 rw [← W.blk_flow] at h
 exact Raw.le_restr_of s h
lemma spread_grade (s:SumFrame A B T) {z} (hz:Track (W.dir T) z):
  Spread (W.dir B) (fun t=> (Raw.restr _) s (z t)) (fun t=> (Raw.proj _) s.swap (z t)) where
 gap _:=Raw.restr_le_proj ..
 run:=by
  filter_upwards [hz] with u hu t ht
  rw [← hu _ ht]
  exact ⟨W.restr_flow .., W.proj_flow ..⟩
end Wind
end CurveBSD.BSD.H2.Recenter
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2.Recenter.Wind
open CAT Filter Topology CategoryTheory MonoidalCategory
variable {G:Rig} {X:Raw G} (W:Wind X) {A B T:G}
abbrev patch (A):Set (W.wide.pt A):=(W.dir A).region 0
private lemma closed (A):IsClosed (W.patch A):=(W.dir A).isClosed_region 0
def slot (a:ℝ) (x:X.pt A):W.patch A:=(W.dir A).enterBack 0 a x
lemma seat_slot (a:ℝ) (x:X.pt A):
  Raw.Seat (W.slot a x).1 (fun t=> W.flow x (t+a)):=
 (W.dir A).rep_enterBack 0 a x
lemma dense_slot (A):DenseRange (Function.uncurry (W.slot (A:=A))):=
 (W.dir A).dense_enterBack 0
variable [X.Geo]
lemma slot_early (x:X.pt A) {a b:ℝ} (h:b≤a):
  W.slot b (W.flow x (a-b))=W.slot a x:=by
 unfold slot flow
 rw [Direction.enterBack_flow _ _ _ _ (sub_nonneg.2 h),add_sub_cancel]
omit [X.Geo] in
lemma slot_ind {P:W.patch A → Prop} (x:W.patch A) (c:IsClosed {x | P x})
  (h : ∀ a x,P (W.slot a x)):P x:=
 (W.dense_slot A).induction_on x c (fun i=> h i.1 i.2)
lemma slot_ind₂ {P:W.patch A → W.patch B → Prop}
  (x:W.patch A) (y:W.patch B)
  (c:IsClosed {p:W.patch A×W.patch B | P p.1 p.2})
  (h : ∀ a x y,P (W.slot a x) (W.slot a y)):P x y:=by
 refine ((W.dense_slot A).prodMap (W.dense_slot B)).induction_on
  (p:=fun p=> P p.1 p.2) (x,y) c ?_
 rintro ⟨⟨a,u⟩,b,v⟩
 change P (W.slot a u) (W.slot b v)
 rw [← W.slot_early u (min_le_left a b), ← W.slot_early v (min_le_right a b)]
 exact h ..
lemma slot_act (a) (e:A ≅ B) (x:X.pt A):
  (Device.act _ e ((W.slot a x).1))=(W.slot a ((Device.act _ e x))).1:=
 ((W.seat_slot ..).act e).eq_of_ae (W.seat_slot ..)
  (.of_forall fun _=> W.act_flow ..)
lemma slot_shift (a c) (x:X.pt A):
  shift c (W.slot a x).1=(W.slot a (shift c x)).1:=
 ((W.seat_slot ..).shift c).eq_of_ae (W.seat_slot ..)
  (.of_forall fun _=> (flow_shift ..).symm)
lemma slot_ten (a) (x:X.pt A) (y:X.pt B):
  (Device.ten _ ((W.slot a x).1) ((W.slot a y).1))=(W.slot a ((Device.ten _ x y))).1:=
 ((W.seat_slot ..).ten (W.seat_slot ..)).eq_of_ae (W.seat_slot ..)
  (.of_forall fun _=> W.ten_flow ..)
lemma slot_blk (a) (s:SumFrame A B T) (x:X.pt A) (y:X.pt B):
  (Raw.blk _ s ((W.slot a x).1) ((W.slot a y).1))=(W.slot a (Raw.blk _ s x y)).1:=
 ((W.seat_slot ..).blk (W.seat_slot ..) s).eq_of_ae (W.seat_slot ..)
  (.of_forall fun _=> W.blk_flow ..)
lemma sort_mem (x y:W.patch A):
  x.1⊓y.1∈W.patch A∧x.1⊔y.1∈W.patch A:=by
 refine W.slot_ind₂ (P:=fun x y=> x.1⊓y.1∈W.patch A∧x.1⊔y.1∈W.patch A) x y (IsClosed.inter (s₁:=(fun p:W.patch A×W.patch A=> p.1.val⊓p.2.val) ⁻¹' W.patch A) (s₂:=(fun p:W.patch A×W.patch A=> p.1.val⊔p.2.val) ⁻¹' W.patch A) ?_ ?_) ?_
 · exact (W.closed A).preimage (by fun_prop)
 · exact (W.closed A).preimage (by fun_prop)
 · intro a x y
   exact (spread_sort _ (track (W.dir A) a x) (track _ a y)).region
    ((W.seat_slot a x).inf (W.seat_slot a y)).rep
    ((W.seat_slot a x).sup (W.seat_slot a y)).rep
lemma hull_mem (s:SumFrame A B T) (z:W.patch T):
  (Raw.restr _) s z.1∈W.patch B∧(Raw.proj _) s.swap z.1∈W.patch B:=by
 refine W.slot_ind z (IsClosed.inter (s₁:=(fun x:W.patch T=> (Raw.restr _) s x.val) ⁻¹' W.patch B) (s₂:=(fun x:W.patch T=> (Raw.proj _) s.swap x.val) ⁻¹' W.patch B) ?_ ?_) ?_
 · exact (W.closed B).preimage ((W.wide.continuous_restr s).comp continuous_subtype_val)
 · exact (W.closed B).preimage ((W.wide.continuous_proj _).comp continuous_subtype_val)
 · intro a z
   exact (W.spread_grade s (track (W.dir T) a z)).region
    ((W.seat_slot a z).restr s).rep ((W.seat_slot a z).proj s.swap).rep
lemma move_mem (c) (x:W.patch A):shift c x.1∈W.patch A:=by
 refine W.slot_ind (P:=fun x=> shift c x.1∈W.patch A) x ?_ ?_
 · exact (W.closed A).preimage (Continuous.h2Shift continuous_subtype_val (continuous_const (y:=c)))
 · intro a x; rw [W.slot_shift]; exact (W.slot ..).2
lemma act_mem (e:A ≅ B) (x:W.patch A):(Device.act _ e x.1)∈W.patch B:=by
 refine W.slot_ind (P:=fun x=> Device.act _ e x.1∈W.patch B) x ?_ ?_
 · exact (W.closed B).preimage ((W.wide.continuous_act e).comp continuous_subtype_val)
 · intro a x; rw [W.slot_act]; exact (W.slot ..).2
lemma ten_mem (x:W.patch A) (y:W.patch B):(Device.ten _ x.1 y.1)∈W.patch (A ⊗ B):=by
 refine W.slot_ind₂ (P:=fun x y=> Device.ten _ x.1 y.1∈W.patch (A ⊗ B)) x y ?_ ?_
 · exact (W.closed _).preimage
    ((W.wide.continuous_ten A B).comp (f:=fun p:W.patch A×W.patch B=> (p.1.1,p.2.1)) (by fun_prop))
 · intro a x y; rw [W.slot_ten]; exact (W.slot ..).2
lemma blk_mem (s:SumFrame A B T) (x:W.patch A) (y:W.patch B):
  (Raw.blk _ s x.1 y.1)∈W.patch T:=by
 refine W.slot_ind₂ (P:=fun x y=> Raw.blk _ s x.1 y.1∈W.patch T) x y ?_ ?_
 · exact (W.closed T).preimage
    ((W.wide.continuous_blk s).comp (f:=fun p:W.patch A×W.patch B=> (p.1.1,p.2.1)) (by fun_prop))
 · intro a x y; rw [W.slot_blk]; exact (W.slot ..).2
def basin:W.wide.Region where
 set:=W.patch
 zero_mem A:=(W.dir A).zero_mem_region _
 sup_mem h k:=(W.sort_mem ⟨_,h⟩ ⟨_,k⟩).2
 inf_mem h k:=(W.sort_mem ⟨_,h⟩ ⟨_,k⟩).1
 shift_mem a _ h:=W.move_mem a ⟨_,h⟩
 act_mem e _ h:=W.act_mem e ⟨_,h⟩
 ten_mem h k:=W.ten_mem ⟨_,h⟩ ⟨_,k⟩
 blk_mem s _ _ h k:=W.blk_mem s ⟨_,h⟩ ⟨_,k⟩
 proj_mem s _ h:=(W.hull_mem s.swap ⟨_,h⟩).2
 restr_mem s _ h:=(W.hull_mem s ⟨_,h⟩).1
def coast:Raw G:=W.basin.raw
instance:W.coast.Geo where
 cat A:=inferInstanceAs (CAT0 ((W.dir A).region 0))
 complete A:=inferInstanceAs (CompleteSpace ((W.dir A).region 0))
instance [X.Conical]:W.coast.Conical where
 cone A:=inferInstanceAs (IsCone ((W.dir A).region 0))
instance [X.Factor]:W.coast.Factor:=inferInstanceAs W.basin.raw.Factor
lemma obeys {L:Law} (h:X.Obeys L):W.coast.Obeys L:=
 W.basin.emb.obeys (Raw.obeys_ulAt (.of_forall fun _=> h))
def ride (a:ℝ) (x:X.pt A):W.coast.pt A:=W.slot a x
def tau (A):Splitter (W.coast.pt A):=(W.dir A).long 0
def val (x:W.coast.pt A):W.wide.pt A:=x.1
lemma ext {x y:W.coast.pt A} (h:W.val x=W.val y):x=y:=
 Subtype.ext h
def Rep (x:W.coast.pt A) (f:ℝ → X.pt A):Prop:=Raw.Seat (W.val x) f
lemma rep_ride (a) (x:X.pt A):
  W.Rep (W.ride a x) (fun t=> W.flow x (t+a)):=
 W.seat_slot ..
lemma rep_pi (x:X.pt A):W.Rep (W.ride 0 x) (W.flow x):=
 (W.dir A).rep_enter 0 x
lemma rep_zero (A):W.Rep (0:W.coast.pt A) (W.flow 0):=
 Raw.seat_zeroAt (o:=W.origin)
lemma exists_rep (x:W.coast.pt A) : ∃ f,W.Rep x f:=⟨_,Raw.seat _⟩
namespace Rep
variable {W} {x x':W.coast.pt A} {y:W.coast.pt B}
 {f f':ℝ → X.pt A} {g:ℝ → X.pt B} (h:W.Rep x f)
include h
lemma seat:Raw.Seat (W.val x) f:=h
lemma unique (k:W.Rep x' f):x=x':=W.ext (h.seat.unique k)
lemma congr (e : ∀ᶠ t in (transverseFilter:Filter ℝ),f t=f' t):W.Rep x f':=
 h.seat.congr e
lemma eq (k:W.Rep x' f') (e : ∀ t,f t=f' t):x=x':=
 (h.congr (.of_forall e)).unique k
lemma dist_lim (k:W.Rep x' f'):
  Tendsto (fun t=> dist (f t) (f' t)) (transverseFilter:Filter ℝ) (𝓝 (dist x x')):=
 h.seat.dist_lim k.seat
lemma le (k:W.Rep x' f') (e : ∀ t,f t≤f' t):x≤x':=
 h.seat.le k.seat (.of_forall e)
lemma act (e:A ≅ B):W.Rep ((Device.act _ e x)) (fun t=> (Device.act _ e (f t))):=
 h.seat.act e
lemma shift (a):W.Rep (shift a x) (fun t=> shift a (f t)):=
 h.seat.shift a
lemma ten (k:W.Rep y g):W.Rep ((Device.ten _ x y)) (fun t=> (Device.ten _ (f t) (g t))):=
 h.seat.ten k.seat
lemma blk (k:W.Rep y g) (s:SumFrame A B T):
  W.Rep (Raw.blk _ s x y) (fun t=> (Raw.blk _ s (f t) (g t))):=
 h.seat.blk k.seat s
lemma inf (k:W.Rep x' f'):W.Rep (x⊓x') (fun t=> f t⊓f' t):=
 h.seat.inf k.seat
lemma sup (k:W.Rep x' f'):W.Rep (x⊔x') (fun t=> f t⊔f' t):=
 h.seat.sup k.seat
lemma centered (hf : ∀ t,Centered (f t)):Centered x:=
 tendsto_nhds_unique_of_eventuallyEq ((W.rep_zero A).seat.cross_lim h.seat
  (W.rep_zero A).seat h.seat) tendsto_const_nhds
  (.of_forall fun t=> (W.centered A t).cross_between (hf t) ..)
end Rep
lemma ind {P:W.coast.pt A → Prop} (x) (c:IsClosed {x | P x})
  (h : ∀ a x,P (W.ride a x)):P x:=
 W.slot_ind (P:=P) x c h
lemma ind₂ {P:W.coast.pt A → W.coast.pt B → Prop}
  (x y) (c:IsClosed {p:W.coast.pt A×W.coast.pt B | P p.1 p.2})
  (h : ∀ a x y,P (W.ride a x) (W.ride a y)):P x y:=
 W.slot_ind₂ (P:=P) x y c h
lemma dist_ride_le (a) (x y:X.pt A):dist (W.ride a x) (W.ride a y)≤dist x y:=
 (W.dir A).short_enterBack 0 ..
lemma dist_pi (x y:X.pt A):Tendsto (fun t=> dist (W.flow x t) (W.flow y t)) atTop
  (𝓝 (dist (W.ride 0 x) (W.ride 0 y))):=
 (W.dir A).dist_enter 0 ..
lemma continuous_ride (a) (A):Continuous (W.ride a (A:=A)):=
 (W.dir A).continuous_enterBack 0 continuous_const continuous_id'
lemma ride_mono (a):Monotone (W.ride a (A:=A)):=
 fun x y h=> (W.rep_ride a x).le (W.rep_ride a y) (fun _=> W.mono _ h)
lemma ride_centered (a) {x:X.pt A} (hx:Centered x):Centered (W.ride a x):=
 (W.rep_ride a x).centered (fun _=> W.centered_flow hx _)
lemma pi_zero (A):W.ride 0 (0:X.pt A)=0:=(W.dir A).enter_base 0
lemma ride_act (a) (e:A ≅ B) (x:X.pt A):
  W.ride a ((Device.act _ e x))=(Device.act _ e (W.ride a x)):=
 W.ext (W.slot_act a e x).symm
lemma ride_shift (a t) (x:X.pt A):
  W.ride a (shift t x)=shift t (W.ride a x):=
 W.ext (W.slot_shift a t x).symm
lemma ride_ten (a) (x:X.pt A) (y:X.pt B):
  W.ride a ((Device.ten _ x y))=(Device.ten _ (W.ride a x) (W.ride a y)):=
 W.ext (W.slot_ten a x y).symm
lemma ride_blk (a) (s:SumFrame A B T) (x:X.pt A) (y:X.pt B):
  W.ride a (Raw.blk _ s x y)=(Raw.blk _ s (W.ride a x) (W.ride a y)):=
 W.ext (W.slot_blk a s x y).symm
lemma tau_speed (A):(W.tau A).speed=(W.dir A).speed:=
 (W.dir A).long_speed 0
lemma tau_ride (s a) (x:X.pt A):
  (W.tau A).shift s (W.ride a x)=W.ride (s+a) x:=
 (W.dir A).long_shift_enterBack 0 s a x
lemma tau_pi (s) (x:X.pt A):
  (W.tau A).shift s (W.ride 0 x)=W.ride s x:=
 (W.dir A).long_shift_enter 0 s x
lemma tau_zero (s) (A):(W.tau A).shift s 0=W.ride s 0:=by
 rw [← W.tau_pi,W.pi_zero]
lemma ride_early (x:X.pt A) {a b:ℝ} (h:b≤a):
  W.ride b (W.flow x (a-b))=W.ride a x:=
 W.slot_early x h
lemma pi_flow (x:X.pt A) {t} (ht:0≤t):
  W.ride 0 (W.flow x t)=(W.tau A).shift t (W.ride 0 x):=
 (W.dir A).enter_flow 0 x ht
section
variable {U V M N J K:Type*}
 [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace M]
 [TopologicalSpace N] [TopologicalSpace J] [TopologicalSpace K] [T2Space K]
lemma closed_comm {f:U → J} {g:M → K} {α:U → M} {γ:J → K}
  (cf:Continuous f) (cg:Continuous g)
  (ca:Continuous α) (cc:Continuous γ):
  IsClosed {x | g (α x)=γ (f x)}:=
 isClosed_eq (cg.comp ca) (cc.comp cf)
lemma closed_comm₂ {f:U → V → J} {g:M → N → K}
  {α:U → M} {β:V → N} {γ:J → K}
  (cf:Continuous (Function.uncurry f)) (cg:Continuous (Function.uncurry g))
  (ca:Continuous α) (cb:Continuous β) (cc:Continuous γ):
  IsClosed {p:U×V | g (α p.1) (β p.2)=γ (f p.1 p.2)}:=
 isClosed_eq (cg.comp (ca.prodMap cb)) (cc.comp cf)
end
lemma continuous_tau (s) (A):Continuous ((W.tau A).shift s):=Continuous.splitShift (W.tau A) (continuous_const (y:=s)) continuous_id'
lemma tau_act (s) (e:A ≅ B) (x:W.coast.pt A):
  (Device.act _ e ((W.tau A).shift s x))=(W.tau B).shift s ((Device.act _ e x)):=by
 refine W.ind (P:=fun x=> Device.act _ e ((W.tau A).shift s x)=(W.tau B).shift s (Device.act _ e x)) x ?_ ?_
 · exact closed_comm (W.coast.continuous_act e) (W.coast.continuous_act e)
    (W.continuous_tau s A) (W.continuous_tau s B)
 · intro a u
   rw [tau_ride,← ride_act,← ride_act,tau_ride]
lemma tau_shift (s t) (x:W.coast.pt A):
  shift t ((W.tau A).shift s x)=(W.tau A).shift s (shift t x):=by
 refine W.ind (P:=fun x=> shift t ((W.tau A).shift s x)=(W.tau A).shift s (shift t x)) x ?_ ?_
 · exact isClosed_eq (CurveBSD.Continuous.h2Shift (W.continuous_tau s A) continuous_const)
    ((W.continuous_tau s A).comp (CurveBSD.Continuous.h2Shift continuous_id' continuous_const))
 · intro a u
   rw [tau_ride,← ride_shift,← ride_shift,tau_ride]
lemma tau_ten (s) (x:W.coast.pt A) (y:W.coast.pt B):
  (Device.ten _ ((W.tau A).shift s x) ((W.tau B).shift s y)) =
   (W.tau (A ⊗ B)).shift s ((Device.ten _ x y)):=by
 refine W.ind₂ (P:=fun x y=> Device.ten _ ((W.tau A).shift s x) ((W.tau B).shift s y)=(W.tau (A ⊗ B)).shift s (Device.ten _ x y)) x y ?_ ?_
 · exact closed_comm₂ (W.coast.continuous_ten A B) (W.coast.continuous_ten A B)
     (W.continuous_tau s _) (W.continuous_tau s _) (W.continuous_tau s _)
 · intro a u v
   rw [tau_ride,tau_ride,← ride_ten,← ride_ten,tau_ride]
lemma tau_blk (s) (l:SumFrame A B T) (x:W.coast.pt A) (y:W.coast.pt B):
  (Raw.blk _ l ((W.tau A).shift s x) ((W.tau B).shift s y))=(W.tau T).shift s (Raw.blk _ l x y):=by
 refine W.ind₂ (P:=fun x y=> Raw.blk _ l ((W.tau A).shift s x) ((W.tau B).shift s y)=(W.tau T).shift s (Raw.blk _ l x y)) x y ?_ ?_
 · exact closed_comm₂ (W.coast.continuous_blk l) (W.coast.continuous_blk l)
     (W.continuous_tau s _) (W.continuous_tau s _) (W.continuous_tau s _)
 · intro a u v
   rw [tau_ride,tau_ride,← ride_blk,← ride_blk,tau_ride]
instance [X.AllTight]:W.coast.AllTight where
 tight A:=by
  constructor
  intro x y
  refine W.ind₂ x y ?_ ?_
  · exact isClosed_near
  · intro a u v
    exact (near u v).map _ (W.continuous_ride a A) (W.ride_mono a) (W.ride_shift a)
section
variable [X.Conical]
lemma norm_pi (x:X.pt A):dist 0 (W.ride 0 x)=dist 0 x:=
 (W.dir A).norm_enter x
lemma scale_pi (t) (x:X.pt A):
  scale t (W.ride 0 x)=W.ride 0 (scale t x):=
 (W.dir A).scale_enter t x
end
lemma still_dist (h:(W.dir A).speed=0) (x y:X.pt A):
  dist (W.ride 0 x) (W.ride 0 y)=dist x y:=
 (W.dir A).dist_enter_eq_of_zero 0 h x y
lemma still_rep (h:(W.dir A).speed=0) (x:X.pt A):
  W.Rep (W.ride 0 x) (fun _=> x):=
 (W.rep_pi x).congr (.of_forall fun _=> by simp [flow,(W.dir A).speed_eq_zero.1 h])
def retain {H:Rig} {Y:Raw H} {F:H ⥤ G} [F.Additive] [F.Braided] {c:ℝ}
  (f:Y.Embedding X F c) (h : ∀ A,(W.dir (F.obj A)).speed=0):
  Y.Embedding W.coast F c where
 pos:=f.pos
 map x:=W.ride 0 (f.map x)
 dist_map x y:=by rw [still_dist W (h _),f.dist_map]
 map_zero _:=by rw [f.map_zero,pi_zero]
 map_sup x y:=by
  rw [f.map_sup]
  exact (W.still_rep (h _) _).unique ((W.still_rep (h _) (f.map x)).sup (W.still_rep (h _) _))
 map_inf x y:=by
  rw [f.map_inf]
  exact (W.still_rep (h _) _).unique ((W.still_rep (h _) (f.map x)).inf (W.still_rep (h _) _))
 map_shift _ _:=by rw [f.map_shift,ride_shift]
 map_act _ _:=by rw [f.map_act,ride_act]
 map_ten _ _:=by rw [f.map_ten,ride_act,ride_ten]
 map_blk _ _ _:=by rw [f.map_blk,ride_blk]
end CurveBSD.BSD.H2.Recenter.Wind
end
section
open CurveBSD Filter
namespace CurveBSD.BSD.H2.Recenter
open CurveBSD
open CAT Filter Topology
variable {X Y:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
 [CAT0 X] [IsCone X]
 [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y]
 (R:Solar X Y) (d:X)
def shaded (x:X):Prop := ∃ C, ∀ t,R.defect x (scale t d)≤C
def Cool:Prop:=Dense {x | shaded R d x}
namespace Cool
def flash (x:X):UL transverseFilter ((R.dir d).flow 0):=
 UL.mk _ _ (fun t=> R.step d t x)
lemma norm_step (t:ℝ) (x:X):
  dist ((R.dir d).flow 0 t) (R.step d t x)=dist 0 x:=by simp [Solar.step]
lemma rep (x):(flash R d x).Rep (fun t=> R.step d t x):=
 UL.Bd.rep ⟨dist 0 x, .of_forall fun _=> by rw [dist_comm,norm_step]⟩
lemma step_scale {s : ℝ} (hs : 0 ≤ s) (x : X) (t) :
  R.step d t (scale s x)=(R.dir x).flow (R (scale t d)) s:=by
 rw [eq_comm, ← dist_eq_zero]
 apply le_antisymm _ dist_nonneg
 apply le_of_sq_le_sq _ le_rfl
 refine (R.step_prox ..).trans ?_
 rw [R.J_scale hs,R.J_scale hs,R.J_def,R.J_def,
  Direction.bus_flow _ _ _ hs,dist_zero_scale hs,
  dist_comm,Direction.dist_flow _ _ hs,R.dir_speed]
 exact le_of_eq (by ring)
lemma norm_flash (x):dist 0 (flash R d x)=dist 0 x:=
 tendsto_nhds_unique_of_eventuallyEq (UL.rep_zero.dist_lim (rep R d x))
  tendsto_const_nhds (.of_forall fun t=> norm_step R d t x)
lemma short (x y):dist (flash R d x) (flash R d y)≤dist x y:=by
 refine le_of_tendsto' ((rep R d x).dist_lim (rep R d y)) (fun _=> ?_)
 exact le_trans (Direction.dist_flow_le _ _ _ zero_le_one)
  (by simpa using R.dir_dist_le x y)
lemma continuous_flash:Continuous (flash R d):=
 (LipschitzWith.of_dist_le_mul (K:=1) fun _ _=> by simpa using short R d _ _).continuous
variable {R d} (H:Cool R d)
include H
lemma region (x):flash R d x∈(R.dir d).region 0:=by
 refine (Dense.denseRange_val H).induction_on x (((R.dir d).isClosed_region 0).preimage
  (continuous_flash R d)) ?_
 rintro ⟨x,C,h⟩
 refine region_of_charge _ _ (rep R d x)
  (E:=fun t=> 2*(C-R.defect x (scale t d)))
  (fun t=> mul_nonneg (by norm_num) (sub_nonneg.mpr (h t))) ?_
 filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs t ht
 rw [dist_comm]
 linarith only [R.step_continue d x hs ht]
def gamma (x:X):(R.dir d).region 0:=
 ⟨flash R d x,H.region x⟩
lemma norm_gamma (x):dist 0 (H.gamma x)=dist 0 x:=norm_flash ..
lemma continuous_gamma:Continuous H.gamma:=
 (continuous_flash R d).subtype_mk _
lemma rep_gamma (x):(H.gamma x).val.Rep (fun t=> R.step d t x):=
 rep ..
lemma dist_gamma (x y):
  dist (H.gamma x) (H.gamma y) ≤
   dist ((asDir d).enter 0 x) ((asDir d).enter 0 y):=by
 refine (Dense.denseRange_val H).induction_on₂ ?_ ?_ x y
 · have:=(asDir d).continuous_enter 0; have:=H.continuous_gamma; apply isClosed_le <;> fun_prop
 rintro ⟨x,_,hx⟩ ⟨y,_,hy⟩
 refine ge_of_tendsto ((asDir d).dist_enter 0 x y) ?_
 filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
 refine le_of_forall_pos_le_add ?_
 intro ε he
 exact le_of_tendsto ((H.rep_gamma x).dist_lim (H.rep_gamma y))
  (transverse_le (R.step_contract (.of_forall hx) (.of_forall hy) hs he))
lemma project (x) (s:ℝ) (hx:shaded R d x):
  dist (((R.dir d).long 0).shift s 0) (H.gamma x)^2 ≤
   s^2*dist 0 d^2+dist 0 x^2-2*s*pair x d:=by
 obtain ⟨_,hx⟩:=hx
 let f t:=R.defect x (scale t d)
 obtain ⟨c,h⟩ : ∃ c,Tendsto f atTop (𝓝 c):=
  R.defect_scale_limit (fun t _=> hx t)
 have k (a:ℝ):Tendsto (fun t=> a+2*(f t-f (t+s)))
   (transverseFilter:Filter ℝ) (𝓝 a):=by
  simpa using ((((h.sub (h.comp (tendsto_atTop_add_const_right _ s tendsto_id))).const_mul 2)
   |>.const_add a).mono_left transverse_le)
 rw [← (R.dir d).enter_base,Direction.long_shift_enter]
 apply le_of_tendsto_of_tendsto
  ((((R.dir d).rep_enterBack 0 s 0).dist_lim (H.rep_gamma x)).pow 2) (k _)
 apply transverse_le
 filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (-s)] with t ht ts
 rw [R.dir_flow]
 simpa only [add_sub_cancel_left] using R.step_proj d x (show 0≤t+s by linarith) ht
lemma coord_gamma (x):
  ((R.dir d).long 0).coord 0 (H.gamma x)=pair x d:=by
 refine (Dense.denseRange_val H).induction_on x ?_ ?_
 · exact isClosed_eq (Continuous.splitCoord ((R.dir d).long 0) (continuous_const (y:=0)) H.continuous_gamma) (Continuous.catPair continuous_id (continuous_const (y:=d)))
 rintro ⟨x,hx⟩
 change ((R.dir d).long 0).coord 0 (H.gamma x)=pair x d
 have a:=H.project x 1 hx
 have b:=H.project x (-1) hx
 rw [Splitter.dist_shift_swap,Splitter.dist_shift_sq,Direction.long_speed,
  R.dir_speed,H.norm_gamma] at a b
 linarith only [a,b]
lemma dist_translated (x y) (s t):
  dist (((R.dir d).long 0).shift s (H.gamma x))
    (((R.dir d).long 0).shift t (H.gamma y)) ≤
   dist ((asDir d).enterBack 0 s x) ((asDir d).enterBack 0 t y):=by
 apply le_of_sq_le_sq _ dist_nonneg
 rw [← Direction.long_shift_enter, ← Direction.long_shift_enter,
  Splitter.dist_shift_shift_sq,Splitter.dist_shift_shift_sq,
  ← ((R.dir d).long 0).coord_sub 0, ← ((asDir d).long 0).coord_sub 0,
  H.coord_gamma,H.coord_gamma,Direction.coord_enter_pair,Direction.coord_enter_pair,
  point_asDir,Direction.long_speed,Direction.long_speed,asDir_speed,R.dir_speed]
 exact add_le_add (add_le_add (pow_le_pow_left₀ dist_nonneg (H.dist_gamma x y) _) le_rfl) le_rfl
lemma exists_new:
  ∃ f:(asDir d).region 0 → (R.dir d).region 0,
   Continuous f ∧ ∀ a x,f ((asDir d).enterBack 0 a x) =
    ((R.dir d).long 0).shift a (H.gamma x):=by
 obtain ⟨f,c,h⟩:=((asDir d).dense_enterBack 0).exists_continuous_of_dist
  (K:=1) (fun p=> ((R.dir d).long 0).shift p.1 (H.gamma p.2))
  (fun i j=> by rw [one_mul]; exact H.dist_translated ..)
 exact ⟨f,c,fun a x=> h (a,x)⟩
def new:=H.exists_new.choose
lemma continuous_new:Continuous H.new:=H.exists_new.choose_spec.1
lemma new_rule (a x):H.new ((asDir d).enterBack 0 a x) =
  ((R.dir d).long 0).shift a (H.gamma x):=
 H.exists_new.choose_spec.2 a x
lemma new_enter (x):H.new ((asDir d).enter 0 x)=H.gamma x:=by
 simpa using H.new_rule 0 x
lemma dist_new (x y):dist (H.new x) (H.new y)≤dist x y:=by
 refine ((asDir d).dense_enterBack 0).induction_on₂ ?_ ?_ x y
 · have:=H.continuous_new; apply isClosed_le <;> fun_prop
 rintro ⟨a,x⟩ ⟨b,y⟩
 simp only [Function.uncurry_apply_pair,H.new_rule]
 exact H.dist_translated ..
lemma norm_new (x):dist 0 (H.new x)=dist 0 x:=by
 refine ((asDir d).dense_enterBack 0).induction_on x ?_ ?_
 · have:=H.continuous_new; apply isClosed_eq <;> fun_prop
 rintro ⟨a,x⟩
 apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
 rw [Function.uncurry_apply_pair,H.new_rule, ← Direction.long_shift_enter,
  Splitter.dist_shift_sq,Splitter.dist_shift_sq,H.norm_gamma,H.coord_gamma,
  Direction.norm_enter,Direction.coord_enter_pair,point_asDir,Direction.long_speed,
  Direction.long_speed,R.dir_speed,asDir_speed]
lemma new_long (a x):
  H.new (((asDir d).long 0).shift a x)=((R.dir d).long 0).shift a (H.new x):=by
 refine ((asDir d).dense_enterBack 0).induction_on x ?_ ?_
 · exact isClosed_eq (H.continuous_new.comp (Continuous.splitShift ((asDir d).long 0) (continuous_const (y:=a)) continuous_id)) (Continuous.splitShift ((R.dir d).long 0) (continuous_const (y:=a)) H.continuous_new)
 rintro ⟨b,x⟩
 rw [Function.uncurry_apply_pair,Direction.long_shift_enterBack,H.new_rule,H.new_rule,
  Splitter.shift_add]
omit H
end Cool
lemma unshrunk {Z:Type*} [MetricSpace Z] [CAT0 Z] (D:Direction Z) {o z:Z}
  (h:dist 0 (D.enter o z)=dist o z) {t} (ht:0≤t):
  dist (D.flow o t) (D.flow z t)=dist o z:=by
 refine (D.short ..).antisymm ?_
 simpa [h] using D.dist_enterBack_le o o z (t:=t) (a:=0) (b:=0)
  (by simpa) (by simpa)
lemma step_unshrunk (x)
  (h : ∀ s,0<s →
   dist 0 ((R.dir d).enter 0 (R (scale s x)))=dist 0 (R (scale s x)))
  {t} (ht:0≤t):
  (R.dir d).flow (R x) t=R.step d t x:=by
 let f:=R (scale t d)
 let z s:=(R.dir d).flow (R (scale s x)) t
 have hd {s} (hs : 0 ≤ s) : dist f (z s) = s * dist 0 x := by
  rcases hs.eq_or_lt with rfl|hs'
  · simp [z,f]
  simpa [z,f,dist_zero_scale hs] using unshrunk (R.dir d) (h _ hs') ht
 have ray:Ray z (dist 0 x):=by
  intro s u hs hu
  refine ((Direction.short ..).trans (R.ray x hs hu).le).antisymm ?_
  have e:=abs_dist_sub_le (z s) (z u) f
  rwa [dist_comm _ f,dist_comm _ f,hd hs,hd hu, ← sub_mul,abs_mul,
   abs_of_nonneg dist_nonneg] at e
 have e:z 1=(R.dir x).flow f 1:=by
  refine ray.unique ((R.dir x).ray f) (by simp [z,f])
   (C:=t*(R.dir d).speed+dist 0 f) ?_ zero_le_one
  refine .of_forall fun s=> ?_
  apply (dist_triangle _ ((R.dir x).flow 0 s) _).trans
  apply add_le_add _ (Direction.short ..)
  rw [dist_comm,R.dir_flow]
  exact ((R.dir d).dist_flow _ ht).le
 simpa only [z,f,Solar.step,scale_one] using e
lemma Cool.agree (H:Cool R d) (x)
  (h : ∀ s,0<s →
   dist 0 ((R.dir d).enter 0 (R (scale s x)))=dist 0 (R (scale s x))):
  (R.dir d).enter 0 (R x)=H.new ((asDir d).enter 0 x):=by
 rw [H.new_enter]
 apply Subtype.ext
 exact (((R.dir d).rep_enter 0 (R x)).congr
  (transverse_le ((eventually_ge_atTop 0).mono (fun _ ht =>
   step_unshrunk R d x h ht)))).unique (H.rep_gamma x)
section
variable (g:Splitter X) (l:Splitter Y)
 (h : ∀ a x,R (g.shift a x)=l.shift a (R x))
private lemma pair_tau {Z:Type*} [MetricSpace Z] [CAT0 Z] [Zero Z]
  (s:Splitter Z) (x y:Z) (t):
  pair (s.shift t x) y=pair x y+t*s.coord 0 y:=by
 rw [pair,pair,dist_comm (s.shift t x),s.dist_shift_sq,s.dist_shift_sq,
  ← s.coord_sub 0 x y,dist_comm y x]
 ring
include h
omit [IsCone X] [CompleteSpace Y] in
lemma coord_R (x):l.coord 0 (R x)=g.coord 0 x:=by
 have hs:g.speed=l.speed:=by
  rw [← g.dist_shift_one 0, ← R.norm,h,R.map_zero,l.dist_shift_one]
 have e:=congrArg (· ^ 2) (R.norm (g.shift 1 x))
 rw [h,l.dist_shift_sq,g.dist_shift_sq,R.norm,hs] at e
 linarith only [e]
lemma J_tau (x) (y) (a):
  R.J (g.shift a x) y=R.J x y+a*l.coord 0 y:=
 R.J_of_pair_add fun t ht=> by
  rw [g.scale_shift ht,h,pair_tau,mul_assoc]
lemma defect_tau (x y) (a):R.defect (g.shift a x) y=R.defect x y:=by
 unfold Solar.defect
 rw [J_tau R g l h,pair_tau,coord_R R g l h]
 ring
end
omit [Lattice X] [Shifted X] in
lemma pair_increment (x) {z:(asDir d).region 0} {f} (hz:z.val.Rep f):
  Tendsto (fun t=> pair x (f t)-pair x (scale t d))
   (transverseFilter:Filter ℝ) (𝓝 (pair ((asDir d).enter 0 x) z)):=by
 let p:=(asDir d).enter 0 x
 have e (s:ℝ):
   Tendsto (fun t=> dist (f t) ((asDir x).flow (scale t d) s))
    (transverseFilter:Filter ℝ) (𝓝 (dist z ((asDir p).flow 0 s))):=by
  unfold p
  rw [asDir_flow,plus_zero_left,Direction.scale_enter]
  exact (hz.dist_lim ((asDir d).rep_enter 0 (scale s x))).congr
   (fun t=> by rw [asDir_flow,asDir_flow,plus_comm])
 rw [pair_comm, ← neg_neg (pair z p), ← asDir_bus]
 have k:=(asDir p).bus_lim 0 z (hd:=fun s _=> e s)
  (by simp [p])
 refine k.neg.congr (fun t=> ?_)
 rw [← (asDir x).bus_sub 0,asDir_bus,asDir_bus,pair_comm (f t),pair_comm (scale t d)]
 ring
lemma Cool.J_increment (H:Cool R d) (x:X)
  (D:Direction ((R.dir d).region 0))
  (speed:D.speed=dist 0 x)
  (ray : ∀ s,D.flow 0 s=H.new ((asDir d).enter 0 (scale s x)))
  {z:(R.dir d).region 0} {f} (hz:z.val.Rep f):
  Tendsto (fun t=> R.J x (f t)-R.J x (R (scale t d)))
   (transverseFilter:Filter ℝ) (𝓝 (- D.bus 0 z)):=by
 have e (s : ℝ) (hs : 0 ≤ s) :
   Tendsto (fun t=> dist (f t) ((R.dir x).flow (R (scale t d)) s))
    (transverseFilter:Filter ℝ) (𝓝 (dist z (D.flow 0 s))):=by
  rw [ray,H.new_enter]
  exact (hz.dist_lim (H.rep_gamma (scale s x))).congr
   (fun t=> by rw [Cool.step_scale R d hs x])
 have k:=D.bus_lim 0 z (hd:=e) (by simp [speed])
 refine k.neg.congr (fun t=> ?_)
 rw [← (R.dir x).bus_sub 0,R.J_def,R.J_def]
 ring
end CurveBSD.BSD.H2.Recenter
end
section
open Filter
namespace CurveBSD
namespace BSD.H2
open Set Filter Topology MeasureTheory BoundedContinuousFunction
section
variable {X Y:Type*} [Lattice X] [Shifted X] [FiniteArea X]
 [Lattice Y] [Shifted Y] [FiniteArea Y] {x y:X} {a b:Y}
lemma disp_covariant {c:ℝ} (hc:0<c)
  (h : ∀ t,gap b (shift (c*t) a)=c*gap y (shift t x)):
  disp a b=(disp x y).map (fun u=> c*u):=by
 refine disp_eq_map ((disp_integrable x y).const_mul c) (fun s=> ?_)
 obtain ⟨t,rfl⟩ : ∃ t,s=c*t:=⟨s/c,(mul_div_cancel₀ s hc.ne').symm⟩
 rw [h,← disp_call, ← integral_const_mul]
 exact integral_congr_ae (Eventually.of_forall fun u=> by
  simp [posPart_def, ← mul_sub,mul_max_of_nonneg _ _ hc.le])
lemma disp_eq_of_gap (h : ∀ t,gap b (shift t a)=gap y (shift t x)):
  disp a b=disp x y:=by
 refine disp_eq (disp_integrable ..) fun t=> ?_
 rw [h,disp_call]
end
private def test (n t:ℝ):ℝ →ᵇ ℝ:=
 mkOfBound ⟨rampR n t,continuous_rampR ..⟩ 1 fun x y=> by
  obtain ⟨x₁,x₂⟩:=rampR_bounds n t x
  obtain ⟨y₁,y₂⟩:=rampR_bounds n t y
  rw [Real.dist_eq,abs_le]
  dsimp
  constructor <;> linarith
private lemma test_lim (μ:Measure ℝ) [IsFiniteMeasure μ] (t:ℝ):
  Tendsto (fun n=> ∫ x,test n t x ∂μ) atTop (𝓝 (μ.real (Ici t))):=by
 rw [← mul_one (μ.real (Ici t)), ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici]
 refine tendsto_integral_filter_of_dominated_convergence (fun _=> 1)
  (Eventually.of_forall fun n=> (test n t).continuous.aestronglyMeasurable)
  (Eventually.of_forall fun n=> Eventually.of_forall fun x=> ?_)
  (integrable_const _) (Eventually.of_forall fun x=> rampR_tendsto ..)
 obtain ⟨h,k⟩:=rampR_bounds n t x
 change ‖rampR n t x‖ ≤ 1
 rwa [Real.norm_of_nonneg h]
private lemma test_call {μ:Measure ℝ} [IsFiniteMeasure μ] (hi:Integrable (fun x=> x) μ)
  {n:ℝ} (hn:0<n) (t:ℝ):
  (∫ x,test n t x ∂μ) =
  n*((∫ x,(x-(t-1/n))⁺ ∂μ) - ∫ x,(x-t)⁺ ∂μ):=by
 have ic (a:ℝ):Integrable (fun x=> (x-a)⁺) μ:=P2.integrable_call hi a
 rw [← integral_sub (ic _) (ic _), ← integral_const_mul]
 refine integral_congr_ae (Eventually.of_forall fun x=> ?_)
 change rampR n t x=n*((x-(t-1/n))⁺ - (x-t)⁺)
 rw [mul_sub,posPart_def,posPart_def,mul_max_of_nonneg _ _ hn.le,mul_max_of_nonneg _ _ hn.le,
  mul_zero,show n*(x-(t-1/n))=1+n*(x-t) by
   linarith only [mul_div_cancel₀ (1:ℝ) hn.ne'],rampR]
 grind
lemma law_eq_of_weak_of_call {ι:Type*} {l:Filter ι} [l.NeBot]
  {μ:ι → Measure ℝ} [∀ i,IsFiniteMeasure (μ i)]
  {ν ω:Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]
  (hi : ∀ i,Integrable (fun x=> x) (μ i)) (hn:Integrable (fun x=> x) ν)
  (hw : ∀ f:ℝ →ᵇ ℝ,Tendsto (fun i=> ∫ x,f x ∂μ i) l (𝓝 (∫ x,f x ∂ω)))
  (hc : ∀ t,Tendsto (fun i=> ∫ x,(x-t)⁺ ∂μ i) l (𝓝 (∫ x,(x-t)⁺ ∂ν))):
  ν=ω:=by
 refine ν.ext_of_Ici ω fun t=> ?_
 have h:ν.real (Ici t)=ω.real (Ici t):=by
  refine tendsto_nhds_unique_of_eventuallyEq (test_lim ν t) (test_lim ω t) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  refine tendsto_nhds_unique ?_ (hw (test n t))
  simp only [test_call hn hn',test_call (hi _) hn']
  exact ((hc _).sub (hc _)).const_mul n
 rw [← ofReal_measureReal, ← ofReal_measureReal (μ:=ω),h]
end BSD.H2
namespace BSD.CAT.UL
open Set Filter Topology MeasureTheory BoundedContinuousFunction H2
variable {ι:Type*} {X:ι → Type*} [∀ i,Lattice (X i)] [∀ i,Shifted (X i)]
 [∀ i,MetricSpace (X i)] [∀ i,Loose (X i)] {l:Ultrafilter ι} [MassConv l X]
 {o x y : ∀ i,X i} {a b:UL l o}
lemma Rep.disp_eq_of_weak (hx:a.Rep x) (hy:b.Rep y)
  {ν:Measure ℝ} [IsFiniteMeasure ν]
  (hw : ∀ f:ℝ →ᵇ ℝ,Tendsto (fun i=> ∫ t,f t ∂disp (x i) (y i))
   (l:Filter ι) (𝓝 (∫ t,f t ∂ν))):
  disp a b=ν:=by
 refine law_eq_of_weak_of_call (fun _=> disp_integrable ..) (disp_integrable ..) hw (fun t=> ?_)
 simp only [disp_call]
 exact hy.gap_lim (hx.shift t)
lemma Rep.disp_eq_of_tendsto (hx:a.Rep x) (hy:b.Rep y)
  {μ:ι → ProbabilityMeasure ℝ} {ν:ProbabilityMeasure ℝ}
  (hw:Tendsto μ (l:Filter ι) (𝓝 ν))
  (hm : ∀ᶠ i in (l:Filter ι),disp (x i) (y i)=μ i):
  disp a b=ν:=by
 refine hx.disp_eq_of_weak hy (fun f =>
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f).congr' ?_)
 filter_upwards [hm] with i hi using by rw [hi]
lemma Rep.near_of_tendsto (hx:a.Rep x) (hy:b.Rep y)
  {μ:ι → ProbabilityMeasure ℝ} {ν:ProbabilityMeasure ℝ}
  (hw:Tendsto μ (l:Filter ι) (𝓝 ν))
  (hm : ∀ᶠ i in (l:Filter ι),disp (x i) (y i)=μ i)
  (hs:Tendsto (fun i=> dist (x i) (y i)^2)
   (l:Filter ι) (𝓝 (∫ t,t^2 ∂ν))):
  Near a b:=by
 rw [near_iff_disp_sq,hx.disp_eq_of_tendsto hy hw hm]
 exact tendsto_nhds_unique hs ((hx.dist_lim hy).pow 2)
end BSD.CAT.UL
end CurveBSD
end
end
