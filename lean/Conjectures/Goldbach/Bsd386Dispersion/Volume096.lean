import Conjectures.Goldbach.Bsd386Dispersion.Volume089
import Conjectures.Goldbach.Bsd386Dispersion.Volume090
import Conjectures.Goldbach.Bsd386Dispersion.Volume091
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Span.TensorProduct
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
variable {O:H.Arith} {S:Stage O}
variable [S.Laws] [S.Local] [Gigs O]
namespace Stable
variable {Y Z:S.Family}
lemma mono (hy:S.Stable Y) (hz:S.Stable Z) (h:Y≤Z):
  S.endSize Y≤S.endSize Z:=
 le_of_tendsto_of_tendsto' hy.tendsto hz.tendsto fun b => size_mono (h b)
lemma add (hy:S.Stable Y) (hz:S.Stable Z):
  S.endSize (Y⊔Z)+S.endSize (Y⊓Z)=S.endSize Y+S.endSize Z:=
 tendsto_nhds_unique ((hy.sup hz).tendsto.add (hy.inf hz).tendsto)
  ((hy.tendsto.add hz.tendsto).congr fun _ => (size_mod ..).symm)
lemma bot:S.Stable ⊥:=by
 have e:S.slots 0=⊥:=funext fun w => S.slot_zero w
 exact e ▸ S.stable_slots .zero
lemma zero:S.endSize ⊥=0:=
 tendsto_nhds_unique bot.tendsto (tendsto_const_nhds.congr fun _ => size_bot.symm)
variable {ι:Type} {X:ι → S.Family}
open Finset
lemma fin (hx : ∀ i,S.Stable (X i)) (s:Finset ι):
  S.Stable (s.sup X):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [sup_empty]; exact bot
 | insert _ _ _ ih => rw [sup_insert]; exact (hx _).sup ih
lemma fin_subadd (hy:S.Stable Y) (hx : ∀ i,S.Stable (X i)) (s:Finset ι):
  S.endSize (Y⊓s.sup X) ≤ ∑ i∈s,S.endSize (Y⊓X i):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [sup_empty,inf_bot_eq,sum_empty,zero]
 | insert _ _ h ih =>
   rw [sum_insert h,sup_insert]
   exact (hy.subadd (hx _) (fin hx _)).trans (add_le_add le_rfl ih)
variable [DecidableEq ι]
def cell (Z:S.Family) (X:ι → S.Family) (I:Finset ι):=Z⊓I.inf X
variable (hz:S.Stable Z) (hx : ∀ i,S.Stable (X i))
include hz hx
lemma cells (I:Finset ι):S.Stable (cell Z X I):=by
 unfold cell
 induction I using Finset.induction_on with
 | empty => simpa
 | insert _ _ _ ih =>
   rw [inf_insert,inf_left_comm]
   exact (hx _).inf ih
omit hz hx [Gigs O] in
private lemma count (s:Finset ι) (k:ℕ) (r:Finset ι → ℝ):
  ∑ I∈s.powersetCard k, ∑ j∈s \ I,r (insert j I) =
   (k+1:ℝ) * ∑ J∈s.powersetCard (k+1),r J:=by
 rw [mul_sum]
 trans ∑ J∈s.powersetCard (k+1), ∑ _j∈J,r J
 · rw [sum_sigma',sum_sigma']
   refine sum_bij' (fun x _ => ⟨insert x.2 x.1,x.2⟩)
    (fun x _ => ⟨x.1.erase x.2,x.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
   all_goals
    rintro ⟨I,j⟩
    simp only [mem_sigma,mem_powersetCard]
    rintro ⟨⟨a,b⟩,c⟩
   · have c:=Finset.mem_sdiff.mp c
     exact ⟨⟨insert_subset c.1 a,by rw [card_insert_of_notMem c.2,b]⟩,mem_insert_self ..⟩
   · exact ⟨⟨(erase_subset ..).trans a,by rw [card_erase_of_mem c,b]; rfl⟩,
      Finset.mem_sdiff.mpr ⟨a c,notMem_erase _ _⟩⟩
   · rw [erase_insert (Finset.mem_sdiff.mp c).2]
   · rw [insert_erase c]
 · exact sum_congr rfl fun I h => by simp [(mem_powersetCard.mp h).2]
def tally (Z:S.Family) (X:ι → S.Family) (s:Finset ι) (k:ℕ):=
 ∑ I∈s.powersetCard k,S.endSize (cell Z X I)
lemma recur (s:Finset ι) (k:ℕ):
  tally Z X s k≤S.endSize Z+(k+1:ℝ)*tally Z X s (k+1):=by
 let Y:=cell Z X
 unfold tally
 rw [← count]
 apply le_trans _ (add_le_add ((fin (hz.cells hx) (s.powersetCard k)).mono hz
  (Finset.sup_le fun _ _ => inf_le_left)) le_rfl)
 generalize hp:powersetCard k s=p
 have sub:p⊆powersetCard k s:=hp ▸ Subset.rfl
 clear hp
 induction p using Finset.induction_on with
 | empty => simp [zero]
 | insert I p hi ih =>
   obtain ⟨hm,hp⟩:=insert_subset_iff.mp sub
   rw [sum_insert hi,sup_insert,sum_insert hi]
   have d:p.sup Y≤(s \ I).sup X:=by
    refine Finset.sup_le fun J hj => ?_
    obtain ⟨a,b⟩:=mem_powersetCard.mp (hp hj)
    have ne : ¬ J⊆I:=fun h => hi ((eq_of_subset_of_card_le h
     (by rw [b,(mem_powersetCard.mp hm).2])) ▸ hj)
    obtain ⟨j,c,e⟩:=not_subset.mp ne
    exact le_trans (inf_le_right.trans (Finset.inf_le c))
     (Finset.le_sup (Finset.mem_sdiff.mpr ⟨a c,e⟩))
   have i:=hz.cells hx I
   have o:S.endSize (Y I⊓p.sup Y) ≤
     ∑ j∈s \ I,S.endSize (Y (insert j I)):=by
    refine (((i.inf (fin (hz.cells hx) p)).mono (i.inf (fin hx _)) (inf_le_inf le_rfl d)).trans
     (i.fin_subadd hx _)).trans ?_
    exact le_of_eq (sum_congr rfl fun j _ => by
     simp only [Y,cell,inf_insert]; rw [inf_assoc,inf_comm _ (X j)])
   linear_combination ih hp+o-i.add (fin (hz.cells hx) p)
lemma uniform {n:ℕ} (hn:1≤n)
  (h : ∀ I:Finset ι,I.card=n → S.endSize (cell Z X I)=0):
  ∃ M, ∀ s:Finset ι, ∑ i∈s,S.endSize (Z⊓X i)≤M:=by
 suffices ∀ k≤n, ∃ M, ∀ s,tally Z X s k≤M by
  obtain ⟨M,g⟩:=this 1 hn
  exact ⟨M,fun s => by simpa [tally,powersetCard_one,cell] using g s⟩
 intro k hk
 induction hk using Nat.decreasingInduction with
 | self => exact ⟨0,fun s => sum_nonpos fun I hI => (h I (mem_powersetCard.mp hI).2).le⟩
 | of_succ k _ ih =>
   obtain ⟨M,g⟩:=ih
   exact ⟨_,fun s => (hz.recur hx s k).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (g s) (by positivity)))⟩
end Stable
def Lit (p:Profile) (v:ℝ) (X:S.Family) (f:Profile) (r:ℝ):Prop:=
 ∃ L ≤ S.slot v f, r ≤ size L ∧ ∀ b, (rect L (X b)) ≤ S.tri v b p
variable {p f:Profile} {v r:ℝ} {X:TimeAxis → S.Family}
structure Flare (p:Profile) (v:ℝ) (X:TimeAxis → S.Family) (f:Profile) (r:ℝ):
  Prop where
 phase:p.Phase S.F
 focus:f.Phase S.F
 mass:0<f.mu
 wide:p.nu<v-f.mu
 stable (t):S.Stable (X t)
 lit (t):Lit p v (X t) (f.right t) r
 room : ∃ n:ℕ,1≤n∧n*f.mu≤v∧p.nu<n*r
namespace Flare
variable (H:Flare p v X f r)
include H
lemma hv:p.nu<v:=by linarith only [H.mass,H.wide]
open Finset
private lemma vanish (g:ℕ → TimeAxis)
  (disj : ∀ i j,i<j → f.right (g i)⊓f.right (g j)=0)
  (I:Finset ℕ) (hw:I.card*f.mu≤v) (hn:p.nu<I.card*r)
  {Y:S.Family} (hy:S.Stable Y) (sub : ∀ i∈I,Y≤X (g i)):
  S.endSize Y=0:=by
 choose L hl hsize hrect using fun i => H.lit (g i)
 obtain ⟨q,hq,m,-,pack⟩:=S.slot_pack _ (fun _ => (H.focus.right _).nonneg)
  (fun _ => Profile.mu_right ..) disj v I
 have ds:size (S.slot v q)-size (I.sup L) ≤ ∑ _i∈I,(f.mu-r):=by
  rw [← pack]
  refine (size_sub_le_dirDist ..).trans ((dirDist_fin_sup ..).trans (sum_le_sum fun i _ => ?_))
  rw [dirDist_of_ge (hl i),S.size_slot v (H.focus.right _).nonneg,Profile.mu_right]
  exact sub_le_sub (min_le_right ..) (hsize i)
 rw [S.size_slot_of_le hq (m.le.trans hw),m,sum_const,nsmul_eq_mul] at ds
 have a:p.nu<size (I.sup L):=by linarith only [hn,ds]
 have e:size (I.sup L)*S.endSize Y≤S.endSize Y*p.nu:=by
  apply le_of_tendsto_of_tendsto' (hy.tendsto.const_mul _) (hy.edge_limit H.phase H.hv)
  intro b
  rw [← size_rect]
  refine size_mono (le_inf ?_ (rect_le_rc ..))
  rw [fin_sup_rect_left]
  exact Finset.sup_le fun i hi => (rect_mono le_rfl (sub i hi b)).trans (hrect i b)
 rw [mul_comm] at e
 exact hy.nonneg.eq_or_lt.elim Eq.symm fun h => (a.not_ge ((mul_le_mul_iff_right₀ h).mp e)).elim
lemma quiet {Z:S.Family} (hz:S.Stable Z) {ε:ℝ} (hε:0<ε):
  ∀ᶠ t in far,S.endSize (Z⊓X t)<ε:=by
 by_contra! h
 obtain ⟨g,hg,d⟩:=list_seq h _ fun t => apart (H.focus.right t) H.focus
 obtain ⟨n,hn,w,u⟩:=H.room
 have x i:=H.stable (g i)
 obtain ⟨M,m⟩:=hz.uniform x hn (fun I e =>
  H.vanish g d I (by rwa [e]) (by rwa [e]) (hz.cells x I)
   (fun _ hi => inf_le_right.trans (Finset.inf_le hi)))
 obtain ⟨N,hN⟩:=exists_nat_gt (M/ε)
 have k:=(sum_le_sum fun i _ => hg i).trans (m (range N))
 rw [sum_const,card_range,nsmul_eq_mul] at k
 exact ((div_lt_iff₀ hε).mp hN).not_ge k
lemma avoid {P:Glass O} (B:(b:ℝ) → Cut ((pair P (S.T b))))
  {M:ℝ} (hb : ∀ᶠ b in atTop,size (B b)≤M)
  {u:Ultrafilter ℝ} (hu : ↑u≤(atTop:Filter ℝ))
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ t in far, ∀ᶠ b in u,size (B b⊓rc P (X t b))<ε:=by
 by_contra! h
 obtain ⟨N,hN⟩:=exists_nat_gt ((M+dim P)/ε)
 rw [div_lt_iff₀ hε] at hN
 suffices ∀ n:ℕ, ∃ Z:S.Family,S.Stable Z ∧
   ∃ A:(b:ℝ) → Cut ((pair P (S.T b))),(∀ b,A b≤B b⊓rc P (Z b)) ∧
   ∀ᶠ b in u, n * ε - (1 - (1/2)^n)*dim P ≤ size (A b) by
  obtain ⟨_,_,A,a,e⟩:=this N
  obtain ⟨b,e,bnd⟩:=(e.and (hb.filter_mono hu)).exists
  have p:0≤(1/2)^N*dim P:=mul_nonneg (by positivity) (dim_nonneg _)
  linarith only [e,hN,bnd,p,size_mono ((a b).trans inf_le_left)]
 intro n
 induction n with
 | zero => exact ⟨_,Stable.bot,fun _ => ⊥,fun _ => bot_le,by simp⟩
 | succ n ih =>
   obtain ⟨Z,hz,A,a,e⟩:=ih
   have pos:0<(1/2:ℝ)^(n+1):=by positivity
   obtain ⟨t,g,d⟩:=(h.and_eventually (H.quiet hz pos)).exists
   refine ⟨_,hz.sup (H.stable t),fun b => A b⊔(B b⊓rc P (X t b)),?_,?_⟩
   · intro b
     rw [Pi.sup_apply,rc_sup]
     exact sup_le ((a b).trans (inf_le_inf le_rfl le_sup_left)) (inf_le_inf le_rfl le_sup_right)
   filter_upwards [e,g,((hz.inf (H.stable t)).tendsto.mono_left hu).eventually (ge_mem_nhds d)]
    with b e g d
   have o:size (A b⊓(B b⊓rc P (X t b)))≤dim P*(1/2)^(n+1):=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left d (dim_nonneg _))
    rw [Pi.inf_apply,← size_rc,rc_inf]
    exact size_mono (inf_le_inf ((a b).trans inf_le_right) inf_le_right)
   rw [Nat.cast_succ]
   rw [pow_succ] at o ⊢
   linarith only [size_mod (A b) (B b⊓rc P (X t b)),e,g,o]
private lemma ascent {x:ℝ} (hx : ∀ t,x=S.endSize (X t)) {w:ℝ} (hw:v<w):
  r*x≤S.edgeNum w p-S.edgeNum (w-f.mu) p:=by
 let g:=((w-v)/f.mu)•f
 have hg:g.Phase S.F:=H.focus.smul (div_nonneg (sub_nonneg.mpr hw.le) H.mass.le)
 have mg:g.mu=w-v:=by rw [Profile.mu_smul,div_mul_cancel₀ _ H.mass.ne']
 have vp:0<v-f.mu:=H.phase.nu_nonneg.trans_lt H.wide
 have ha:p.nu≤w-f.mu:=by linarith only [hw,H.wide]
 have sw:Split w v g.mu:=by
  rw [mg]
  exact Split.make (add_sub_cancel ..).symm (H.phase.nu_nonneg.trans_lt H.hv) (sub_pos.mpr hw)
 have sa:Split (w-f.mu) (v-f.mu) g.mu:=Split.make (by rw [mg]; ring) vp sw.right
 refine le_of_forall_pos_le_add fun ε hε => ?_
 let u:=Ultrafilter.of (atTop:Filter ℝ)
 have hu : ↑u≤(atTop:Filter ℝ):=Ultrafilter.of_le _
 have loss {w a} (s:Split w a g.mu) (ha:p.nu<a):
   ∀ᶠ t in far, ∀ᶠ b in u,S.corner p g w (X t b)<ε/2:=
  H.avoid _ ((stripe_limit H.phase hg s ha.le).eventually (ge_mem_nhds (lt_add_one _)))
   hu (half_pos hε)
 obtain ⟨t,d,o,u'⟩:=((apart hg H.focus).and
  ((loss sw H.hv).and (loss sa H.wide))).exists
 rw [inf_comm] at d
 have hf:=H.focus.right t
 have sf:Split w (w-f.mu) (f.right t).mu:=
  Split.make (by rw [Profile.mu_right,sub_add_cancel]) sa.pos (by rw [Profile.mu_right]; exact H.mass)
 have e {v}:=(H.stable t).edge_limit H.phase (v:=v)
 have lim:=((stripe_limit H.phase hf sf ha).add
  ((e H.hv).sub (e (H.hv.trans hw)))).add_const ε
 rw [sub_self,add_zero] at lim
 rw [hx t]
 apply le_of_tendsto_of_tendsto (((H.stable t).tendsto.const_mul r).mono_left hu) (lim.mono_left hu)
 obtain ⟨L,hL,s,rect⟩:=H.lit t
 filter_upwards [o,u',(eventually_gt_atTop 0).filter_mono hu] with b o u' hb
 have lo:r*size (X t b)≤S.corner p (f.right t) v (X t b):=by
  apply (mul_le_mul_of_nonneg_right s (size_nonneg _)).trans
  rw [← size_rect,corner,stripe,inf_assoc]
  exact size_mono (le_inf (rect b) (rect_mono hL le_rfl))
 linarith only [o,u',lo,square H.phase hf hg d sf sw hb (X t b)]
lemma bound {x:ℝ} (hx : ∀ t,x=S.endSize (X t)):r*x≤f.mu*p.mu:=by
 have h:=S.edgeNum_tendsto H.phase
 have hw:Tendsto (fun w => w-f.mu) atTop atTop:=
  tendsto_atTop_add_const_right _ (-f.mu) tendsto_id
 have hl:=h.sub (h.comp hw)
 rw [sub_self] at hl
 rw [← sub_nonpos]
 refine ge_of_tendsto hl ?_
 filter_upwards [eventually_gt_atTop v] with w hw
 simp only [Function.comp_apply]
 linear_combination H.ascent hx hw
end Flare
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
variable {O:H.Arith} {S:Stage O}
variable [S.Laws]
open MeasureTheory
private lemma lit_move {U:Glass O} {x x':Cut U} {z:TimeAxis}
  (hx:Ratl x) (h:S.Shift z x x') (d:ℝ):
  size (lit x' (-(z.R*d)))=size (lit x (-d)):=by
 have e:=lit_tail (h.rat hx) (-(z.R*d))
 rw [neg_neg,(S.shift_bot z).sigma_scale h hx.band_bot,
  map_measureReal_apply (by fun_prop) measurableSet_Ioi] at e
 have m:(fun t => z.R*t) ⁻¹' Set.Ioi (z.R*d)=Set.Ioi (- -d):=by
  ext; simp [mul_lt_mul_iff_right₀ z.R_pos]
 rw [m,lit_tail hx,h.size] at e
 exact sub_right_inj.mp e.symm
variable [S.Local]
variable {p q f:Profile} {v d:ℝ}
private lemma aim (N:S.Needle 1) (hv:0<v) (hd:v<d):
  Tendsto (fun n => size (lit (S.slot v (N.pulse n)) (-d))/N.m n) atTop (𝓝 1):=by
 have lim:=((Local.focus N hv).div_const (d-v)).const_sub 1
 rw [zero_div,sub_zero] at lim
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
 all_goals
  filter_upwards [N.small.eventually (ge_mem_nhds hv)] with n hn
  have e:=(S.size_slot_of_le (N.phase n).nonneg hn).trans (N.mass n)
 · rw [sub_le_comm,le_div_iff₀ (sub_pos.mpr hd),le_div_iff₀' (N.m.pos n),
    ← mul_assoc,mul_sub _ 1,mul_one,mul_div_cancel₀ _ (N.m.pos n).ne']
   exact e ▸ lit_markov (S.rat_slot v (N.phase n)) v d
 · exact (div_le_one (N.m.pos n)).mpr ((size_mono (lit_le ..)).trans_eq e)
variable [H.TensorSlope O]
private lemma rectangle (hp:p.Phase S.F) (hq:q.Lsc) (hf:f.Phase S.F)
  (pair:q.TestPair f p) (z:TimeAxis):
  Lit q v (S.above (p.right z) (z.R*d)) (f.right z)
   (size (lit (S.slot v f) (-d))):=by
 refine ⟨_,lit_le _ (-(z.R*d)),(lit_move (S.rat_slot v hf) (S.shift_slot z v hf) d).ge,
  fun b => ?_⟩
 have fr:=S.free_tri v b hq.nonneg
 refine fr.extend_rect (S.rat_slot b (hp.right z)) ?_ _
 exact (((S.shift_slot z v hf).rect (S.shift_slot z b hp)).le_iff
  (S.shift_free _ fr)).mpr (S.rect_le_tri v b hq hf.basic hp.basic pair)
variable [Gigs O]
private lemma bound_BXca8434d04ea5 (hp:p.Phase S.F) (hq:q.Phase S.F)
  (lsc:q.Lsc) (inside:p.StrictlyInside q)
  (wide:q.nu<v) (hd:v<d) (dp:p.nu<d):
  S.endSize (S.above p d)≤q.mu:=by
 let X z:=S.above (p.right z) (z.R*d)
 have stable z:S.Stable (X z):=
  S.stable_above (hp.right z) (by rw [Profile.nu_right]; gcongr; exact z.R_pos)
 have hx z:S.endSize (S.above p d)=S.endSize (X z):=by
  have e:(fun b => size (X z b))=(fun b => size (S.above p d b)):=
   funext fun b => ((S.shift_slot z b hp).high d).size
  unfold endSize
  rw [e]
 let N:=Grid.test.seq S
 obtain ⟨δ,hδ,η,w⟩:=inside.wiggle hp.basic hq.level
 have v0:=hq.nu_nonneg.trans_lt wide
 have lim:=aim N v0 hd
 have h:=lim.mul_const (S.endSize (S.above p d))
 have s:=N.small.const_sub v
 rw [sub_zero] at s
 have t:=lim.mul s
 rw [one_mul] at h t
 apply le_of_tendsto h
 filter_upwards [N.thin.within_pulse (z:=1) S.F hδ,s.eventually (lt_mem_nhds wide),
  t.eventually (lt_mem_nhds wide)] with i wi sd td
 have m:=N.m.pos i
 let r:=size (lit (S.slot v (N.pulse i)) (-d))
 have flare:Flare q v X (N.pulse i) r:=by
  refine ⟨hq,N.phase i,m,sd,stable,rectangle hp lsc (N.phase i) (w.test wi),?_⟩
  let n := ⌊v/N.m i⌋₊
  have b:=(div_lt_iff₀ m).mp (Nat.lt_floor_add_one (v/N.m i))
  have lower:v-N.m i≤n*N.m i:=by unfold n; linarith only [b]
  have pos:=pos_of_mul_pos_left ((hq.nu_nonneg.trans_lt sd).trans_le lower) m.le
  refine ⟨n,Nat.succ_le_of_lt (by exact_mod_cast pos),
   (le_div_iff₀ m).mp (Nat.floor_le (div_nonneg v0.le m.le)), ?_⟩
  refine td.trans_le ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ m,mul_comm (n:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left lower (size_nonneg _)
 rw [div_mul_eq_mul_div,div_le_iff₀' m]
 exact flare.bound hx
lemma endSize_above (hp:p.Phase S.F) (hd:p.nu<d):
  S.endSize (S.above p d)=p.mu:=by
 refine le_antisymm ?_ (ge_of_tendsto (S.stable_above hp hd).tendsto ?_)
 · obtain ⟨v,hv,h⟩:=exists_between hd
   obtain ⟨q,hq,m,n⟩:=hp.majorize
   refine ge_of_tendsto m ?_
   filter_upwards [n.eventually (gt_mem_nhds hv)] with i hi
   obtain ⟨e,g,l⟩:=hq i
   exact bound_BXca8434d04ea5 hp g l e hi h hd
 · filter_upwards [eventually_ge_atTop p.mu] with b hb
   exact (S.size_slot_of_le hp.nonneg hb).symm.trans_le (size_mono (le_high ..))
private lemma supporting (hp:p.Phase S.F) (hd:p.nu<d) {a:ℝ} (ha:p.nu<a):
  S.edgeNum a p≤S.edgeNum d p+(a-d)*p.mu:=by
 have t:=(S.stable_above hp hd).tendsto
 rw [endSize_above hp hd] at t
 apply le_of_tendsto_of_tendsto (S.edge_tendsto hp ha.le)
  ((S.edge_tendsto hp hd.le).add (t.const_mul (a-d)))
 filter_upwards [eventually_ge_atTop 0] with b hb
 rw [← S.num_size _ hb (hp.nu_nonneg.trans ha.le),← S.num_size _ hb (hp.nu_nonneg.trans hd.le)]
 linarith only [S.above_support hp d a hb]
private lemma linear (hp:p.Phase S.F) (hd:p.nu<d):
  S.edgeNum d p-d*p.mu=S.E p-p.mu*p.nu:=by
 apply tendsto_nhds_unique _ (S.edgeNum_tendsto hp)
 apply tendsto_const_nhds.congr'
 filter_upwards [eventually_gt_atTop p.nu] with a ha
 linarith only [supporting hp hd ha,supporting hp ha hd]
variable (S)
lemma affine:S.Affine:=by
 constructor
 intro p b hp hb
 have e:=linear hp.transpose ((Profile.nu_transpose p).trans_lt hb)
 rw [edgeNum,fee,Profile.transpose_transpose,S.E_transpose hp,
  Profile.mu_transpose,Profile.nu_transpose] at e
 linarith only [e]
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
structure Axis (C:Casting) (ω:Sample) (a:Place ℚ → ℝ):Prop extends C.Scene ω where
 nn (u):0≤a u
 clear {F:Level} (w:Place F):Glass w → C.Clear ω w (a (w.below ℚ))
 sky (F p):Splits F p → C.xi F ω (shadow F (.finite p))=0
variable {w:Place F}
lemma Glass.detect (g:Glass w):Detect w:=by
 cases w
 · exact g.detect_finite
 · exact detect_arch _
lemma Law.clears (h:C.Law) (g:Glass w):C.Clears w:=by
 cases w
 · exact g.clears_finite h
 · exact h.sun _ g
lemma Law.coherent (h:C.Law) (u:Place ℚ):
  ∃ c,UnitPaid C.P c ∧ ∀ᵐ ω ∂C.P, ∀ (F:Level) (w:Place F),
   Glass w → w.below ℚ=u → C.Clear ω w (c ω):=by
 obtain ⟨L,x,g,rfl⟩:=some_test u
 obtain ⟨c,hc,v⟩:=h.clears g
 use c,hc
 simp only [ae_all_iff,eventually_imp_distrib_left]
 intro F w gw we
 obtain ⟨b,hb,v'⟩:=h.clears gw
 filter_upwards [v,v',h.scene] with ω cl cl' S
 rwa [cl.unique g g.detect cl' gw S we (hc.nonneg _) (hb.nonneg _)]
lemma no_shadow {p} (eq:w.below ℚ = .finite p) (split:Splits F p)
  {μ:Measure F.Time} (sup : ∀ᵐ x ∂μ,x.g•w=w) (u):
  μ (shadow F u)=0:=
 by
  refine measure_mono_null ?_ (ae_iff.mp sup)
  intro x m h
  exact m.2 (split _ eq x.g h)
lemma sky (C:Casting) (F p) (h:Splits F p):
  ∀ᵐ ω ∂C.P,C.xi F ω (shadow F (.finite p))=0:=by
 have k (w:Place F):gamma F w (shadow F (.finite p))=0:=by
  by_cases eq:w.below ℚ = .finite p
  · exact no_shadow eq h (ae_gamma_smul ..) _
  exact measure_mono_null inter_subset_left (gamma_wrong _ eq)
 have paid:=C.paid_xi (shadow_meas F (.finite p))
 apply (lintegral_eq_zero_iff' paid.meas).mp
 simp [paid.mean,gammaTotal_apply,k]
lemma Law.axis (h:C.Law):
  ∃ a:Place ℚ → Sample → ℝ,(∀ u,UnitPaid C.P (a u)) ∧
   ∀ᵐ ω ∂C.P,C.Axis ω (fun u => a u ω):=by
 choose a ha s using h.coherent
 use a,ha
 filter_upwards [h.scene,ae_all_iff.mpr s,
  ae_all_iff.mpr fun F => ae_all_iff.mpr fun p => ae_all_iff.mpr (C.sky F p)]
  with ω S k d
 exact ⟨S,fun u => (ha u).nonneg ω,fun w g => k _ _ w g rfl,d⟩
namespace Axis
variable {a:Place ℚ → ℝ} (A:C.Axis ω a) {u:Place ℚ}
include A
lemma value (F:Level) {s} (hs:MeasurableSet s) (sub:s⊆window u):
  C.xi F ω (box F s)=ENNReal.ofReal (a u)*gammaTotal F (box F s):=by
 obtain ⟨L,x,g,rfl⟩:=some_test u
 exact (A.clear x g).axis g A.toScene F hs sub
lemma off (F:Level) (h:a u=0):C.xi F ω (box F (window u))=0:=by
 rw [A.value F (window_meas u) Subset.rfl,h,ENNReal.ofReal_zero,zero_mul]
lemma eclipse (g:Glass w) (e:w.below ℚ=u) (z:C.xi F ω (shadow F u)=0):
  a u=0:=by
 subst u
 obtain ⟨s,-,sub,pos⟩:=g.detect
 rw [Agree.apply (A.clear w g) (t:=shadow F _) inter_subset_left,Measure.smul_apply,
  smul_eq_mul,mul_eq_zero] at z
 rcases z with z|z
 · exact (ENNReal.ofReal_eq_zero.mp z).antisymm (A.nn _)
 · exact (pos (measure_mono_null (inter_subset_inter_left _ (box_mono sub)) z)).elim
lemma separate (lit:C.Lit ω w) (ne:w.below ℚ≠u):a u=0:=by
 cases w with
 | finite v =>
   obtain ⟨L,x,g,e,sp⟩:=split_test (v.below ℚ) u ne
   obtain ⟨y,k,b,-⟩:=lit.atLevel L
   exact A.eclipse g e (no_shadow b sp (A.support _ _ k) _)
 | infinite v =>
   cases u with
   | infinite _ => exact (ne (congrArg Place.infinite (Subsingleton.elim ..))).elim
   | finite p =>
     obtain ⟨L,x,g,e⟩:=some_test (.finite p)
     obtain ⟨M,-,-,-,sp⟩:=split_test p _ ne.symm
     apply A.eclipse g e
     rw [A.shadow_eq lit L, ← A.shadow_eq lit M]
     exact A.sky M p sp
lemma complete (lit:C.Lit ω w) (cl:C.Clear ω w (a (w.below ℚ))):
  Agree (C.xi F ω) (ENNReal.ofReal (a (w.below ℚ))•gamma F w) (box F {0}ᶜ):=by
 apply (A.inverts F).assemble (.gamma_smul _ _)
 intro u
 by_cases e:w.below ℚ=u
 · subst u; exact cl
 · exact Agree.of_null (A.off _ (A.separate lit e)) (by simp [gamma_wrong _ e])
end Axis
structure TrueAxis (C:Casting) (ω:Sample) (a:Place ℚ → ℝ):Prop extends C.Axis ω a where
 aligned {F:Level} (w:Place F):Glass w → C.e F w ω=a (w.below ℚ)
lemma Law.trueAxis (h:C.Law):
  ∀ᵐ ω ∂C.P, ∃ a,C.TrueAxis ω a:=by
 obtain ⟨a,ha,s⟩:=h.axis
 have eq (F:Level) (w:Place F) (g:Glass w):
   ∀ᵐ ω ∂C.P,C.e F w ω=a (w.below ℚ) ω:=
  h.press_one g.mass (ha _) (s.mono fun _ A lit =>
   onLine_of_nonzero _ _ _ (A.complete lit (A.clear w g)))
 filter_upwards [s,ae_all_iff.mpr fun F => ae_all_iff.mpr fun w => ae_all_iff.mpr (eq F w)]
  with ω A p
 exact ⟨_,A,p _⟩
namespace TrueAxis
variable {a:Place ℚ → ℝ} (A:C.TrueAxis ω a)
include A
lemma zero_residual (res:ω∈C.residual) (u):a u=0:=by
 obtain ⟨L,x,g,rfl⟩:=some_test u
 rw [← A.aligned x g,dark res]
lemma dark_nz (res:ω∈C.residual) (F:Level):C.xi F ω (box F {0}ᶜ)=0:=by
 have z:Inverts (0:Measure F.Time):=by simp [Inverts]
 have k:=(A.inverts F).assemble z (fun u =>
  Agree.of_null (A.off _ (A.zero_residual res u)) (by simp))
 exact (k.apply Subset.rfl).trans (by simp)
lemma uncolored (lit:C.Lit ω w) {s:Set ℝ} (hs:MeasurableSet s) (ne:0∉s):
  C.xi F ω (box F s)=ENNReal.ofReal (C.e F w ω)*gamma F w (box F s):=by
 obtain ⟨L,v,g,e⟩:=some_test (w.below ℚ)
 have f:F≤F⊔L:=le_sup_left
 have l:L≤F⊔L:=le_sup_right
 obtain ⟨x,k,rfl⟩:=lit.lift f
 have b:Level.below l x=v:=
  g.unique (by rw [e,Level.below_base,Level.below_base])
 subst v
 have aL:=A.complete (k.below l) (A.clear _ g)
 rw [← A.aligned _ g,k.e_below] at aL
 have hL:=aL.apply (box_mono (subset_compl_singleton_iff.mpr ne))
 rw [Measure.smul_apply,smul_eq_mul, ← A.project l _ (box_meas hs) ne,
  ← gamma_preimage_restr _ x l (box_meas hs) ne,pull_box] at hL
 rw [k.e_below, ← A.project f _ (box_meas hs) ne,
  ← gamma_preimage_restr _ x f (box_meas hs) ne,pull_box]
 exact hL
lemma dawn {v:IPlace F} (lit:C.Lit ω (.infinite v)):
  Agree (C.xi F ω) (ENNReal.ofReal (C.e F (.infinite v) ω)•gamma F (.infinite v))
   (box F {0}ᶜ):=by
 obtain ⟨L,_|y,g,e⟩:=some_test ((Place.infinite v).below ℚ)
 · cases e
 obtain ⟨z,-,b,d⟩:=lit.atLevel L
 rw [← d,g.unique (b.trans e.symm),A.aligned _ g,e]
 apply A.complete lit
 rw [← e]
 exact A.recolor_clear lit (A.clear _ g)
end TrueAxis
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
variable (v:FPlace F) {j:ℕ}
def atTick (j:ℕ) (g:F.G):F.Time:=⟨beat v j,g⟩
lemma atTick_mass (g:F.G):
  gamma F (.finite v) {atTick v j g}=ENNReal.ofReal (weight v j g):=by
 rw [show atTick v j g=atom v j g from TimeType.ext (by simp [atTick,beat_eq]) rfl]
 exact gamma_finite_atom ..
def price:ℝ≥0∞ := ENNReal.ofReal (Real.log v.p/v.ramificationIdx ℚ)
lemma atTick_eq (hj:0<j) (g:F.G):
  gamma F (.finite v) {atTick v j g}=(v.frobCoset ℚ j).indicator (fun _ => price v) g:=by
 rw [atTick_mass]
 by_cases hg:g∈v.frobCoset ℚ j
 · rw [indicator_of_mem hg,weight_ne_zero_eq _ (by positivity) hg,min_eq_left,mul_one]
   · rfl
   · exact Real.one_le_exp (mul_nonneg (by positivity) (log_pos v).le)
 rw [indicator_of_notMem hg,weight_eq_zero _ hg,ENNReal.ofReal_zero]
lemma free_tick (hj:0<j) (g:F.G):Free (atTick v j g):=by
 obtain ⟨L,h,hL⟩:=((eventually_ge_atTop F).and (Level.eventually_inertiaDeg_gt v.p j)).exists
 refine ⟨fun e => (beat_pos v hj).ne' (congrArg TimeType.t e),L,h,?_⟩
 rw [gammaTotal_apply]
 apply ENNReal.tsum_eq_zero.mpr
 intro w
 refine mul_eq_zero_of_right _ ?_
 by_cases hw:w.below ℚ=(Place.finite v).below ℚ
 · obtain x|x:=w; swap; · cases hw
   have e:x.below ℚ=v.below ℚ:=Place.finite.inj hw
   have nx:1∉x.frobCoset ℚ j:=by
    rw [x.one_mem_frobCoset ℚ]
    have xe:x.p=v.p:=by simpa using congrArg FPlace.p e
    exact_mod_cast (Nat.not_dvd_of_pos_of_lt hj (hL x xe))
   apply measure_mono_null (t:={atTick x j 1})
   · exact fun y hy => TimeType.ext ((trail_t _ hy).trans (by simp [atTick,beat,e])) hy.1
   rw [atTick_eq x hj,indicator_of_notMem nx]
 · refine measure_mono_null ?_ (gamma_wrong _ hw)
   intro y hy
   change y.t∈window ((Place.finite v).below ℚ)
   rw [trail_t _ hy]
   exact beat_mem v hj
lemma Law.tick_mean (hc:C.Law) (hj:0<j) (g:F.G):
  Paid C.P ((C.event F (.finite v)).indicator fun ω => C.xi F ω {atTick v j g})
   (ENNReal.ofReal (F.mass (.finite v))*(v.frobCoset ℚ j).indicator (fun _ => price v) g):=by
 rw [← atTick_eq v hj]
 refine hc.disintegrate (free_tick v hj g) ?_ _
 filter_upwards [hc.trueAxis] with ω h res
 obtain ⟨_,a⟩:=h
 refine measure_mono_null ?_ (a.dark_nz res F)
 exact singleton_subset_iff.mpr (beat_pos v hj).ne'
lemma Scene.power (S:C.Scene ω) {x:F.Time} (pos:0<x.t) {n:ℕ} (hn:0<n):
  C.xi F ω {x}≤C.xi F ω {x^n}:=by
 have good {m : ℕ} (hm : 0 < m) : Good ({x^m} : Set F.Time) := by
  have:0<(x^m).t:=by simp; positivity
  exact ⟨isCompact_singleton,fun e => this.ne (congrArg TimeType.t e)⟩
 induction n,hn using Nat.le_induction with
 | base => simp
 | succ n hn ih =>
   have step:=S.composes F {x^n} {x} 1 (good hn)
    (by simpa using good (m:=1) one_pos)
   rw [singleton_mul_singleton, ← pow_succ] at step
   have e:=step (good (by omega)) (by
    rw [disjoint_singleton,pow_succ]
    simpa [eq_comm] using (good (m:=1) one_pos).2) one_pos (by
     simp
     exact Real.one_le_exp (by simp; positivity))
   rw [ENNReal.ofReal_one,one_mul] at e
   exact (le_min ih le_rfl).trans e
def root (v:FPlace F) (j:ℕ):=atTick v (j*Nat.card F.G) 1
lemma Law.same (hc:C.Law) (hj:0<j) (g:F.G):
  ∀ᵐ ω ∂C.P,C.Lit ω (.finite v) →
   C.xi F ω {atTick v j g} =
    (v.frobCoset ℚ j).indicator (fun _ => C.xi F ω {root v j}) g:=by
 have a:=hc.tick_mean v hj g
 by_cases h:g∈v.frobCoset ℚ j
 · let n:=Nat.card F.G
   have hn:0<n:=Nat.card_pos
   have h':1∈v.frobCoset ℚ ((j*n:ℕ):ℤ):=by
    simpa [n,pow_card_eq_one'] using v.zpow_mem_frobCoset ℚ h n
   have b:=hc.tick_mean v (mul_pos hj hn) 1
   rw [indicator_of_mem h] at a
   rw [indicator_of_mem h'] at b
   have e:atTick v (j*n) 1=atTick v j g^n:=by
    apply TimeType.ext
    · simp [atTick,beat_eq]; ring
    · simp [atTick,n]
   have sat:=a.saturate b (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (by
    filter_upwards [hc.scene] with ω s
    rw [e]
    by_cases k:ω∈C.event F (.finite v)
    · rw [indicator_of_mem k,indicator_of_mem k]
      exact s.power (beat_pos v hj) hn
    · simp [k])
   filter_upwards [sat] with ω z k
   rw [indicator_of_mem h]
   rwa [indicator_of_mem k,indicator_of_mem k] at z
 · rw [indicator_of_notMem h,mul_zero] at a
   filter_upwards [(lintegral_eq_zero_iff' a.meas).mp a.mean] with ω z k
   rw [indicator_of_notMem h]
   exact (indicator_of_mem k _).symm.trans z
lemma box_mass (μ:Measure F.Time) (c)
  (eq : ∀ g,μ {atTick v j g}=(v.frobCoset ℚ j).indicator (fun _ => c) g):
  μ (box F {beat v j})=Nat.card (v.frobCoset ℚ j)*c:=by
 have cover:box F {beat v j} = ⋃ g,({atTick v j g}:Set F.Time):=by
  ext ⟨t,g⟩
  simp [box,atTick,eq_comm]
 rw [cover,measure_iUnion _ (fun _ => measurableSet_singleton _)]
 · simp_rw [eq]
   let:=Fintype.ofFinite (v.frobCoset ℚ j)
   rw [← tsum_subtype,tsum_fintype]; simp [Nat.card_eq_fintype_card]
 · intro g g' ne
   exact disjoint_singleton.mpr fun e => ne (congrArg TimeType.g e)
lemma Law.agree_tick (hc:C.Law) (hj:0<j):
  ∀ᵐ ω ∂C.P,C.Lit ω (.finite v) →
   Agree (C.xi F ω) (ENNReal.ofReal (C.e F (.finite v) ω)•gamma F (.finite v))
    (box F {beat v j}):=by
 filter_upwards [ae_all_iff.mpr (hc.same v hj),hc.trueAxis] with ω eq h k
 obtain ⟨_,A⟩:=h
 have e:=A.uncolored k (measurableSet_singleton _) (beat_pos v hj).ne
 rw [box_mass v _ _ (fun g => eq g k),box_mass v _ _ (atTick_eq v hj),mul_left_comm] at e
 have hp:0<Nat.card (v.frobCoset ℚ j):=by rw [v.card_frobCoset ℚ]; exact Nat.card_pos
 replace e:=(ENNReal.mul_right_inj (by positivity) (by simp)).mp e
 refine (Agree.iUnion (u:=fun g => {atTick v j g}) (fun g => Agree.singleton ?_)).mono ?_
 · rw [eq _ k,e,Measure.smul_apply,atTick_eq v hj]
   by_cases h:g∈v.frobCoset ℚ j <;> simp [h]
 · exact fun x hx => mem_iUnion.mpr ⟨x.g,TimeType.ext hx rfl⟩
lemma Law.nonzero (hc:C.Law) (w:Place F):
  ∀ᵐ ω ∂C.P,C.Lit ω w →
   Agree (C.xi F ω) (ENNReal.ofReal (C.e F w ω)•gamma F w) (box F {0}ᶜ):=by
 cases w with
 | infinite v => exact hc.trueAxis.mono fun _ ⟨_,a⟩ => a.dawn
 | finite v =>
   filter_upwards [ae_all_iff.mpr fun j:{j:ℕ // 0<j} => hc.agree_tick v j.prop,
    hc.trueAxis] with ω eq h k
   obtain ⟨_,a⟩:=h
   apply (a.inverts F).assemble (.gamma_smul _ _)
   intro u
   by_cases e:(Place.finite v).below ℚ=u
   · subst u
     refine (Agree.iUnion (fun j => eq j k)).mono ?_
     rintro x ⟨j,hj,e⟩
     exact mem_iUnion.mpr ⟨⟨j,hj⟩,e.symm⟩
   exact Agree.of_null (a.off _ (a.separate k e)) (by simp [gamma_wrong _ e])
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
namespace Law
variable (c:C.Law)
include c
private lemma bound (h:F≤L) (v:FPlace F) (J:Set L.Time)
  (good:Good J) (zero : ∀ x∈J,x.t=0) (gp:Grouped h J):
  let w:=Place.finite v
  ∀ᵐ ω ∂C.P,(C.Lit ω w∨ω∈C.residual) →
   C.xi L ω J≤gammaTotal L J *
    (ENNReal.ofReal (C.e F w ω)/ENNReal.ofReal (F.mass w)):=by
 intro w
 have hp:=c.pressure_zero h v J (C.event F w∪C.residual) good zero gp
  ((C.measurable_event ..).union (C.measurable_residual)) (by
   filter_upwards [c.nonzero w,c.trueAxis] with ω eq hz k
   apply onLine_of_nonzero
   rcases k with k|k
   · exact eq k
   obtain ⟨_,a⟩:=hz
   exact Agree.of_null (a.dark_nz k F) (by simp [dark k]))
 filter_upwards [hp] with ω p k
 replace p:=ENNReal.ofReal_le_ofReal (p k)
 rw [div_mul_eq_mul_div,mul_div_assoc,ENNReal.ofReal_mul measureReal_nonneg,
  ENNReal.ofReal_div_of_pos (F.mass_pos _),
  ofReal_measureReal (C.xi_finite _ good).ne,
  ofReal_measureReal (gammaTotal_lt_top L good.1 good.2).ne] at p
 exact p
variable {z:F.Time}
private lemma residual_zero (zt:z.t=0) : ∀ᵐ ω ∂C.P,ω∈C.residual → C.xi F ω {z}=0:=by
 by_cases e:z=1
 · exact .of_forall fun _ _ => e ▸ C.xi_one ..
 obtain ⟨v⟩:Nonempty (FPlace F):=inferInstance
 have g:Grouped (F:=F) le_rfl {z}:=by
  rintro k eq x (rfl:x=z)
  simp at eq
  simp [eq]
 filter_upwards [c.bound le_rfl v {z} ⟨isCompact_singleton,Ne.symm e⟩ (by simpa) g] with ω b h
 simpa [dark h] using b (.inr h)
omit c in
private lemma free_zero (zt:z.t=0) (ne:z≠1):Free z:=by
 refine ⟨ne,F,le_rfl,?_⟩
 have:trail z le_rfl {1} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,e⟩
  have:x=z:=by simpa using e
  subst x
  exact ne (TimeType.ext zt hx)
 simp [this]
omit c in
private lemma grouped (z:F.Time) (h:F≤L) (w:Place F):
  Grouped h (trail z h (key h w)):=by
 rintro k hk x ⟨⟨u,b,fix⟩,e⟩
 obtain rfl:Level.restrTime h x=z:=e
 refine ⟨⟨k•u,by rw [Level.below_smul,hk,b,one_smul],?_⟩,TimeType.ext rfl ?_⟩
 · simp [mul_smul,fix]
 · simp [hk]
omit c in
private lemma transfer (ne:z≠1) (h:F≤L) (w:Place F) (k:C.Lit ω w) (s:C.Scene ω):
  C.xi L ω (trail z h (key h w))=C.xi F ω {z}:=by
 obtain ⟨u,l,b⟩:=k.lift h
 rw [← s.project h _ (measurableSet_singleton _) ne.symm]
 apply measure_congr
 filter_upwards [s.support L u l] with x hx
 exact and_iff_right (show x.g∈key h w from ⟨u,b,hx⟩)
private lemma upper (zt:z.t=0) (ne:z≠1) (v:FPlace F):
  let w:=Place.finite v
  ∀ᵐ ω ∂C.P,C.Lit ω w →
   C.xi F ω {z}≤ENNReal.ofReal (C.e F w ω)*gamma F w {z}:=by
 intro w
 have f:=(free_zero zt ne).follow w
 filter_upwards [ae_all_iff.mpr fun i:Ici F =>
  c.bound i.property v _ (trail_good ne i.property (key i.property w))
   (fun _ hy => (trail_t _ hy).trans zt) (grouped _ _ _),c.scene] with ω b s k
 set a:=ENNReal.ofReal (F.mass w)
 have ap:a≠0:=(ENNReal.ofReal_pos.mpr (F.mass_pos _)).ne'
 rw [show ENNReal.ofReal (C.e F w ω)*gamma F w {z} =
  a*gamma F w {z}*(ENNReal.ofReal (C.e F w ω)/a) by
   rw [mul_comm a,mul_assoc,ENNReal.mul_div_cancel ap ENNReal.ofReal_ne_top,mul_comm]]
 refine ge_of_tendsto (ENNReal.Tendsto.mul_const f (.inr
  (ENNReal.div_ne_top ENNReal.ofReal_ne_top ap))) (.of_forall fun i => ?_)
 rw [← transfer ne i.property w k s]
 exact b i (.inl k)
private lemma zero (zt:z.t=0) (w:Place F):
  ∀ᵐ ω ∂C.P,C.Lit ω w →
   C.xi F ω {z}=ENNReal.ofReal (C.e F w ω)*gamma F w {z}:=by
 by_cases e:z=1
 · simp [e,C.xi_one]
 have p:=c.disintegrate (free_zero zt e) (c.residual_zero zt) w
 cases w with
 | infinite v =>
   simp at p ⊢
   filter_upwards [(lintegral_eq_zero_iff' p.meas).mp p.mean] with ω z k
   exact (indicator_of_mem k _).symm.trans z
 | finite v =>
   have h:=p.saturate ((C.paid_e F _).mul _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (gamma_lt_top _ _ isCompact_singleton (Ne.symm e)).ne) (by
     filter_upwards [c.upper zt e v] with ω b
     by_cases k:ω∈C.event F (.finite v)
     · rw [indicator_of_mem k]; exact b k
     · simp [k])
   filter_upwards [h] with ω q k
   exact (indicator_of_mem k _).symm.trans q
omit c in
private lemma assemble {μ ν:Measure F.Time} (h:Agree μ ν (box F {0}ᶜ))
  (eq : ∀ g:F.G,μ {⟨0,g⟩}=ν {⟨0,g⟩}):μ=ν:=by
 ext I
 refine (h.union (Agree.iUnion (fun g => Agree.singleton (eq g)))).apply ?_
 intro x _
 by_cases e:x.t=0
 · exact .inr (mem_iUnion.mpr ⟨x.g,TimeType.ext e rfl⟩)
 · exact .inl e
lemma literal_impl:C.Literal:=by
 intro F
 filter_upwards [ae_all_iff.mpr (fun w:Place F => c.nonzero w),
  ae_all_iff.mpr (fun g:F.G => ae_all_iff.mpr
   (c.zero (z:=⟨0,g⟩) rfl)),c.trueAxis,
  ae_all_iff.mpr (fun g:F.G => c.residual_zero (z:=⟨0,g⟩) rfl)] with ω nz z h r
 rcases C.case ω F with b|⟨w,k⟩
 · obtain ⟨_,a⟩:=h
   simp only [dark b,ENNReal.ofReal_zero,zero_smul,Measure.sum_zero]
   exact assemble (Agree.of_null (a.dark_nz b F) (by simp)) (fun g => r g b)
 · rw [assemble (nz _ k) (fun g => z g w k)]
   ext
   rw [Measure.sum_apply_of_countable,tsum_eq_single w]
   exact fun v ne => by simp [k.other ne]
end Law
end CurveBSD.BSD.P2.Wild.Casting
end
section
open Filter
namespace CurveBSD.BSD.P2.PencilBG
open Common LineBundle Module Filter
open scoped PowerSeries
variable {X:Curve (AlgebraicClosure ℚ)} {L:LineBundle X.toSch} {x y:L.Section}
variable {G:Type}
structure Pair (x y:L.Section):Prop where
 pos:0<L.degree
 gen (p:X.pts (AlgebraicClosure ℚ)):x.app p≠0∨y.app p≠0
lemma Pair.swap (h:Pair x y):Pair y x:=⟨h.pos,fun p => (h.gen p).symm⟩
lemma Pair.x_sub (h:Pair x y) (a:(AlgebraicClosure ℚ)):x-a•y≠0:=by
 obtain ⟨p,hp⟩:=y.exists_zero h.pos
 intro h0
 apply (h.gen p).resolve_right (not_not_intro hp)
 rw [sub_eq_zero.mp h0]
 simp [hp]
lemma Pair.x_ne (h:Pair x y):x≠0:=by simpa using h.x_sub 0
lemma Pair.y_ne (h:Pair x y):y≠0:=h.swap.x_ne
def step (x:L.Section) (n:ℕ):(L^n).Section →ₗ[(AlgebraicClosure ℚ)] (L^(n+1)).Section:=
 Section.mulLinear.flip x
lemma step_inj (hx:x≠0) (n:ℕ):Function.Injective (step x n):=
 (injective_iff_map_eq_zero _).mpr fun s hs => ((s.mul_eq_zero x).mp hs).resolve_right hx
def V (x:L.Section) : ∀ n:ℕ,Submodule (AlgebraicClosure ℚ) (L^n).Section
 | 0 => ⊥
 | n+1 => (step x n).range
lemma mem_V (h:0<L.degree) {n:ℕ} {s:(L^n).Section}:
  s ∈ V x n ↔ ∀ p, x.order p ≤ s.order p := by
 cases n with
 | zero =>
   rw [V,Submodule.mem_bot]
   refine ⟨by rintro rfl; simp,fun hs => ?_⟩
   by_contra hne
   obtain ⟨p,hp⟩:=x.exists_zero h
   have hh:=(Section.one_le_order_iff.mpr hp).trans (hs p)
   rw [s.order_eq_zeros hne] at hh
   have hd:=s.degree_eq_zeroCount hne
   rw [degree_pow,Nat.cast_zero,zero_mul,eq_comm,Int.ofNat_eq_zero] at hd
   have hpos:s.zeros p≠0:=fun he => by simp [he] at hh
   exact hpos ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hd _ <|
    Finsupp.mem_support_iff.mpr hpos)
 | succ n =>
   constructor
   · rintro ⟨t,rfl⟩ p
     change _≤(t.mul x).order _
     rw [Section.order_mul]
     exact le_add_self
   · intro hs
     let e:=Iso.comm (L^n) L
     obtain ⟨t,ht⟩ := Section.divides (s := x) (M := L^n) (e.sections s)
        (fun p => (hs p).trans_eq (Iso.order_sections e s p).symm)
     exact ⟨t,e.sections.injective ht.symm⟩
abbrev W (x:L.Section) (n:ℕ):=(L^n).Section ⧸ V x n
def diff (x:L.Section) (n:ℕ):=finrank (AlgebraicClosure ℚ) (W x n)
lemma diff_zero (x:L.Section):diff x 0=1:=by
 have e:finrank (AlgebraicClosure ℚ) (L^(0:ℕ)).Section=1:=LineBundle.finrank_one
 have h:=(V x 0).finrank_quotient_add_finrank
 have z:finrank (AlgebraicClosure ℚ) (V x 0)=0:=finrank_bot _ _
 rw [z,add_zero,e] at h
 exact h
lemma diff_succ (hx:x≠0) (n:ℕ):
  diff x (n+1)+finrank (AlgebraicClosure ℚ) (L^n).Section=finrank (AlgebraicClosure ℚ) (L^(n+1)).Section:=by
 rw [← LinearMap.finrank_range_of_inj (step_inj hx n)]
 exact (V x (n+1)).finrank_quotient_add_finrank
def stepQ (x y:L.Section) (n:ℕ):(L^n).Section →ₗ[(AlgebraicClosure ℚ)] W x (n+1):=
 (V x _).mkQ ∘ₗ step y n
lemma stepQ_rank (h:Pair x y) (n:ℕ):
  finrank (AlgebraicClosure ℚ) (stepQ x y n).range=diff x n:=by
 have ker:(stepQ x y n).ker=V x n:=by
  ext s
  rw [LinearMap.mem_ker]
  change Submodule.Quotient.mk (step y n s)=_ ↔ _
  rw [Submodule.Quotient.mk_eq_zero,mem_V h.pos,mem_V h.pos]
  apply forall_congr'
  intro p
  change _≤(s.mul y).order _ ↔ _
  rw [Section.order_mul]
  rcases h.gen p with hx|hy
  · rw [Section.order_eq_zero.mpr hx]
    simp
  · rw [Section.order_eq_zero.mpr hy,add_zero]
 have hh:=(stepQ x y n).finrank_range_add_finrank_ker
 rw [ker] at hh
 exact Nat.add_right_cancel (hh.trans (V x n).finrank_quotient_add_finrank.symm)
lemma diff_mono (h:Pair x y):Monotone (diff x):=
 monotone_nat_of_le_succ fun n => by
  rw [← stepQ_rank h n]
  exact Submodule.finrank_le _
lemma diff_large (h:Pair x y):
  ∀ᶠ n in atTop,diff x n=L.degree.toNat:=by
 have hd:1≤L.degree:=h.pos
 have aux (n:ℕ) (hn:n≥2*X.genus):
   (finrank (AlgebraicClosure ℚ) (L^n).Section:ℤ)=n*L.degree+1-X.genus:=by
  rw [finrank_large,degree_pow]
  rw [degree_pow]
  nlinarith
 filter_upwards [eventually_ge_atTop (2*X.genus+1)] with n hn
 obtain _|n:=n
 · omega
 have e:=congrArg (Nat.cast (R:=ℤ)) (diff_succ h.x_ne n)
 rw [Nat.cast_add,aux n (by omega),aux _ (by omega),
  Nat.cast_add,Nat.cast_one,add_mul,one_mul] at e
 omega
structure Profile (G:Type) [Fintype G] (x:L.Section) where
 start:G → ℕ
 card (n:ℕ):Nat.card {g // start g≤n}=diff x n
variable [Fintype G]
lemma profile_exists (h:Pair x y) (hc:(Fintype.card G:ℤ)=L.degree):
  Nonempty (Profile G x):=by
 let e:=Fintype.equivFinOfCardEq (show Fintype.card G=L.degree.toNat by omega)
 have hex (g:G) : ∃ n,(e g).val<diff x n:=by
  obtain ⟨n,hn⟩:=(diff_large h).exists
  exact ⟨n,hn.symm ▸ (e g).isLt⟩
 let s g:=Nat.find (hex g)
 refine ⟨⟨s,fun n => ?_⟩⟩
 have hn:diff x n≤L.degree.toNat:=by
  obtain ⟨m,he,hm⟩:=((diff_large h).and (eventually_ge_atTop n)).exists
  exact (diff_mono h hm).trans he.le
 have hs g:s g≤n ↔ (e g).val<diff x n:=
  ⟨fun hle => (Nat.find_spec (hex g)).trans_le (diff_mono h hle),Nat.find_min' (hex g)⟩
 let f:{g // s g≤n} ≃ Fin (diff x n):=
  { toFun g:=⟨e g.1,(hs _).mp g.2⟩
    invFun i:=⟨e.symm (i.castLE hn),(hs _).mpr (by rw [Equiv.apply_symm_apply]; exact i.2)⟩
    left_inv g:=Subtype.ext (e.symm_apply_apply _)
    right_inv i:=Fin.ext (by
     have he:=congrArg Fin.val (e.apply_symm_apply (i.castLE hn))
     exact he) }
 rw [Nat.card_congr f,Nat.card_fin]
variable (P:Profile G x)
namespace Profile
lemma exists_unit : ∃ u, ∀ g,P.start g=0 ↔ g=u:=by
 have h:=P.card 0
 rw [diff_zero,Nat.card_eq_fintype_card,Fintype.card_eq_one_iff] at h
 obtain ⟨u,hu⟩:=h
 exact ⟨u,fun g => ⟨fun hg => congrArg Subtype.val (hu ⟨g,hg.le⟩),
  by rintro rfl; exact Nat.eq_zero_of_le_zero u.2⟩⟩
def unit:=P.exists_unit.choose
lemma zero (g):P.start g=0 ↔ g=P.unit:=P.exists_unit.choose_spec g
lemma count (n:ℕ):(∑ g,if P.start g≤n then 1 else 0)=diff x n:=by
 rw [← P.card n,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
lemma count_succ (n:ℕ):
  Fintype.card {g // P.start g=n+1}+diff x n=diff x (n+1):=by
 rw [Fintype.card_subtype,Finset.card_filter, ← P.count, ← P.count,
  ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun g _ => ?_
 split_ifs <;> omega
abbrev H (n:ℕ):={m:PencilMon G // P.start m.gen+m.x+m.y=n}
def equiv (n:ℕ):P.H n ≃ Σ g:G,Fin (n+1-P.start g) where
 toFun
  | ⟨⟨g,i,j⟩,h⟩ => ⟨g,i,by change P.start g+i+j=n at h; omega⟩
 invFun
  | ⟨g,i,h⟩ => ⟨⟨g,i,n-(P.start g+i)⟩,by dsimp; omega⟩
 left_inv:=by
  rintro ⟨⟨g,i,j⟩,h⟩
  subst n
  apply Subtype.ext
  simp
 right_inv:=by rintro ⟨g,i,h⟩; rfl
instance (n:ℕ):Fintype (P.H n):=Fintype.ofEquiv _ (P.equiv n).symm
lemma card_H (hx:x≠0) (n:ℕ):
  Fintype.card (P.H n)=finrank (AlgebraicClosure ℚ) (L^n).Section:=by
 rw [Fintype.card_congr (P.equiv n),Fintype.card_sigma]
 simp only [Fintype.card_fin]
 induction n with
 | zero =>
   have e:finrank (AlgebraicClosure ℚ) (L^(0:ℕ)).Section=diff x 0:=by
    rw [diff_zero]; exact LineBundle.finrank_one
   rw [e, ← P.count]
   refine Finset.sum_congr rfl fun g _ => ?_
   split <;> omega
 | succ n ih =>
   rw [← diff_succ hx, ← ih, ← P.count, ← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun g _ => ?_
   split <;> omega
def bump (b:Bool) {n:ℕ} (m:P.H n):P.H (n+1):=
 if b then ⟨⟨m.val.gen,m.val.x,m.val.y+1⟩,by dsimp; rw [← add_assoc,m.2]⟩
 else ⟨⟨m.val.gen,m.val.x+1,m.val.y⟩,by dsimp; have:=m.2; omega⟩
def init {n:ℕ} (g) (h:P.start g=n):P.H n:=⟨⟨g,0,0⟩,h⟩
abbrev Family := ∀ g,(L^P.start g).Section
variable (s:P.Family)
def mono (y:L.Section) (n:ℕ) (m:P.H n):(L^n).Section:=
 ((s m.val.gen).gmul (x.pow m.val.x)).gmul' (y.pow m.val.y) m.2
@[simp] theorem read_mono {S:Type} [CommRing S] {f:(AlgebraicClosure ℚ) →+* S}
  (u:L.Total f) (n:ℕ) (m:P.H n):
  u.read (P.mono s y n m) =
   u.read (s m.val.gen)*u.coord x^m.val.x*u.coord y^m.val.y:=by
 simp [mono]
lemma mono_init {n:ℕ} (g) (h:P.start g=n):
  P.mono s y n (P.init g h)=(s g).regrade h:=by
 exact Section.ext_read (by intros; simp [init])
lemma step_mono (b:Bool) (n:ℕ) (m:P.H n):
  step (if b then y else x) n (P.mono s y n m)=P.mono s y _ (P.bump b m):=by
 apply Section.ext_read
 intro S _ _ f u
 rw [show u.read (n:=n+1) (step _ n _)=_ from
  Total.read_mul u (P.mono s y n m) (if b then y else x)]
 cases b <;> simp [bump] <;> ring
structure Split (s:P.Family) (y:L.Section):Prop where
 unit:(s P.unit).regrade ((P.zero _).mpr rfl) = .one
 span (n:ℕ):⊤≤Submodule.span (AlgebraicClosure ℚ) (Set.range (P.mono s y n))
private lemma span0
  (hu:(s P.unit).regrade ((P.zero _).mpr rfl) = .one) (y:L.Section):
  ⊤≤Submodule.span (AlgebraicClosure ℚ) (Set.range (P.mono s y 0)):=by
 let t:(L^(0:ℕ)).Section := .one
 have ht:t≠0:=by
  let p:X.pts (AlgebraicClosure ℚ):=Classical.ofNonempty
  have e:t.order p=0:=Section.order_one _
  exact fun h => by simp [h] at e
 apply le_trans (b:=Submodule.span (AlgebraicClosure ℚ) {t})
 · apply (Submodule.eq_top_of_finrank_eq ?_).ge
   rw [finrank_span_singleton ht]; exact LineBundle.finrank_one.symm
 · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨_,(P.mono_init ..).trans hu⟩)
private lemma pick {A B:Type*} [AddCommGroup A] [AddCommGroup B]
  [Module (AlgebraicClosure ℚ) A] [Module (AlgebraicClosure ℚ) B] [FiniteDimensional (AlgebraicClosure ℚ) B]
  (f:A →ₗ[(AlgebraicClosure ℚ)] B) (hf:Function.Surjective f)
  {S:Set A} (hs:Submodule.span (AlgebraicClosure ℚ) S=⊤) {I:Type} [Fintype I]
  (hc:Fintype.card I=finrank (AlgebraicClosure ℚ) B):
  ∃ a:I → A,(∀ i,a i∈S) ∧
   ∀ M:Submodule (AlgebraicClosure ℚ) A,f.ker≤M → (∀ i,a i∈M) → ⊤≤M:=by
 have hs':⊤≤Submodule.span (AlgebraicClosure ℚ) (f '' S):=by
  rw [← Submodule.map_span,hs,Submodule.map_top,LinearMap.range_eq_top.mpr hf]
 let b:=Basis.ofSpan hs'
 let e:=(Fintype.equivFinOfCardEq hc).trans ((finBasis (AlgebraicClosure ℚ) B).indexEquiv b)
 choose a ha he using fun i => Basis.ofSpan_subset hs' (Set.mem_range_self (e i))
 refine ⟨a,ha,fun M hfM hm => ?_⟩
 have hb:⊤≤M.map f:=by
  rw [← b.span_eq,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,rfl⟩:=e.surjective j
  exact ⟨_,hm i,he i⟩
 have hm':=Submodule.comap_map_eq f M
 rw [top_unique hb,Submodule.comap_top,sup_eq_left.mpr hfM] at hm'
 exact hm'.le
private lemma pick_step (h:Pair x y)
  (n:ℕ) {S:Set (L^(n+1)).Section} (hs:Submodule.span (AlgebraicClosure ℚ) S=⊤):
  ∃ a:{g // P.start g=n+1} → (L^(n+1)).Section,(∀ i,a i∈S) ∧
   ∀ M:Submodule (AlgebraicClosure ℚ) (L^(n+1)).Section,
    (∀ b:Bool,(step (if b then y else x) n).range≤M) →
    (∀ i,a i∈M) → ⊤≤M:=by
 let N:=(stepQ x y n).range
 let f:=N.mkQ ∘ₗ (V x (n+1)).mkQ
 have hf:Function.Surjective f:=N.mkQ_surjective.comp (V x _).mkQ_surjective
 have hc:Fintype.card {g // P.start g=n+1}=finrank (AlgebraicClosure ℚ) (W x (n+1) ⧸ N):=
  Nat.add_right_cancel ((P.count_succ n).trans (by
   rw [← stepQ_rank h n]
   exact N.finrank_quotient_add_finrank.symm))
 obtain ⟨a,ha,hma⟩:=pick f hf hs hc
 refine ⟨a,ha,fun M hb => hma M ?_⟩
 intro t ht
 obtain ⟨v,hv⟩:=(Submodule.Quotient.mk_eq_zero N).mp ht
 have htv:t-step y n v∈V x _:=by
  rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_sub,sub_eq_zero]
  exact hv.symm
 exact M.sub_mem_iff_left (hb true ⟨v,rfl⟩) |>.mp (hb false htv)
lemma split_exists (h:Pair x y) {S : ∀ n:ℕ,Set (L^n).Section}
  (hs : ∀ n,Submodule.span (AlgebraicClosure ℚ) (S n)=⊤) (hu:Section.one∈S 0):
  ∃ s,P.Split s y ∧ ∀ g,s g∈S _:=by
 choose a ha hma using fun n => P.pick_step h n (hs _)
 let t : ∀ n:ℕ,{g // P.start g=n} → (L^n).Section
  | 0,_ => .one
  | n+1,g => a n g
 let s:P.Family:=fun g => t _ ⟨g,rfl⟩
 have e {n:ℕ} (g) (hg:P.start g=n):(s g).regrade hg=t n ⟨g,hg⟩:=by
  subst n; rfl
 have ht (n) (g):t n g∈S _:=by cases n with
  | zero => exact hu
  | succ n => exact ha ..
 have unit:=e _ ((P.zero _).mpr rfl)
 refine ⟨s,⟨unit,fun n => ?_⟩,fun g => ht _ _⟩
 induction n with
 | zero => exact P.span0 s unit y
 | succ n ih =>
   apply hma
   · intro b
     rw [← Submodule.map_top, ← top_unique ih,Submodule.map_span]
     refine Submodule.span_mono ?_
     rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
     exact ⟨_,(P.step_mono ..).symm⟩
   · rintro ⟨g,hg⟩
     exact Submodule.subset_span ⟨_,(P.mono_init ..).trans (e _ hg)⟩
structure BasisData (y:L.Section) where
 s:P.Family
 unit:(s P.unit).regrade ((P.zero _).mpr rfl) = .one
 b (n:ℕ):Basis (P.H n) (AlgebraicClosure ℚ) (L^n).Section
 eq (n:ℕ) (m:P.H n):b n m=P.mono s y n m
namespace BasisData
variable {P} (B:P.BasisData y)
lemma read_unit {S:Type} [CommRing S] {f:(AlgebraicClosure ℚ) →+* S}
  (u:L.Total f):u.read (B.s P.unit)=1:=by
 have e:=congrArg (u.read (n:=0)) B.unit
 simpa using e
def coeff (g h:G):P.H (P.start g+P.start h) →₀ (AlgebraicClosure ℚ):=
 (B.b _).repr ((B.s g).gmul (B.s h))
def Integral:Prop := ∀ g h m,IsIntegral ℤ (B.coeff g h m)
lemma integral_of (hi : ∀ g h,g≠P.unit → h≠P.unit → ∀ m,IsIntegral ℤ (B.coeff g h m)):
  B.Integral:=by
 classical
 intro g h
 by_cases hu:g≠P.unit∧h≠P.unit
 · exact hi g h hu.1 hu.2
 have hz:=(P.zero _).mpr (Eq.refl P.unit)
 have he : ∃ m,(B.s g).gmul (B.s h)=B.b _ m:=by
  rcases not_and_or.mp hu with hg|hh
  · obtain rfl:=not_not.mp hg
    refine ⟨P.init h (by omega), ?_⟩
    exact Section.ext_read (by intros; simp [B.eq,mono_init,B.read_unit])
  · obtain rfl:=not_not.mp hh
    refine ⟨P.init g (by omega), ?_⟩
    exact Section.ext_read (by intros; simp [B.eq,mono_init,B.read_unit])
 obtain ⟨m,he⟩:=he
 intro m'
 rw [coeff,he,Basis.repr_self,Finsupp.single_apply]
 split
 · exact isIntegral_one
 · exact isIntegral_zero
def scale (a:G → (AlgebraicClosure ℚ)ˣ) (hu:a P.unit=1):P.BasisData y where
 s g:=(a g:(AlgebraicClosure ℚ))•B.s g
 unit:=by simp [hu,B.unit] <;> rfl
 b n:=(B.b n).unitsSMul (fun m => a m.val.gen)
 eq n m:=by
  rw [Basis.unitsSMul_apply,B.eq]
  change (a m.val.gen:(AlgebraicClosure ℚ))•P.mono B.s y n m=_
  exact Section.ext_read (by intros; simp; ring)
lemma scale_coeff (a:G → (AlgebraicClosure ℚ)ˣ) (hu:a P.unit=1) (g h:G) (m):
  (B.scale a hu).coeff g h m =
   (a m.val.gen:(AlgebraicClosure ℚ))⁻¹*((a g:(AlgebraicClosure ℚ))*a h*B.coeff g h m):=by
 have e:((B.scale a hu).s g).gmul ((B.scale a hu).s h) =
   ((a g:(AlgebraicClosure ℚ))*a h)•((B.s g).gmul (B.s h)):=
  Section.ext_read (by intros; simp [scale]; ring)
 rw [coeff,e,scale,Basis.repr_unitsSMul,map_smul,Finsupp.smul_apply]
 change (((a _)⁻¹:(AlgebraicClosure ℚ)ˣ):(AlgebraicClosure ℚ))*_=_
 rw [Units.val_inv_eq_inv_val]
 rfl
lemma make_integral:
  ∃ B':P.BasisData y,B'.Integral ∧ ∀ g, ∃ m:ℤ,B'.s g=m•B.s g:=by
 classical
 let c:(Σ g h,P.H (P.start g+P.start h)) → (AlgebraicClosure ℚ):=
  fun ⟨g,h,m⟩ => B.coeff g h m
 let:Algebra.IsAlgebraic ℤ (AlgebraicClosure ℚ):=
  ⟨fun z => (IsFractionRing.isAlgebraic_iff ℤ ℚ (AlgebraicClosure ℚ)).mpr (Algebra.IsAlgebraic.isAlgebraic _)⟩
 obtain ⟨d,hd,hc⟩:=Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image c)
 have hd':(d:(AlgebraicClosure ℚ))≠0:=by exact_mod_cast hd
 let u:=Units.mk0 (d:(AlgebraicClosure ℚ)) hd'
 let a g:=if g=P.unit then (1:(AlgebraicClosure ℚ)ˣ) else u
 have hu:a P.unit=1:=ite_eq_left rfl
 refine ⟨B.scale a hu,integral_of _ ?_, ?_⟩
 · intro g h hg hh m
   rw [scale_coeff,show a g=u from ite_eq_right hg,show a h=u from ite_eq_right hh,
    mul_assoc, ← mul_assoc]
   have hh':=hc (B.coeff g h m)
    (Finset.mem_image.mpr ⟨⟨g,h,m⟩,Finset.mem_univ _,rfl⟩)
   rw [zsmul_eq_mul] at hh'
   apply IsIntegral.mul _ hh'
   dsimp only [a]
   split
   · simpa [u,eq_intCast] using isIntegral_algebraMap (A:=(AlgebraicClosure ℚ)) (x:=d)
   · rw [inv_mul_cancel₀ u.ne_zero]
     exact isIntegral_one
 · intro g
   change ∃ m:ℤ,(a g:(AlgebraicClosure ℚ))•B.s g=_
   dsimp only [a]
   split
   · exact ⟨1,by simp⟩
   · exact ⟨d,Int.cast_smul_eq_zsmul ..⟩
end BasisData
lemma basis_exists (h:Pair x y) {S : ∀ n:ℕ,Set (L^n).Section}
  (hs : ∀ n,Submodule.span (AlgebraicClosure ℚ) (S n)=⊤) (hu:Section.one∈S 0)
  (hz : ∀ n, ∀ t∈S n, ∀ m:ℤ,m•t∈S n):
  ∃ B:P.BasisData y,B.Integral ∧ ∀ g,B.s g∈S _:=by
 obtain ⟨s,sp,hS⟩:=P.split_exists h hs hu
 let B:P.BasisData y:=
  ⟨s,sp.unit,fun n =>
   basisOfTopLeSpanOfCardEqFinrank _ (sp.span n) (P.card_H h.x_ne n),
   fun n m => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank ..) m⟩
 obtain ⟨B',hi,he⟩:=B.make_integral
 refine ⟨B',hi,fun g => ?_⟩
 obtain ⟨m,hm⟩:=he g
 rw [hm]
 exact hz _ _ (hS g) m
end Profile
end CurveBSD.BSD.P2.PencilBG
end
section
open Filter
namespace CurveBSD.BSD.P2.PencilBG
open Common LineBundle Module Filter
open scoped PowerSeries
variable {X:Curve (AlgebraicClosure ℚ)} {L:LineBundle X.toSch} {x y:L.Section}
variable {G:Type}
open PowerSeries
private lemma unit_root {f:(AlgebraicClosure ℚ)⟦X⟧} (hf:f.constantCoeff≠0)
  {n:ℕ} (hn:0<n) : ∃ g,g^n=f:=by
 have B (r:ℚ) (k:ℕ):binomialSeries (AlgebraicClosure ℚ) r^k=binomialSeries (AlgebraicClosure ℚ) (k*r):=by
  induction k with
  | zero => simp [binomialSeries_zero]
  | succ k ih => rw [pow_add,pow_one,ih,Nat.cast_succ,add_mul,one_mul,binomialSeries_add]
 obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq f.constantCoeff hn
 let h:=C f.constantCoeff⁻¹*f-1
 have hh:h.constantCoeff=0:=by simp [h,hf]
 have hs:=HasSubst.of_constantCoeff_zero hh
 refine ⟨C z*(binomialSeries (AlgebraicClosure ℚ) (n:ℚ)⁻¹).subst h, ?_⟩
 rw [mul_pow, ← map_pow,hz, ← subst_pow hs,B,
  mul_inv_cancel₀ (by exact_mod_cast hn.ne'), ← Nat.cast_one,binomialSeries_nat,
  pow_one, ← coe_substAlgHom hs,map_add,map_one,substAlgHom_X]
 change C f.constantCoeff*(1+(_-1))=_
 rw [add_sub_cancel, ← mul_assoc, ← map_mul,mul_inv_cancel₀ hf,map_one,one_mul]
private lemma normal {f:(AlgebraicClosure ℚ)⟦X⟧} (hf:f≠0) {n:ℕ} (hn:0<n)
  (ho:f.order=n):
  ∃ a:(AlgebraicClosure ℚ)⟦X⟧,HasSubst a∧a.order=1∧f.subst a=(PowerSeries.X:(AlgebraicClosure ℚ)⟦X⟧)^n:=by
 have hc:=mt constantCoeff_divXPowOrder_eq_zero_iff.mp hf
 obtain ⟨g,hg⟩:=unit_root hc hn
 have hp:((PowerSeries.X:(AlgebraicClosure ℚ)⟦X⟧)*g)^n=f:=by
  rw [mul_pow,hg]
  simpa [ho] using (X_pow_order_mul_divXPowOrder (f:=f))
 have hi:IsUnit (coeff 1 ((PowerSeries.X:(AlgebraicClosure ℚ)⟦X⟧)*g)):=by
  rw [← hg,map_pow] at hc
  simpa using (mt (fun h => by rw [h,zero_pow hn.ne']) hc:g.constantCoeff≠0)
 refine ⟨_,HasSubst.substInvOfIsUnit ((PowerSeries.X:(AlgebraicClosure ℚ)⟦X⟧)*g) hi,order_eq.mpr ⟨?_,?_⟩, ?_⟩
 · rintro i he
   obtain rfl:i=1:=by exact_mod_cast he
   rw [coeff_one_substInvOfIsUnit]
   exact Units.ne_zero _
 · intro i he
   obtain rfl:i=0:=Nat.lt_one_iff.mp (by exact_mod_cast he)
   rw [coeff_zero_eq_constantCoeff,constantCoeff_substInvOfIsUnit]
 · rw [← hp,subst_pow (HasSubst.substInvOfIsUnit ..),
    subst_substInvOfIsUnit_right _ (by simp)]
private lemma normalize {p:X.pts (AlgebraicClosure ℚ)} (hx:x≠0) (hp:x.app p=0)
  (hy:y.app p≠0):
  ∃ (a:X.Param p) (e:(L.fiber a.arc).Frame) (n:ℕ),0<n∧x.order p=n ∧
   L.taylor a.arc e x=(PowerSeries.X:(AlgebraicClosure ℚ)⟦X⟧)^n∧L.taylor a.arc e y=1:=by
 let a:X.Param p:=Classical.ofNonempty
 let d:(L.fiber a.arc).Frame:=Classical.ofNonempty
 have ho:(L.taylor a.arc d y).order=0:=by
  rw [← y.order_param,Section.order_eq_zero.mpr hy]
 have hu:IsUnit (L.taylor a.arc d y):=by
  rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,Ne,
   ← one_le_order_iff_constCoeff_eq_zero,ho]
  decide
 let e:=hu.unit•d
 have he:L.taylor a.arc e y=1:=by
  change (hu.unit•d).coord _=1
  rw [LineMod.Frame.coord_smul]
  exact Units.inv_mul hu.unit
 obtain ⟨n,hn⟩ : ∃ n:ℕ,x.order p=n:=
  ⟨_,(ENat.natCast_toNat (x.order_ne_top hx p)).symm⟩
 have hp':0<n:=by
  have:=hn ▸ (Section.one_le_order_iff.mpr hp)
  exact_mod_cast this
 obtain ⟨t,hs,ho,hh⟩:=normal
  ((map_ne_zero_iff _ (L.taylor_injective a e)).mpr hx) hp' ((x.order_param ..).symm.trans hn)
 have:=Sch.smooth_dim_curve X.toSch
 have hr:X.RegularArc (X.substArc hs a.arc):=by
  rw [← Sch.arcOrder_eq_one,Sch.arcOrder_substArc,a.arcOrder,ho,one_mul]
 refine ⟨hr.param (by rw [Sch.center_substArc,a.center]),substFrame hs e,n,hp',hn,
  (taylor_subst hs ..).trans ?_,(taylor_subst hs ..).trans ?_⟩
 · rw [Sch.changeVar,coe_substAlgHom]
   exact hh
 · rw [he,map_one]
def test (x y:L.Section):Option (AlgebraicClosure ℚ) → L.Section
 | none => y
 | some c => x-c•y
variable (h:Pair x y)
namespace Pair
include h
lemma test_ne : ∀ i,test x y i≠0
 | none => h.y_ne
 | some c => h.x_sub c
lemma test_y {c:(AlgebraicClosure ℚ)} {p:X.pts (AlgebraicClosure ℚ)} (hp:(test x y (some c)).app p=0):
  y.app p≠0:=by
 intro he
 simp [test,he] at hp
 exact ((h.gen p).resolve_left (not_not_intro hp)) he
lemma test_unique (p:X.pts (AlgebraicClosure ℚ)) : ∃! i,(test x y i).app p=0:=by
 by_cases hp:y.app p=0
 · refine ⟨none,hp,?_⟩
   rintro (_|c) hc
   · rfl
   · exact (h.test_y hc hp).elim
 let d:(L.fiber p).Frame:=Classical.ofNonempty
 have hy:d.coord (y.app p)≠0:=by simpa using hp
 let c:=d.coord (x.app p)/d.coord (y.app p)
 have he (a:(AlgebraicClosure ℚ)):(test x y (some a)).app p=0 ↔ c=a:=by
  rw [← map_eq_zero_iff d.coord d.coord.injective]
  simpa [test,sub_eq_zero] using (div_eq_iff hy (a:=d.coord (x.app p)) (c:=a)).symm
 refine ⟨some c,(he c).mpr rfl,?_⟩
 rintro (_|a) ha
 · exact (hp ha).elim
 · rw [(he _).mp ha]
def label (h:Pair x y) (p:X.pts (AlgebraicClosure ℚ)):=(h.test_unique p).exists.choose
lemma label_iff (p:X.pts (AlgebraicClosure ℚ)) (i):
  h.label p=i ↔ (test x y i).app p=0:=
 let he:=(h.test_unique p).exists.choose_spec
 ⟨by rintro rfl; exact he,(h.test_unique p).unique he⟩
lemma label_surj:Function.Surjective h.label:=by
 intro i
 obtain ⟨p,hp⟩:=(test x y i).exists_zero h.pos
 exact ⟨p,(h.label_iff ..).mpr hp⟩
end Pair
def xval (n:ℕ):Option (AlgebraicClosure ℚ) → (AlgebraicClosure ℚ)⟦X⟧
 | some c => C c+(PowerSeries.X:(AlgebraicClosure ℚ)⟦X⟧)^n
 | none => 1
def yval (n:ℕ):Option (AlgebraicClosure ℚ) → (AlgebraicClosure ℚ)⟦X⟧
 | some _ => 1
 | none => (PowerSeries.X:(AlgebraicClosure ℚ)⟦X⟧)^n
structure Charts (h:Pair x y) where
 pt:X.pts (AlgebraicClosure ℚ) ≃ Option (AlgebraicClosure ℚ)
 a (p:X.pts (AlgebraicClosure ℚ)):X.Param p
 e (p):(L.fiber (a p).arc).Frame
 index:X.pts (AlgebraicClosure ℚ) → ℕ
 pos (p) : 0 < index p
 order (p):(test x y (h.label p)).order p=index p
 x_eq (p):L.taylor (a p).arc (e p) x=xval (index p) (h.label p)
 y_eq (p):L.taylor (a p).arc (e p) y=yval (index p) (h.label p)
lemma charts (pt:X.pts (AlgebraicClosure ℚ) ≃ Option (AlgebraicClosure ℚ)) : ∃ D:Charts h,D.pt=pt:=by
 have aux p i (hp:(test x y i).app p=0):
   ∃ (a:X.Param p) (e:(L.fiber a.arc).Frame) (n:ℕ),
    0<n∧(test x y i).order p=n ∧
    L.taylor a.arc e x=xval n i∧L.taylor a.arc e y=yval n i:=by
  cases i with
  | none =>
    obtain ⟨a,e,n,hn,ho,hy,hx⟩:=normalize h.y_ne hp ((h.gen p).resolve_right (not_not_intro hp))
    exact ⟨a,e,n,hn,ho,hx,hy⟩
  | some c =>
    obtain ⟨a,e,n,hn,ho,hx,hy⟩:=normalize (h.x_sub c) hp (h.test_y hp)
    refine ⟨a,e,n,hn,ho,?_,hy⟩
    rw [map_sub,map_smul,hy,Algebra.smul_def,mul_one,sub_eq_iff_eq_add'] at hx
    exact hx
 choose a e n hn ho hx hy using fun p => aux p _ ((h.label_iff p _).mp rfl)
 exact ⟨⟨pt,a,e,n,hn,ho,hx,hy⟩,rfl⟩
variable {h} (D:Charts h) [Fintype G]
namespace Profile.BasisData
variable {P:Profile G x} (B:P.BasisData y)
def code (n:ℕ) (s:(L^n).Section):PencilMon G →₀ (AlgebraicClosure ℚ):=
 ((B.b n).repr s).embDomain (Function.Embedding.subtype _)
abbrev data:PencilData where
 Gen:=G
 unit:=P.unit
 start:=P.start
 table g j:=B.code _ ((B.s g).gmul (B.s j))
 Point:=Option (AlgebraicClosure ℚ)
 tGen i g:=(L^P.start g).taylor (D.a (D.pt.symm i)).arc ((D.e _).pow _) (B.s g)
 tX i:=L.taylor (D.a (D.pt.symm i)).arc (D.e _) x
 tY i:=L.taylor (D.a (D.pt.symm i)).arc (D.e _) y
lemma code_val (n:ℕ) (s:(L^n).Section) (m:P.H n):
  B.code n s m.val=(B.b n).repr s m:=
 Finsupp.embDomain_apply_self _ _ m
lemma code_pure (n:ℕ) (s:(L^n).Section):
  (B.data D).Pure (B.code n s) n:=by
 intro m hm
 by_contra hne
 apply hm
 refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
 rintro ⟨m,rfl⟩
 exact hne m.2
lemma exists_code {n:ℕ} {c} (hc:(B.data D).Pure c n):
  ∃ s,B.code n s=c:=by
 refine ⟨(B.b n).repr.symm (Finsupp.subtypeDomain _ c), ?_⟩
 ext m
 by_cases hm:(B.data D).weight m=n
 · rw [B.code_val _ _ ⟨m,hm⟩,LinearEquiv.apply_symm_apply]
   rfl
 · exact (not_not.mp (mt (B.code_pure D _ _ _) hm)).trans (not_not.mp (mt (hc m) hm)).symm
lemma expansion (n:ℕ) (s:(L^n).Section) (i:Option (AlgebraicClosure ℚ)):
  (B.data D).expansion i (B.code n s) =
   (L^n).taylor (D.a (D.pt.symm i)).arc ((D.e _).pow n) s:=by
 rw [PencilData.expansion,code,Finsupp.linearCombination_embDomain]
 conv_rhs => rw [← (B.b n).linearCombination_repr s]
 rw [Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,
  Finsupp.sum,Finsupp.sum,map_sum]
 refine Finset.sum_congr rfl fun m _ => ?_
 rw [map_smul,B.eq]
 congr 1
 exact (P.read_mono _ ⟨_,D.e _⟩ n m).symm
lemma order (n:ℕ) (s:(L^n).Section) (i):
  ((B.data D).expansion i (B.code n s)).order=s.order (D.pt.symm i):=by
 rw [expansion]
 exact (s.order_param ..).symm
lemma shift {b:Bool} {n:ℕ} {s:(L^n).Section}
  (hs:s∈V (if b then y else x) n) (m:P.H n)
  (hm : (B.b n).repr s m ≠ 0) : 1 ≤ if b then m.val.y else m.val.x := by
 classical
 cases n with
 | zero =>
   have he:s=0:=(Submodule.mem_bot ..).mp hs
   simp [he] at hm
 | succ n =>
   obtain ⟨t,rfl⟩:=hs
   by_contra h0
   apply hm
   rw [← (B.b n).sum_repr t,map_sum,map_sum,Finsupp.finsetSum_apply]
   refine Finset.sum_eq_zero fun i _ => ?_
   have ne:P.bump b i≠m:=by
    rintro rfl
    apply h0
    cases b <;> simp [bump]
   rw [map_smul,B.eq,step_mono, ← B.eq,map_smul,Basis.repr_self]
   simp [ne]
lemma divisible (b:Bool) {n:ℕ} {c} (hc:(B.data D).Pure c n)
  (hs : ∀ i,(L.taylor (D.a (D.pt.symm i)).arc (D.e _) (if b then y else x)).order ≤
   ((B.data D).expansion i c).order) (m) (hm:c m≠0):
  1 ≤ if b then m.y else m.x := by
 obtain ⟨s,rfl⟩:=B.exists_code D hc
 let m':P.H n:=⟨m,hc m hm⟩
 apply B.shift (s:=s) _ m' ((B.code_val n s m') ▸ hm)
 rw [mem_V h.pos]
 intro p
 obtain ⟨i,rfl⟩:=D.pt.symm.surjective p
 specialize hs i
 rw [order, ← Section.order_param] at hs
 exact hs
lemma good (hd:(Fintype.card G:ℤ)=L.degree) (hi:B.Integral):
  (B.data D).Good where
 start_eq_zero:=P.zero
 table_weight _ _:=B.code_pure D _ _
 table_integral g j m:=by
  by_cases hm:(B.data D).table g j m=0
  · rw [hm]; exact isIntegral_zero
  · rw [show (B.data D).table g j m=_ from
     B.code_val _ ((B.s g).gmul (B.s j)) ⟨m,B.code_pure D _ _ _ hm⟩]
    exact hi ..
 expansion_table i g j:=(B.expansion D _ _ i).trans (Total.read_gmul ⟨_,D.e _⟩ _ _)
 gen_unit i:=B.read_unit ⟨_,D.e _⟩
 frame i:=by
  simp only [data,D.x_eq,D.y_eq]
  cases h.label _ <;> simp [xval,yval,(D.pos _).ne']
 divisible_X _ _ hc hs:=B.divisible D false hc hs
 divisible_Y _ _ hc hs:=B.divisible D true hc hs
 divisor c n hc hne:=by
  obtain ⟨s,rfl⟩:=B.exists_code D hc
  have hs:s≠0:=by
   rintro rfl
   simp [code] at hne
  refine ⟨s.zeros.mapDomain D.pt,fun i => ?_, ?_⟩
  · obtain ⟨p,rfl⟩:=D.pt.surjective i
    change _=((s.zeros.mapDomain D.pt (D.pt p):ℕ):ℕ∞)
    rw [Finsupp.mapDomain_apply_of_injective D.pt.injective,order,
     Equiv.symm_apply_apply,Section.order_eq_zeros hs]
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have he:=Section.degree_eq_zeroCount hs
    rw [degree_pow, ← hd, ← Nat.cast_mul,Nat.cast_inj] at he
    exact he.symm
def geo (hd:(Fintype.card G:ℤ)=L.degree) (hi:B.Integral)
  (hG:G=Unit ∨ ∃ n,G=Fin n):
  GPencilProto X L x y where
 P:=⟨_,B.good D hd hi⟩
 coded:=⟨hG,rfl⟩
 radical:=by
  intro i
  refine ⟨_,D.pos (D.pt.symm i), ?_⟩
  simp only [data,D.x_eq,D.y_eq]
  cases h.label _ with
  | none => exact Or.inr ⟨rfl,rfl⟩
  | some c => exact Or.inl ⟨rfl,c,rfl⟩
 deg_eq:=hd
 generate:=h.gen
 points:=D.pt
 split:=B.s
 basis:=B.b
 split_unit:=B.unit
 basis_eq:=B.eq
 param:=D.a
 frame:=D.e
 tX p:=congrArg (fun q => L.taylor (D.a q).arc (D.e q) x) (D.pt.symm_apply_apply p)
 tY p:=congrArg (fun q => L.taylor (D.a q).arc (D.e q) y) (D.pt.symm_apply_apply p)
 tGen p g:=congrArg (fun q => (L^P.start g).taylor (D.a q).arc ((D.e q).pow _) (B.s g))
  (D.pt.symm_apply_apply p)
end Profile.BasisData
end CurveBSD.BSD.P2.PencilBG
end
section
open Filter
namespace CurveBSD
namespace BSD.P2.PencilBG
open Common LineBundle Module Filter
open scoped PowerSeries
variable {X:Curve (AlgebraicClosure ℚ)} {L:LineBundle X.toSch} {x y:L.Section}
variable {G:Type}
lemma degree_one_zero {s:L.Section} (hs:s≠0) (hd:L.degree=1):
  ∃ q:X.pts (AlgebraicClosure ℚ),s.order q=1 ∧ ∀ p,s.app p=0 → p=q:=by
 rw [Section.degree_eq_zeroCount hs] at hd
 obtain ⟨q,hq⟩:=(Finsupp.sum_eq_one_iff s.zeros).mp (show s.zeroCount=1 by exact_mod_cast hd)
 refine ⟨q,by simp [s.order_eq_zeros hs,hq], ?_⟩
 intro p hp
 by_contra hne
 rw [← Section.one_le_order_iff,s.order_eq_zeros hs,hq,
  Finsupp.single_eq_of_ne hne,Nat.cast_zero] at hp
 simp at hp
lemma line_charts (h:Pair x y) (hd:L.degree=1):
  ∃ D:Charts h,(∀ p,h.label p=D.pt p) ∧ ∀ p,D.index p=1:=by
 have hi:Function.Injective h.label:=by
  intro p q e
  obtain ⟨_,_,hz⟩:=degree_one_zero (h.test_ne (h.label q)) hd
  exact (hz _ ((h.label_iff ..).mp e)).trans (hz _ ((h.label_iff ..).mp rfl)).symm
 obtain ⟨D,e⟩:=charts h (Equiv.ofBijective _ ⟨hi,h.label_surj⟩)
 refine ⟨D,fun p => by rw [e]; rfl,fun p => ?_⟩
 obtain ⟨q,ho,hz⟩:=degree_one_zero (h.test_ne (h.label p)) hd
 obtain rfl:=hz _ ((h.label_iff ..).mp rfl)
 rw [D.order] at ho
 exact_mod_cast ho
lemma degree_one_geo (h:Pair x y) (hd:L.degree=1):
  ∃ A:GPencilData X L x y,A.P.toPencilData=PencilData.projectiveLine:=by
 classical
 obtain ⟨D,hl,hi⟩:=line_charts h hd
 have hc:(Fintype.card Unit:ℤ)=L.degree:=by simp [hd]
 obtain ⟨P⟩:=profile_exists h hc
 have hu:=(P.zero _).mpr (Eq.refl P.unit)
 obtain ⟨B,hb,_⟩:=P.basis_exists h (S:=fun _ => Set.univ)
  (fun _ => Submodule.span_univ) trivial (by intros; trivial)
 let A:=B.geo D hc hb (Or.inl rfl)
 suffices hA:A.P.toPencilData=PencilData.projectiveLine from
  ⟨⟨A,A.canonical_line hA⟩,hA⟩
 change B.data D=_
 unfold Profile.BasisData.data PencilData.projectiveLine
 congr 1
 · exact funext fun _ => hu
 · funext g j
   let m:=P.init P.unit (n:=P.start P.unit+P.start P.unit) (by omega)
   have he:(B.s g).gmul (B.s j)=B.b _ m:=by
    change (B.s P.unit).gmul (B.s P.unit)=_
    rw [B.eq,Profile.mono_init]
    exact Section.ext_read (by intros; simp [B.read_unit])
   rw [he,Profile.BasisData.code,Basis.repr_self,Finsupp.embDomain_single]
   rfl
 · funext i g
   exact B.read_unit ⟨_,D.e _⟩
 · funext i
   rw [D.x_eq,hl,hi,Equiv.apply_symm_apply]
   cases i <;> simp [xval]
 · funext i
   rw [D.y_eq,hl,hi,Equiv.apply_symm_apply]
   cases i <;> simp [yval]
open PS PLine
abbrev lineCurve:Curve (AlgebraicClosure ℚ):=⟨PLine (AlgebraicClosure ℚ),inferInstance⟩
lemma line_degree:(hyperplane (AlgebraicClosure ℚ) Bool).degree=1:=by
 classical
 have he:=order_center (K:=(AlgebraicClosure ℚ)) false
 have hx:PS.coord (AlgebraicClosure ℚ) false≠0:=by
  intro e
  simp [e] at he
 rw [Section.degree_eq_zeroCount hx,Section.zeroCount]
 rw [Finsupp.sum_eq_single (std true 0) _ (by intros; rfl)]
 · rw [Section.order_eq_zeros hx] at he
   exact_mod_cast he
 · intro p _ hp
   have ez:=order_else false hp
   rw [Section.order_eq_zeros hx] at ez
   exact_mod_cast ez
lemma line_pair:Pair (X:=lineCurve) (PS.coord (AlgebraicClosure ℚ) false) (PS.coord (AlgebraicClosure ℚ) true):=by
 refine ⟨by rw [line_degree]; decide,fun p => ?_⟩
 by_cases hp:(PS.coord (AlgebraicClosure ℚ) false).app p=0
 · right
   rw [Ne,coord_eq_zero,(coord_eq_zero false _).mp hp]
   intro e
   simpa using (std_eq_flip true (0:(AlgebraicClosure ℚ)) 0).mp e
 · exact Or.inl hp
lemma line_geo:
  ∃ A:GPencilData lineCurve _ (PS.coord (AlgebraicClosure ℚ) false) (PS.coord (AlgebraicClosure ℚ) true),
   A.P.toPencilData=PencilData.projectiveLine:=
 degree_one_geo line_pair line_degree
end BSD.P2.PencilBG
namespace BSD.P2.PencilData
lemma projectiveLine_good:projectiveLine.Good:=by
 obtain ⟨A,h⟩:=PencilBG.line_geo
 exact h ▸ A.P.good
end BSD.P2.PencilData
end CurveBSD
end
namespace CurveBSD
section
open scoped PowerSeries
namespace BSD.P2.Pencil
lemma line_good:PencilData.projectiveLine.Good:=by
 exact PencilData.projectiveLine_good
abbrev line:Pencil:=⟨PencilData.projectiveLine,line_good⟩
@[simp] theorem line_deg:line.deg=1:=rfl
@[simp] theorem line_start (g:line.Gen):line.start g=0:=rfl
@[simp] theorem line_tGen (p:line.Point) (g:line.Gen):line.tGen p g=1:=rfl
@[simp] theorem line_tX_some (a:(AlgebraicClosure ℚ)):
  line.tX (some a)=PowerSeries.C a+PowerSeries.X:=rfl
@[simp] theorem line_tY_some (a:(AlgebraicClosure ℚ)):line.tY (some a)=1:=rfl
@[simp] theorem line_tX_none:line.tX none=1:=rfl
@[simp] theorem line_tY_none:line.tY none=PowerSeries.X:=rfl
@[simp] theorem line_weight (m:line.Mon):line.weight m=m.x+m.y:=by
 simp [PencilData.weight]
end BSD.P2.Pencil
end
namespace BSD.P2.Pencil
lemma Radical.isArith {P:Pencil} (h:P.Radical):P.IsArith:=by
 exact Radical.isArith_impl h
lemma line_radical:line.Radical:=by
 intro p
 refine ⟨1,Nat.zero_lt_one, ?_⟩
 rw [pow_one]
 change Option Qbar at p
 cases p with
 | none => exact Or.inr ⟨rfl,rfl⟩
 | some a => exact Or.inl ⟨rfl,a,rfl⟩
instance:line.IsArith:=line_radical.isArith
end Pencil
namespace Collision
abbrev family:Unit → Pencil:=fun _ => Pencil.line
abbrev Expr:=Term (Marker family)
def JetOnly:Marker family → Prop
 | .pin _ => False
 | .jet .. => True
def LevelLe (u:Factorial) (a:ℚ) (w:ℝ) (e:Expr) (s:ℝ) (d:Expr) (t:ℝ):=
 reference u family (fun _ => a) w (e.inf (d.shift (s-t))) s =
  reference u family (fun _ => a) w e s
end BSD.P2.Collision
section
open scoped Classical
namespace BSD.P2.Collision
def pin (p:Pole):Expr := .atom (.pin p)
def atX (x:Qbar):Expr := .atom (.jet () (some x))
def meet {ι:Type*} (s:Finset ι) (f:ι → Expr):Expr:=
 if h:s.Nonempty then s.toList.foldr (fun i => (f i).inf) (f h.choose) else .const 0
section
variable {ι:Type*} {s:Finset ι}
lemma all_meet (hs:s.Nonempty) (f:ι → Expr) (Q:Expr → Prop)
  (hq : ∀ e d,Q (e.inf d) ↔ Q e∧Q d):
  Q (meet s f) ↔ ∀ i∈s,Q (f i):=by
 have fold (l:List ι):Q (l.foldr (fun i => (f i).inf) (f hs.choose)) ↔
   (∀ i∈l,Q (f i))∧Q (f hs.choose):=by
  induction l <;> simp [*, and_assoc]
 simpa [meet,dite_eq_left hs] using (fold s.toList).trans
  (and_iff_left_of_imp (fun h => h _ (Finset.mem_toList.mpr hs.choose_spec)))
end
def jet (a:ℚ) (x:Qbar):=(atX x).scale (a:ℝ)⁻¹
abbrev Valid (p:Pole):Prop:=p.IsPin∧0<p
def node (j:ℕ) (D:Qbar):Qbar:=j+D⁻¹
def pad (j:ℕ):ℝ:=8*(j:ℝ)+100
end BSD.P2.Collision
end
section
open Polynomial Finset
open scoped Classical
namespace BSD.P2.Collision
section Frame
variable {d:Unit → ℕ}
def coord:Canvas.Frame family d ≃ Fin (d ()+1) where
 toFun v:=
  ⟨(v ()).1.x,by
   have h:=(v ()).2
   rw [Pencil.line_weight] at h
   omega⟩
 invFun i _:=⟨⟨(),i,d ()-i⟩,by rw [Pencil.line_weight]; exact Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)⟩
 left_inv v:=by
  funext j; cases j
  apply Subtype.ext
  have h:=(v ()).2
  rw [Pencil.line_weight] at h
  have eq:d ()-(v ()).1.x=(v ()).1.y:=by omega
  dsimp only
  rw [eq]
 right_inv _:=rfl
abbrev Row (d:Unit → ℕ):=Canvas.Frame family d → Qbar
def poly (z:Row d):Qbar[X]:=
 ∑ v:Canvas.Frame family d,monomial (coord v) (z v)
def vec (p:Qbar[X]):Row d:=fun v => p.coeff (coord v)
lemma coeff_poly (z:Row d) (i:ℕ):
  (poly z).coeff i =
   if h:i<d ()+1 then z (coord.symm ⟨i,h⟩) else 0:=by
 rw [poly,finsetSum_coeff]
 split
 · rename_i hi
   rw [sum_eq_single (coord.symm ⟨i,hi⟩)]
   · simp
   · intro v _ hne
     rw [coeff_monomial,Finsupp.single_apply,ite_eq_right]
     exact fun h => hne (coord.eq_symm_apply.mpr (Fin.ext h))
   · simp
 · rename_i hi
   exact sum_eq_zero fun v _ => by
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right]
    rintro rfl
    exact hi (coord v).isLt
lemma coeff_poly_coord (z:Row d) (v):(poly z).coeff (coord v)=z v:=by
 rw [coeff_poly,dite_eq_left (coord v).isLt]
 simp
@[simp] lemma vec_poly (z:Row d):vec (poly z)=z:=
 funext (coeff_poly_coord z)
lemma poly_vec {p:Qbar[X]} (h:p.natDegree≤d ()):
  poly (vec (d:=d) p)=p:=by
 ext i
 rw [coeff_poly]
 split
 · simp [vec]
 · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
def unary:Canvas.Frame family d ≃ Pencil.line.HMon (d ()) where
 toFun v:=v ()
 invFun a _:=a
 left_inv _:=rfl
 right_inv _:=rfl
lemma canvas_taylor (z:Row d) (x:Qbar) (k:ℕ)
  (i:Fin k):
  (((family ()).taylor (some x) (d ()) k).mulVec
   (fun b => z (unary.symm b))) i =
   (taylor x (poly z)).coeff i:=by
 rw [poly,map_sum,finsetSum_coeff]
 symm
 refine Fintype.sum_equiv unary _ _ (fun v => ?_)
 dsimp only
 rw [Equiv.symm_apply_apply,taylor_monomial,coeff_C_mul,mul_comm]
 congr 1
 rw [← coeff_coe]
 change _=PowerSeries.coeff _ (Pencil.line.term (some x) (v ()).1)
 congr 1
 simp [PencilData.term]
 rw [add_comm]
 rfl
lemma vanish_iff_canvas (z:Row d) (x:Qbar) (k:ℕ):
  Vanish (poly z) x k ↔ Canvas.Vanish family d () (some x) k z:=by
 rw [Vanish,X_pow_dvd_iff,Canvas.Vanish]
 have h : ∀ (_:DecidableEq Unit) (m:Canvas.Frame family d) b,
   Function.update m () b=unary.symm b:=by
  intro _ m b
  funext u
  change Function.update _ _ _ ()=_
  rw [Function.update_self]
  rfl
 simp_rw [h,funext_iff,canvas_taylor,Pi.zero_apply]
 simp [Fin.forall_iff]
lemma deg_poly (z:Row d):(poly z).natDegree≤d ():=by
 refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
 rw [coeff_poly,dite_eq_right (by omega)]
lemma poly_sub (x y:Row d):poly (x-y)=poly x-poly y:=by
 simp [poly]
end Frame
end BSD.P2.Collision
end
end CurveBSD
end
namespace CurveBSD.BSD.P2.Assembly
open CurveBSD.BSD.P2.H SharedCat
structure Tariff where
 r:Option Level → ℝ
 fee:ℝ → Pole → ℝ
inductive Price (t:Tariff) (w:ℝ):Pole → ℝ → Prop
 | fee {A} (ha:0≤A):Price t w A (t.fee w A)
 | pin {A} (ha:0≤A) (hp:A.IsPin):Price t w A 0
 | box {B:FreqBox} {i:Tint} (hw:B.μ≤w):Price t w (B.pole i) (B.bound i t.r w)
inductive Span (w:ℝ):Sector → Pole → Pole → Prop
 | test {p B} {ι:Type} {s:Finset ι} {t C f}
    (test:PeriodTest p B s t C f)
    (hs:s.Nonempty) (act:B.Active p w):
    Span w (.whole p) (B.pole t) (s.sup' hs (fun i => (C i).pole (f i)))
inductive Direct (w:ℝ):Sector → ℝ → Pole → Pole → Prop
 | cross {a:Route} {i:ℤ} {B C:FreqBox}
    (unram:a.Unram)
    (band:(B.trans (i*logPeriod a.prime)).band=C.band)
    (lt:B.h<C.h)
    (act:C.Active a.prime w):
    Direct w a.sec (B.crossDur a.prime C) (C.pole (a.turn i)) (B.pole a.tint)
 | digit {a:Route} {x t s:ℝ}
    (ht:0<t) (lt:t<s) (hw:s≤w):
    Direct w a.sec (Real.exp x*(s-t)) (s•a.target.pole) (t•a.pool x)
variable {ι:Type} {P:ι → Pencil} {t:Tariff}
abbrev Goal (P:ι → Pencil):=ℝ → Term (Marker P) → ℝ → ℝ
section
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
structure Deal (g:Goal P) (t:Tariff) (w:ℝ) (L:LocTests X) (S:Table P X):
  Prop where
 models:S.Models g w
 price {A c} (h:Price t w A c):L.costLe (S.cut A) c
 jet (i x a):L.costLe (S.jet i x a) 0
 span {v A B} (h:Span w v A B):L.span v (S.cut 0) (S.cut A) (S.cut B)
 direct {v d A B} (h:Direct w v d A B):L.le v d (S.cut A) (S.cut B)
end
structure Station (g:Goal P) (t:Tariff) (W:ℝ) where
 A:Arith.{0}
 [sh:Shifts A]
 provider:Provider A
 T:A.C
 [neutral:Neutral T]
 S:Table P (Cut T)
 clone : ∃ d:Clone.Desk (Gauss.TensorCat.of A.G),d.Covers (A.η.obj T) S.Marked
 serve {Q:Pole} (hq:0≤Q) (hp:Q.IsPin):
  Deal g t (W-Q.width) (cutTests T) (S.prior Q)
noncomputable instance projection2077L81p1:BsdAux.TypeOf (@Station.sh) := @Station.sh
noncomputable instance projection2077L81p2:BsdAux.TypeOf (@Station.neutral) := @Station.neutral
variable {A B:Pole} {v:Sector} {w c d:ℝ}
lemma Price.nn (h:Price t w A c):0≤A:=by
 cases h
 · assumption
 · assumption
 · exact FreqBox.pole_nonneg _ _
lemma Span.nn (h:Span w v A B):0≤A∧0≤B:=by
 cases h with
 | test test hs act =>
   refine ⟨FreqBox.pole_nonneg _ _, ?_⟩
   obtain ⟨i,hi⟩:=hs
   exact (Finset.le_sup' _ hi).trans' (FreqBox.pole_nonneg _ _)
lemma Direct.nn (h:Direct w v d A B):0≤A∧0≤B:=by
 cases h with
 | cross => exact ⟨FreqBox.pole_nonneg _ _,FreqBox.pole_nonneg _ _⟩
 | @digit a x _ _ ht lt =>
   exact ⟨smul_nonneg (ht.trans lt).le (Sector.pole_nonneg _),
    smul_nonneg ht.le (a.pool_nonneg x)⟩
lemma inf_sup' {M X:Type*} [SemilatticeSup M] [SemilatticeInf X]
  (p:M → Prop) (f:M → X)
  (hsup : ∀ {x y},p x → p y → p (x⊔y)∧f (x⊔y)=f x⊓f y)
  {J:Type*} {s:Finset J} (hs:s.Nonempty) (g:J → M) (hg : ∀ i∈s,p (g i)):
  p (s.sup' hs g)∧f (s.sup' hs g)=s.inf' hs (fun i => f (g i)):=by
 induction hs using Finset.Nonempty.cons_induction with
 | singleton i => simpa using hg
 | cons i s hi h ih =>
   have h':=ih (fun j hj => hg j (Finset.mem_cons_of_mem hj))
   rw [Finset.sup'_cons h,Finset.inf'_cons h,← h'.2]
   exact hsup (hg i (Finset.mem_cons_self ..)) h'.1
lemma Deal.period {g:Goal P} {X:Type*}
  [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  {S:Table P X} {L} (h:Deal g t w L S):
  Period t.r Set.univ w L S.cut where
 cost _ _ hw _:=h.price (.box hw)
 cross _ _ _ _ u _ b lt act:=h.direct (.cross u b lt act)
 digit _ _ {_ _} _ ht lt hw:=h.direct (.digit ht lt hw)
 span {_ _ _ _ _ C f} test hs act _:=by
  have e:=inf_sup' (0 ≤ ·) S.cut
   (fun ha hb => ⟨ha.trans le_sup_left,h.models.sup ha hb⟩)
   hs (fun i => (C i).pole (f i)) (fun _ _ => FreqBox.pole_nonneg _ _)
  rw [← e.2]
  exact h.span (.test test hs act)
end CurveBSD.BSD.P2.Assembly
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H2
open CAT
open MeasureTheory ProbabilityTheory Filter Filter Topology
open scoped Real
section
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [FiniteArea X] [Zero X]
def Fog (x:X):Prop:=
 disp 0 x=gaussianReal 0 (dist 0 x^2).toNNReal
lemma HasDyadic.fog {s:Set X} (h:HasDyadic s) {x} (hx:x∈s):Fog x:=
 h.gaussian hx
end
namespace Fog
def mist (r:ℝ):ProbabilityMeasure ℝ:=
 ⟨gaussianReal 0 (r^2).toNNReal,inferInstance⟩
@[simp] lemma coe_mist (r:ℝ):
  (mist r:Measure ℝ)=gaussianReal 0 (r^2).toNNReal:=rfl
lemma sq_mist (r:ℝ) : ∫ x,x^2 ∂(mist r)=r^2:=by
 have e:=variance_fun_id_gaussianReal (μ:=0) (v:=(r^2).toNNReal)
 rwa [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal,
  Real.coe_toNNReal _ (sq_nonneg _),show (fun x:ℝ => (x-0)^2)=(fun x => x^2) from
   funext fun x => by rw [sub_zero]] at e
lemma charFun_mist (r t:ℝ):
  charFun (mist r:Measure ℝ) t=Complex.exp (-(r*(t:ℂ))^2/2):=by
 rw [coe_mist,charFun_gaussianReal,Real.coe_toNNReal _ (sq_nonneg _),
  Complex.ofReal_pow,Complex.ofReal_zero]
 congr 1; ring
lemma continuous_mist:Continuous mist:=by
 apply SeqContinuous.continuous
 intro r d hr
 refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
 simp only [Function.comp_apply,charFun_mist]
 exact ((((hr.ofReal.mul_const _).pow 2).neg).div_const _).cexp
lemma tendsto_charFun
  {μ:Measure ℝ} [IsProbabilityMeasure μ] {r:ℝ}
  (hm : ∫ x,x ∂μ=0) (hi:Integrable (fun x => x^2) μ)
  (hv : ∫ x,x^2 ∂μ=r^2) (t:ℝ):
  Tendsto (fun n:ℕ => charFun μ ((√n)⁻¹*t)^n) atTop
   (𝓝 (charFun (mist r:Measure ℝ) t)):=by
 rw [charFun_mist]
 rcases eq_or_ne r 0 with rfl | hr
 · rw [zero_pow (by decide)] at hv
   have h:=(integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg x) hi).mp hv
   have h1 (s:ℝ):charFun μ s=1:=by
    rw [charFun_apply]
    calc
     _ = ∫ _,(1:ℂ) ∂μ:=integral_congr_ae (h.mono fun x hx => by
      simp [sq_eq_zero_iff.mp hx])
     _=_:=by simp
   simp only [h1,one_pow,Complex.ofReal_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,neg_zero,zero_div,Complex.exp_zero]
   exact tendsto_const_nhds
 rw [← Complex.ofReal_mul]
 refine (tendsto_charFun_inv_sqrt_mul_pow (X:=fun x => r⁻¹*x) (P:=μ)
  (by fun_prop) (by rw [integral_const_mul,hm,mul_zero]) ?_ (r*t)).congr ?_
 · simp only [Pi.pow_apply,mul_pow]
   rw [integral_const_mul,hv, ← mul_pow,inv_mul_cancel₀ hr,one_pow]
 · intro n
   rw [charFun_map_mul,mul_left_comm,inv_mul_cancel_left₀ hr]
lemma tendsto_doubling
  (μ:ℕ → ProbabilityMeasure ℝ) {r:ℝ}
  (hm : ∫ x,x ∂(μ 0:Measure ℝ)=0)
  (hi:Integrable (fun x => x^2) (μ 0:Measure ℝ))
  (hv : ∫ x,x^2 ∂(μ 0:Measure ℝ)=r^2)
  (step : ∀ n (t:ℝ),charFun (μ (n+1)) t=charFun (μ n) ((√2)⁻¹*t)^2):
  Tendsto μ atTop (𝓝 (mist r)):=by
 refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
 refine ((tendsto_charFun hm hi hv t).comp
  (tendsto_pow_atTop_atTop_of_one_lt (by decide:(1:ℕ)<2))).congr fun n => ?_
 simp only [Function.comp_apply,Nat.cast_pow,Nat.cast_ofNat]
 induction n generalizing t with
 | zero => simp
 | succ n ih =>
   rw [step, ← ih,pow_succ,pow_succ,Real.sqrt_mul (by positivity),mul_inv,mul_assoc,
    pow_mul]
end Fog
open Fog
namespace Raw
def stateLaw {G:Rig} {V:Raw G} {A:G} (x:V.pt A):ProbabilityMeasure ℝ:=
 ⟨disp 0 x,disp_prob (V.mass_eq A) _ _⟩
variable {I:Type} [Nonempty I] {G:I → Rig}
 {l:Ultrafilter I} {X : ∀ i,Raw (G i)} {A:piRig G}
def Misty (l:Ultrafilter I) (X : ∀ i,Raw (G i)) (A:piRig G)
  (x : ∀ i,(X i).pt (A i)):Prop:=
 ∃ r:ℝ,Tendsto (fun i => dist 0 (x i)) l (𝓝 r) ∧
  Tendsto (fun i => stateLaw (x i)) l (𝓝 (mist r))
variable {x : ∀ i,(X i).pt (A i)}
lemma Misty.of_fog (hb:UL.Bd l 0 x) (hf : ∀ᶠ i in (l:Filter I),Fog (x i)):
  Misty l X A x:=by
 have h:=hb.tendsto.congr (fun i => dist_comm (x i) 0)
 exact ⟨_,h,((continuous_mist.tendsto _).comp h).congr'
  (hf.mono fun i hi => Subtype.ext hi.symm)⟩
lemma Misty.bd (h:Misty l X A x):UL.Bd l 0 x:=by
 obtain ⟨r,hd,_⟩:=h
 exact UL.bd_of_le hd (.of_forall fun i => (dist_comm ..).le)
lemma Sits.fog {p:(piAmbient l X).Region} {a:p.raw.pt A}
  (k:Sits a x) (h:Misty l X A x):
  Fog a:=by
 obtain ⟨r,hd,hm⟩:=h
 obtain rfl:=tendsto_nhds_unique hd (sits_zero.dist_lim k)
 change disp 0 a=(mist (dist 0 a):Measure ℝ)
 have hw:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm
 refine law_eq_of_weak_of_call (l:=(l:Filter I))
  (μ:=fun i => disp 0 (x i)) (ν:=disp 0 a) (ω:=(mist (dist 0 a):Measure ℝ))
  (fun i => disp_integrable 0 (x i)) (disp_integrable 0 a) (fun f => hw f) (fun t => ?_)
 simp only [disp_call]
 exact k.gap_lim (sits_zero.shift t)
lemma Misty.near (h:Misty l X A x):
  Near 0 (piMk l X (A:=A) x):=by
 have k:=seat_piMk h.bd
 obtain ⟨r,hd,hm⟩:=h
 exact seat_zero.rep.near_of_tendsto k.rep hm (.of_forall fun _ => rfl) (by
  rw [sq_mist]; exact hd.pow 2)
lemma Misty.sits (h:Misty l X A x):
  Sits (pack (A:=A) (piAmbient l X).tightRegion x) x:=
 sits_pack h.bd h.near
end Raw
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {a b c d:Coords σ} {u v:ℝ}
structure Test (F:Level) (a:Coords σ) where
 b:Coords σ
 M:Mat a b
 ok:Moderate σ F M
namespace Test
variable (A:Test F a)
def target (u:ℝ):ℝ:=(A.ok.up u).choose
lemma allowed (u):Allowed σ F (A.target u-u) A.M:=
 (A.ok.up u).choose_spec.2
def wireK (u:ℝ):Subobject (wire F a u):=
 kernelSubobject (feed F u (A.target u) A.M)
lemma kernel_eq_of_le {v'} (h:Allowed σ F (v-u) A.M) (le:v≤v'):
  kernelSubobject (feed F u v A.M)=kernelSubobject (feed F u v' A.M):=by
 have hv:Allowed σ F (v'-v) (1:Mat A.b A.b) := .one (sub_nonneg.mpr le)
 have e:(feed F u v A.M) ≫ feed F v v' (1:Mat A.b A.b)=feed F u v' A.M:=by
  rw [feed_comp h hv]; simp
 rw [← e,kernel_comp,kernel_eq_bot_iff.mpr (mono_feed hv .one),pull_bot]
lemma wireK_eq (h:Allowed σ F (v-u) A.M):
  A.wireK u=kernelSubobject (feed F u v A.M):=
 (le_total (A.target u) v).elim
  (A.kernel_eq_of_le (A.allowed u)) (fun k ↦ (A.kernel_eq_of_le h k).symm)
def k (u:ℝ):ℝ:=size (A.wireK u)
lemma k_zero:A.k 0=0:=by
 refine le_antisymm ((size_le_len _).trans ?_) (size_nonneg _)
 simp [len_wire]
lemma wireK_shift {p:Pole} (hp:Pin F p) (e:v-u=p.width):
  (A.wireK v).pull (feed F u v (scalar F a p))=A.wireK u:=by
 let s:=A.target u
 have h:Allowed σ F (s-u) A.M:=A.allowed u
 let t:=s+p.width
 have h':Allowed σ F (t-v) A.M:=h.mono (by unfold t; linarith)
 have et:t-s=p.width:=by unfold t; abel
 rw [wireK_eq _ h', ← kernel_comp,scalar_comm _ hp e et h,kernel_comp,
  kernel_eq_bot_iff.mpr (mono_feed (hp.at_gap _ et) (scalar_inj ..)),pull_bot]
 rfl
variable (w:World σ F)
def ker (u):Subobject (w.tape a u):=
 (A.wireK u).fmap w.inc
lemma size_ker (u):size (A.ker w u)=A.k u:=
 w.lenPres.size_fmap _
lemma ker_eq (h:Allowed σ F (v-u) A.M):
  A.ker w u=kernelSubobject (w.through u v A.M):=by
 rw [ker,wireK_eq _ h,fmap_kernel]
 rfl
lemma slide {p:Pole} (hp:Pin F p) (e:v-u=p.width):
  (A.ker w v).pull (w.slide a u v p)=A.ker w u:=by
 unfold ker World.slide World.through
 rw [← fmap_pull,wireK_shift _ hp e]
lemma through_le {N:Mat c a}
  (h:Allowed σ F (v-u) N) (hz : ∀ᶠ n in σ.f,A.M n*N n=0):
  imageSubobject (w.through u v N)≤A.ker w v:=by
 rw [ker_eq _ _ (A.allowed v),image_le_kernel_iff,World.through_comp _ h (A.allowed v)]
 exact (w.through_congr ((A.allowed v).comp h) (N:=0) hz).trans w.through_zero
def pre {N:Mat c a} (hN:Moderate σ F N):Test F c where
 b:=A.b
 M n:=A.M n*N n
 ok:=A.ok.mul hN
lemma ker_pre {N:Mat c a} (hN:Allowed σ F (v-u) N):
  (A.pre hN.moderate).ker w u=(A.ker w v).pull (w.through u v N):=by
 have h:Allowed σ F (A.target v-u) (A.pre hN.moderate).M:=(A.allowed v).comp hN
 rw [ker_eq _ _ h,ker_eq _ _ (A.allowed v),
  ← kernel_comp,World.through_comp _ hN (A.allowed v)]
 rfl
private lemma allows_two (A B:Test F a) (u):
  ∃ v,Allowed σ F (v-u) A.M∧Allowed σ F (v-u) B.M:=
 ⟨max (A.target u) (B.target u),(A.allowed u).mono (by gcongr; exact le_max_left ..),
  (B.allowed u).mono (by gcongr; exact le_max_right ..)⟩
lemma moderate_rows (B:Test F a):Moderate σ F (rows A.M B.M):=
 let ⟨_,h,k⟩:=allows_two A B 0
 (h.rows k).moderate
def both (B:Test F a):Test F a where
 b:=pair A.b B.b
 M:=rows A.M B.M
 ok:=A.moderate_rows B
lemma ker_lift {C:Type*} [Category* C] [Abelian C] {X Y Z:C} (s:BinSum Y Z)
  (f:X ⟶ Y) (g:X ⟶ Z):
  kernelSubobject (s.lift f g)=kernelSubobject f⊓kernelSubobject g:=by
 rw [← pull_bot, ← s.subobj_bot,BinSum.subobj_eq_pull,pull_inf,
  ← pull_comp, ← pull_comp,s.lift_fst,s.lift_snd,pull_bot,pull_bot]
lemma ker_both (B:Test F a) (u):
  (A.both B).ker w u=A.ker w u⊓B.ker w u:=by
 obtain ⟨v,h,k⟩:=allows_two A B u
 have h':Allowed σ F (v-u) (A.both B).M:=h.rows k
 rw [ker_eq _ _ h',ker_eq _ _ h,ker_eq _ _ k]
 change kernelSubobject (w.through _ _ (rows A.M B.M))=_
 rw [World.through_rows _ h k,ker_lift]
def full (F:Level) (a:Coords σ):Test F a:=⟨a,0, .zero⟩
def empty (F:Level) (a:Coords σ):Test F a:=
 ⟨a,1,(Allowed.one le_rfl).moderate⟩
lemma ker_full:(full F a).ker w u=⊤:=by
 rw [ker_eq _ _ (v:=u) (show Allowed _ _ _ _ from (Allowed.zero (A:=a) (B:=a)))]
 change kernelSubobject (w.through _ _ (0:Mat a a))=_
 rw [World.through_zero,kernelSubobject_zero]
lemma ker_empty:(empty F a).ker w u=⊥:=by
 have h:Allowed σ F (u-u) (empty F a).M:=Allowed.one (by simp)
 rw [ker_eq _ _ h]
 change kernelSubobject (w.through _ _ (1:Mat a a))=_
 rw [World.through_one,kernel_eq_bot_iff]
 infer_instance
end BSD.P2.Primary.Test
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level} {a c:Coords σ}
namespace Test
open CountCat
variable (A:Test F a) {s t:ℝ}
private lemma centered (I:Index) (z:(wire F a t).Test I) (hz:In z (A.wireK t)):
  ∃ x:Lists I a,z=roomRead a F _ I x ∧
   ∀ᶠ n in σ.f, ∀ i,(A.M n).mulVec (x n i)=0 ∧
    ∀ j,Exact σ F (t•Pole.H) n (x n i j):=by
 obtain ⟨x,hx,rfl⟩:=roomRead_surj (valH _) z
 unfold wireK feed at hz
 rw [in_kernel_roomMap (valH _) (valH _) (A.allowed t).mb hx] at hz
 obtain ⟨g,hg,hg'⟩:=pairs_center (hz.and (BB.pairs_exact a hx (valH _)))
 have hy:BB σ F (t•Pole.H) (center g x):=
  Bound.of_exact (hg'.mono fun _ h _ ↦ (h _).2 _)
 refine ⟨_, ?_,hg'⟩
 exact (roomRead_eq (valH _) hx hy).mpr (cost_sub_center hg x)
private abbrev asCols {I:Index} {K:Type} (x:Lists I a K):
  ∀ n,Matrix (a n) (I n) K:=
 fun n ↦ Matrix.of fun i j ↦ x n j i
variable {I:Index}
private lemma asCols_allowed {x:Lists I a} (hx:
  ∀ᶠ n in σ.f, ∀ i j,Exact σ F (t•Pole.H) n (x n i j)):
  Allowed σ F t (asCols x):=by
 constructor
 · exact Bound.of_exact (hx.mono fun _ h _ ↦ h _ _)
 · filter_upwards [hx] with n hn i j
   apply isIntegral_of_abs_le_one
   intro v hv
   change v.abs (x n j i)≤_
   refine ((hn j i).2 v).trans ?_
   simp [Pole.H_inl,hv]
private lemma residue {J L M:Type} [Finite J]
  [AddCommGroup L] [AddCommGroup M] [Module.Free ℤ L] [Module.Finite ℤ L]
  (g:L →+ M) (z:J → L) {D:ℕ} (hd:0<D):
  ∃ y:J → L,(∀ i, ∃ j,D•g (y i)=g (z i)-g (z j)) ∧
   Nat.card (Set.range (g∘z))≤D^Module.finrank ℤ L*Nat.card (Set.range (g∘y)):=by
 let Q:=L ⧸ (nsmulAddMonoidHom D).range
 have card:Nat.card Q=_:=AddSubgroup.index_range_nsmul L D
 have:Finite Q:=Nat.finite_of_card_ne_zero (card.symm ▸ pow_ne_zero _ hd.ne')
 let r (i:J):Q:=z i
 let p (i:Set.range r):=i.2.choose
 have h (i:J) : ∃ l,D•g l=g (z i)-g (z (p (Set.rangeFactorization r i))):=by
  let c:=Set.rangeFactorization r i
  have e:r (p c)=r i:=c.2.choose_spec
  obtain ⟨l,hl⟩:=QuotientAddGroup.eq_iff_sub_mem.mp e.symm
  exact ⟨l,by rw [← map_nsmul,show D•l=_ from hl,map_sub]⟩
 choose y hy using h
 refine ⟨y,fun i ↦ ⟨_,hy i⟩, ?_⟩
 rw [← card, ← Nat.card_prod]
 let w (v:Set.range (g∘z)):=v.2.choose
 refine Nat.card_le_card_of_injective (fun v ↦ (r (w v),⟨_,w v,rfl⟩)) ?_
 intro v v' e
 obtain ⟨er,ey⟩:=Prod.mk.inj e
 have ep:Set.rangeFactorization r (w v)=Set.rangeFactorization r (w v'):=
  Subtype.ext er
 have yg:g (y (w v))=g (y (w v')):=congrArg Subtype.val ey
 have ez (t:Set.range (g∘z)):(t:M) =
   D•g (y (w t))+g (z (p (Set.rangeFactorization r (w t)))):=by
  rw [hy,sub_add_cancel]
  exact t.2.choose_spec.symm
 exact Subtype.ext (by rw [ez v,ez v',ep,yg])
private lemma rank_bound {J B:Type} [Fintype J] [Fintype B] (x:J → B → F):
  Module.finrank ℤ (Submodule.span ℤ (Set.range x)) ≤
  F.degree*(Matrix.of (fun b i ↦ (x i b:Qbar))).rank:=by
 let M:=Matrix.of (fun b i ↦ x i b)
 change _≤F.degree*(M.map (algebraMap F Qbar)).rank
 rw [Linear.rank_map,Matrix.rank_eq_finrank_span_cols]
 have:=Module.Finite.span_of_finite ℤ (Set.finite_range x)
 have:Module.Flat ℤ ℚ:=IsLocalization.flat _ (nonZeroDivisors ℤ)
 rw [← Submodule.finrank_span_eq_finrank_span ℤ ℚ]
 let U:=Submodule.span F (Set.range x)
 change _≤F.degree*Module.finrank F U
 rw [show F.degree*Module.finrank F U =
  Module.finrank ℚ (U.restrictScalars ℚ) from Module.finrank_mul_finrank ℚ F U]
 exact Submodule.finrank_mono <| Submodule.span_le.mpr fun _ h ↦ Submodule.subset_span h
private abbrev divisor (σ:Scale) (δ:ℝ) (n):=2*modulus (σ.k n) δ
private lemma half {n} {y:F} {z z':Qbar}
  (I:IsIntegral ℤ (y:Qbar))
  (e:divisor σ (t-s) n•(y:Qbar)=z-z')
  (hz:Exact σ F (t•Pole.H) n z) (hz':Exact σ F (t•Pole.H) n z'):
  Exact σ F (s•Pole.H) n (y:Qbar):=by
 refine ⟨y.2,fun v ↦ ?_⟩
 by_cases h:v.IsArch; swap
 · simpa [Pole.H_inl,h] using AbsPlace.abs_le_one h I
 simp only [Pole.smul_apply,Pole.H_inl,h, ↓reduceIte,mul_one]
 let D:=divisor σ (t-s) n
 refine le_of_mul_le_mul_left ?_ (show (0:ℝ)<D from
  Nat.cast_pos.mpr (Nat.mul_pos (by decide) (NeZero.pos _)))
 calc
  _=v.abs (z-z'):=by rw [← e,nsmul_eq_mul,map_mul,h.abs_natCast]
  _≤v.abs z+v.abs z':=by simpa using v.abs.sub_le z 0 z'
  _≤2*σ.rad n t:=by
   simpa [two_mul,Pole.H_inl,h] using add_le_add (hz.2 v) (hz'.2 v)
  _=2*σ.rad n (t-s)*σ.rad n s:=by
   rw [mul_assoc, ← Scale.rad_add,sub_add_cancel]
  _ ≤ ↑D*σ.rad n s:=by
   unfold D divisor
   have:=σ.rad_pos n s
   push_cast
   gcongr
   exact rad_le_modulus ..
private abbrev solves (t:ℝ) (n) (x:a n → Qbar):=
 (A.M n).mulVec x=0 ∧ ∀ j,Exact σ F (t•Pole.H) n (x j)
private lemma reduce {n} {x:Lists I a} {r}
  (hx : ∀ i,A.solves t n (x n i)) (hr:(asCols x n).rank≤r) (s:ℝ):
  ∃ y:I n → _,(∀ i,A.solves s n (y i)) ∧
   (Set.range (x n)).ncard≤divisor σ (t-s) n^(F.degree*r)*(Set.range y).ncard:=by
 have hd:0<divisor σ (t-s) n:=Nat.mul_pos (by decide) (NeZero.pos _)
 let b (i) (j):F:=⟨_,((hx i).2 j).1⟩
 let L:=Submodule.span ℤ (Set.range b)
 have:Module.Finite ℤ L:=Module.Finite.span_of_finite ℤ (Set.finite_range b)
 let g:L →+ (a n → Qbar):=
  ⟨⟨fun v j ↦ v.val j,rfl⟩,fun _ _ ↦ rfl⟩
 obtain ⟨y,hy,hc⟩:=residue g (fun i ↦ ⟨b i,Submodule.subset_span ⟨_,rfl⟩⟩) hd
 refine ⟨_, ?_,le_trans hc (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hd <|
  (rank_bound b).trans (Nat.mul_le_mul_left _ hr)))⟩
 intro i
 obtain ⟨k,e⟩:=hy i
 change divisor _ _ _•g (y i)=x n i-x n k at e
 constructor
 · have:divisor σ (t-s) n•(A.M n).mulVec (g (y i))=0:=by
    rw [← Matrix.mulVec_smul,e,Matrix.mulVec_sub,(hx i).1,(hx k).1,sub_self]
   exact (smul_eq_zero.mp this).resolve_left hd.ne'
 intro j
 refine half (y:=(y i).val j) ?_ (congrFun e j) ((hx i).2 j) ((hx k).2 j)
 refine Submodule.span_induction (p:=fun v _ ↦ IsIntegral ℤ (v j:Qbar))
  ?_ ?_ ?_ ?_ (y i).2
 · rintro _ ⟨l,rfl⟩
   refine isIntegral_of_abs_le_one fun v hv ↦ ((hx l).2 j |>.2 v).trans ?_
   simp [Pole.H_inl,hv]
 · exact isIntegral_zero
 · exact fun _ _ _ _ hp hq ↦ hp.add hq
 · exact fun c _ _ hp ↦ IsIntegral.smul c hp
private lemma residue_rate (F:Level) (c:Coords σ) {δ:ℝ} (hδ:0≤δ):
  rate σ (fun n ↦ divisor σ δ n^(F.degree*c.card n)) =
   ENNReal.ofReal (cap F c*δ):=by
 apply rate_of_tendsto
 have h:=((tendsto_const_nhds (x:=Real.log 2)).div_atTop σ.k_real).add (limit_modulus σ δ)
 rw [zero_add,posPart_of_nonneg hδ] at h
 refine ((c.tendsto.mul_const (F.degree:ℝ)).mul h).congr (fun n ↦ ?_)
 have hk:(σ.k n:ℝ)≠0:=Nat.cast_ne_zero.mpr (σ.k_pos n).ne'
 unfold divisor
 rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
  Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne _))]
 field_simp
private lemma count_le (h:s≤t)
  {x:Lists I a}
  (hx : ∀ᶠ n in σ.f, ∀ i,A.solves t n (x n i))
  (rk : ∀ᶠ n in σ.f,(asCols x n).rank≤c.card n):
  Reduced.charge (roomRead a F (t•Pole.H) I x) ≤
   ENNReal.ofReal (cap F c*(t-s)+A.k s):=by
 have hs:=sub_nonneg.mpr h
 have hb:BB σ F (t•Pole.H) x:=
  Bound.of_exact (hx.mono fun _ hn _ ↦ (hn _).2 _)
 choose! y hy he using fun n ↦ (A.reduce (x:=x) (n:=n) (t:=t) (r:=c.card n) · · s)
 have hy':=(hx.and rk).mono (fun n hn ↦ hy n hn.1 hn.2)
 have hyb:BB σ F (s•Pole.H) y:=
  Bound.of_exact (hy'.mono fun _ hn _ ↦ (hn _).2 _)
 have hi:In (roomRead a F _ I y) (A.wireK s):=by
  unfold wireK feed
  rw [in_kernel_roomMap (valH _) (valH _) (A.allowed s).mb hyb]
  filter_upwards [(pairs_tendsto ..).eventually hy'] with r hr
  rw [delta,Matrix.mulVec_sub,(hr _).1,(hr _).1,sub_self]
 rw [charge_roomRead (valH _) hb,k,
  ENNReal.ofReal_add (mul_nonneg (cap_nonneg ..) hs) (size_nonneg _),
  ← residue_rate F c hs]
 refine le_trans (rate_mono ((hx.and rk).mono fun n hn ↦ he n hn.1 hn.2)) ?_
 refine (rate_mul_le ..).trans (add_le_add le_rfl ?_)
 exact (charge_roomRead (valH _) hyb).symm.le.trans hi.charge_le
lemma increment (h:s≤t) {M:Mat c a} (hi:Inj σ M):
  ∃ (b:Coords σ) (N:Mat b a),
   Allowed σ F t N ∧
   (∀ᶠ n in σ.f,A.M n*N n=0) ∧
   Inj σ (cols M N) ∧
   A.k t-A.k s≤cap F (pair c b)*(t-s):=by
 obtain ⟨J,z,hz,hq⟩:=exists_charge (A.wireK t)
 obtain ⟨x,rfl,hx⟩:=A.centered J z hz
 have he:=hx.mono fun _ hn i ↦ (hn i).2
 obtain ⟨b,f,hj,rk⟩:=hi.extend (asCols x)
 refine ⟨b,_,?_,?_,hj,?_⟩
 · exact (asCols_allowed he).of_entries (.of_forall fun n i j ↦ .inr ⟨i,f n j,rfl⟩)
 · filter_upwards [hx] with n hn
   ext i j
   exact congrFun (hn (f n j)).1 i
 · have hc:=A.count_le h hx rk
   rw [hq] at hc
   exact sub_le_iff_le_add.mpr ((ENNReal.ofReal_le_ofReal_iff <| add_nonneg
    (mul_nonneg (cap_nonneg ..) (sub_nonneg.mpr h)) (size_nonneg _)).mp hc)
end BSD.P2.Primary.Test
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {a b c d:Coords σ} {u v:ℝ}
structure Mark (F:Level) (p:Pole):Prop where
 nn:0≤p
 anc:p.IsAnchor
 lvl:p.AtLevel F
namespace Test
section
variable (A:Test F a) (w:World σ F)
private structure Row (p:Pole) (W:ℝ) where
 b:Coords σ
 M:Mat b a
 ok:Allowed σ F W M
 ind:Inj σ M
 S (v:ℝ):Subobject (w.tape b v)
 X (v:ℝ):Subobject (w.tape a v)
 sub v:X v≤A.ker w v
 maps v:
  (S v).push (w.through v (v+W) M)=(X v).push (w.widen a v (v+W))
 agree:size (S W⊓w.anchor b W p)=size (S (W-p.width))
private def Keeps {p W} (r:Row A w p W) (δ t v:ℝ):=
 A.k (min t v)+cap F r.b*(v-t)⁺ ≤ size (r.S v)+cap F r.b*δ
private def State (p:Pole) (W δ t:ℝ):=
 ∃ r:Row A w p W,Keeps A w r δ t W∧Keeps A w r δ t (W-p.width)
end
variable (A:Test F a) (w:World σ F) [w.Good]
variable {p:Pole} (hp:Mark F p)
variable {W δ t t':ℝ} (hW:p.width≤W)
include hp hW
omit [w.Good] in
private lemma state_zero (δ):State A w p W δ 0:=by
 have hw:=(Pole.width_nonneg hp.nn).trans hW
 let r:Row A w p W:={
  b:=noCoords σ
  M:=0
  ok:=Allowed.zero
  ind:=Inj.empty _
  S:=fun _ ↦ ⊥
  X:=fun _ ↦ ⊥
  sub:=fun _ ↦ bot_le
  maps:=fun _ ↦ by simp
  agree:=by rw [bot_inf_eq,size_bot,size_bot]
 }
 have h (v) (hv:0≤v):Keeps A w r δ 0 v:=by
  simp [Keeps,r,min_eq_left hv,cap_no,k_zero]
 exact ⟨r,h W hw,h _ (sub_nonneg.mpr hW)⟩
omit hp hW [w.Good] in
private lemma size_range (c:Coords σ) (ht:0≤t) (v:ℝ):
  size (imageSubobject (w.widen c (v-t) v))=cap F c*(v-t)⁺ := by
 have:=w.mono_widen c (sub_le_self v ht)
 rw [size_imageSubobject,rk_of_mono,World.len_tape]
omit hW in
private lemma agree_range (c:Coords σ) (ht:0≤t) (ht':t≤W):
  size (imageSubobject (w.widen c (W-t) W)⊓w.anchor c W p) =
   size (imageSubobject (w.widen c (W-p.width-t) (W-p.width))):=by
 have h₀:=sub_nonneg.mpr ht'
 have h₁:=sub_le_self W ht
 have:=w.mono_widen c h₁
 rw [size_range _ c ht, ← push_pull,size_push_of_mono,w.pull_widen_anchor c h₀ h₁,
  w.size_anchor c h₀ hp.nn hp.anc hp.lvl,sub_right_comm]
omit hp hW in
private lemma step_arith (k:ℝ → ℝ)
  {v m n y:ℝ}
  (h:t≤t') (hd:t'-t≤δ) (cross:t'≤v∨v≤t)
  (hn:0≤n) (bound:k t'-k t≤(m+n)*(t'-t))
  (old:k (min t v)+m*(v-t)⁺ ≤ y+m*δ):
  k (min t' v)+(m+n)*(v-t')⁺ ≤ y+n*(v-t')⁺ + (m+n)*δ:=by
 obtain h₁|h₂:=cross
 · have h₂:=h.trans h₁
   rw [min_eq_left h₂,posPart_of_nonneg (sub_nonneg.mpr h₂)] at old
   rw [min_eq_left h₁,posPart_of_nonneg (sub_nonneg.mpr h₁)]
   linarith [mul_le_mul_of_nonneg_left hd hn]
 · have h₁:=h₂.trans h
   rw [min_eq_right h₂,posPart_of_nonpos (sub_nonpos.mpr h₂)] at old
   rw [min_eq_right h₁,posPart_of_nonpos (sub_nonpos.mpr h₁)]
   linarith [mul_nonneg hn ((sub_nonneg.mpr h).trans hd)]
private lemma state_step
  (h:t≤t') (hd:t'-t≤δ) (ht:0≤t') (ht':t'≤W)
  (cross:t'≤W-p.width∨W-p.width≤t)
  (s:State A w p W δ t):
  State A w p W δ t':=by
 have hw:=(Pole.width_nonneg hp.nn).trans hW
 obtain ⟨r,hk,hr⟩:=s
 obtain ⟨c,N,hN,hz,hi,bound⟩:=A.increment h r.ind
 have hNW:=hN.mono ht'
 have hsmall (v):Allowed σ F (v-(v-t')) N:=hN.mono (by simp)
 let r':Row A w p W:={
  b:=pair r.b c
  M:=cols r.M N
  ok:=r.ok.cols hNW
  ind:=hi
  S v:=(w.binTape _ _ _).subobj (r.S v) (imageSubobject (w.widen c (v-t') v))
  X v:=r.X v⊔imageSubobject (w.through (v-t') v N)
  sub v:=sup_le (r.sub v) (A.through_le w (hsmall v) hz)
  maps v:=by
   have hab:W≤(v+W)-v:=by simp
   have hw':v≤v+W:=by simpa
   rw [w.push_binTape (r.ok.mono hab) (hNW.mono hab),r.maps,push_sup]
   congr 1
   rw [← push_top, ← push_comp,w.widen_through (sub_le_self v ht) (hNW.mono hab),
    ← push_top, ← push_comp,w.through_widen (hsmall v) hw']
  agree:=by
   rw [← w.binTape_anchor hw,inf_bin,size_bin,size_bin,r.agree,agree_range w hp c ht ht']
 }
 rw [cap_pair] at bound
 have g (v) (hc:t'≤v∨v≤t) (ok:Keeps A w r δ t v):Keeps A w r' δ t' v:=by
  dsimp only [Keeps,r']
  rw [size_bin,cap_pair,size_range w c ht]
  exact step_arith A.k h hd hc (cap_nonneg ..) bound ok
 exact ⟨r',g _ (.inl ht') hk,g _ cross hr⟩
omit hp hW in
private lemma march (P:ℝ → Prop) (hd:0<δ)
  {u v:ℝ} (huv:u≤v) (start:P u)
  (step : ∀ s t, u ≤ s → s ≤ t → t ≤ v → t-s ≤ δ → P s → P t) :
  P v:=by
 have g (n:ℕ):P (min (u+n*δ) v):=by
  induction n with
  | zero => simpa [huv] using start
  | succ n ih =>
    push_cast
    refine step _ _ (le_min (le_add_of_nonneg_right (by positivity)) huv)
     (min_le_min (by linarith) le_rfl) (min_le_right ..) ?_ ih
    rcases le_total (u+n*δ) v with h|h
    · rw [min_eq_left h]
      linarith [min_le_left (u+(n+1)*δ) v]
    · rw [min_eq_right h]
      linarith [min_le_right (u+(n+1)*δ) v]
 obtain ⟨n,hn⟩:=exists_nat_gt ((v-u)/δ)
 have:v≤u+n*δ:=by linarith [(div_lt_iff₀ hd).mp hn]
 simpa only [min_eq_right this] using g n
private lemma state_end (hd:0<δ):State A w p W δ W:=by
 have h₀:=sub_nonneg.mpr hW
 have h₁:=sub_le_self W (Pole.width_nonneg hp.nn)
 refine march _ hd h₁ (march _ hd h₀ (state_zero A w hp hW _) ?_) ?_
 · intro s t hs h ht gap
   exact state_step A w hp hW h gap (hs.trans h) (ht.trans h₁) (.inl ht)
 · intro s t hs h ht gap
   exact state_step A w hp hW h gap ((h₀.trans hs).trans h) ht (.inr hs)
lemma size_inf_anchor:
  size (A.ker w W⊓w.anchor a W p)=size (A.ker w (W-p.width)):=by
 have hw:=(Pole.width_nonneg hp.nn).trans hW
 let R:=W-p.width
 let B:=w.anchor a W p
 let S:={x:Subobject (w.tape a W)×Subobject (w.tape a R) |
  size (x.1⊓B)=size x.2}
 have hc:IsClosed S:=
  isClosed_eq
   (continuous_size.comp (continuous_fst.inf continuous_const))
   (continuous_size.comp continuous_snd)
 change (A.ker w W,A.ker w R)∈S
 rw [← hc.closure_eq,Metric.mem_closure_iff]
 intro ε hε
 obtain ⟨d,hd,hε⟩ : ∃ d:ℝ,0<d∧cap F a*d<ε:=by
  have:=cap_nonneg F a
  refine ⟨ε/(cap F a+1),by positivity, ?_⟩
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith
 obtain ⟨r,hk,hr⟩:=state_end A w hp hW hd
 have hle (v):v≤v+W:=le_add_of_nonneg_right hw
 have ok (v):Allowed σ F ((v+W)-v) r.M:=r.ok.mono (by simp)
 have mono1 (v):=w.mono_through (ok v) r.ind
 have mono2 (v):=w.mono_widen a (hle v)
 have sz (v):size (r.X v)=size (r.S v):=by
  rw [← size_push_of_mono (w.widen _ _ (v+W)), ← r.maps,size_push_of_mono]
 refine ⟨(r.X W,r.X R), ?_, ?_⟩
 · change size (r.X W⊓w.anchor a W p)=size (r.X R)
   unfold R
   rw [sz, ← r.agree, ← size_push_of_mono (w.widen _ _ (W+W)),
    ← w.pull_widen_anchor a hw (hle W),push_inf_pull,
    ← r.maps, ← push_inf_pull,w.pull_anchor hw (hle _) (ok _) r.ind,size_push_of_mono]
 · rw [Prod.dist_eq,max_lt_iff]
   have g (v) (hv:v≤W) (h:Keeps A w r d W v):
     dist (A.ker w v) (r.X v)<ε:=by
    unfold Keeps at h
    rw [min_eq_right hv,posPart_of_nonpos (sub_nonpos.mpr hv),mul_zero,add_zero] at h
    rw [dist_eq_size_sub (r.sub v),size_ker,sz]
    exact ((sub_le_iff_le_add'.mpr h).trans (mul_le_mul_of_nonneg_right
     (r.ind.cap_le F) hd.le)).trans_lt hε
   exact ⟨g W le_rfl hk,g R (sub_le_self W (Pole.width_nonneg hp.nn)) hr⟩
end BSD.P2.Primary.Test
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {a b c d:Coords σ} {u v:ℝ}
lemma push_fst_kernel {C:Type*} [Category* C] [Abelian C] [Length C]
  {X Y Z:C} (s:BinSum X Y) (f:X ⟶ Z) (g:Y ⟶ Z)
  (U:Subobject X) (V:Subobject Y):
  ((s.subobj U V)⊓kernelSubobject (s.desc f g)).push s.fst =
   U⊓(V.push g).pull f:=by
 let k:=kernelSubobject (s.desc f g)
 let x:=U.push s.inl
 let y:=V.push s.inr
 have mod:y⊔((x⊔y)⊓k)=y⊔(x⊓(k⊔y)):=by
  rw [inf_comm _ k, ← sup_inf_assoc_of_le _ le_sup_right,sup_comm y k,
   ← sup_inf_assoc_of_le _ le_sup_right,inf_comm,sup_comm x]
 have pull:k⊔y=(V.push g).pull (s.desc f g):=by
  rw [show k⊔y=((y.push (s.desc f g)).pull _) from (pull_push ..).symm]
  unfold y
  rw [← push_comp,s.inr_desc]
 have drop (t):(y⊔t).push s.fst=t.push s.fst:=by
  simp [push_sup,y, ← push_comp]
 change ((x⊔y)⊓k).push _=_
 rw [← drop,mod,drop,pull]
 unfold x
 rw [← push_inf_pull, ← push_comp,s.inl_fst,push_id, ← pull_comp,s.inl_desc]
structure Formula (F:Level) (a:Coords σ) where
 c:Coords σ
 test:Test F c
 f:Mat c a
 ok:Allowed σ F 0 f
namespace Formula
variable (x y:Formula F a) (z:Formula F d) (w:World σ F)
lemma ok_self:Allowed σ F (u-u) x.f:=by simpa using x.ok
def base (u:ℝ) (p:Pole):Subobject (w.tape x.c u):=
 x.test.ker w u⊓w.anchor x.c u p
def read (u:ℝ) (p:Pole):Subobject (w.tape a u):=
 (x.base w u p).push (w.through u u x.f)
def kernel (A:Test F a):Formula F a:=⟨a,A,1,.one le_rfl⟩
lemma read_kernel (A:Test F a) (u p):
  (kernel A).read w u p=A.ker w u⊓w.anchor a u p:=by
 unfold kernel read base
 rw [World.through_one,push_id]
def all (F:Level) (a:Coords σ):=kernel (Test.full F a)
def zero (F:Level) (a:Coords σ):=kernel (Test.empty F a)
variable {p:Pole}
lemma read_all:(all F a).read w u p=w.anchor a u p:=by
 rw [all,read_kernel,Test.ker_full,top_inf_eq]
lemma read_zero:(zero F a).read w u p=⊥:=by
 rw [zero,read_kernel,Test.ker_empty,bot_inf_eq]
variable [w.Good]
lemma read_le (h:0≤u):x.read w u p≤w.anchor a u p:=
 push_le_iff_le_pull.mpr (inf_le_right.trans (w.le_pull_anchor h le_rfl x.ok_self p))
section
variable (hp:Mark F p) (hu:p.width≤u)
def hidden:Test F x.c:=
 Test.both ⟨a,x.f,x.ok.moderate⟩ x.test
omit [w.Good] in
lemma ker_hidden (u:ℝ):
  x.hidden.ker w u=kernelSubobject (w.through u u x.f)⊓x.test.ker w u:=by
 rw [hidden,Test.ker_both,Test.ker_eq _ _ (v:=u) x.ok_self]
include hp hu
lemma size_eq:
  size (x.read w u p)=size (x.read w (u-p.width) 0):=by
 unfold read base
 rw [w.anchor_zero,inf_top_eq]
 have h:=size_inf_add_size_push (w.through u u x.f) (x.base w u p)
 unfold base at h
 have h':=size_inf_add_size_push (w.through _ (u-p.width) x.f) (x.test.ker w (u-p.width))
 rw [inf_comm, ← inf_assoc, ← ker_hidden,x.hidden.size_inf_anchor w hp hu,
  x.test.size_inf_anchor w hp hu] at h
 rw [inf_comm, ← ker_hidden] at h'
 exact add_left_cancel (h.trans h'.symm)
end
def cross:Test F (pair x.c z.c):=
 (x.test.pre (alFst (b:=z.c) (u:=0)).moderate).both
  (z.test.pre (alSnd (u:=0)).moderate)
lemma base_cross (h:0≤u):
  (x.cross z).ker w u⊓w.anchor (pair x.c z.c) u p =
   (w.binTape x.c z.c u).subobj (x.base w u p) (z.base w u p):=by
 unfold base
 rw [← inf_bin,w.binTape_anchor h,BinSum.subobj_eq_pull]
 unfold cross
 rw [Test.ker_both,Test.ker_pre _ _ (alFst (u:=u)),Test.ker_pre _ _ (alSnd (u:=u))]
abbrev join:Formula F a:=
 ⟨_,x.cross y,cols x.f y.f,x.ok.cols y.ok⟩
lemma read_join (h:0≤u):
  (x.join y).read w u p=x.read w u p⊔y.read w u p:=by
 unfold read join base
 rw [base_cross _ _ _ h]
 exact w.push_binTape x.ok_self y.ok_self _ _
variable {M:Mat a b} {N:Mat d b}
abbrev matched (ok : ∃ s,Allowed σ F s M∧Allowed σ F s N):Formula F a where
 c:=pair x.c z.c
 test:=(x.cross z).both {
  b:=b
  M:=cols (fun n ↦ M n*x.f n) (fun n ↦ N n*z.f n)
  ok:=by
   obtain ⟨s,h,k⟩:=ok
   have hM:Allowed σ F (s-0) M:=by simpa
   have hN:Allowed σ F (s-0) N:=by simpa
   exact ((hM.comp x.ok_self).cols (hN.comp z.ok_self)).moderate
 }
 f:=cols x.f 0
 ok:=x.ok.cols .zero
lemma read_matched (h:0≤u) (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (v-u) N):
  (x.matched z ⟨_,hM,hN⟩).read w u p =
   x.read w u p ⊓
    (((z.read w u p).push (w.through u v N)).pull (w.through u v M)):=by
 let s:=w.binTape x.c z.c u
 let m:=w.through u u x.f ≫ w.through u v M
 let n:=w.through u u z.f ≫ w.through u v N
 have xm:=hM.comp (x.ok_self (u:=u))
 have yn:=hN.comp (z.ok_self (u:=u))
 have hb:(x.matched z ⟨_,hM,hN⟩).base w u p =
   s.subobj (x.base w u p) (z.base w u p)⊓kernelSubobject (s.desc m n):=by
  rw [← base_cross _ _ _ h]
  unfold base matched m n
  rw [w.through_comp x.ok_self hM,w.through_comp z.ok_self hN, ← w.through_cols xm yn]
  rw [Test.ker_both,inf_right_comm]
  congr 1
  exact Test.ker_eq _ _ (xm.cols yn)
 have eq:w.through u u (x.matched z ⟨_,hM,hN⟩).f=s.fst ≫ w.through u u x.f:=by
  change w.through _ _ (cols x.f _)=_
  rw [World.through_cols _ x.ok_self .zero,World.through_zero]
  simp [BinSum.desc,s]
 rw [read,hb,eq,push_comp,push_fst_kernel]
 unfold m n
 rw [pull_comp,push_comp,push_inf_pull]
 rfl
def meet:Formula F a:=
 x.matched y (M:=(1:Mat a a)) (N:=1)
  ⟨_,Allowed.one le_rfl,Allowed.one le_rfl⟩
lemma read_meet (h:0≤u):
  (x.meet y).read w u p=x.read w u p⊓y.read w u p:=by
 have i:Allowed σ F (u-u) (1:Mat a a) := .one (by simp)
 rw [meet,read_matched _ _ _ h i i,World.through_one,push_id,pull_id]
lemma exists_pin (a:Coords σ) {d:Pole} (hd:Pin F d):
  ∃ x:Formula F a, ∀ (u:ℝ) (_:0≤u) (p:Pole),
   x.read w u p=w.pin a u d⊓w.anchor a u p:=by
 obtain ⟨q,hq,he,h⟩:=Pin.fresh F hd.nn hd.width
 refine ⟨(all F a).matched (all F a) ⟨_,(hq.allowed a).mono he.le,hd.allowed a⟩, ?_⟩
 intro u hu p
 let v:=u+d.width
 have huv:u≤v:=le_add_of_nonneg_right hd.width
 have ed:v-u=d.width:=by simp [v]
 have eq:=ed.trans he.symm
 rw [read_matched _ _ _ hu (hq.at_gap a eq) (hd.at_gap a ed),read_all]
 change w.anchor a u p ⊓
  pull (w.slide a u v q) ((w.anchor a u p).push (w.slide a u v d))=_
 have aq:(w.anchor a v p).pull (w.slide a u v q)=w.anchor a u p:=
  w.pull_anchor hu huv (hq.at_gap _ eq) (scalar_inj ..) _
 have ad:(w.anchor a v p).pull (w.slide a u v d)=w.anchor a u p:=
  w.pull_anchor hu huv (hd.at_gap _ ed) (scalar_inj ..) _
 have pin:(w.pin a v d).pull (w.slide a u v q)=w.pin a u d:=by
  have:=w.mono_slide a hq eq
  apply push_injective (w.slide a u v q)
  rw [push_pull,w.image_slide _ hq eq,w.push_slide_pin _ hq hd eq,
   ← w.pin_sup _ hq hd,h]
 have e:(w.anchor a u p).push (w.slide a u v d)=w.pin a v d⊓w.anchor a v p:=by
  rw [← ad,push_pull,w.image_slide _ hd ed]
 rw [e,pull_inf,pin,aq,inf_comm,inf_assoc,inf_idem]
variable {δ:ℝ}
omit [w.Good] in
private lemma flat (hu:u≤0) (s t:Subobject (w.tape a u)):s≤t:=by
 have h:s=⊥:=by
  rw [← size_eq_zero]
  refine le_antisymm ((size_le_len _).trans ?_) (size_nonneg _)
  rw [w.len_tape,posPart_of_nonpos hu,mul_zero]
 rw [h]
 exact bot_le
lemma exists_widen (a:Coords σ) (hd:0≤δ):
  ∃ z:Formula F a, ∀ (u v:ℝ),v-u=δ → 0≤v → ∀ p,
   z.read w v p=(w.anchor a u p).push (w.widen a u v):=by
 have hp:Pin F (δ•Pole.H):=⟨smul_nonneg hd Pole.H_nonneg,valH _⟩
 have esc:scalar F a (δ•Pole.H)=1:=by
  funext n
  simp [scalar,balance_zero]
 obtain ⟨z,hz⟩:=exists_pin w a hp
 refine ⟨z, ?_⟩
 intro u v e hv p
 rw [hz _ hv, ← w.image_slide a hp (by simpa using e),World.slide,esc, ← push_pull]
 congr 1
 rcases le_total u 0 with h|h
 · exact le_antisymm (flat w h ..) (flat w h ..)
 exact w.pull_widen_anchor a h (by linarith) p
lemma exists_image (hd:0≤δ) (h:Allowed σ F δ N):
  ∃ z:Formula F b, ∀ (u v:ℝ),v-u=δ → 0≤v → ∀ p,
   z.read w v p=(w.anchor d u p).push (w.through u v N):=by
 obtain ⟨y,hy⟩:=exists_widen w d hd
 refine ⟨(all F b).matched y ⟨_,Allowed.one hd,h⟩, ?_⟩
 intro u v e hv p
 have uv:u≤v:=by linarith
 have ht:v≤v+δ:=by linarith
 have h1:Allowed σ F (v+δ-v) (1:Mat b b) := .one (by linarith)
 have h2:Allowed σ F (v+δ-v) N:=h.mono (by linarith)
 have h3:Allowed σ F (v-u) N:=h.mono (by linarith)
 have:=w.mono_widen b ht
 rw [read_matched _ _ _ hv h1 h2,read_all,hy u v e hv p, ← push_comp,w.widen_through uv h2,
  ← w.through_widen h3 ht,push_comp]
 rw [show w.through v (v+δ) (1:Mat b b)=w.widen b v (v+δ) from rfl,
  pull_push_of_mono,inf_eq_right,push_le_iff_le_pull]
 rcases le_total u 0 with hu|hu
 · exact flat w hu ..
 exact w.le_pull_anchor hu uv h3 p
end BSD.P2.Primary.Formula
end CurveBSD
end
namespace CurveBSD
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
namespace Signal
variable {X:Type}
def inc (C:Chord X):Signal X:=
 Finsupp.single C.tip 1-Finsupp.single C.base 1
lemma inc_apply_zero {C:Chord X} {x} (l:x≠C.base) (r:x≠C.tip):inc C x=0:=by
 simp [inc,l.symm,r.symm]
open Finsupp (linearCombination)
lemma inc_eval (C:Chord X) (f:X → ℝ):
  linearCombination ℝ f (inc C)=f C.tip-f C.base:=by
 simp [inc,Finsupp.linearCombination_single]
variable [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {α:Type} [Fintype α]
lemma comm (u v:Signal X):cov u v=cov v u:=by
 simp only [cov,Finsupp.sum,mul_sum]
 rw [sum_comm]
 exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ by rw [inf_comm,mul_left_comm]))
lemma lin (u v:Signal X):
  cov u v=linearCombination ℝ (fun x ↦
   linearCombination ℝ (fun y ↦ size (x⊓y)/size (⊤:X)) v) u:=by
 simp only [cov,Finsupp.linearCombination_apply,smul_eq_mul]
lemma left (k:α → ℝ) (u:α → Signal X) (v:Signal X):
  cov (∑ i,k i•u i) v = ∑ i,k i*cov (u i) v:=by
 simp only [lin,map_sum,map_smul,smul_eq_mul]
lemma right (u:Signal X) (k:α → ℝ) (v:α → Signal X):
  cov u (∑ i,k i•v i) = ∑ i,k i*cov u (v i):=by
 rw [comm,left]
 exact sum_congr rfl (fun _ _ ↦ by rw [comm])
variable {C D:Chord X}
lemma inc_self (h:C.base≤C.tip):
  cov (inc C) (inc C)=C.len/size (⊤:X):=by
 rw [lin,inc_eval,inc_eval,inc_eval,inf_idem,inf_idem,
   inf_eq_right.mpr h,inf_eq_left.mpr h,sub_self,sub_zero,← sub_div]
 rfl
lemma inc_before (h:C.base≤C.tip) (k:D.base≤D.tip) (e:C.tip≤D.base):
  cov (inc C) (inc D)=0:=by
 rw [lin,inc_eval,inc_eval,inc_eval,inf_eq_left.mpr (e.trans k),inf_eq_left.mpr e,
  inf_eq_left.mpr (h.trans (e.trans k)),inf_eq_left.mpr (h.trans e)]
 ring
lemma inc_apart (h:C.base≤C.tip) (k:D.base≤D.tip) (e:C.Apart D):
  cov (inc C) (inc D)=0:=by
 rcases e with e|e
 · exact inc_before h k e
 rw [comm]; exact inc_before k h e
variable [CompleteSpace X]
lemma against_lin (u:Signal X) (f:Score X):
  against u f=linearCombination ℝ (fun x ↦ charge f x/size (⊤:X)) u:=by
 rw [Finsupp.linearCombination_apply]; rfl
lemma against_sum (k:α → ℝ) (u:α → Signal X) (f:Score X):
  against (∑ i,k i•u i) f = ∑ i,k i*against (u i) f:=by
 simp only [against_lin,map_sum,map_smul,smul_eq_mul]
lemma against_inc (len:0<C.len) (f:Score X):
  against (inc C) f=C.value f*(C.len/size (⊤:X)):=by
 rw [against_lin,inc_eval,← sub_div,← mul_div_assoc,Chord.value_mul len]
end Signal
namespace Mesh
variable [LinearOrder ι] [Fintype ι]
structure Pulse (M:Mesh r) where
 path:M.Pixel → M.Trail
 mask:M.Pixel → Prop
 scale:ℝ
namespace Pulse
variable {M:Mesh r} {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X]
 [LengthLattice X] (u:M.Pulse) (V:Venue r I X) (s:Stage r) (P:M.Scheme s)
def cell (x):=(u.path x).chord V s
def weight (x):=u.scale*(ind (u.mask x)*M.ξ x.1)
def signal:Signal X:=
 ∑ x,u.weight x•Signal.inc (u.cell V s x)
lemma weight_zero {x} (h : ¬ u.mask x):u.weight x=0:=by
 simp [weight,ind_no h]
lemma congr {v:M.Pulse} (hm:u.mask=v.mask) (hs:u.scale=v.scale)
  (ht : ∀ x,u.mask x → u.path x=v.path x):
  u.signal V s=v.signal V s:=by
 refine sum_congr rfl (fun x _ ↦ ?_)
 by_cases h:u.mask x
 · rw [cell,cell,ht x h,weight,weight,hm,hs]
 · rw [u.weight_zero h,v.weight_zero (by rwa [← hm]),zero_smul,zero_smul]
variable [M.Sharp]
structure OK (e:Seed r) (p:Page (M.game s P)):Prop where
 pixel (x):(u.path x).pixel=x
 used (x):u.mask x → M.Used s P e p (u.path x)
variable {u s P} {e:Seed r} {p:Page (M.game s P)}
lemma OK.support (h:u.OK s P e p):
  (u.signal V s).support⊆M.cuts s P e V p:=by
 intro a m; by_contra k
 apply (Finsupp.mem_support_iff.mp m)
 rw [signal,Finsupp.finsetSum_apply]
 apply sum_eq_zero; intro x _
 by_cases y:u.mask x
 · have z:Signal.inc (u.cell V s x) a=0:=
    Signal.inc_apply_zero
     (fun eq ↦ k ((M.mem_cuts s P e V).mpr ⟨_,h.used _ y,Or.inl eq⟩))
     (fun eq ↦ k ((M.mem_cuts s P e V).mpr ⟨_,h.used _ y,Or.inr eq⟩))
   rw [Finsupp.smul_apply,z,smul_zero]
 · rw [u.weight_zero y,zero_smul]; rfl
variable [CompleteSpace X]
omit [M.Sharp] in
private lemma ratio {t:M.Trail} (h:t.OK s):
  (t.chord V s).len/size (⊤:X)=M.vol s:=by
 rw [h.len V,mul_div_cancel_left₀ _ V.good.mass.ne']
lemma OK.against_eq (h:u.OK s P e p) (f:Score X):
  against (u.signal V s) f =
   u.scale*(2*s.V) *
    𝔼 x,ind (u.mask x)*M.ξ x.1*(u.cell V s x).value f:=by
 rw [signal,Signal.against_sum,mul_assoc,← M.vol_sum,mul_sum,mul_sum]
 refine sum_congr rfl (fun x _ ↦ ?_)
 by_cases y:u.mask x
 · have g:=(h.used x y).ok
   rw [cell,Signal.against_inc (show 0<((u.path x).chord V s).len from g.node_len_pos V initial_univ),ratio V g,weight]; ring
 simp only [u.weight_zero y,ind_no y,zero_mul,mul_zero]
lemma OK.cov_eq (h:u.OK s P e p) {v:M.Pulse} (k:v.OK s P e p)
  (A:M.Pixel → Prop)
  (matchup : ∀ x,u.mask x∧v.mask x∧u.path x=v.path x ↔ A x):
  cov (u.signal V s) (v.signal V s) =
   u.scale*v.scale*(2*s.V)*𝔼 x,ind (A x)*(M.ξ x.1)^2:=by
 rw [signal,signal,Signal.left,mul_assoc,← M.vol_sum,mul_sum,mul_sum]
 refine sum_congr rfl (fun x _ ↦ ?_)
 by_cases hu:u.mask x
 swap
 · rw [u.weight_zero hu,ind_no (fun a ↦ hu ((matchup x).mpr a).1)]
   ring
 have sep (y) (hy:v.mask y) (ne:u.path x≠v.path y):
   cov (Signal.inc (u.cell V s x)) (Signal.inc (v.cell V s y))=0:=
  Signal.inc_apart ((h.used x hu).ok.le V) ((k.used y hy).ok.le V)
   (((h.used x hu).pair (k.used y hy)).apart V (h.used x hu).ok (k.used y hy).ok ne)
 rw [Signal.right,sum_eq_single_of_mem x (mem_univ _)]
 · by_cases hv:v.mask x
   swap
   · rw [v.weight_zero hv,ind_no (fun a ↦ hv ((matchup x).mpr a).2.1)]
     ring
   obtain eq|ne:=eq_or_ne (u.path x) (v.path x)
   · have g:=(k.used x hv).ok
     rw [cell,cell,eq,Signal.inc_self (g.le V),ratio V g,weight,weight,
      ind_yes hu,ind_yes hv,ind_yes ((matchup x).mp ⟨hu,hv,eq⟩)]
     ring
   rw [sep x hv ne,ind_no (fun a ↦ ne ((matchup x).mpr a).2.2)]
   ring
 · intro y _ ne
   by_cases m:v.mask y
   · rw [sep y m,mul_zero]
     intro eq; apply ne
     exact (k.pixel y).symm.trans ((congrArg Trail.pixel eq.symm).trans (h.pixel x))
   · rw [v.weight_zero m,zero_mul]
lemma OK.zero (h:u.OK s P e p) {v:M.Pulse} (k:v.OK s P e p)
  (sep : ∀ x,u.mask x → v.mask x → u.path x≠v.path x):
  cov (u.signal V s) (v.signal V s)=0:=by
 rw [h.cov_eq V k (fun _ ↦ False)]
 · simp [ind]
 · exact fun x ↦ iff_false_intro (fun m ↦ sep x m.1 m.2.1 m.2.2)
end Pulse
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
namespace Mesh
variable [LinearOrder ι] [Fintype ι] {I:P2.Primary.Ink ι} {X:Type}
 [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 (M:Mesh r) [M.Sharp] (V:Venue r I X) (s:Stage r) (P:M.Scheme s)
 (e:Seed r) (p:Page (M.game s P))
def intercept:=M.gain s*((1-r.ε)/2)
def reader (c:r.Cell):M.Pulse where
 path:=M.target s P e p
 mask:=M.Band p.bin c
 scale:=(M.σ s)⁻¹
def pilotPulse:M.Pulse where
 path:=M.target s P e p
 mask:=M.Pilot
 scale:=1
def sounder (i) (a:(M.game s P i).Seat):M.Pulse where
 path:=M.test s P e p i a
 mask:=M.Mask s P p i a
 scale:=s.T/M.σ s
def scene:Script s.race (M.game s P) X where
 cuts:=M.cuts s P e V p
 read c:=(M.reader s P e p c).signal V s
 pilot:=(M.pilotPulse s P e p).signal V s
 probe i a:=(M.sounder s P e p i a).signal V s
lemma reader_ok (c):(M.reader s P e p c).OK s P e p:=
 ⟨fun _ ↦ rfl,fun _ _ ↦ M.used_target s P e p _⟩
lemma pilot_ok:(M.pilotPulse s P e p).OK s P e p:=
 ⟨fun _ ↦ rfl,fun _ _ ↦ M.used_target s P e p _⟩
lemma sounder_ok (i a):(M.sounder s P e p i a).OK s P e p:=
 ⟨fun _ ↦ rfl,fun _ h ↦ Mask.used e h⟩
def issue:Issue s.race X where
 g:=M.game s P
 slope:=M.slope s
 gain:=M.gain s
 intercept:=M.intercept s
 Seed:=Seed r
 sample e wins b c:=M.sample V s ⟨M.labels s P e wins,b,c⟩
 script e p:=M.scene V s P e p
variable [CompleteSpace X]
lemma read_pair (b c:r.Cell):
  cov ((M.scene V s P e p).read b) ((M.scene V s P e p).read c) =
   1 - |r.center p.bin b-r.center p.bin c| := by
 refine ((M.reader_ok s P e p b).cov_eq V (M.reader_ok s P e p c)
  (fun x ↦ M.Band p.bin b x∧M.Band p.bin c x)
   (fun _ ↦ by simp [reader])).trans ?_
 rw [M.e_band_pair]
 simp only [reader]
 field_simp [(M.σ_pos s).ne']
 rw [M.σ_sq]
 ring
lemma pilot_var:cov (M.scene V s P e p).pilot (M.scene V s P e p).pilot≤1:=by
 refine le_of_eq_of_le ((M.pilot_ok s P e p).cov_eq V (M.pilot_ok s P e p)
  M.Pilot (fun _ ↦ by simp [pilotPulse])) ?_
 simp only [pilotPulse,one_mul]
 have hv:s.V≤r.ε^2:=by
  rw [Round.Ok.V_eq]
  exact le_trans (mul_le_of_le_one_right (M.ok.v_pos ..).le
   (prod_le_one₀ (fun _ _ ↦ (M.ok.v_pos ..).le)
    (fun _ _ ↦ (M.ok.v_le ..).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)))) (M.ok.v_le ..)
 apply le_trans (mul_le_of_le_one_right (by linarith [M.ok.V_pos s]) ?_)
 · nlinarith [r.ε_pos,r.ε_le]
 exact expect_le univ_nonempty fun _ _ ↦ le_trans (mul_le_of_le_one_left (sq_nonneg _) (ind_le _))
  (pow_le_one₀ (M.ξ_nonneg _) (M.ξ_le _))
lemma pilot_read (c:r.Cell):
  s.T*cov (M.scene V s P e p).pilot ((M.scene V s P e p).read c) =
   M.intercept s+M.gain s*r.center p.bin c:=by
 rw [Signal.comm]
 have h:=(M.reader_ok s P e p c).cov_eq V (M.pilot_ok s P e p)
  (fun x ↦ M.Band p.bin c x∧M.Pilot x)
  (fun _ ↦ by simp [pilotPulse,reader])
 dsimp only [scene]
 rw [h,M.e_band_pilot,intercept,gain]
 simp only [reader,pilotPulse]; ring
lemma probe_var (i a) (h:a≤(p.wins i).1):
  cov ((M.scene V s P e p).probe i a) ((M.scene V s P e p).probe i a) =
   2*(M.game s P i).info a:=by
 refine ((M.sounder_ok s P e p i a).cov_eq V (M.sounder_ok s P e p i a)
  (M.Probe s P p.bin i a)
  (fun _ ↦ by simp [sounder,Mask,h])).trans ?_
 erw [M.e_power,Game.info,M.price_eq s P i a p.bin]
 simp only [sounder]
 field_simp [(M.σ_pos s).ne',M.ν_pos.ne']
 rw [M.σ_sq]
 ring
lemma probe_pair {i j:WithBot ι} {a b}
  (hne:(⟨i,a⟩:Σ i,(M.game s P i).Seat)≠⟨j,b⟩):
  cov ((M.scene V s P e p).probe i a) ((M.scene V s P e p).probe j b)=0:=
 (M.sounder_ok s P e p i a).zero V (M.sounder_ok s P e p j b)
  (fun _ h k ↦ Mask.separate e h k hne)
lemma probe_pilot_signal (i a):
  cov ((M.scene V s P e p).probe i a) (M.scene V s P e p).pilot=0:=
 (M.sounder_ok s P e p i a).zero V (M.pilot_ok s P e p)
  (fun _ h k ↦ (h.2.not_pilot k).elim)
lemma probe_read (i a) (c:r.Cell):
  s.T*cov ((M.scene V s P e p).probe i a) ((M.scene V s P e p).read c) =
   if (p.slip i).active a then 2*(M.game s P i).info a else 0:=by
 split
 · rename_i hit
   rw [← M.probe_var V s P e p i a ((p.slip i).seat_of_active hit).le]
   dsimp only [scene]
   let h:=M.sounder_ok s P e p i a
   rw [h.cov_eq V (M.reader_ok s P e p c) (M.Mask s P p i a)
      (fun _ ↦ ⟨And.left,fun m ↦ ⟨m,m.2.band c,(m.target e).mpr hit⟩⟩),
     h.cov_eq V h (M.Mask s P p i a) (fun _ ↦ by simp [sounder])]
   simp only [sounder,reader]; ring
 · rename_i miss
   exact mul_eq_zero_of_right _ ((M.sounder_ok s P e p i a).zero V (M.reader_ok s P e p c)
    (fun _ h _ k ↦ miss ((Mask.target e h).mp k)))
def endChord (x):=(M.target s P e p x).chord V s
lemma end_le (x):(M.endChord V s P e p x).base≤(M.endChord V s P e p x).tip:=
 (M.used_target s P e p x).ok.le V
lemma end_len (x):0<(M.endChord V s P e p x).len:=
 (M.used_target s P e p x).ok.node_len_pos V initial_univ
def selected (c:r.Cell):Address r:=⟨M.labels s P e p.wins,p.bin,c⟩
lemma end_exchange {x c} (h:M.Band p.bin c x):
  (M.endChord V s P e p x).tip ≤
   (M.endChord V s P e p x).base⊔M.rect V s (M.selected s P e p c) x.1:=
 (M.used_target s P e p x).ok.exchange V (M.targets s P e p x)
  (V.blob s (M.selected s P e p c)).paint (fun _ ↦ rfl)
  _ (M.corner_cube s x.1) (fun _ ↦ rfl) h
lemma end_value {x c} (h:M.Band p.bin c x):
  (M.σ s)⁻¹*M.ξ x.1 ≤
   (M.endChord V s P e p x).value (M.sample V s (M.selected s P e p c)):=by
 have n:=inv_nonneg.mpr (M.σ_pos s).le
 rw [sample,Chord.value_scale _ _ n]
 apply mul_le_mul_of_nonneg_left _ n
 exact Chord.le_value (M.end_le ..) (M.end_len ..) (M.snapshot_bounded ..)
  ((M.end_exchange V s P e p h).trans (sup_le_sup_left (M.rect_le ..) _))
lemma read_against (c:r.Cell) (f):
  against ((M.scene V s P e p).read c) f =
   (M.σ s)⁻¹*(2*s.V) *
    𝔼 x,ind (M.Band p.bin c x)*M.ξ x.1*(M.endChord V s P e p x).value f:=
 (M.reader_ok s P e p c).against_eq V f
lemma witness (c:r.Cell):
  1≤against ((M.scene V s P e p).read c) (M.sample V s (M.selected s P e p c)):=by
 rw [M.read_against]
 have sig:=M.σ_pos s
 have hv:=M.ok.V_pos s
 calc
  _=(M.σ s)⁻¹*(2*s.V)*((M.σ s)⁻¹ *
    𝔼 x,ind (M.Band p.bin c x)*(M.ξ x.1)^2):=by
     rw [M.e_band p.bin c (fun y ↦ (M.ξ y)^2), ← ν]
     field_simp
     rw [M.σ_sq]
  _≤_:=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   rw [mul_expect]
   apply expect_le_expect; intro x _
   by_cases h:M.Band p.bin c x
   · rw [ind_yes h,one_mul,one_mul,sq,mul_left_comm]
     exact mul_le_mul_of_nonneg_left (M.end_value V s P e p h) (M.ξ_nonneg _)
   simp [ind_no h]
lemma Q_eq (c:r.Cell) (f):
  (M.scene V s P e p).Q (M.slope s) c f =
   (2/M.μ) *
    𝔼 x,ind (M.Band p.bin c x)*M.ξ x.1*(M.endChord V s P e p x).value f:=by
 have:=M.σ_pos s
 have:=M.ok.V_pos s
 have:=M.μ_pos
 erw [Script.Q,M.read_against,slope,m]; field_simp
lemma Q_mono (c:r.Cell) {f g:Score X}
  (hf:f.Bounded) (hg:g.Bounded) (h:f≤g):
  (M.scene V s P e p).Q (M.slope s) c f≤(M.scene V s P e p).Q (M.slope s) c g:=by
 rw [M.Q_eq,M.Q_eq]
 refine mul_le_mul_of_nonneg_left (expect_le_expect (fun x _ ↦ ?_))
  (div_nonneg (by norm_num) M.μ_pos.le)
 exact mul_le_mul_of_nonneg_left (Chord.value_mono (M.end_le ..) hf hg h)
  (mul_nonneg (ind_nonneg _) (M.ξ_nonneg _))
lemma Q_shift (c:r.Cell) {f:Score X} (hf:f.Bounded) (a):
  (M.scene V s P e p).Q (M.slope s) c (f.shift a) =
   (M.scene V s P e p).Q (M.slope s) c f+a:=by
 rw [M.Q_eq,M.Q_eq]
 simp_rw [Chord.value_shift (M.end_len V s P e p _) hf,mul_add,expect_add_distrib]
 rw [← expect_mul,M.e_band_ξ]
 have:=M.μ_pos
 field_simp
lemma Q_scale (c:r.Cell) (f:Score X) {a:ℝ} (ha:0≤a):
  (M.scene V s P e p).Q (M.slope s) c (f.scale a) =
   a*(M.scene V s P e p).Q (M.slope s) c f:=by
 rw [M.Q_eq,M.Q_eq,mul_left_comm a]
 congr 1
 rw [mul_expect]
 exact expect_congr rfl (fun x _ ↦ by rw [Chord.value_scale _ _ ha,mul_left_comm])
lemma Q_const (c:r.Cell) (a:ℝ):
  (M.scene V s P e p).Q (M.slope s) c (Score.const a)=a:=by
 rw [M.Q_eq]
 simp_rw [Chord.value_const (M.end_len V s P e p _)]
 rw [← expect_mul,M.e_band_ξ]
 have:=M.μ_pos
 field_simp
lemma Q_bound (c:r.Cell) {f:Score X} (h:UnitCost f):
  (M.scene V s P e p).Q (M.slope s) c f≤1:=by
 rw [← M.Q_const V s P e p c 1]
 exact M.Q_mono V s P e p c h.bounded ⟨1,1,le_rfl,le_rfl⟩ h.one
lemma scene_ok:(M.scene V s P e p).OK p (fun c ↦ M.sample V s (M.selected s P e p c))
  (M.slope s) (M.gain s) (M.intercept s) where
 chain:=M.chain s P e V p
 read_support c:=(M.reader_ok s P e p c).support V
 pilot_support:=(M.pilot_ok s P e p).support V
 probe_support i a:=(M.sounder_ok s P e p i a).support V
 read_pair:=M.read_pair V s P e p
 witness_le:=M.witness V s P e p
 q_mono c:=M.Q_mono V s P e p c
 q_shift c:=M.Q_shift V s P e p c
 q_scale c:=M.Q_scale V s P e p c _
 pilot_var:=M.pilot_var V s P e p
 pilot_read:=M.pilot_read V s P e p
 probe_var:=M.probe_var V s P e p
 probe_pair:=M.probe_pair V s P e p
 probe_pilot:=M.probe_pilot_signal V s P e p
 probe_read:=M.probe_read V s P e p
lemma issue_ok {Accept:Score X → Prop} {δ:ℝ}
  (h : ∀ a,Approximate (M.sample V s a) Accept δ):
  (M.issue V s P).OK Accept δ r.slack where
 ready:=M.ready s P
 slope_pos:=M.slope_pos s
 slope_rate:=M.slope_rate s
 gain:=M.gain_ge s
 sample _ _ _ _:=h _
 script e p:=M.scene_ok V s P e p
 pilot e x y hx:=(M.pilotPulse s P e x).congr V s (v:=M.pilotPulse s P e y) rfl rfl
  (fun _ ↦ M.target_pilot s P e hx)
 probe e x y i a hx hy hb past play:=by
  have m:=M.mask_congr s P i a hx hy hb
  exact (M.sounder s P e x i a).congr V s (v:=M.sounder s P e y i a) m rfl
   (fun z hz ↦ M.test_congr s P e hz (by rw [← m]; exact hz) hb past play)
end Mesh
end BSD.H.Restrict.Geo
end CurveBSD
end
