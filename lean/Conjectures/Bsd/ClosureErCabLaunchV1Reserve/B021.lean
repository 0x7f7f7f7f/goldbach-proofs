import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B020
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog

-- OAI.NumberTheory.RankCircuits.Lens.Cover
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace StencilCover
private theorem cuts (P:ℝ→ℝ→Prop) (self:∀ x,P x x)
   (trans:∀ x y z,P x y→P y z→P x z)
   (s:Finset ℝ) {l r:ℝ} (lr:l≤ r)
   (step:∀ x y,l≤ x→x < y→y≤ r →
     (∀ z∈s,z≤ x ∨ y≤ z)→P x y):
   P l r:=by
 induction s using Finset.induction_on generalizing l r with
 | empty =>
   rcases lr.eq_or_lt with rfl|h
   · exact self _
   · exact step l r le_rfl h le_rfl (by simp)
 | @insert a s _ ih =>
   have aux (b c:ℝ) (lb:l≤ b) (bc:b≤ c) (cr:c≤ r)
       (h:a≤ b ∨ c≤ a):P b c:=by
     refine ih bc fun x y bx xy yc safe =>
       step x y (lb.trans bx) xy (yc.trans cr) ?_
     intro z hz
     rcases Finset.mem_insert.mp hz with rfl|hz
     · exact h.imp (·.trans bx) (yc.trans ·)
     · exact safe z hz
   by_cases h:a≤ l ∨ r≤ a
   · exact aux l r le_rfl lr le_rfl h
   · push Not at h
     exact trans l a r
       (aux l a le_rfl h.1.le h.2.le (.inr le_rfl))
       (aux a r h.1.le h.2.le le_rfl (.inl le_rfl))
private def cap (F:ℝ→ℝ) (a b x:ℝ):=F (min b (max a x))
private theorem cap_step (F:ℝ→ℝ) {x y q a b:ℝ} (xq:x < q) (qy:q < y)
   (_ab:a≤ b) (ha:a≤ x ∨ y≤ a) (hb:b≤ x ∨ y≤ b):
   cap F a b y-cap F a b x=if a≤ q∧q≤ b then F y-F x else 0:=by
 unfold cap
 split
 · rw [show min b (max a y)=y by (first|linarith|nlinarith|ring|positivity|grind),show min b (max a x)=x by (first|linarith|nlinarith|ring|positivity|grind)]
 · rename_i h
   have:q < a ∨ b < q:=by simpa only [not_and_or,not_le] using h
   rw [show min b (max a y)=min b (max a x) by (first|linarith|nlinarith|ring|positivity|grind),sub_self]
private theorem cap_full (F:ℝ→ℝ) {l r a b:ℝ} (la:l≤ a) (ab:a≤ b) (br:b≤ r):
   cap F a b r-cap F a b l=F b-F a:=by
 rw [cap,cap,show min b (max a r)=b by (first|linarith|nlinarith|ring|positivity|grind),show min b (max a l)=a by (first|linarith|nlinarith|ring|positivity|grind)]
private theorem finite {ι:Type} (S:Finset ι) (a b w:ι→ℝ) (F:ℝ→ℝ)
   (l c d r lo hi:ℝ) (lc:l≤ c) (cd:c≤ d) (dr:d≤ r)
   (ok:∀ i∈S,l≤ a i∧a i≤ b i∧b i≤ r∧0≤ w i)
   (mono:∀ x y,l≤ x→x≤ y→y≤ r→F x≤ F y)
   (low:∀ q,c < q→q < d→lo≤ ∑ i∈S with a i≤ q∧q≤ b i,w i)
   (high:∀ q,l < q→q < r→(∑ i∈S with a i≤ q∧q≤ b i,w i)≤ hi):
   lo*(F d-F c)≤ ∑ i∈S,w i*(F (b i)-F (a i)) ∧
   (∑ i∈S,w i*(F (b i)-F (a i)))≤ hi*(F r-F l):=by
 let G (t:ℝ):=∑ i∈S,w i*cap F (a i) (b i) t
 have gap (x y:ℝ):
     G y-G x=∑ i∈S,w i*(cap F (a i) (b i) y-cap F (a i) (b i) x):=by
   simp only [G,mul_sub,Finset.sum_sub_distrib]
 have full:G r-G l=∑ i∈S,w i*(F (b i)-F (a i)):=by
   rw [gap]
   refine Finset.sum_congr rfl fun i h=>?_
   obtain ⟨la,ab,br,_⟩:=ok i h
   rw [cap_full F la ab br]
 rw [← full,← cap_full F lc cd dr]
 refine cuts (fun x y =>
     lo*(cap F c d y-cap F c d x)≤ G y-G x ∧
     G y-G x≤ hi*(F y-F x)) (by simp) ?_
   (insert c (insert d (S.image a ∪ S.image b))) (by (first|linarith|nlinarith|ring|positivity|grind)) ?_
 · intro x y z h k
   constructor <;> (first|linarith|nlinarith|ring|positivity|grind)
 intro x y lx xy yr safe
 obtain ⟨q,xq,qy⟩:=exists_between xy
 have pos:=sub_nonneg.mpr (mono x y lx xy.le yr)
 have step:G y-G x=(∑ i∈S with a i≤ q∧q≤ b i,w i)*(F y-F x):=by
   rw [gap,Finset.sum_mul,Finset.sum_filter]
   refine Finset.sum_congr rfl fun i h=>?_
   rw [cap_step F xq qy (ok i h).2.1
     (safe (a i) (by simp;exact .inr (.inr (.inl ⟨i,h,rfl⟩))))
     (safe (b i) (by simp;exact .inr (.inr (.inr ⟨i,h,rfl⟩))))]
   split <;> simp
 have sc:=safe c (by simp)
 have sd:=safe d (by simp)
 rw [step,cap_step F xq qy cd sc sd]
 refine ⟨?_,mul_le_mul_of_nonneg_right (high q (by (first|linarith|nlinarith|ring|positivity|grind)) (by (first|linarith|nlinarith|ring|positivity|grind))) pos⟩
 split
 · exact mul_le_mul_of_nonneg_right (low q (by (first|linarith|nlinarith|ring|positivity|grind)) (by (first|linarith|nlinarith|ring|positivity|grind))) pos
 · rw [mul_zero]
   exact mul_nonneg (Finset.sum_nonneg fun i h=>(ok i (Finset.mem_filter.mp h).1).2.2.2) pos
abbrev fiber {I:NSA.Obj} (S:HFinset I) (a b:I→(fixed ℝ)) (q:(fixed ℝ)):HFinset I:=
 HFinset.filter (opack fun i=>truthData (a i≤ q∧q≤ b i)) S
theorem packed {A B:NSA.Obj} (f:A→B) (h:∀ i,opack f i=f i):
   IsInternal f:=⟨_,(funext h).symm⟩
open ShelfModel in
private theorem cover_at {I:NSA.Obj.{0}} (S:HFinset I) (a b w:Arr I (fixed ℝ))
   (F:Arr (fixed ℝ) (fixed ℝ))
   (l c d r lo hi:(fixed ℝ)) (lc:l≤ c) (cd:c≤ d) (dr:d≤ r)
   (ok:∀ i∈S,l≤ a i∧a i≤ b i∧b i≤ r∧0≤ w i)
   (mono:∀ x y,l≤ x→x≤ y→y≤ r→F x≤ F y)
   (low:∀ q,c < q→q < d→lo≤ hsumOn (fiber S a b q) w)
   (high:∀ q,l < q→q < r→hsumOn (fiber S a b q) w≤ hi)
   {j:Stage} {T:Sample→Type} (hI:Rep j I T)
   {s:∀ i,Finset (T i)} (hs:Rep j S s)
   {A B W:∀ i,T i→ℝ} (ha:Rep j a A) (hb:Rep j b B) (hw:Rep j w W)
   {f:Sample→ℝ→ℝ} (hf:Rep j F f)
   {L C D R U V:Sample→ℝ} (hl:Rep j l L) (hc:Rep j c C)
   (hd:Rep j d D) (hr:Rep j r R) (hu:Rep j lo U) (hv:Rep j hi V):
   let v:=hsumOn S (fun i=>w i*(F (b i)-F (a i)))
   lo*(F d-F c)≤ v∧v≤ hi*(F r-F l):=by
 classical
 have E:=rep_std j ℝ
 have ok':Tr j (∀ i∈S,l≤ a i∧a i≤ b i∧b i≤ r∧0≤ w i)
     (fun k=>∀ i∈s k,L k≤ A k i∧A k i≤ B k i∧B k i≤ R k∧0≤ W k i):=by
   refine tr_all _ _ _ _ hI fun i u y h=>?_
   have x:=rep_ieval (hI.reidx u) (E.reidx u) (ha.reidx u) h
   have z:=rep_ieval (hI.reidx u) (E.reidx u) (hb.reidx u) h
   have v:=rep_ieval (hI.reidx u) (E.reidx u) (hw.reidx u) h
   exact tr_arrow _ _ _ _ (HFinset.rep_mem (hI.reidx u) (hs.reidx u) h)
     (tr_and _ _ _ _ (ple (hl.reidx u) x) (tr_and _ _ _ _ (ple x z)
       (tr_and _ _ _ _ (ple z (hr.reidx u)) (ple (pz _) v))))
 have mo:Tr j (∀ x y,l≤ x→x≤ y→y≤ r→F x≤ F y)
     (fun k=>∀ x y,L k≤ x→x≤ y→y≤ R k→f k x≤ f k y):=by
   refine tr_all _ _ _ _ E fun x u _ hx=>tr_all _ _ _ _ (E.reidx u) fun y v _ hy=>?_
   have e:=(E.reidx u).reidx v
   have g:=(hf.reidx u).reidx v
   exact tr_arrow _ _ _ _ (ple ((hl.reidx u).reidx v) (hx.reidx v))
     (tr_arrow _ _ _ _ (ple (hx.reidx v) hy)
       (tr_arrow _ _ _ _ (ple hy ((hr.reidx u).reidx v))
         (ple (rep_ieval e e g (hx.reidx v)) (rep_ieval e e g hy))))
 let val (k:Sample) (q:ℝ):=
   (FMeasure.count ((s k).filter fun i=>A k i≤ q∧q≤ B k i)).eval (W k)
 have slice (q:Hy ℝ) (u:Reidx j) (y:Sample→ℝ) (h:Rep u.stage q y):
     Rep u.stage (hsumOn (fiber S a b q) w) (fun i=>val (u i) (y i)):=by
   have t:=hI.reidx u
   have e:=E.reidx u
   have p:Rep u.stage (opack fun i=>truthData (a i≤ q∧q≤ b i))
       (fun k i=>A (u k) i≤ y k∧y k≤ B (u k) i):=by
     refine opack_rep _ _ _ _ _ _ t (rep_std _ Prop) fun i v _ hi'=>?_
     have t':=t.reidx v
     have e':=e.reidx v
     exact rep_truthData _ _ (tr_and _ _ _ _
       (ple (rep_ieval t' e' ((ha.reidx u).reidx v) hi') (h.reidx v))
       (ple (h.reidx v) (rep_ieval t' e' ((hb.reidx u).reidx v) hi')))
   have sel:Rep u.stage (fiber S a b q)
       (fun k=>(s (u k)).filter fun i=>A (u k) i≤ y k∧y k≤ B (u k) i):=by
     convert HFinset.rep_filter t p (hs.reidx u) using 1
     funext k
     apply Finset.ext
     intro i
     simp only [Finset.mem_filter]
   exact rep_heval t (HMeasure.rep_count t sel)
     w (fun i=>W (u i)) (fun _ v _ k =>
       rep_ieval (t.reidx v) (e.reidx v) ((hw.reidx u).reidx v) k)
 have low':Tr j (∀ q,c < q→q < d→lo≤ hsumOn (fiber S a b q) w)
     (fun k=>∀ q,C k < q→q < D k→U k≤ val k q):=by
   refine tr_all _ _ _ _ E fun q u y h=>?_
   exact tr_arrow _ _ _ _ (plt (hc.reidx u) h)
     (tr_arrow _ _ _ _ (plt h (hd.reidx u)) (ple (hu.reidx u) (slice q u y h)))
 have high':Tr j (∀ q,l < q→q < r→hsumOn (fiber S a b q) w≤ hi)
     (fun k=>∀ q,L k < q→q < R k→val k q≤ V k):=by
   refine tr_all _ _ _ _ E fun q u y h=>?_
   exact tr_arrow _ _ _ _ (plt (hl.reidx u) h)
     (tr_arrow _ _ _ _ (plt h (hr.reidx u)) (ple (slice q u y h) (hv.reidx u)))
 have z:=rep_heval hI (HMeasure.rep_count hI hs)
   (fun i=>w i*(F (b i)-F (a i)))
   (fun k i=>W k i*(f k (B k i)-f k (A k i))) (by
     intro i u y h
     have t:=hI.reidx u
     have e:=E.reidx u
     exact pm (rep_ieval t e (hw.reidx u) h) (ps
       (rep_ieval e e (hf.reidx u) (rep_ieval t e (hb.reidx u) h))
       (rep_ieval e e (hf.reidx u) (rep_ieval t e (ha.reidx u) h))))
 apply (tr_and _ _ _ _ (ple (pm hu (ps (rep_ieval E E hf hd) (rep_ieval E E hf hc))) z)
   (ple z (pm hv (ps (rep_ieval E E hf hr) (rep_ieval E E hf hl))))).mpr
 filter_upwards [(ple hl hc).mp lc,(ple hc hd).mp cd,(ple hd hr).mp dr,
   ok'.mp ok,mo.mp mono,low'.mp low,high'.mp high] with k h₁ h₂ h₃ h₄ h₅ h₆ h₇
 simp only [val,FMeasure.eval_count] at h₆ h₇ ⊢
 exact finite (s k) (A k) (B k) (W k) (f k) (L k) (C k) (D k) (R k)
   (U k) (V k) h₁ h₂ h₃ h₄ h₅ h₆ h₇
theorem integrate {I:NSA.Obj.{0}} (S:HFinset I) (a b w:I→(fixed ℝ)) (F:(fixed ℝ)→(fixed ℝ))
   (l c d r lo hi:(fixed ℝ)) (lc:l≤ c) (cd:c≤ d) (dr:d≤ r)
   (ok:∀ i∈S,l≤ a i∧a i≤ b i∧b i≤ r∧0≤ w i)
   (mono:∀ x y,l≤ x→x≤ y→y≤ r→F x≤ F y)
   (low:∀ q,c < q→q < d→lo≤ hsumOn (fiber S a b q) w)
   (high:∀ q,l < q→q < r→hsumOn (fiber S a b q) w≤ hi)
   (la:IsInternal a:=by apply packed;(apply Transfer.finish (j:=.first);(case t=>solve_by_elim (maxDepth:=36) [tr_eq,tr_and,tr_or,tr_not,tr_iff,tr_arrow,tr_ex,tr_all,tr_fact,tr_nonempty,tr_std,tr_readProp,rep_readType,rep_read,models_push,models_assumeProof,models_empty,rep_std,Rep.reidx]);intro wdI);exact fun _=>rfl) (lb:IsInternal b:=by apply packed;(apply Transfer.finish (j:=.first);(case t=>solve_by_elim (maxDepth:=36) [tr_eq,tr_and,tr_or,tr_not,tr_iff,tr_arrow,tr_ex,tr_all,tr_fact,tr_nonempty,tr_std,tr_readProp,rep_readType,rep_read,models_push,models_assumeProof,models_empty,rep_std,Rep.reidx]);intro wdI);exact fun _=>rfl)
   (lw:IsInternal w:=by apply packed;(apply Transfer.finish (j:=.first);(case t=>solve_by_elim (maxDepth:=36) [tr_eq,tr_and,tr_or,tr_not,tr_iff,tr_arrow,tr_ex,tr_all,tr_fact,tr_nonempty,tr_std,tr_readProp,rep_readType,rep_read,models_push,models_assumeProof,models_empty,rep_std,Rep.reidx]);intro wdI);exact fun _=>rfl) (lF:IsInternal F:=by apply packed;(apply Transfer.finish (j:=.first);(case t=>solve_by_elim (maxDepth:=36) [tr_eq,tr_and,tr_or,tr_not,tr_iff,tr_arrow,tr_ex,tr_all,tr_fact,tr_nonempty,tr_std,tr_readProp,rep_readType,rep_read,models_push,models_assumeProof,models_empty,rep_std,Rep.reidx]);intro wdI);exact fun _=>rfl):
   let v:=hsumOn S (fun i=>w i*(F (b i)-F (a i)))
   lo*(F d-F c)≤ v∧v≤ hi*(F r-F l):=by
 obtain ⟨a,rfl⟩:=la
 obtain ⟨b,rfl⟩:=lb
 obtain ⟨w,rfl⟩:=lw
 obtain ⟨F,rfl⟩:=lF
 obtain ⟨j,_,h0⟩:=exists_rep_hy I
 obtain ⟨u1,_,h1⟩:=(rep_hFinset h0).exists_rep S
 obtain ⟨u2,_,h2⟩:=(rep_arr (h0.reidx u1) (rep_std u1.stage ℝ)).exists_rep a
 obtain ⟨u3,_,h3⟩:=(rep_arr ((h0.reidx u1).reidx u2) (rep_std u2.stage ℝ)).exists_rep b
 obtain ⟨u4,_,h4⟩:=(rep_arr (((h0.reidx u1).reidx u2).reidx u3) (rep_std u3.stage ℝ)).exists_rep w
 obtain ⟨u5,_,h5⟩:=(rep_arr (rep_std u4.stage ℝ) (rep_std u4.stage ℝ)).exists_rep F
 obtain ⟨u6,_,h6⟩:=(rep_std u5.stage ℝ).exists_rep l
 obtain ⟨u7,_,h7⟩:=(rep_std u6.stage ℝ).exists_rep c
 obtain ⟨u8,_,h8⟩:=(rep_std u7.stage ℝ).exists_rep d
 obtain ⟨u9,_,h9⟩:=(rep_std u8.stage ℝ).exists_rep r
 obtain ⟨u10,_,h10⟩:=(rep_std u9.stage ℝ).exists_rep lo
 obtain ⟨u11,_,h11⟩:=(rep_std u10.stage ℝ).exists_rep hi
 exact cover_at S a b w F l c d r lo hi lc cd dr ok mono low high
   (((((((((((h0.reidx u1).reidx u2).reidx u3).reidx u4).reidx u5).reidx u6).reidx u7).reidx u8).reidx u9).reidx u10).reidx u11)
   ((((((((((h1.reidx u2).reidx u3).reidx u4).reidx u5).reidx u6).reidx u7).reidx u8).reidx u9).reidx u10).reidx u11)
   (((((((((h2.reidx u3).reidx u4).reidx u5).reidx u6).reidx u7).reidx u8).reidx u9).reidx u10).reidx u11)
   ((((((((h3.reidx u4).reidx u5).reidx u6).reidx u7).reidx u8).reidx u9).reidx u10).reidx u11)
   (((((((h4.reidx u5).reidx u6).reidx u7).reidx u8).reidx u9).reidx u10).reidx u11)
   ((((((h5.reidx u6).reidx u7).reidx u8).reidx u9).reidx u10).reidx u11)
   (((((h6.reidx u7).reidx u8).reidx u9).reidx u10).reidx u11)
   ((((h7.reidx u8).reidx u9).reidx u10).reidx u11)
   (((h8.reidx u9).reidx u10).reidx u11)
   ((h9.reidx u10).reidx u11)
   (h10.reidx u11)
   h11
end StencilCover
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Lens.Weight
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
def hitWeight (p:HPrime):(fixed ℝ):=p.log/p.num
namespace HitWeight
def err (N δ:(fixed ℝ)):(fixed ℝ):=
 4*δ^2+4*(hsqrt (hsqrt N))⁻¹
variable {x y N δ:(fixed ℝ)}
def Search (N δ x y:(fixed ℝ)):=
 0 < N∧0 ≤ δ∧N/2 ≤ x∧y ≤ 2*N∧x*δ ≤ y-x∧y-x ≤ y*δ
open ShelfModel in
set_option maxHeartbeats 700000 in
private theorem bracket (s:HFinset hPrimes)
   (h:∀ p:HPrime,p∈s → x ≤ p.num∧p.num ≤ y):
   x*hsumOn s hitWeight ≤ PNT.logTotal s∧PNT.logTotal s ≤ y*hsumOn s hitWeight:=by
 have e:∀ p:HPrime,p∈s →
     x*hitWeight p ≤ p.log∧p.log ≤ y*hitWeight p:=by
   intro p hp
   have n:=p.num_pos
   have a:0≤hitWeight p:=(div_pos p.log_pos n).le
   have t:p.num*hitWeight p=p.log:=mul_div_cancel₀ _ n.ne'
   exact ⟨(mul_le_mul_of_nonneg_right (h p hp).1 a).trans_eq t,
     t.symm.trans_le (mul_le_mul_of_nonneg_right (h p hp).2 a)⟩
 obtain ⟨j,X,Y,a,b⟩:=pair_rep_hy x y
 obtain ⟨r,S,c⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep s
 have A:=a.reidx r
 have B:=b.reidx r
 have H:=rep_std r.stage Nat.Primes
 let w (p:Nat.Primes):=PNT.logp p/(p.val:ℝ)
 have L:Rep r.stage (PNT.logTotal s) (fun i=>∑ p∈S i,PNT.logp p):=by
   unfold PNT.logTotal
   exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty c)
 have W:=rep_heval H (HMeasure.rep_count H c) hitWeight (fun _=>w) (by
   intro p u t l
   have n:=phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) l)
   exact pd (Lift.rep_map Real.log n) n)
 have E:Tr r.stage (∀ p:HPrime,p∈s → x*hitWeight p≤p.log∧p.log≤y*hitWeight p)
     (fun i=>∀ p∈S i,X (r i)*w p≤PNT.logp p∧PNT.logp p≤Y (r i)*w p):=by
   refine tr_all _ _ _ _ H fun p u t l=>?_
   have n:=phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) l)
   have q:=Lift.rep_map Real.log n
   exact tr_arrow _ _ _ _ (HFinset.rep_mem (H.reidx u) (c.reidx u) l)
     (tr_and _ _ _ _ (ple (pm (A.reidx u) (pd q n)) q)
       (ple q (pm (B.reidx u) (pd q n))))
 apply (tr_and _ _ _ _ (ple (pm A W) L) (ple L (pm B W))).mpr
 refine (E.mp e).mono fun i t=>?_
 simp only [FMeasure.eval_count,Finset.mul_sum]
 exact ⟨Finset.sum_le_sum fun p hp=>(t p hp).1,Finset.sum_le_sum fun p hp=>(t p hp).2⟩
private theorem control (inf:Much 2 1 N) (g:Search N δ x y):
   2≤x∧x≤y∧Grow 2 y N∧0<(hsqrt (hsqrt N))⁻¹∧1≤N/hsqrt (hsqrt N):=by
 obtain ⟨hn,hd,hx,hy,q,_⟩:=g
 have n:4≤N:=by
   by_contra! z
   apply inf
   refine ⟨2,?_⟩
   rw [abs_of_pos hn,abs_one,abs_of_pos (by norm_num: (0:Hy ℝ)<2),max_self]
   nlinarith
 have px:0≤x:=by linarith
 have xy:x≤y:=by linarith [mul_nonneg px hd]
 have gy:Grow 2 y N:=by
   refine ⟨1,?_⟩
   rw [abs_of_nonneg (px.trans xy),abs_of_pos hn,abs_of_pos (by norm_num: (0:Hy ℝ)<2),max_self,pow_one]
   exact hy
 have a:=trop_hsqrt N
 have b:=trop_hsqrt (hsqrt N)
 rw [max_eq_left hn.le] at a
 rw [max_eq_left a.1] at b
 have h:1≤hsqrt N:=by nlinarith [a.1,a.2]
 have k:1≤hsqrt (hsqrt N):=by nlinarith [b.1,b.2]
 have m:0<hsqrt (hsqrt N):=by linarith
 refine ⟨by linarith,xy,gy,inv_pos.mpr m,(le_div_iff₀ m).mpr ?_⟩
 nlinarith [a.2,b.2]
theorem upper (pnt:PNT.Effective) (inf:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 1 N)) (g:Search N δ x y)
   (s:HFinset hPrimes)
   (h:∀ p:HPrime,p∈s → x ≤ p.num∧p.num ≤ y):
   hsumOn s hitWeight ≤ δ+err N δ:=by
 obtain ⟨hx,e,gy,pr,hr⟩:=control inf g
 have u:=pnt.logTotal_le g.1 inf (x:=x-1) (y:=y) (by linarith) (by linarith) gy
   s (fun p hp=>⟨by linarith [(h p hp).1],(h p hp).2⟩)
 obtain ⟨hn,hd,l,r,a,b⟩:=g
 rw [div_eq_mul_inv] at u hr
 apply le_of_mul_le_mul_left _ (show 0<x by linarith)
 unfold err
 linarith only [u,hr,(bracket s h).1,b,mul_le_mul_of_nonneg_right b hd,
   mul_nonneg (show 0≤4*x-y by linarith) (sq_nonneg δ),
   mul_le_mul_of_nonneg_right l pr.le]
theorem lower (pnt:PNT.Effective) (inf:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 1 N)) (g:Search N δ x y)
   (s:HFinset hPrimes)
   (h:∀ p:HPrime,p∈s → x ≤ p.num∧p.num ≤ y)
   (bad:HFinset hPrimes) (few:(OAI.NumberTheory.RankCircuits.Growth.Grow 2 ((HFinset.card bad:(fixed ℝ))) (hsqrt N)))
   (all:∀ p:HPrime,x ≤ p.num → p.num ≤ y → p ∉ bad → p∈s):
   δ-err N δ ≤ hsumOn s hitWeight:=by
 obtain ⟨hx,e,gy,pr,_⟩:=control inf g
 have u:=pnt.logTotal_ge g.1 inf (x:=x) (y:=y) (by linarith) gy
   s bad few (fun p px=>all p px.le)
 obtain ⟨hn,hd,l,r,a,b⟩:=g
 rw [div_eq_mul_inv] at u
 have py:0<y:=by linarith
 apply le_of_mul_le_mul_left _ py
 unfold err
 linarith only [u,(bracket s h).2,a,mul_le_mul_of_nonneg_right b hd,
   mul_nonneg py.le (sq_nonneg δ),mul_le_mul_of_nonneg_right (show N≤4*y by linarith) pr.le]
end HitWeight
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Tally.Chord
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.FMeasure

variable {I : Type*} (μ : FMeasure I)

private theorem some_pos (x : I → ℝ) (e : μ.eval x = 0) :
    (∀ i ∈ μ.supp, x i = 0) ∨ (∃ i ∈ μ.supp, 0 < x i) := by
  by_cases h : ∃ i ∈ μ.supp, 0 < x i
  · exact .inr h
  push Not at h
  left
  intro i hi
  by_contra ne
  have : μ.eval x < μ.eval (fun _ => 0) :=
    μ.mono_on_strict h ⟨i,hi,lt_of_le_of_ne (h i hi) ne⟩
  rw [eval_zero,e] at this
  exact lt_irrefl _ this

theorem chord (m : 0 < μ.mass) (x y : I → ℝ)
    (e : μ.eval x = 0) (d : μ.eval y = 0) :
    ∃ i ∈ μ.supp, ∃ j ∈ μ.supp, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * x i + (1-t)*x j = 0 ∧ 0 ≤ t * y i + (1-t)*y j := by
  rcases μ.some_pos x e with h|⟨k,hk,xk⟩
  · obtain ⟨i,hi,yi⟩ : ∃ i ∈ μ.supp, 0 ≤ y i := by
      rcases μ.some_pos y d with h0|⟨i,hi,p⟩
      · obtain ⟨i,hi⟩ := μ.supp_nonempty_iff.mpr m
        exact ⟨i,hi,(h0 _ hi).ge⟩
      · exact ⟨i,hi,p.le⟩
    exact ⟨i,hi,i,hi,1,zero_le_one,le_rfl,by simp [h i hi],by simpa⟩
  obtain ⟨i,hi,max⟩ := Finset.exists_max_image (μ.supp.filter (fun i => 0 < x i))
    (fun i => y i / x i) ⟨k, Finset.mem_filter.mpr ⟨hk,xk⟩⟩
  obtain ⟨hi,xi⟩ := Finset.mem_filter.mp hi
  let c := y i / x i
  have eq : y i = c * x i := (div_mul_cancel₀ _ xi.ne').symm
  have z : μ.eval (fun j => y j - c * x j) = 0 := by rw [eval_sub, eval_mul,d,e]; ring
  obtain ⟨j,hj,xj,yj⟩ : ∃ j ∈ μ.supp, x j ≤ 0 ∧ c * x j ≤ y j := by
    rcases μ.some_pos _ z with h|⟨j,hj,p⟩
    · rcases μ.some_pos (fun i => -x i) (by rw [eval_neg,e,neg_zero]) with h0|⟨j,hj,p⟩
      · exfalso; (first | nlinarith [h0 i hi] | (field_simp; nlinarith [h0 i hi]) | grind)
      · exact ⟨j,hj,by (first | linarith | nlinarith | ring | positivity | grind),by (first | nlinarith [h j hj] | (field_simp; nlinarith [h j hj]) | grind)⟩
    · refine ⟨j,hj,?_,by (first | linarith | nlinarith | ring | positivity | grind)⟩
      by_contra! bad
      have h : y j / x j ≤ c := max j (Finset.mem_filter.mpr ⟨hj,bad⟩)
      exact (not_le_of_gt (sub_pos.mp p)) ((div_le_iff₀ bad).mp h)
  let t := -x j / (x i - x j)
  have p:0<x i-x j:=sub_pos.mpr (lt_of_le_of_lt xj xi)
  have t0 : 0 ≤ t := div_nonneg (neg_nonneg.mpr xj) p.le
  have t1 : t ≤ 1 := (div_le_iff₀ p).mpr (by linarith)
  have cross : t * x i + (1-t)*x j = 0 := by
    linarith only [show t * (x i-x j) = -x j from div_mul_cancel₀ _ p.ne']
  refine ⟨i,hi,j,hj,t,t0,t1,cross,?_⟩
  rw [eq]
  linarith only [congrArg (fun a => c*a) cross,mul_le_mul_of_nonneg_left yj (sub_nonneg.mpr t1)]

private theorem pair_unit (m : 0 < μ.mass) (f g : I → ℝ) (u : μ.eval f = 1) :
    ∃ i ∈ μ.supp, ∃ j ∈ μ.supp, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ μ.mass ∧
      1 = a * f i + b * f j ∧ μ.eval g = a * g i + b * g j := by
  obtain ⟨i,hi,j,hj,t,t0,t1,cross,high⟩ := μ.chord m
    (fun i => g i - μ.eval g * f i) (fun i => f i - μ.mass⁻¹)
    (by rw [eval_sub,eval_mul,u]; ring)
    (by rw [eval_sub,eval_const,u]; field_simp; all_goals ring)
  let d := t * f i + (1-t)*f j
  have h : μ.mass⁻¹ ≤ d := by unfold d; linarith
  have d0 : 0 < d := lt_of_lt_of_le (inv_pos.mpr m) h
  have c : μ.eval g * d = t * g i + (1-t)*g j := by unfold d; linarith
  refine ⟨i,hi,j,hj,t/d,(1-t)/d,div_nonneg t0 d0.le,
    div_nonneg (sub_nonneg.mpr t1) d0.le,?_,?_,?_⟩
  · rw [←add_div,div_le_iff₀ d0]
    linarith only [mul_le_mul_of_nonneg_left h m.le,mul_inv_cancel₀ m.ne']
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff d0.ne',one_mul]
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff d0.ne',c]

private theorem pair_nonzero (f g : I → ℝ) (h : μ.eval f ≠ 0) :
    ∃ i ∈ μ.supp, ∃ j ∈ μ.supp, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ μ.mass ∧
      μ.eval f = a * f i + b * f j ∧ μ.eval g = a * g i + b * g j := by
  have m : 0 < μ.mass := by
    apply μ.supp_nonempty_iff.mp
    by_contra bad
    rw [μ.eval_eq f, Finset.not_nonempty_iff_eq_empty.mp bad, Finset.sum_empty] at h
    exact h rfl
  obtain ⟨i,hi,j,hj,a,b,u,v,s,e,d⟩ := μ.pair_unit m
    (fun i => (μ.eval f)⁻¹ * f i) g (by rw [eval_mul, inv_mul_cancel₀ h])
  refine ⟨i,hi,j,hj,a,b,u,v,s,?_,d⟩
  field_simp at e
  linarith only [e]

theorem cone_pair (f g : I → ℝ) :
    (μ.eval f = 0 ∧ μ.eval g = 0) ∨
    ∃ i ∈ μ.supp, ∃ j ∈ μ.supp, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ μ.mass ∧
      μ.eval f = a * f i + b * f j ∧ μ.eval g = a * g i + b * g j := by
  by_cases h : μ.eval f = 0
  · by_cases j : μ.eval g = 0
    · exact .inl ⟨h,j⟩
    · right; simpa only [and_comm] using μ.pair_nonzero g f j
  · exact .inr (μ.pair_nonzero f g h)

end OAI.NumberTheory.RankCircuits.NSA.FMeasure

end
end

-- OAI.NumberTheory.RankCircuits.Weave.Mesh
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace RateGrid
open scoped Tally
variable {G:Scale}
private theorem meshMod (G:Scale) {x:fixed ℝ} (p:0≤x) (q:x≤1):G.Mod x:=
 Grow.of_abs_le ((abs_of_nonneg p).le.trans (q.trans (le_abs_self _)))
private theorem legalMeshL:Legal (@l G):=by
 refine legal_fun fun P _ t=>?_
 unfold l hval
 exact Lift.plot_map₂ (fun x y:ℝ=>x/y)
   (Lift.plot_map (fun n:ℕ=>(n:ℝ)) (plot_read _ _ _
     (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto (count G) P)) t)))
   (legal_auto (size G) P)
private theorem legalMeshR:Legal (@r G):=by
 refine legal_fun fun P _ t=>?_
 unfold r hval
 exact Lift.plot_map₂ (fun x y:ℝ=>x/y)
   (Lift.plot_map (fun n:ℕ=>(n:ℝ)) (Lift.plot_map₂ (fun a b:ℕ=>a+b) (plot_read _ _ _
     (plot_push _ _ (plot_push _ _ (legal_auto empty P) (legal_auto (count G) P)) t)) (legal_auto 1 P)))
   (legal_auto (size G) P)
theorem fraction_mono {x y:(fixed ℝ)} (h:x ≤ y) (i:Index G):
   fraction x i ≤ fraction y i:=by
 rcases le_total x (l i) with a|a
 · rw [fraction_zero a];exact (fraction_bounds y i).1
 rcases le_total (r i) y with b|b
 · rw [fraction_one b];exact (fraction_bounds x i).2
 obtain ⟨lo,lr,hi,-⟩:=bounds i
 have u:=lo.trans a
 have v:=b.trans hi
 unfold fraction
 rw [max_eq_right u,max_eq_right (u.trans h),min_eq_right (h.trans b),
   min_eq_right b,min_eq_left a,min_eq_left (a.trans h)]
 have e:= (Scale.res_le_iff (meshMod G u (h.trans v)) (meshMod G (u.trans h) v)).mpr (AlmostLE.of_le h)
 exact mul_le_mul_of_nonneg_left (sub_le_sub e le_rfl) (N_pos G).le
set_option maxHeartbeats 1700000 in
theorem right_le_left (f:(fixed ℝ) → G.R) {x y:(fixed ℝ)}
   (px:0 < x) (py:0 < y)
   (mx:G.Mod x) (my:G.Mod y)
   (mono:Antitone f) (nn:∀ a,0 ≤ f a) (fx:f x = 0)
   (lf:Legal f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]):
   G.res y*avg G (fun i=>f (y*r i)) ≤
   G.res x*avg G (fun i=>f (x*l i)):=by
 haveI:=Scale.Small.testable G (Index G)
 let q (t:(fixed ℝ)):=(y*t)/x
 have lq:Legal q:=legal_fun fun J _ p=>Lift.plot_map₂ (fun a b:ℝ=>a/b)
   (Lift.plot_map₂ (fun a b:ℝ=>a*b) (legal_auto y J) p) (legal_auto x J)
 have qm:Monotone q:=fun _ _ h=>div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h py.le) px.le
 have q0:q 0=0:=by simp [q]
 let w (i:Index G):=f (x*l i)
 have lw:Legal w:=legal_fun fun J _ t=>lf.map (Lift.plot_map₂ (fun a b:ℝ=>a*b)
   (legal_auto x J) (legalMeshL.map t))
 have lu:Legal (fun i:Index G=>f (y*r i)):=legal_fun fun J _ t=>lf.map
   (Lift.plot_map₂ (fun a b:ℝ=>a*b) (legal_auto y J) (legalMeshR.map t))
 let K (t:fixed ℝ) (i:Index G):=G.res x*(fraction (q t) i*w i)
 have lk (t):Legal (K t):=legal_bin Scale.legal_mul (legalK _)
   (legal_bin Scale.legal_mul (legal_fraction.app (legal_auto _)) lw)
 let P (t:fixed ℝ):=avg G (K t)
 have lp:Legal P:=by
   refine legal_fun fun J _ p=>?_
   refine (((((legal_ravg (g:=G) J).app (legal_auto (Index G) J)).app
     (plot_proof fun _=>inferInstanceAs (Testable (Index G)))).app
     (plot_proof fun _=>inferInstanceAs (HFinite (Index G)))).app
     (plot_proof fun _=>inferInstanceAs (Nonempty (Index G)))).app ?_
   refine plot_fun fun W b _ v=>?_
   exact (Scale.legal_mul.map (legal_auto (G.res x) W)).app
     ((Scale.legal_mul.map ((legal_fraction.map (lq.map (p.reindex b))).app v)).app (lw.map v))
 have xp:0≤G.res x:=by
   rw [←G.res_zero,Scale.res_le_iff G.mod_zero mx];exact AlmostLE.of_le px.le
 refine le_trans (b:=P 1-P 0) ?_ ?_
 swap
 · change ravg (K 1)-ravg (K 0)≤G.res x*ravg w
   rw [←ravg_sub (lk 1) (lk 0),←ravg_mul _ lw]
   refine ravg_mono (legal_bin Scale.legal_sub (lk 1) (lk 0)) (legal_bin Scale.legal_mul (legalK _) lw) fun i=>?_
   have c:0≤w i:=nn _
   unfold K
   rw [←mul_sub,←sub_mul]
   apply mul_le_mul_of_nonneg_left _ xp
   exact mul_le_of_le_one_left c ((sub_le_self _ (fraction_bounds (q 0) i).1).trans (fraction_bounds (q 1) i).2)
 have d:Legal (fun i:Index G=>P (r i)-P (l i)):=legal_bin Scale.legal_sub
   (legal_fun fun _ _ p=>lp.map (legalMeshR.map p)) (legal_fun fun _ _ p=>lp.map (legalMeshL.map p))
 rw [telescope P lp]
 change G.res y*ravg _ ≤ N G*ravg _
 rw [←ravg_mul _ lu,←ravg_mul _ d]
 refine ravg_mono (legal_bin Scale.legal_mul (legalK _) lu)
   (legal_bin Scale.legal_mul (legalK _) d) ?_
 intro i
 obtain ⟨lo,lr,hi,-⟩:=bounds i
 have v:
     G.res x*(avg G (fraction (q (r i)))-avg G (fraction (q (l i))))*f (y*r i)
     ≤ P (r i)-P (l i):=by
   have a:Legal (fraction (q (r i)):Index G→G.R):=legal_fraction.app (legal_auto _)
   have b:Legal (fraction (q (l i)):Index G→G.R):=legal_fraction.app (legal_auto _)
   have c:=legal_bin Scale.legal_sub a b
   change G.res x*(ravg _-ravg _)*f (y*r i)≤ravg (K (r i))-ravg (K (l i))
   rw [mul_comm _ (f (y*r i)),←ravg_sub a b,←ravg_mul _ c,
     ←ravg_mul _ (legal_bin Scale.legal_mul (legalK _) c),←ravg_sub (lk _) (lk _)]
   refine ravg_mono (legal_bin Scale.legal_mul (legalK _)
     (legal_bin Scale.legal_mul (legalK _) c)) (legal_bin Scale.legal_sub (lk _) (lk _)) fun j=>?_
   unfold K w
   have s:=fraction_mono (qm lr.le) j
   rcases le_total (q (r i)) (l j) with m|m
   · rw [fraction_zero m,fraction_zero ((qm lr.le).trans m)]
     simp
   · have e:x*l j≤y*r i:=by rw [mul_comm];exact (le_div_iff₀ px).mp m
     rw [←mul_sub,←sub_mul,mul_comm (f (y*r i)),mul_assoc]
     exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mono e) (sub_nonneg.mpr s)) xp
 apply le_trans _ (mul_le_mul_of_nonneg_left v (N_pos G).le)
 rcases le_total x (y*r i) with m|m
 · rw [le_antisymm ((mono m).trans_eq fx) (nn _)];simp
 have h₁:q (r i)≤1:=(div_le_one px).mpr m
 have h₂:=qm lr.le
 have h₃:0 ≤ q (l i):=q0 ▸ qm lo
 rw [avg_fraction G (h₃.trans h₂) h₁,avg_fraction G h₃ (h₂.trans h₁)]
 have xq (t:(fixed ℝ)) (mt:G.Mod t) (mq:G.Mod (q t)):
     G.res x*G.res (q t) = G.res y*G.res t:=by
   rw [←Scale.res_mul mx mq,←Scale.res_mul my mt];congr 1;unfold q;field_simp
 rw [mul_sub,xq (r i) (meshMod G (lo.trans lr.le) hi) (meshMod G (h₃.trans h₂) h₁),
   xq (l i) (meshMod G lo (lr.le.trans hi)) (meshMod G h₃ (h₂.trans h₁))]
 apply le_of_eq
 linear_combination -G.res y*f (y*r i)*step i
set_option maxHeartbeats 850000 in
theorem left_eq_left (f:(fixed ℝ) → G.R) {g:Scale} (h:g < G) {x y:(fixed ℝ)}
   (px:0 < x) (py:0 < y)
   (mx:g.Mod x) (my:g.Mod y)
   (mono:Antitone f) (nn:∀ a,0 ≤ f a) (fx:f x = 0) (fy:f y = 0)
   (mf:g.Mod (f 0))
   (lf:Legal f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (g.v) ((G.res x*avg G (fun i=>f (x*l i))).val) (
         (G.res y*avg G (fun i=>f (y*l i))).val):=by
 have cmp (z:(fixed ℝ)) (m:g.Mod z) (v:f z = 0):
     OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (g.v) ((G.res z*avg G (fun i=>f (z*l i))).val) (
         (G.res z*avg G (fun i=>f (z*r i))).val):=by
   have lz:Legal (fun t=>f (z*t)):=legal_fun fun J _ a=>lf.map
     (Lift.plot_map₂ (fun a b:ℝ=>a*b) (legal_auto z J) a)
   rw [lag (fun t=>f (z*t)) lz,mul_zero,mul_one,v,sub_zero,mul_add]
   change g.Tiny (_-_)
   rw [Scale.R.val_add,add_sub_cancel_left,Scale.R.val_mul,Scale.R.val_mul]
   have u:g.Tiny (z-(G.res z).val):=Scale.Tiny.mono (G:=G) (Scale.res_approx (m.mono h.le)) h.le
   have d:g.Mod (G.res z).val:=by simpa only [sub_sub_cancel] using m.sub u.mod
   rw [mul_comm (G.res z).val]
   exact ((tiny_inverse G h).mul_mod mf).mul_mod d
 have i:=right_le_left f px py (mx.mono h.le) (my.mono h.le) mono nn fx lf
 have j:=right_le_left f py px (my.mono h.le) (mx.mono h.le) mono nn fy lf
 exact AlmostLE.antisymm ((AlmostEq.le (cmp x mx fx)).trans (AlmostLE.of_le (Scale.R.val_le.mpr j)))
   ((AlmostEq.le (cmp y my fy)).trans (AlmostLE.of_le (Scale.R.val_le.mpr i)))
end RateGrid
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Lens.Coverage
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace HitSide
variable (n:HitSide) (L H:Slot)
def rim:(fixed ℝ):=
 4*(n.wide L H).a*(n.nar L H).ell
abbrev fog:(fixed ℝ):=
 HitWeight.err (hitRatio L H) (n.nar L H).ell
private theorem search (q:(fixed ℝ)) (qa:(n.wide L H).a ≤ q) (qb:q ≤ (n.wide L H).b):
   ∃ x y,HitWeight.Search (hitRatio L H) (n.nar L H).ell x y ∧
   ∀ p:HPrime,x ≤ p.num∧p.num ≤ y ↔
     n.send p (n.nar L H).a ≤ q∧q ≤ n.send p (n.nar L H).b:= by
 have q0:0<q:=(n.wide L H).a_pos.trans_le qa
 have pos:0<hitRatio L H:=div_pos H.a_pos L.a_pos
 cases n
 · simp only [send,pick_lo]
   rw [lo_wide] at qa qb
   refine ⟨q/L.b,q/L.a,⟨pos,L.ell_pos.le,?_,?_,?_,?_⟩,?_⟩
   · rw [show hitRatio L H/2=H.a/(2*L.a) by unfold hitRatio;ring]
     exact (div_le_div_of_nonneg_left H.a_pos.le L.b_pos L.b_le).trans
       (div_le_div_of_nonneg_right qa L.b_pos.le)
   · rw [hitRatio,←mul_div_assoc]
     exact div_le_div_of_nonneg_right (qb.trans H.b_le) L.a_pos.le
   · rw [le_sub_iff_add_le,div_mul_eq_mul_div,←add_div,div_le_div_iff₀ L.b_pos L.a_pos]
     nlinarith only [mul_le_mul_of_nonneg_left L.rel_width.1 q0.le]
   · rw [sub_le_comm,div_mul_eq_mul_div,←sub_div,div_le_div_iff₀ L.a_pos L.b_pos]
     nlinarith only [mul_le_mul_of_nonneg_left L.rel_width.2 q0.le]
   · intro p;rw [div_le_iff₀ L.b_pos,le_div_iff₀ L.a_pos,and_comm]
 · simp only [send,pick_hi]
   rw [hi_wide] at qa qb
   refine ⟨H.a/q,H.b/q,⟨pos,H.ell_pos.le,?_,?_,?_,?_⟩,?_⟩
   · rw [show hitRatio L H/2=H.a/(2*L.a) by unfold hitRatio;ring]
     exact div_le_div_of_nonneg_left H.a_pos.le q0 (qb.trans L.b_le)
   · rw [hitRatio,←mul_div_assoc]
     exact (div_le_div_of_nonneg_left H.b_pos.le L.a_pos qa).trans
       (div_le_div_of_nonneg_right H.b_le L.a_pos.le)
   · rw [div_mul_eq_mul_div,←sub_div]
     exact div_le_div_of_nonneg_right H.rel_width.1 q0.le
   · rw [div_mul_eq_mul_div,←sub_div]
     exact div_le_div_of_nonneg_right H.rel_width.2 q0.le
   · intro p
     rw [div_le_iff₀ q0,le_div_iff₀ q0,div_le_iff₀ p.num_pos,le_div_iff₀ p.num_pos,
       mul_comm q]
private theorem send_width (p:HPrime)
   (h:n.send p (n.nar L H).a ≤ (n.wide L H).b):
   n.send p (n.nar L H).b-n.send p (n.nar L H).a ≤ n.rim L H:= by
 have gen (S W:Slot) (k:(fixed ℝ)) (p:0 < k) (h:k*S.a ≤ W.b):
     k*S.b-k*S.a ≤ 4*W.a*S.ell:= by
   have m:k*S.b≤4*W.a:=by
     calc
       _≤k*(2*S.a):=mul_le_mul_of_nonneg_left S.b_le p.le
       _=2*(k*S.a):=by ring
       _≤2*(2*W.a):=mul_le_mul_of_nonneg_left (h.trans W.b_le) (by norm_num)
       _=4*W.a:=by ring
   rw [←mul_sub]
   refine (mul_le_mul_of_nonneg_left S.rel_width.2 p.le).trans ?_
   rw [←mul_assoc];exact mul_le_mul_of_nonneg_right m S.ell_pos.le
 cases n
 · exact gen L H p.num p.num_pos h
 · simp only [send,rim,nar,wide,pick_hi,flip_hi,pick_lo,div_eq_inv_mul] at h ⊢
   exact gen H L _ (inv_pos.mpr p.num_pos) h
variable {n L H} {S:HFinset hPrimes} {p:HPrime}
theorem Eligible.tile_width (e:n.Eligible L H p):
   (n.tile L H p).b-(n.tile L H p).a ≤ n.rim L H:= by
 rw [e.tile.2,e.tile.1]
 apply send_width
 rw [← e.tile.1]
 exact le_trans (Slot.lt _).le (n.tile_sub ..).2.1
namespace Stencil
variable (st:n.Stencil L H S)
include st
theorem coverage {l r:(fixed ℝ)} (cell:(n.wide L H).Cell l r)
   (q:(fixed ℝ)) (qa:(n.wide L H).a ≤ q) (qb:q ≤ (n.wide L H).b):
   let w:= hsumOn (n.across L H (n.inside L H S l r) q) hitWeight
   w ≤ (n.nar L H).ell+n.fog L H ∧
   (l+n.rim L H ≤ q → q ≤ r-n.rim L H →
     (n.nar L H).ell-n.fog L H ≤ w):= by
 obtain ⟨x,y,g,h⟩:=search n L H q qa qb
 let A:= n.across L H (n.inside L H S l r) q
 have within (p:HPrime) (hp:p∈A):x ≤ p.num∧p.num ≤ y:= by
   obtain ⟨pi,l,u⟩:=mem_across.mp hp
   have e:= st.hit (mem_inside.mp pi).1
   rw [h,← e.tile.1,← e.tile.2]
   exact ⟨l,u⟩
 refine ⟨HitWeight.upper st.pnt st.inf g A within,fun lq qr =>
   HitWeight.lower st.pnt st.inf g A within _ st.few ?_⟩
 intro p px py clean
 obtain ⟨a,b⟩:=(h p).mp ⟨px,py⟩
 have w:= send_width n L H p (a.trans qb)
 have a':l ≤ n.send p (n.nar L H).a:= by (first|linarith|nlinarith|ring|positivity|grind)
 have b':n.send p (n.nar L H).b ≤ r:= by (first|linarith|nlinarith|ring|positivity|grind)
 have e:= (n.eligible_iff L H p).mpr ⟨cell.1.trans a',b'.trans cell.2.2⟩
 have ps:p∈S:= by
   by_contra miss
   exact clean (HFinset.mem_sdiff.mpr ⟨mem_eligible.mpr e,miss⟩)
 rw [mem_across,mem_inside,e.tile.1,e.tile.2]
 exact ⟨⟨ps,a',b'⟩,a,b⟩
omit st in
theorem fog_bound (n:HitSide) (L H:Slot):
   (OAI.NumberTheory.RankCircuits.Growth.Grow 2 (n.fog L H) ((n.nar L H).ell*n.error L H)):=by
 let d:=(n.nar L H).ell
 let w:=(n.wide L H).ell
 let a:=(hsqrt (hsqrt (hitRatio L H)))⁻¹
 have dp:0<d:=(n.nar L H).ell_pos
 have wp:0<w:=(n.wide L H).ell_pos
 have ap:0≤a:=inv_nonneg.mpr (trop_hsqrt _).1
 have de:d≤n.error L H:=le_trans ((le_div_iff₀ wp).mpr
   (mul_le_of_le_one_right dp.le (n.wide L H).ell_lt.le)) (n.error37 L H).2.1
 have ae:a≤d*n.error L H:=by
   rw [mul_comm,←div_le_iff₀ dp]
   unfold error
   have pos:0<hitRatio L H:=div_pos H.a_pos L.a_pos
   exact le_add_of_nonneg_left (add_nonneg
     (add_nonneg (div_pos dp wp).le (div_pos L.t_pos H.t_pos).le)
     (div_pos H.t_pos (mul_pos pos L.t_pos)).le)
 have scale4 {x:fixed ℝ} (p:0≤x) (e:x≤d*n.error L H):Grow 2 (4*x) (d*n.error L H):=by
   have h:Grow 2 x (d*n.error L H):=Grow.of_abs_le ((abs_of_nonneg p).le.trans (e.trans (le_abs_self _)))
   rw [show 4*x=x+x+(x+x) by ring]
   exact (h.add h).add (h.add h)
 exact (scale4 (sq_nonneg d) (by rw [sq];exact mul_le_mul_of_nonneg_left de dp.le)).add (scale4 ap ae)
omit st in
open ShelfModel in
private theorem pay (B:HFinset hPrimes):0≤hsumOn B hitWeight ∧
   ((¬∃ p:HPrime,p∈B) → hsumOn B hitWeight=0):=by
 obtain ⟨r,S,b⟩:=(rep_hFinset (rep_std .first Nat.Primes)).exists_rep B
 have H:=rep_std r.stage Nat.Primes
 have W:=rep_heval H (HMeasure.rep_count H b) hitWeight
   (fun _ (p:Nat.Primes)=>Real.log p.val/(p.val:ℝ)) (by
     intro p u t l
     have n:=phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) l)
     exact pd (Lift.rep_map Real.log n) n)
 constructor
 · apply (ple (pz _) W).mpr
   refine Filter.Eventually.of_forall fun i=>?_
   rw [FMeasure.eval_count]
   exact Finset.sum_nonneg fun p _=>div_nonneg
     (Real.log_nonneg (by exact_mod_cast p.property.one_le)) (Nat.cast_nonneg _)
 intro h
 have e:Tr r.stage (∀ p:HPrime,p∉B) (fun i=>∀ p:Nat.Primes,p∉S i):=
   tr_all _ _ _ _ H fun p u _ t=>tr_not _ _ (HFinset.rep_mem (H.reidx u) (b.reidx u) t)
 apply (W.eq_iff (pz _)).mpr
 refine (e.mp fun p t=>h ⟨p,t⟩).mono fun i y=>?_
 rw [FMeasure.eval_count]
 exact Finset.sum_eq_zero fun p t=>(y p t).elim
theorem across_weight (q:(fixed ℝ)):
   (OAI.NumberTheory.RankCircuits.Growth.Grow 2 (hsumOn (n.across L H S q) hitWeight) ((n.nar L H).ell)):= by
 by_cases h:∃ p:HPrime,p∈n.across L H S q
 · obtain ⟨p,h⟩:=h
   obtain ⟨_,a,b⟩:=mem_across.mp h
   have sub:= n.tile_sub L H p
   have u:= (st.coverage (Slot.full _) q (sub.1.trans a) (b.trans sub.2.1)).1
   rw [inside_full] at u
   have hp:=(pay (n.across L H S q)).1
   have m:Grow 2 ((n.nar L H).ell*n.error L H) (n.nar L H).ell:=by
     simpa only [mul_one] using (Grow.refl (n.nar L H).ell).mul (Much.grow st.small)
   exact Grow.trans (Grow.of_abs_le ((abs_of_nonneg hp).le.trans (u.trans (le_abs_self _))))
     ((Grow.refl _).add ((fog_bound n L H).trans m))
 · rw [(pay _).2 h];exact Grow.zero _
end Stencil
end HitSide
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Tally.ConePair
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open HMeasure
variable {I:Obj} (μ:HMeasure I) [HMeasure.SlimSupport μ]
open ShelfModel in
set_option maxHeartbeats 1600000 in
theorem heval_cone_pair {f g:I→(fixed ℝ)} (lf:Legal f) (lg:Legal g):
   (heval μ f=0∧heval μ g=0) ∨
   ∃ i∈supp μ,∃ j∈supp μ,∃ a b:(fixed ℝ),
     0≤a∧0≤b∧a+b≤ mass μ ∧
     heval μ f=a*f i+b*f j∧heval μ g=a*g i+b*g j:=by
 obtain ⟨f,hf⟩:=lf.on_supp μ
 obtain ⟨g,hg⟩:=lg.on_supp μ
 rw [←heval_congr μ (legal_ieval_const f) lf hf,←heval_congr μ (legal_ieval_const g) lg hg]
 have t:(heval μ f=0∧heval μ g=0) ∨
     ∃ i∈supp μ,∃ j∈supp μ,∃ a b:(fixed ℝ),
       0≤a∧0≤b∧a+b≤ mass μ ∧
       heval μ f=a*f i+b*f j∧heval μ g=a*g i+b*g j:=by
   obtain ⟨j,X,x⟩:=exists_rep_hy I
   obtain ⟨r,M,m⟩:=(rep_hMeasure x).exists_rep μ
   obtain ⟨s,F,u⟩:=(rep_arr (x.reidx r) (rep_std _ ℝ)).exists_rep f
   obtain ⟨t,B,v⟩:=(rep_arr ((x.reidx r).reidx s) (rep_std _ ℝ)).exists_rep g
   have p:=((x.reidx r).reidx s).reidx t
   have q:=(m.reidx s).reidx t
   let A i:=F (t i)
   let D i:=M (s (t i))
   have h:=rep_heval p q (fun i=>f i) A (fun _ l _ y=>
     rep_ieval (p.reidx l) (rep_std _ ℝ) ((u.reidx t).reidx l) y)
   have k:=rep_heval p q (fun i=>g i) B (fun _ l _ y=>
     rep_ieval (p.reidx l) (rep_std _ ℝ) (v.reidx l) y)
   let L i:=∃ a∈(D i).supp,∃ b∈(D i).supp,∃ c d:ℝ,
     0≤c∧0≤d∧c+d≤(D i).mass∧(D i).eval (A i)=c*A i a+d*A i b ∧
     (D i).eval (B i)=c*B i a+d*B i b
   refine (tr_or _ _ _ L (tr_and _ _ _ _ (h.eq_iff (pz _)) (k.eq_iff (pz _))) ?_).mpr
     (Filter.Eventually.of_forall fun i=>(D i).cone_pair (A i) (B i))
   refine tr_ex _ _ _ _ p fun a l _ e=>?_
   have y:=p.reidx l
   have d:=(rep_supp p q).reidx l
   refine tr_and _ _ _ _ (HFinset.rep_mem y d e) ?_
   refine tr_ex _ _ _ _ y fun b n _ j=>?_
   have z:=y.reidx n
   refine tr_and _ _ _ _ (HFinset.rep_mem z (d.reidx n) j) ?_
   have ai:=rep_ieval z (rep_std _ ℝ) (((u.reidx t).reidx l).reidx n) (e.reidx n)
   have aj:=rep_ieval z (rep_std _ ℝ) (((u.reidx t).reidx l).reidx n) j
   have bi:=rep_ieval z (rep_std _ ℝ) ((v.reidx l).reidx n) (e.reidx n)
   have bj:=rep_ieval z (rep_std _ ℝ) ((v.reidx l).reidx n) j
   refine tr_ex _ _ _ _ (rep_std _ ℝ) fun c r _ i=>?_
   refine tr_ex _ _ _ _ (rep_std _ ℝ) fun d s _ j=>?_
   have a:=i.reidx s
   have w:=((((rep_mass p q).reidx l).reidx n).reidx r).reidx s
   exact tr_and _ _ _ _ (ple (pz _) a) (tr_and _ _ _ _ (ple (pz _) j)
     (tr_and _ _ _ _ (ple (pa a j) w) (tr_and _ _ _ _
       (((((h.reidx l).reidx n).reidx r).reidx s).eq_iff
         (pa (pm a ((ai.reidx r).reidx s)) (pm j ((aj.reidx r).reidx s))))
       (((((k.reidx l).reidx n).reidx r).reidx s).eq_iff
         (pa (pm a ((bi.reidx r).reidx s)) (pm j ((bj.reidx r).reidx s)))))))
 apply t.imp_right
 rintro ⟨i,hi,j,hj,a,b,t⟩
 exact ⟨i,hi,j,hj,a,b,by rwa [← hf i hi,← hf j hj,← hg i hi,← hg j hj]⟩
open Growth in
set_option maxHeartbeats 720000 in
theorem reval_cone_pair {G:Scale} [G.ModMass μ]
   {f g:I→G.R} (lf:Legal f) (lg:Legal g):
   (reval μ f=0∧reval μ g=0) ∨
   ∃ i∈supp μ,∃ j∈supp μ,∃ a b:G.R,
     0≤a∧0≤b∧a+b≤G.res (mass μ) ∧
     reval μ f=a*f i+b*f j∧reval μ g=a*g i+b*g j:=by
 obtain ⟨x,hx⟩:=lf.approxRes_on μ
 obtain ⟨y,hy⟩:=lg.approxRes_on μ
 have mx:∀ i∈supp μ,G.Mod (x i):=fun i hi=>(hx i hi).bounded (f i).mod
 have my:∀ i∈supp μ,G.Mod (y i):=fun i hi=>(hy i hi).bounded (g i).mod
 rw [←Scale.res_eq (reval_approx_on μ (legal_ieval_const x) hx),
   ←Scale.res_eq (reval_approx_on μ (legal_ieval_const y) hy)]
 rcases heval_cone_pair μ (legal_ieval_const x) (legal_ieval_const y) with ⟨u,v⟩|h
 · rw [u,v,Scale.res_zero];exact .inl ⟨rfl,rfl⟩
 right
 obtain ⟨i,hi,j,hj,a,b,p,q,s,x,y⟩:=h
 have m:=G.mod_mass μ
 have good {x:fixed ℝ} (p:0≤x) (e:x≤ mass μ):G.Mod x:=
   Grow.trans (Grow.of_abs_le ((abs_of_nonneg p).le.trans (e.trans (le_abs_self _)))) m
 have am:=good p ((le_add_of_nonneg_right q).trans s)
 have bm:=good q ((le_add_of_nonneg_left p).trans s)
 have pos {x:fixed ℝ} (u:G.Mod x) (h:0≤x):0≤G.res x:=by
   rw [←G.res_zero,Scale.res_le_iff G.mod_zero u]
   exact AlmostLE.of_le h
 refine ⟨i,hi,j,hj,G.res a,G.res b,pos am p,pos bm q,?_,?_,?_⟩
 · rw [←Scale.res_add am bm]
   exact (Scale.res_le_iff (am.add bm) m).mpr (AlmostLE.of_le s)
 · rw [x,Scale.res_add (am.mul (mx i hi)) (bm.mul (mx j hj)),Scale.res_mul am (mx i hi),
     Scale.res_mul bm (mx j hj),Scale.res_eq (hx i hi),Scale.res_eq (hx j hj)]
 · rw [y,Scale.res_add (am.mul (my i hi)) (bm.mul (my j hj)),Scale.res_mul am (my i hi),
     Scale.res_mul bm (my j hj),Scale.res_eq (hy i hi),Scale.res_eq (hy j hj)]
end OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.RankCircuits.Tally
open NSA
structure ConeRel {K:Type*} [Field K] [LinearOrder K] (R:K→K→Prop):Prop where
 zero:R 0 0
 add:∀ {x y u v},R x y→R u v→R (x+u) (y+v)
 scale:∀ {a x y},0≤a→R x y→R (a*x) (a*y)
namespace ConeRel
variable {I:Obj} {μ:HMeasure I} [HMeasure.SlimSupport μ] {s} [h:Support μ s]
abbrev ascendH {R} (c:ConeRel R):Ascend (heval μ) R where
 Along p:= ∀ i∈s,p i
 surely b i _:=b i
 lift _ {_ _} lf lg ok:=by
   rcases heval_cone_pair μ lf lg with ⟨x,y⟩|p
   · rw [x,y]
     exact c.zero
   · obtain ⟨i,hi,j,hj,a,b,u,v,_,x,y⟩:=p
     rw [x,y]
     rw [h.eq] at hi hj
     exact c.add (c.scale u (ok i hi)) (c.scale v (ok j hj))
abbrev ascendR {G} [Scale.ModMass G μ] {R} (c:ConeRel R):
   Ascend (reval (G:=G) μ) R where
 Along p:= ∀ i∈s,p i
 surely b i _:=b i
 lift _ {_ _} lf lg ok:=by
   rcases reval_cone_pair μ lf lg with ⟨x,y⟩|p
   · rw [x,y]
     exact c.zero
   · obtain ⟨i,hi,j,hj,a,b,u,v,_,x,y⟩:=p
     rw [x,y]
     rw [h.eq] at hi hj
     exact c.add (c.scale u (ok i hi)) (c.scale v (ok j hj))
end ConeRel
end OAI.NumberTheory.RankCircuits.Tally
end
end
-- OAI.NumberTheory.RankCircuits.Weave.Rebase
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace RadialView
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
def recip (P:RadialView V) (x:(fixed ℝ)):(OAI.NumberTheory.RankCircuits.HX.Hom V V):=
 if 0<x then P x⁻¹ else Hom.id V
theorem legal_recip:Legal (@recip G _ C):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ f=>plot_fun fun J u _ h=>?_
 exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y:ℝ=>x<y) (legal_auto 0 J) h))
   ((f.reindex u).app (Lift.plot_map (fun x:ℝ=>x⁻¹) h))
   (Hom.legal_id.map ((a.reindex r).reindex u))
variable {P:RadialView V} {s t:Slot}
theorem On.recip_fcut (p:P.On s.a s.b) (x):
   P.recip (s.a⁻¹*x)=P (s.fcut x):=by
 rcases le_total x (s.a/s.b) with h|h
 · rw [p.of_ge (Slot.fcut_of_le s.lt.le le_rfl h),recip]
   split
   · apply p.of_ge
     have m:=mul_le_mul_of_nonneg_left h (inv_pos.mpr s.a_pos).le
     rw [←mul_div_assoc,inv_mul_cancel₀ s.a_pos.ne',one_div] at m
     exact (inv_inv s.b).symm.trans_le (inv_anti₀ (by assumption) m)
   · rfl
 rw [recip,ite_eq_left (mul_pos (inv_pos.mpr s.a_pos)
   ((div_pos s.a_pos s.b_pos).trans_le h)),Slot.fcut,max_eq_left h]
 congr 1
 simp only [mul_inv,inv_inv,div_eq_mul_inv]
theorem On.recip_stop (p:P.On s.a s.b):P.recip s.a⁻¹=0:=by
 rw [recip,ite_eq_left (inv_pos.mpr s.a_pos),inv_inv,p.left]
theorem On.recip_comp (p:P.On s.a s.b) {x y} (h:x≤y):
   (P.recip y).comp (P.recip x)=P.recip y:=by
 by_cases hx:0<x
 · rw [recip,recip,ite_eq_left hx,ite_eq_left (hx.trans_le h),p.comp,
       min_eq_left (inv_anti₀ hx h)]
 unfold recip;rw [ite_eq_right hx,Hom.comp_id]
theorem On.recip_anti (p:P.On s.a s.b) (U:V.Sub):
   Antitone (fun x=>((P.recip x).image U).dim):=by
 intro x y h
 dsimp only
 rw [←p.recip_comp h,Hom.image_comp]
 exact Hom.dim_image_le ..
open RateGrid
theorem On.hl_recip (p:P.On s.a s.b) (w:s.InRange G) (U):
   P.hl s U=G.res s.a⁻¹*avg G
     (fun i=>((P.recip (s.a⁻¹*l i)).image U).dim):=by
 rw [hl,w.hrate]
 simp only [p.recip_fcut]
set_option maxHeartbeats 490000 in
theorem On.hl_rebase (p:P.On s.a s.b) (q:P.On t.a t.b)
   {g:Scale} (ws:s.Warm g G) (wt:t.Warm g G)
   {U} (m:g.Mod (Obj.Sub.dim U)):
   OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (g.v) ((P.hl s U).val) ((P.hl t U).val):=by
 rw [p.hl_recip ws.inRange,q.hl_recip wt.inRange]
 have lp:Legal P:=p.legal
 have l:Legal (fun x=>((P.recip x).image U).dim):=by
   refine legal_fun fun J _ a=>?_
   have b:=legal_auto V J
   exact (Obj.Sub.legal_dim.map b).app ((((Hom.legal_image.map b).app b).app
     (((legal_recip.map b).app (lp J)).app a)).app (legal_auto U J))
 have z:(0:HX.Hom V V).image U=⊥:=bot_unique (Hom.image_le_iff.mpr (by intro x _;simp))
 refine left_eq_left (fun x=>((P.recip x).image U).dim) ws.2
   (inv_pos.mpr s.a_pos) (inv_pos.mpr t.a_pos) ws.1.2.1 wt.1.2.1
   (p.recip_anti U) (fun _=>Obj.Sub.dim_nonneg _) ?_ ?_ ?_ l
 · rw [p.recip_stop,z,Obj.Sub.dim_bot]
 · rw [q.recip_stop,z,Obj.Sub.dim_bot]
 · have d:=Hom.dim_image_le (P.recip 0) U
   have a:=Obj.Sub.dim_nonneg ((P.recip 0).image U)
   exact Grow.trans (Grow.of_abs_le ((abs_of_nonneg (Scale.R.val_le.mpr a)).le.trans
     ((Scale.R.val_le.mpr d).trans (le_abs_self _)))) m
open scoped Tally in
theorem On.hl_injection {W:C.Obj} {Q:RadialView W}
   (p:P.On s.a s.b) (q:Q.On s.a s.b)
   {f:(OAI.NumberTheory.RankCircuits.HX.Hom V W)} (inj:f.Injective)
   (comm:∀ x,f.comp (P x)=(Q x).comp f) (U):
   Q.hl s (f.image U)=P.hl s U:=by
 have lp:Legal P:=p.legal;have lq:Legal Q:=q.legal
 unfold hl
 apply congrArg (fun v=>s.hrate G*avg G v)
 funext i
 rw [←Hom.image_comp,←comm,Hom.image_comp,inj.dim_image]
end RadialView
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Lens.StencilMass
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace HitSide
variable {n:HitSide} {L H:Slot} {S:HFinset hPrimes}
namespace Stencil
variable (st:n.Stencil L H S)
open ShelfModel in
set_option maxHeartbeats 700000 in
private theorem edge (n:HitSide) (L H:Slot) (k:Bool):IsInternal (fun p:HPrime=>if k then (n.tile L H p).a else (n.tile L H p).b):=by
 let s:=n.wide L H
 let t:=n.nar L H
 obtain ⟨j,U,V,a,b⟩:=pair_rep_hy s t
 let z (p:Nat.Primes) (v:ℝ):=n.pick (p.val*v) (v/p.val)
 let x i p:=z p (V i).a
 let y i p:=z p (V i).b
 let Q i p:=(U i).a≤x i p∧x i p<y i p∧y i p≤(U i).b
 let g i p:=if Q i p then (if k then x i p else y i p) else if k then (U i).a else (U i).b
 have m:=rep_std j Nat.Primes
 obtain ⟨d,D⟩:=(rep_arr m (rep_std j ℝ)).exists_represented g
 refine ⟨d,funext fun p=>?_⟩
 obtain ⟨r,P,e⟩:=m.exists_rep p
 have E:=rep_ieval (m.reidx r) (rep_std _ ℝ) (D.reidx r) e
 have v:=Lift.rep_map Stamp.toBand (a.reidx r)
 have u:=Lift.rep_map Stamp.toBand (b.reidx r)
 have A:=Lift.rep_map Band.a v
 have B:=Lift.rep_map Band.b v
 have num:=phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) e)
 have send {c:Hy ℝ} {C:Sample→ℝ} (h:Rep r.stage c C):
     Rep r.stage (n.send p c) (fun i=>z (P i) (C i)):=by
   cases n
   · exact pm num h
   · exact pd h num
 have X:=send (Lift.rep_map Band.a u)
 have Y:=send (Lift.rep_map Band.b u)
 let l:=n.send p t.a
 let w:=n.send p t.b
 have q:Tr r.stage (s.a≤l∧l<w∧w≤ s.b) (fun i=>Q (r i) (P i)):=
   tr_and _ _ _ _ (ple A X) (tr_and _ _ _ _ (plt X Y) (ple Y B))
 rw [show n.tile L H p=s.trim l w by cases n<;>rfl]
 by_cases h:s.a≤l∧l<w∧w≤ s.b
 · have a:=(Slot.Cell.trim (s:=s) (l:=l) (r:=w) ⟨h.1,h.2.1.le,h.2.2⟩ h.2.1)
   rw [a.1,a.2]
   cases k
   · exact (Y.eq_iff E).mpr ((q.mp h).mono fun i d=>by simp only [g,if_pos d,Bool.false_eq_true,if_false,y])
   · exact (X.eq_iff E).mpr ((q.mp h).mono fun i d=>by simp only [g,if_pos d,if_true,x])
 rw [Slot.trim,dif_neg h]
 have o:=(tr_not _ _ q).mp h
 cases k
 · exact (B.eq_iff E).mpr (o.mono fun i d=>by simp only [g,if_neg d,Bool.false_eq_true,if_false])
 · exact (A.eq_iff E).mpr (o.mono fun i d=>by simp only [g,if_neg d,if_true])
open ShelfModel in
private theorem weight:IsInternal hitWeight:=by
 have m:=rep_std .first Nat.Primes
 obtain ⟨d,D⟩:=(rep_arr m (rep_std .first ℝ)).exists_represented
   (fun _ (p:Nat.Primes)=>Real.log p.val/(p.val:ℝ))
 refine ⟨d,funext fun p=>?_⟩
 obtain ⟨r,P,e⟩:=m.exists_rep p
 have a:=phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) e)
 exact (pd (Lift.rep_map Real.log a) a).unique (rep_ieval (m.reidx r) (rep_std _ ℝ) (D.reidx r) e)
include st
open StencilCover ShelfModel in
set_option maxHeartbeats 780000 in
private theorem bracket (F:(fixed ℝ)→(fixed ℝ))
   (mono:∀ x y,(n.wide L H).Cell x y→F x≤F y)
   (lF:IsInternal F)
   {l r:(fixed ℝ)} (cell:(n.wide L H).Cell l r):
   let v:=hsumOn (n.inside L H S l r) fun p =>
     hitWeight p*(F (n.tile L H p).b-F (n.tile L H p).a)
   ∃ c d,l≤c∧c≤d∧d≤r∧c-l≤n.rim L H∧r-d≤n.rim L H ∧
     ((n.nar L H).ell-n.fog L H)*(F d-F c)≤v ∧
     v≤((n.nar L H).ell+n.fog L H)*(F r-F l):=by
 let c:=min r (l+n.rim L H)
 let d:=max c (r-n.rim L H)
 have lr:=cell.2.1
 have rim:0≤n.rim L H:=(mul_pos (mul_pos (by norm_num) (n.wide L H).a_pos) (n.nar L H).ell_pos).le
 have lc:l≤c:=le_min lr (le_add_of_nonneg_right rim)
 have cd:c≤d:=le_max_left ..
 have dr:d≤r:=max_le (min_le_left ..) (sub_le_self _ rim)
 refine ⟨c,d,lc,cd,dr,sub_le_iff_le_add'.mpr (min_le_right ..),
   sub_le_comm.mpr (le_max_right ..),?_⟩
 refine StencilCover.integrate (n.inside L H S l r)
   (fun p=>(n.tile L H p).a) (fun p=>(n.tile L H p).b) hitWeight F
   l c d r _ _ lc cd dr ?_ ?_ ?_ ?_ (la:=edge n L H true) (lb:=edge n L H false) (lw:=weight) (lF:=lF)
 · intro p hp
   obtain ⟨_,a,b⟩:=mem_inside.mp hp
   exact ⟨a,(Slot.lt _).le,b,(div_pos (HPrime.log_pos p) (HPrime.num_pos p)).le⟩
 · exact fun x y lx xy yr=>mono x y ⟨cell.1.trans lx,xy,yr.trans cell.2.2⟩
 · intro q cq qd
   exact (st.coverage cell q (cell.1.trans (lc.trans cq.le)) (qd.le.trans (dr.trans cell.2.2))).2
     ((lt_or_ge (l+n.rim L H) r).elim (fun h=>by simpa [c,min_eq_right h.le] using cq.le)
       (fun h=>((not_lt_of_ge (qd.le.trans dr)) (by simpa [c,min_eq_left h] using cq)).elim))
     ((lt_max_iff.mp qd).elim (fun h=>(cq.asymm h).elim) (·.le))
 · exact fun q lq qr=>(st.coverage cell q (cell.1.trans lq.le) (qr.le.trans cell.2.2)).1
end Stencil
end HitSide
structure Slot.StencilMass (s:Slot) (F:(fixed ℝ)→(fixed ℝ)) (V E:(fixed ℝ)):Prop where
 rep:IsInternal F
 legalF:Legal F
 mono:∀ x y,s.Cell x y→F x≤F y
 density:∀ x y,s.Cell x y →
   (Grow 2 (F y-F x) (V*(s.muOn x y/s.mu+E)))
theorem Slot.StencilMass.bound {s:Slot} {F} {V E x y:(fixed ℝ)}
   (m:s.StencilMass F V E) (e:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 E 1)) (cell:s.Cell x y):(Grow 2 (F y-F x) V):=by
 have r:Grow 2 (s.muOn x y/s.mu) 1:=Grow.of_abs_le (by
   rw [abs_div,abs_of_pos s.mu_pos,abs_one]
   exact (div_le_one s.mu_pos).mpr (s.abs_muOn x y))
 apply (m.density _ _ cell).trans
 simpa only [mul_one] using (Grow.refl V).mul (r.add (Much.grow e))
namespace HitSide.Stencil
variable {n:HitSide} {L H:Slot} {S:HFinset hPrimes}
variable (st:n.Stencil L H S)
variable {F:(fixed ℝ)→(fixed ℝ)} {V:(fixed ℝ)}
private theorem rim_small
   (m:(n.wide L H).StencilMass F V (n.error L H))
   {x y:(fixed ℝ)} (cell:(n.wide L H).Cell x y) (w:y-x≤n.rim L H):
   (Grow 2 (F y-F x) (V*n.error L H)):=by
 let s:=n.wide L H
 let d:=(n.nar L H).ell
 have le:s.muOn x y/s.mu≤4*n.error L H:=by
   apply (div_le_iff₀ s.mu_pos).mpr
   refine cell.mu_le.trans ((mul_le_mul_of_nonneg_left w (div_pos s.t_pos s.a_pos).le).trans ?_)
   calc
     s.t/s.a*n.rim L H=4*(d/s.ell)*s.mu:=by
       change s.t/s.a*(4*s.a*d)=4*(d/s.ell)*(s.t*s.ell)
       have:=s.a_pos
       have:=s.ell_pos
       field_simp
     _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (n.error37 L H).2.1
       (by norm_num)) s.mu_pos.le
 have r:Grow 2 (s.muOn x y/s.mu) (4*n.error L H):=Grow.of_abs_le (by
   rw [abs_of_nonneg (div_nonneg (s.muOn_nonneg cell.2.1) s.mu_pos.le)]
   exact le.trans (le_abs_self _))
 have a:Grow 2 (n.error L H) (n.error L H):=Grow.refl _
 rw [show 4*n.error L H=n.error L H+n.error L H+(n.error L H+n.error L H) by ring] at r
 exact (m.density _ _ cell).trans ((Grow.refl V).mul ((r.trans ((a.add a).add (a.add a))).add a))
private theorem width_of_bracket {d e f v full core V:(fixed ℝ)}
   (fog:(Grow 2 f (d*e))) (hf:(Grow 2 full V)) (hc:(Grow 2 core V))
   (gap:(Grow 2 (full-core) (V*e)))
   (low:(d-f)*core≤v) (high:v≤(d+f)*full):
   (Grow 2 (v-d*full) (V*d*e)):=by
 have x:Grow 2 (f*full) (V*d*e):=by convert fog.mul hf using 1;ring
 have y:Grow 2 (f*core) (V*d*e):=by convert fog.mul hc using 1;ring
 have z:Grow 2 (d*(full-core)) (V*d*e):=by convert (Grow.refl d).mul gap using 1;ring
 rcases le_total 0 (v-d*full) with h|h
 · exact Grow.trans (Grow.of_abs_le ((abs_of_nonneg h).le.trans
     ((show v-d*full≤f*full by linarith).trans (le_abs_self _)))) x
 exact Grow.trans (Grow.of_abs_le ((abs_of_nonpos h).le.trans
   ((show -(v-d*full)≤d*(full-core)+f*core by linarith).trans (le_abs_self _)))) (z.add y)
include st
theorem estimate (m:(n.wide L H).StencilMass F V (n.error L H))
   {l r} (cell:(n.wide L H).Cell l r):
   (Grow 2 ((hsumOn (n.inside L H S l r) fun p=>hitWeight p*(F (n.tile L H p).b-F (n.tile L H p).a))-(n.nar L H).ell*(F r-F l)) (V*(n.nar L H).ell*n.error L H)):=by
 obtain ⟨c,d,lc,cd,dr,w₁,w₂,low,high⟩:=st.bracket F m.mono m.rep cell
 have ac:=cell.1.trans lc
 have db:=dr.trans cell.2.2
 refine width_of_bracket (fog_bound n L H) (m.bound st.small cell)
   (m.bound st.small ⟨ac,cd,db⟩) ?_ low high
 convert (rim_small m ⟨cell.1,lc,cd.trans db⟩ w₁).add
   (rim_small m ⟨ac.trans cd,dr,cell.2.2⟩ w₂) using 1
 ring
end HitSide.Stencil
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Tally.Cone
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tally
open NSA Growth
variable {K:Type*} [Field K] [LinearOrder K]
def PlusBound (k x y:K):Prop:=(Grow k x y)∧0≤y
def TotLittle (k x y:K):Prop:=(x=0 ∨ (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much k x y))∧0≤y
variable [IsStrictOrderedRing K]
theorem PlusBound.cone (k:K):ConeRel (PlusBound k) where
 zero:=⟨Grow.zero _,le_rfl⟩
 add h t:=⟨(h.1.trans (Grow.of_abs_le ((abs_of_nonneg h.2).le.trans
   ((le_add_of_nonneg_right t.2).trans (le_abs_self _))))).add
   (t.1.trans (Grow.of_abs_le ((abs_of_nonneg t.2).le.trans
   ((le_add_of_nonneg_left h.2).trans (le_abs_self _))))),add_nonneg h.2 t.2⟩
 scale p h:=⟨(Grow.refl _).mul h.1,mul_nonneg p h.2⟩
theorem TotLittle.cone (k:K):ConeRel (TotLittle k) where
 zero:=⟨.inl rfl,le_rfl⟩
 add h t:=by
   refine ⟨?_,add_nonneg h.2 t.2⟩
   have a:=Grow.of_abs_le (g:=k) ((abs_of_nonneg h.2).le.trans
     ((le_add_of_nonneg_right t.2).trans (le_abs_self _)))
   have b:=Grow.of_abs_le (g:=k) ((abs_of_nonneg t.2).le.trans
     ((le_add_of_nonneg_left h.2).trans (le_abs_self _)))
   rcases h.1 with rfl|p <;> rcases t.1 with rfl|q
   · exact .inl (zero_add _)
   · rw [zero_add];exact .inr (Much.trans_grow q b)
   · rw [add_zero];exact .inr (Much.trans_grow p a)
   · exact .inr (Much.add (Much.trans_grow p a) (Much.trans_grow q b))
 scale {a x y} p h:=by
   refine ⟨?_,mul_nonneg p h.2⟩
   rcases p.eq_or_lt with rfl|w
   · exact .inl (zero_mul _)
   rcases h.1 with rfl|v
   · exact .inl (mul_zero _)
   right
   intro u
   apply v
   simpa only [←mul_assoc,inv_mul_cancel₀ w.ne',one_mul] using (Grow.refl a⁻¹).mul u
variable {I:Obj} {μ:HMeasure I} [HMeasure.SlimSupport μ] {s} [Support μ s]
instance (k):Ascend (heval μ) (PlusBound k):=(PlusBound.cone k).ascendH
instance (k):Ascend (heval μ) (TotLittle k):=(TotLittle.cone k).ascendH
variable {G:Scale} [G.ModMass μ]
instance (k):Ascend (reval (G:=G) μ) (PlusBound k):=(PlusBound.cone k).ascendR
instance (k):Ascend (reval (G:=G) μ) (TotLittle k):=(TotLittle.cone k).ascendR
end OAI.NumberTheory.RankCircuits.Tally
namespace OAI.NumberTheory.RankCircuits.Tally
open NSA Growth
set_option maxHeartbeats 500000 in
example {G:Scale} {I:Obj.{0}} (s:HFinset I) [G.Light s]
   (x y:I→G.R) (lx:Legal x) (ly:Legal y)
   (h:∀ i∈s,PlusBound 2 (x i).val (y i).val):
   (Grow 2 ((Scale.sumOn s x).val) ((Scale.sumOn s y).val)):=by
 letI : HMeasure.SlimSupport (HMeasure.count s):=G.count_slim s
 unfold Scale.sumOn
 rcases reval_cone_pair (G:=G) (f:=x) (g:=y) (HMeasure.count s) lx ly with ⟨a,b⟩|t
 · rw [a,b];exact Grow.refl _
 obtain ⟨i,u,j,v,a,b,p,q,_,r,t⟩:=t
 rw [HMeasure.supp_count] at u v
 have e:=Scale.R.val_le.mpr p
 have d:=Scale.R.val_le.mpr q
 rw [Scale.R.val_zero] at e d
 have c:=PlusBound.cone (2:fixed ℝ)
 have g:=(c.add (c.scale e (h i u)) (c.scale d (h j v))).1
 rw [r,t]
 exact g
example {I:Obj.{0}} (μ:HMeasure I) [HMeasure.SlimSupport μ] (x y:I→(fixed ℝ))
   (lx:Legal x) (ly:Legal y) (k:(fixed ℝ))
   (h:∀ i,PlusBound k (x i) (y i)):PlusBound k (heval μ x) (heval μ y):=
 by
   have c:=PlusBound.cone k
   rcases heval_cone_pair μ lx ly with ⟨a,b⟩|t
   · rw [a,b];exact c.zero
   obtain ⟨i,_,j,_,a,b,p,q,_,r,t⟩:=t
   rw [r,t]
   exact c.add (c.scale p (h i)) (c.scale q (h j))
end OAI.NumberTheory.RankCircuits.Tally
end
end
-- OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Energy
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
open Finset Real
noncomputable section
def fermionEnergy (s:Finset ℕ):ℝ:= ∑ i∈s,((i:ℝ)+1/2)
theorem fermionEnergy_nonneg (s:Finset ℕ):0≤fermionEnergy s:=
  Finset.sum_nonneg (fun i _↦by positivity)
theorem Fermion.weight_eq_twice_energy (s:State):(weight s:ℝ)=2*fermionEnergy s:=by
  simp only [weight,fermionEnergy,Nat.cast_sum,Finset.mul_sum,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  exact Finset.sum_congr rfl fun i _↦by ring
def fermionStates (H:ℝ):Finset (Finset ℕ):=Fermion.states ⌊2*H⌋
@[simp] theorem mem_fermionStates {s:Finset ℕ} {H:ℝ} :
    s∈fermionStates H↔fermionEnergy s≤H:=by
  rw [fermionStates,Fermion.mem_states,Int.le_floor,Int.cast_natCast,
    Fermion.weight_eq_twice_energy]
  constructor <;> intro h <;> linarith
theorem Fermion.states_eq_fermionStates (B:ℤ):states B=fermionStates ((B:ℝ)/2):=by
  rw [fermionStates,show 2*((B:ℝ)/2)=B by ring,Int.floor_intCast]
def fermionCount (H:ℝ):ℕ:=(fermionStates H).card
theorem fermionCount_pos {H:ℝ} (hH:0≤H):0<fermionCount H:=
  Finset.card_pos.mpr ⟨∅,mem_fermionStates.mpr (by simpa [fermionEnergy] using hH)⟩
def fermionLogPartition (a:ℝ):ℝ:=
  ∑' i:ℕ,Real.log (1+Real.exp (-a*((i:ℝ)+1/2)))
private theorem summable_modeWeight {a:ℝ} (ha:0<a) :
    Summable (fun i:ℕ↦Real.exp (-a*((i:ℝ)+1/2))):=
  Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun _↦by linarith)
theorem summable_fermionWeight {a:ℝ} (ha:0<a) :
    Summable (fun s:Finset ℕ↦Real.exp (-a*fermionEnergy s)):=by
  simpa only [fermionEnergy,Finset.mul_sum,Real.exp_sum] using
    summable_finsetProd_of_summable_nonneg (fun i↦Real.exp_nonneg _) (summable_modeWeight ha)
theorem tsum_fermionWeight {a:ℝ} (ha:0<a) :
    ∑' s:Finset ℕ,Real.exp (-a*fermionEnergy s)=Real.exp (fermionLogPartition a):=by
  rw [fermionLogPartition,Real.rexp_tsum_eq_tprod (fun _↦by positivity)
    (Real.summable_log_one_add_of_summable (summable_modeWeight ha)),
    tprod_one_add (summable_finsetProd_of_summable_nonneg (fun _↦Real.exp_nonneg _)
      (summable_modeWeight ha))]
  simp only [fermionEnergy,Finset.mul_sum,Real.exp_sum]
theorem fermionCount_le_exp {a:ℝ} (ha:0<a) (H:ℝ) :
    (fermionCount H:ℝ)≤Real.exp (a*H+fermionLogPartition a):=by
  have hsum:=(summable_fermionWeight ha).sum_le_tsum (fermionStates H)
    (fun s _↦(Real.exp_pos _).le)
  rw [tsum_fermionWeight ha] at hsum
  have hmin : ∑ s∈fermionStates H,Real.exp (-a*H) ≤
      ∑ s∈fermionStates H,Real.exp (-a*fermionEnergy s):=
    Finset.sum_le_sum fun s hs↦Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (mem_fermionStates.mp hs) (by linarith))
  have h:=hmin.trans hsum
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  rw [Real.exp_add]
  simpa [fermionCount,← Real.exp_add,mul_assoc,mul_comm (Real.exp (a*H))] using
    mul_le_mul_of_nonneg_right h (Real.exp_pos (a*H)).le
end
end
section
open Filter Real
open scoped Topology
private theorem exists_tilt_near_one {s c:ℝ} (hc:c<2*s) :
    ∃ q:ℝ,0<q∧q<1∧c<s*q+s*q ^ 3:=by
  have ht:Tendsto (fun q:ℝ↦s*q+s*q ^ 3) (𝓝[<] 1) (𝓝 (2*s)):=by
    have h:Continuous (fun q:ℝ↦s*q+s*q ^ 3):=by fun_prop
    simpa [two_mul] using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Set.Iio 1))
  have hp:∀ᶠ q:ℝ in 𝓝[<] 1,0<q:=nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)
  have hlt:∀ᶠ q:ℝ in 𝓝[<] 1,q<1:=self_mem_nhdsWithin
  exact (hp.and (hlt.and (ht.eventually (eventually_gt_nhds hc)))).exists
theorem tendsto_log_fermionCount_div_sqrt_of_partition {A:ℝ} (hA:0<A)
    (hF:∀ k:ℝ,0<k→Tendsto (fun X:ℝ↦fermionLogPartition (k/X)/X)
      atTop (𝓝 (A/k)))
    (hlower:∀ q:ℝ,0<q→q<1 → ∀ᶠ X:ℝ in atTop,
      fermionLogPartition ((√A/q)/X)+(√A*q ^ 3)*X-log 2 ≤
        log (fermionCount (X ^ 2))) :
    Tendsto (fun H:ℝ↦log (fermionCount H)/√H) atTop (𝓝 (2*√A)):=by
  have hs:0 < √A:=sqrt_pos.mpr hA
  have hsq:=sq_sqrt hA.le
  have hX:∀ᶠ X:ℝ in atTop,0<X:=eventually_gt_atTop 0
  have hscaled:Tendsto (fun X:ℝ↦log (fermionCount (X ^ 2))/X) atTop (𝓝 (2*√A)):=by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      obtain ⟨q,hq,hq1,hqc⟩:=exists_tilt_near_one hc
      have hquot:A/(√A/q) = √A*q:=by field_simp;nlinarith
      have hzero:Tendsto (fun X:ℝ↦log 2/X) atTop (𝓝 0):=
        tendsto_const_nhds.div_atTop tendsto_id
      have ht:=((hF (√A/q) (div_pos hs hq)).add_const (√A*q ^ 3)).sub hzero
      rw [hquot,sub_zero] at ht
      filter_upwards [ht.eventually (eventually_gt_nhds hqc),hlower q hq hq1,hX] with X h₁ h₂ hpos
      apply lt_of_lt_of_le h₁
      calc
        fermionLogPartition ((√A/q)/X)/X+√A*q ^ 3-log 2/X =
            (fermionLogPartition ((√A/q)/X)+(√A*q ^ 3)*X-log 2)/X:=by
              field_simp
        _≤_:=div_le_div_of_nonneg_right h₂ hpos.le
    · intro c hc
      have ht:=(hF (√A) hs).const_add (√A)
      have heq : √A+A/√A=2*√A:=by field_simp;nlinarith
      rw [heq] at ht
      filter_upwards [ht.eventually (eventually_lt_nhds hc),hX] with X hbound hpos
      apply lt_of_le_of_lt _ hbound
      have hcount:0<(fermionCount (X ^ 2):ℝ):=by
        exact_mod_cast fermionCount_pos (sq_nonneg X)
      have hlog:=(log_le_log hcount (fermionCount_le_exp (div_pos hs hpos) (X ^ 2)))
      rw [log_exp] at hlog
      calc
        log (fermionCount (X ^ 2))/X ≤
            ((√A/X)*X ^ 2+fermionLogPartition (√A/X))/X:=
              div_le_div_of_nonneg_right hlog hpos.le
        _ = √A+fermionLogPartition (√A/X)/X:=by field_simp
  apply (hscaled.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with H hH
  simp [Function.comp_apply,sq_sqrt hH]
theorem tendsto_logb_fermionCount_div_sqrt_of_log {L:ℝ}
    (h:Tendsto (fun H:ℝ↦log (fermionCount H)/√H) atTop (𝓝 L)) :
    Tendsto (fun H:ℝ↦logb 2 (fermionCount H)/√H) atTop (𝓝 (L/log 2)):=by
  simpa only [logb,div_right_comm (log _) (log 2)] using h.div_const (log 2)
end
section
noncomputable section
section
open MeasureTheory Real Set Filter Topology
def fermionProfile (x:ℝ):ℝ:=log (1+exp (-x))
def fermionFreeEnergy:ℝ:= ∫ x in Ioi (0:ℝ),fermionProfile x
theorem fermionProfile_pos (x:ℝ):0<fermionProfile x:=
  log_pos (by simpa using exp_pos (-x))
private theorem antitone_fermionProfile:Antitone fermionProfile:=by
  intro x y hxy
  exact log_le_log (by positivity) (add_le_add_right (exp_le_exp.mpr (neg_le_neg hxy)) 1)
private theorem summable_profile_nat {a:ℝ} (ha:0<a) :
    Summable (fun i:ℕ↦fermionProfile (a*i)):=by
  simpa only [fermionProfile,neg_mul] using Real.summable_log_one_add_of_summable
    (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun i:ℕ↦le_refl (i:ℝ)))
private theorem integrable_profile_scaled {a:ℝ} (ha:0<a) :
    IntegrableOn (fun x:ℝ↦fermionProfile (a*x)) (Ioi 0):=
  (antitone_fermionProfile.comp_monotone (fun _ _ h↦mul_le_mul_of_nonneg_left h ha.le)).antitoneOn (Ici 0)
    |>.integrableOn_Ioi_zero_of_summable (summable_profile_nat ha) (fun x _↦(fermionProfile_pos (a*x)).le)
theorem fermionFreeEnergy_pos:0<fermionFreeEnergy:=by
  have hi:IntegrableOn fermionProfile (Ioi 0):=by
    simpa using integrable_profile_scaled zero_lt_one
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x↦(fermionProfile_pos x).le) hi).mpr
  have hs:Function.support fermionProfile=univ:=
    Set.eq_univ_of_forall fun x↦(fermionProfile_pos x).ne'
  rw [hs,univ_inter]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi
set_option maxHeartbeats 1600000 in
theorem fermionLogPartition_integral_bounds {a:ℝ} (ha:0<a) :
    fermionFreeEnergy-a*fermionProfile 0≤a*fermionLogPartition a ∧
    a*fermionLogPartition a≤fermionFreeEnergy+a*fermionProfile 0:=by
  let F (x:ℝ):=fermionProfile (a*x)
  have anti:Antitone F:=antitone_fermionProfile.comp_monotone
    (fun _ _ h↦mul_le_mul_of_nonneg_left h ha.le)
  have nonneg (x:ℝ):0≤F x:=(fermionProfile_pos _).le
  have hs:Summable (fun i:ℕ↦F i):=summable_profile_nat ha
  have hm:Summable (fun i:ℕ↦F (i+1/2)):=
    hs.of_nonneg_of_le (fun i↦nonneg _) (fun i↦anti (by linarith))
  have hl : ∑' i:ℕ,F (i+1/2) ≤ ∑' i:ℕ,F i:=
    hm.tsum_le_tsum (fun i↦anti (by linarith)) hs
  have hr : ∑' i:ℕ,F (i+1:ℕ) ≤ ∑' i:ℕ,F (i+1/2):=
    (summable_nat_add_iff 1 |>.mpr hs).tsum_le_tsum (fun i↦anti (by push_cast;linarith)) hm
  have h₁:=(anti.antitoneOn (Ici 0)).tsum_le_integral (integrable_profile_scaled ha) (fun x _↦nonneg x)
  have h₂:=(anti.antitoneOn (Ici 0)).integral_le_tsum hs (fun x _↦nonneg x)
  have heq:=hs.tsum_eq_zero_add
  have hi:a*(∫ x in Ioi 0,F x)=fermionFreeEnergy:=by
    unfold F
    rw [integral_comp_mul_left_Ioi fermionProfile _ ha,smul_eq_mul,mul_inv_cancel_left₀ ha.ne',mul_zero]
    rfl
  have hmEq:(∑' i:ℕ,F (i+1/2))=fermionLogPartition a:=by
    simp only [F,fermionProfile,fermionLogPartition,neg_mul]
  have hF:F 0=fermionProfile 0:=by simp [F]
  rw [← hmEq,← hi,← hF]
  constructor
  · rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ ha.le
    change (∑' i:ℕ,F (i:ℝ))=F (0:ℕ)+∑' i:ℕ,F (i+1:ℕ) at heq
    norm_cast at heq
    linarith
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith
theorem tendsto_fermionFreeEnergy :
    Tendsto (fun a:ℝ↦a*fermionLogPartition a) (𝓝[>] 0) (𝓝 fermionFreeEnergy):=by
  have h0:Tendsto (fun a:ℝ↦a*fermionProfile 0) (𝓝[>] 0) (𝓝 0):=by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)).mul_const
      (fermionProfile 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h0.const_sub fermionFreeEnergy) (by simpa using h0.const_add fermionFreeEnergy)
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).2
end
end
end
section
open Filter Real
open scoped Topology
theorem eventually_exp_le_exp_div_of_rate {F G:ℝ→ℝ} {c:ℝ} (hc:c<0)
    (h:Tendsto (fun X↦(F X-G X)/X) atTop (𝓝 c)) {d:ℝ} (hd:0<d) :
    ∀ᶠ X in atTop,exp (F X)≤exp (G X)/d:=by
  have hz:Tendsto (fun X:ℝ↦-log d/X) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (-log d)
  filter_upwards [h.eventually_lt hz hc,eventually_gt_atTop (0:ℝ)] with X hX hpos
  have hsub:=(div_lt_div_iff_of_pos_right hpos).mp hX
  rw [← exp_log hd,← exp_sub]
  exact exp_le_exp.mpr (by linarith)
private theorem eventually_fermion_tilt {A k t w:ℝ} (hk:0<k) (ht:0<t)
    (hF:∀ k:ℝ,0<k →
      Tendsto (fun X:ℝ↦fermionLogPartition (k/X)/X) atTop (𝓝 (A/k)))
    (hgap:(t-k)*w+A/t-A/k<0) :
    ∀ᶠ X:ℝ in atTop,exp ((t/X-k/X)*(w*X ^ 2)+fermionLogPartition (t/X)) ≤
      exp (fermionLogPartition (k/X))/4:=by
  apply eventually_exp_le_exp_div_of_rate hgap _ (by norm_num)
  refine (((hF t ht).const_add ((t-k)*w)).sub (hF k hk)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  field_simp
theorem eventually_fermion_tilt_tails {A q:ℝ} (hA:0<A)
    (hF:∀ k:ℝ,0<k →
      Tendsto (fun X:ℝ↦fermionLogPartition (k/X)/X) atTop (𝓝 (A/k)))
    (hq:0<q) (hq1:q<1) :
    let k:=sqrt A/q
    let a:=q*k
    let b:=k/q
    ∀ᶠ X:ℝ in atTop,0<X ∧
      exp ((b/X-k/X)*(q ^ 4*X ^ 2)+fermionLogPartition (b/X)) ≤
        exp (fermionLogPartition (k/X))/4 ∧
      exp ((a/X-k/X)*X ^ 2+fermionLogPartition (a/X)) ≤
        exp (fermionLogPartition (k/X))/4:=by
  dsimp only
  let k:=sqrt A/q
  have hk:0<k:=div_pos (sqrt_pos.mpr hA) hq
  have hAk:A=(q*k) ^ 2:=by
    rw [show q*k=sqrt A by dsimp [k];field_simp,sq_sqrt hA.le]
  have gap₁:(k/q-k)*q ^ 4+A/(k/q)-A/k<0:=by
    rw [show (k/q-k)*q ^ 4+A/(k/q)-A/k = -(1-q) ^ 2*k*q ^ 2 by
      rw [hAk];field_simp;ring]
    have hp:0<(1-q) ^ 2*k*q ^ 2:=by positivity
    linarith
  have gap₂:(q*k-k)*1+A/(q*k)-A/k<0:=by
    rw [show (q*k-k)*1+A/(q*k)-A/k = -(1-q) ^ 2*k by
      rw [hAk];field_simp;ring]
    have hp:0<(1-q) ^ 2*k:=by positivity
    linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_fermion_tilt hk (div_pos hk hq) hF gap₁,
    eventually_fermion_tilt hk (mul_pos hq hk) hF gap₂] with X hX h₁ h₂
  exact ⟨hX,h₁,by simpa only [one_mul] using h₂⟩
end
section
open Real
theorem fermionPartition_le_window {a w b:ℝ} (ha:0<a) (haw:a<w) (hwb:w<b)
    (L H:ℝ):exp (fermionLogPartition w) ≤
    exp ((b-w)*L+fermionLogPartition b)+fermionCount H*exp (-w*L) +
      exp ((a-w)*H+fermionLogPartition a):=by
  classical
  let mid (s:Finset ℕ):=if s∈fermionStates H then exp (-w*L) else 0
  have hm:HasSum mid ((fermionCount H:ℝ)*exp (-w*L)):=by
    have h:=hasSum_sum_of_ne_finset_zero (L:= .unconditional _) (s:=fermionStates H) (f:=mid)
      (fun s hs↦by simp only [mid,hs,↓reduceIte])
    have hh : ∑ s∈fermionStates H,mid s=(fermionCount H:ℝ)*exp (-w*L):=calc
      _ = ∑ _s∈fermionStates H,exp (-w*L):=
        Finset.sum_congr rfl (fun s hs↦by simp only [mid,hs,↓reduceIte])
      _=_:=by simp [fermionCount]
    exact hh ▸ h
  have hw (c:ℝ) (hc:0<c):HasSum (fun s:Finset ℕ↦exp (-c*fermionEnergy s))
      (exp (fermionLogPartition c)):=tsum_fermionWeight hc ▸ (summable_fermionWeight hc).hasSum
  have hb:=((hw b (ha.trans (haw.trans hwb))).mul_left (exp ((b-w)*L)))
  have hr:=((hw a ha).mul_left (exp ((a-w)*H)))
  rw [exp_add,exp_add]
  apply hasSum_le _ (hw w (ha.trans haw)) ((hb.add hm).add hr)
  intro s
  have hmid:0≤ mid s:=by simp only [mid];split <;> positivity
  have hlow:0≤exp ((b-w)*L)*exp (-b*fermionEnergy s):=by positivity
  have hhigh:0≤exp ((a-w)*H)*exp (-a*fermionEnergy s):=by positivity
  rcases le_total (fermionEnergy s) L with h|h
  · have he : -w*fermionEnergy s≤(b-w)*L+-b*fermionEnergy s:=by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwb.le) (sub_nonneg.mpr h)]
    have hh:=Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
  by_cases hs:fermionEnergy s≤H
  · have hle:exp (-w*fermionEnergy s)≤ mid s:=by
      simp only [mid,mem_fermionStates.mpr hs,↓reduceIte]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))
    linarith
  · have he : -w*fermionEnergy s≤(a-w)*H+-a*fermionEnergy s:=by
      nlinarith [mul_nonneg (sub_nonneg.mpr haw.le) (sub_nonneg.mpr (le_of_not_ge hs))]
    have hh:=Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
end
section
open Filter Real
open scoped Topology
private theorem tendsto_fermionLogPartition_scaled (k:ℝ) (hk:0<k) :
    Tendsto (fun X:ℝ↦fermionLogPartition (k/X)/X) atTop (𝓝 (fermionFreeEnergy/k)):=by
  have ht:Tendsto (fun X:ℝ↦k/X) atTop (𝓝[>] 0):=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop k,(eventually_gt_atTop (0:ℝ)).mono
      (fun _ hx↦div_pos hk hx)⟩
  refine ((tendsto_fermionFreeEnergy.comp ht).div_const k).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  dsimp only [Function.comp_apply]
  field_simp
private theorem eventually_fermionCount_sqrt_lower (q:ℝ) (hq:0<q) (hq1:q<1) :
    ∀ᶠ X:ℝ in atTop,fermionLogPartition ((√fermionFreeEnergy/q)/X) +
      (√fermionFreeEnergy*q ^ 3)*X-log 2≤log (fermionCount (X ^ 2)):=by
  let k:= √fermionFreeEnergy/q
  let a:=q*k
  let b:=k/q
  have hk:0<k:=div_pos (sqrt_pos.mpr fermionFreeEnergy_pos) hq
  have ha:0<a:=mul_pos hq hk
  have haw:a<k:=by dsimp [a];nlinarith [mul_pos (sub_pos.mpr hq1) hk]
  have hwb:k<b:=(lt_div_iff₀ hq).mpr (by simpa [mul_comm] using haw)
  filter_upwards [eventually_fermion_tilt_tails fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled hq hq1] with X ⟨hX,hlow,hhigh⟩
  have hwindow:=fermionPartition_le_window (div_pos ha hX)
    ((div_lt_div_iff_of_pos_right hX).mpr haw) ((div_lt_div_iff_of_pos_right hX).mpr hwb)
    (q ^ 4*X ^ 2) (X ^ 2)
  have half:exp (fermionLogPartition (k/X))/2 ≤
      (fermionCount (X ^ 2):ℝ)*exp (-(k/X)*(q ^ 4*X ^ 2)):=by
    linarith only [hwindow,hlow,hhigh]
  have key : -(k/X)*(q ^ 4*X ^ 2) = -((√fermionFreeEnergy*q ^ 3)*X):=by
    dsimp [k]
    field_simp
  rw [key,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at half
  rw [le_log_iff_exp_le (by exact_mod_cast fermionCount_pos (sq_nonneg X)),exp_sub,exp_add,
    exp_log (by norm_num:(0:ℝ)<2)]
  linarith only [half]
theorem tendsto_log_fermionCount_div_sqrt :
    Tendsto (fun H:ℝ↦log (fermionCount H)/√H) atTop (𝓝 (2*√fermionFreeEnergy)):=
  tendsto_log_fermionCount_div_sqrt_of_partition fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled eventually_fermionCount_sqrt_lower
theorem tendsto_logb_fermionCount_div_sqrt :
    Tendsto (fun H:ℝ↦logb 2 (fermionCount H)/√H) atTop
      (𝓝 (2*√fermionFreeEnergy/log 2)):=
  tendsto_logb_fermionCount_div_sqrt_of_log tendsto_log_fermionCount_div_sqrt
end
section
namespace Fermion
open Filter Real
open scoped Topology
theorem tendsto_label_log_of_states {H:ℕ→ℕ} {t:ℝ} (ht:0<t)
    (h:Tendsto (fun n:ℕ↦logb 2 ((states (H n)).card)/n) atTop (𝓝 t)) :
    Tendsto (fun n:ℕ↦logb 2 (Fintype.card (Label (H n)))/n) atTop (𝓝 t):=by
  have hcount:∀ᶠ n:ℕ in atTop,2≤(states (H n)).card:=by
    filter_upwards [h.eventually (eventually_gt_nhds ht)] with n hn
    by_contra! hsmall
    interval_cases (states (H n)).card <;> simp at hn
  have hbounds:∀ᶠ n:ℕ in atTop,
      logb 2 (states (H n)).card-1≤logb 2 (Fintype.card (Label (H n))) ∧
      logb 2 (Fintype.card (Label (H n)))≤logb 2 (states (H n)).card:=by
    filter_upwards [hcount] with n hn
    rw [card_label]
    have hc:(2:ℝ)≤(states (H n)).card:=by exact_mod_cast hn
    have hp:(0:ℝ)<(states (H n)).card-1:=by linarith
    rw [Nat.cast_sub (by omega:1≤(states (H n)).card),Nat.cast_one]
    constructor
    · have hhalf:=logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num)
          (show 0<((states (H n)).card:ℝ)/2 by positivity)
          (show ((states (H n)).card:ℝ)/2≤(states (H n)).card-1 by linarith)
      simpa [logb_div (show ((states (H n)).card:ℝ)≠0 by positivity) (by norm_num:(2:ℝ)≠0),
        logb_self_eq_one] using hhalf
    · exact logb_le_logb_of_le (by norm_num) hp (by linarith)
  have hlow:=h.sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h
  · filter_upwards [hbounds] with n hn
    simpa only [sub_div] using div_le_div_of_nonneg_right hn.1 (Nat.cast_nonneg n:(0:ℝ)≤n)
  · filter_upwards [hbounds] with n hn
    exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg n)
theorem tendsto_logb_cube_overhead {H:ℕ→ℕ} {q:ℝ} (hq:0≤q)
    (hH:∀ n:ℕ,(H n:ℝ)≤q*(n:ℝ) ^ 2) :
    Tendsto (fun n:ℕ↦logb 2 ((H n+1:ℕ) ^ 3)/n) atTop (𝓝 0):=by
  have hlog:Tendsto (fun n:ℕ↦logb 2 (n:ℝ)/n) atTop (𝓝 0):=by
    simpa [Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hup:=(tendsto_const_div_atTop_nhds_zero_nat (logb 2 (q+1))).add (hlog.const_mul 2)
  have hupper:=hup.const_mul 3
  simp only [mul_zero,add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall fun n↦div_nonneg
      (logb_nonneg (by norm_num) (by exact_mod_cast (Nat.one_le_pow 3 _ (by omega):1≤(H n+1) ^ 3)))
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn':(1:ℝ)≤n:=by exact_mod_cast hn
    have hq':0<q+1:=by linarith
    have hm:=logb_le_logb_of_le (b:=(2:ℝ)) (by norm_num)
      (show 0<(H n:ℝ)+1 by positivity)
      (show (H n:ℝ)+1≤(q+1)*(n:ℝ) ^ 2 by nlinarith [hH n])
    rw [logb_mul hq'.ne' (by positivity),logb_pow] at hm
    push_cast
    rw [logb_pow]
    push_cast at hm ⊢
    have hh:=div_le_div_of_nonneg_right hm (Nat.cast_nonneg n:(0:ℝ)≤n)
    simpa only [add_div,mul_div_assoc] using
      mul_le_mul_of_nonneg_left hh (by norm_num:(0:ℝ)≤3)
end Fermion
end
section
noncomputable section
namespace Fermion
open Filter Real
open scoped Topology
private abbrev countCoefficient:ℝ:=2*√fermionFreeEnergy/log 2
private theorem countCoefficient_pos:0<countCoefficient:=
  div_pos (mul_pos (by norm_num) (sqrt_pos.mpr fermionFreeEnergy_pos)) (log_pos (by norm_num))
private theorem tendsto_natCast_sq :
    Tendsto (fun n:ℕ↦(n:ℝ) ^ 2) atTop atTop:=
  (tendsto_pow_atTop (by norm_num:2≠0)).comp tendsto_natCast_atTop_atTop
private theorem tendsto_floor_scaled (a:ℝ) :
    Tendsto (fun n:ℕ↦(⌊a*(n:ℝ) ^ 2⌋ : ℝ)/(n:ℝ) ^ 2) atTop (𝓝 a):=by
  have he:Tendsto (fun n:ℕ↦1/(n:ℝ) ^ 2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_natCast_sq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub he)
    (tendsto_const_nhds (x:=a))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn':0<(n:ℝ) ^ 2:=by positivity
    rw [le_div_iff₀ hn',sub_mul,inv_mul_cancel₀ hn'.ne']
    linarith [Int.lt_floor_add_one (a*(n:ℝ)^2)]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
private theorem tendsto_states_log {B:ℕ→ℤ} {w:ℝ} (hw:0<w)
    (hB:Tendsto (fun n:ℕ↦(B n:ℝ)/2/(n:ℝ)^2) atTop
      (𝓝 (w/countCoefficient ^ 2))) :
    Tendsto (fun n:ℕ↦logb 2 ((states (B n)).card)/n) atTop (𝓝 (√w)):=by
  have hc:=countCoefficient_pos
  let X (n:ℕ):ℝ:=(B n:ℝ)/2
  have hp:0<w/countCoefficient ^ 2:=by positivity
  have hX:Tendsto X atTop atTop:=by
    refine (hB.pos_mul_atTop hp tendsto_natCast_sq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by positivity)
  have hs:Tendsto (fun n:ℕ↦√(X n)/n) atTop (𝓝 (√w/countCoefficient)):=by
    simpa only [Real.sqrt_div (show 0≤w from hw.le),Real.sqrt_sq hc.le,
      Real.sqrt_div' _ (sq_nonneg (_:ℝ)),Real.sqrt_sq (Nat.cast_nonneg _)] using hB.sqrt
  have ha:=(tendsto_logb_fermionCount_div_sqrt.comp hX).mul hs
  change Tendsto _ _ (𝓝 (countCoefficient*(√w/countCoefficient))) at ha
  rw [show countCoefficient*(√w/countCoefficient) = √w by rw [mul_comm,div_mul_cancel₀ _ hc.ne']] at ha
  refine ha.congr' ?_
  filter_upwards [hX.eventually_gt_atTop 0] with n hn
  change logb 2 (fermionCount (X n))/√(X n)*(√(X n)/n)=_
  rw [states_eq_fermionStates]
  unfold fermionCount
  field_simp [ne_of_gt (sqrt_pos.mpr hn)]
  rfl
private def scaledCutoff (x:ℝ) (n:ℕ):ℕ:=
  ⌊(2*x ^ 2/countCoefficient ^ 2)*(n:ℝ) ^ 2⌋₊
private def scaledShift (δ:ℝ) (n:ℕ):ℤ:=
  ⌊(δ/countCoefficient ^ 2)*(n:ℝ) ^ 2⌋
private theorem scaledCutoff_le (x:ℝ) (n:ℕ) :
    (scaledCutoff x n:ℝ)≤(2*x ^ 2/countCoefficient ^ 2)*(n:ℝ)^2:=
  Nat.floor_le (by positivity)
private theorem tendsto_scaledCutoff (x:ℝ) :
    Tendsto (fun n:ℕ↦(scaledCutoff x n:ℝ)/2/(n:ℝ)^2) atTop
      (𝓝 (x ^ 2/countCoefficient ^ 2)):=by
  have h:=((tendsto_nat_floor_mul_div_atTop
    (show 0≤2*x ^ 2/countCoefficient ^ 2 by positivity)).comp tendsto_natCast_sq).div_const 2
  convert h using 1
  · funext n
    dsimp [scaledCutoff]
    ring
  · congr 1
    ring
private theorem tendsto_scaledShift (δ:ℝ) :
    Tendsto (fun n:ℕ↦(scaledShift δ n:ℝ)/(n:ℝ)^2) atTop
      (𝓝 (δ/countCoefficient ^ 2)):=
  tendsto_floor_scaled _
private theorem tendsto_shifted_cutoffs (t u δ:ℝ) :
    Tendsto (fun n:ℕ↦(((scaledCutoff u n:ℤ)+scaledCutoff t n +
      2*scaledShift δ n:ℤ):ℝ)/2/(n:ℝ)^2) atTop
        (𝓝 ((t^2+u^2+δ)/countCoefficient ^ 2)) ∧
    Tendsto (fun n:ℕ↦(((scaledCutoff u n:ℤ)+scaledCutoff t n -
      2*scaledShift δ n:ℤ):ℝ)/2/(n:ℝ)^2) atTop
        (𝓝 ((t^2+u^2-δ)/countCoefficient ^ 2)):=by
  have h:=(tendsto_scaledCutoff t).add (tendsto_scaledCutoff u)
  constructor
  · convert h.add (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
  · convert h.sub (tendsto_scaledShift δ) using 1
    · funext n
      push_cast
      ring
    · congr 1
      ring
private theorem eventually_dim_pos {D:ℕ→ℕ} {l:ℝ} (hl:0<l)
    (h:Tendsto (fun n:ℕ↦logb 2 (D n)/n) atTop (𝓝 l)) :
    ∀ᶠ n in atTop,0<D n:=by
  filter_upwards [h.eventually_const_lt hl] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn
private theorem tendsto_logb_product {D Q:ℕ→ℕ} {w:ℝ} (hw:0<w)
    (hD:Tendsto (fun n:ℕ↦logb 2 (D n)/n) atTop (𝓝 w))
    (hQ:Tendsto (fun n:ℕ↦logb 2 (Q n)/n) atTop (𝓝 0)) (hq:∀ n,0<Q n) :
    Tendsto (fun n:ℕ↦logb 2 (Q n*D n:ℕ)/n) atTop (𝓝 w):=by
  refine (by simpa using hQ.add hD:Tendsto _ _ (𝓝 w)).congr' ?_
  filter_upwards [eventually_dim_pos hw hD] with n hn
  simp only [Nat.cast_mul,logb_mul (b:=2) (x:=(Q n:ℝ)) (y:=(D n:ℝ))
    (by exact_mod_cast (hq n).ne') (by exact_mod_cast hn.ne'),add_div]
theorem exists_scaled_dimensions (t u δ:ℝ) (ht:0<t) (hu:0<u)
    (hlo : -(t^2+u^2)<δ) (hhi:δ<t^2+u^2) :
    ∃ (H E:ℕ→ℕ) (s:ℕ→ℤ),
      (∀ᶠ n in atTop,0<Fintype.card (Label (H n))∧0<(states (E n)).card) ∧
      Tendsto (fun n:ℕ↦logb 2 (Fintype.card (Label (H n)))/n) atTop (𝓝 t) ∧
      Tendsto (fun n:ℕ↦logb 2 ((states (E n)).card)/n) atTop (𝓝 u) ∧
      Tendsto (fun n:ℕ↦logb 2 (((H n+1)^3*(states ((E n:ℤ)+H n+2*s n)).card:ℕ))/n)
        atTop (𝓝 (√(t^2+u^2+δ))) ∧
      Tendsto (fun n:ℕ↦logb 2 (((H n+1)^3*(states ((E n:ℤ)+H n-2*s n)).card:ℕ))/n)
        atTop (𝓝 (√(t^2+u^2-δ))):=by
  let H:=scaledCutoff t
  let E:=scaledCutoff u
  let s:=scaledShift δ
  have hstate (x:ℝ) (hx:0<x) :
      Tendsto (fun n:ℕ↦logb 2 ((states (scaledCutoff x n)).card)/n) atTop (𝓝 x):=by
    have hx':=@tendsto_states_log (fun n↦(scaledCutoff x n:ℤ)) (x^2) (by positivity)
      (by simpa only [Int.cast_natCast] using tendsto_scaledCutoff x)
    simpa only [sqrt_sq hx.le] using hx'
  have hlabel:=tendsto_label_log_of_states ht (hstate t ht)
  have htag:=tendsto_logb_cube_overhead (by positivity:0≤2*t^2/countCoefficient^2)
    (scaledCutoff_le t)
  obtain ⟨hp,hm⟩:=tendsto_shifted_cutoffs t u δ
  refine ⟨H,E,s,(eventually_dim_pos ht hlabel).and (eventually_dim_pos hu (hstate u hu)),
    hlabel,hstate u hu,?_,?_⟩
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hp)
      (by simpa only [H,Nat.cast_pow] using htag) (fun _↦by positivity)
  · exact tendsto_logb_product (sqrt_pos.mpr (by linarith)) (tendsto_states_log (by linarith) hm)
      (by simpa only [H,Nat.cast_pow] using htag) (fun _↦by positivity)
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
-- OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
namespace Fermion
open scoped BigOperators
variable {α k E:Type*} [CommRing k] [Ring E] [Algebra k E]
def normal (k:Type*) [CommRing k] [Algebra k E] (C A:α→E):List α→E
 | []=>1
 |f :: r=>C f*normal k C A r+(-1:k) ^ r.length • (normal k C A r*A f)
private def contractions (C A:α→E) (κ:α→α→k) (x:α) (r:List α):E:=
  ∑ j:Fin r.length,((-1:k) ^ j.val*κ x r[j.val]) • normal k C A (r.eraseIdx j.val)
private theorem contractions_cons (C A:α→E) (κ:α→α→k) (x f:α) (r:List α) :
    contractions C A κ x (f :: r)=κ x f • normal k C A r -
      C f*contractions C A κ x r +
      (-1:k) ^ r.length • (contractions C A κ x r*A f):=by
  classical
  unfold contractions
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,List.getElem_cons_zero,List.eraseIdx_zero,
    Fin.val_succ,List.getElem_cons_succ,List.eraseIdx_cons_succ,normal,Finset.mul_sum,
    Finset.sum_mul,Finset.smul_sum,← Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hlen:(r.eraseIdx j.val).length+1=r.length:=by
    have hj:=j.isLt
    rw [List.length_eraseIdx_of_lt j.isLt]
    omega
  have hsign:(-1:k) ^ r.length = -((-1:k) ^ (r.eraseIdx j.val).length):=by
    conv_lhs=>rw [← hlen,pow_succ]
    simp
  simp [hsign,pow_succ,smul_add,smul_smul,mul_comm,
    mul_left_comm]
theorem ann_mul_normal (C A:α→E) (κ:α→α→k)
    (hac:∀ x y,A x*C y+C y*A x=algebraMap k E (κ x y))
    (haa:∀ x y,A x*A y+A y*A x=0) (x:α) (r:List α) :
    A x*normal k C A r=(-1:k) ^ r.length • (normal k C A r*A x) +
      ∑ j:Fin r.length,((-1:k) ^ j.val*κ x r[j.val]) • normal k C A (r.eraseIdx j.val):=by
  change _=_+contractions C A κ x r
  induction r with
 |nil=>simp [normal,contractions]
 |cons f r ih =>
    have hc:=eq_sub_of_add_eq (hac x f)
    have ha:=eq_neg_of_add_eq_zero_left (haa x f)
    rw [contractions_cons,normal,List.length_cons,pow_succ]
    simp only [mul_neg,mul_one,neg_smul,mul_add,mul_smul_comm,← mul_assoc (A x),hc,
      sub_mul,mul_assoc (C f),ih,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      (add_mul),smul_add,mul_assoc,ha,mul_neg,smul_neg]
    abel
end Fermion
end
section
namespace Fermion
open scoped BigOperators
variable {α:Type*}
def Matching:List α→List α→Type
 | [],_=>Unit
 |_ :: l,r=>Matching l r ⊕ Σ j:Fin r.length,Matching l (r.eraseIdx j.val)
instance matchingFintype:(l r:List α)→Fintype (Matching l r)
 | [],_=>inferInstanceAs (Fintype Unit)
 |_ :: l,r=>by
    letI:=matchingFintype l r
    letI (j:Fin r.length):=matchingFintype l (r.eraseIdx j.val)
    exact inferInstanceAs (Fintype (_ ⊕ Σ _:Fin r.length,_))
namespace Matching
def residual : {l r:List α}→Matching l r→List α
 | [],r,_=>r
 |x :: _,_,.inl m=>x :: residual m
 |_ :: _,_,.inr ⟨_,m⟩=>residual m
def weight {k:Type*} [CommRing k] (κ:α→α→k) :
    {l r:List α}→Matching l r→k
 | [],_,_=>1
 |_ :: _,_,.inl m=>weight κ m
 |x :: l,r,.inr ⟨j,m⟩ =>
    ((-1:k) ^ l.length*((-1:k) ^ j.val*κ x r[j.val]))*weight κ m
theorem residual_sign {k:Type*} [CommRing k] (l r:List α) (p:Matching l r) :
    (-1:k) ^ (residual p).length=(-1:k) ^ l.length*(-1:k) ^ r.length:=by
  induction l generalizing r with
 |nil=>simp [residual]
 |cons x l ih =>
    rcases p with p|⟨j,p⟩
    · simpa [residual,pow_succ,mul_assoc,mul_comm,mul_left_comm] using
        congrArg (fun v:k↦v*(-1)) (ih r p)
    · rw [residual,ih]
      have h:=j.isLt
      have hlen:(r.eraseIdx j.val).length+1=r.length:=by
        rw [List.length_eraseIdx_of_lt h]
        omega
      rw [List.length_cons,← congrArg (fun n:ℕ↦(-1:k) ^ n) hlen,pow_succ,pow_succ]
      ring
end Matching
variable {k E:Type*} [CommRing k] [Ring E] [Algebra k E]
def wickSum (κ:α→α→k) (H:List α→E) (l r:List α):E:=
  ∑ p:Matching l r,p.weight κ • H p.residual
private theorem wickSum_cons (κ:α→α→k) (H:List α→E) (x:α) (l r:List α) :
    wickSum κ H (x :: l) r=wickSum κ (fun w↦H (x :: w)) l r +
      ∑ j:Fin r.length,((-1:k) ^ l.length*((-1:k) ^ j.val*κ x r[j.val])) •
        wickSum κ H l (r.eraseIdx j.val):=by
  unfold wickSum
  change (∑ p:Matching l r ⊕ (Σ j:Fin r.length,Matching l (r.eraseIdx j.val)),_)=_
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [Matching.residual,Matching.weight,Finset.smul_sum,smul_smul]
variable (C A:α→E) (κ:α→α→k)
private theorem wickSum_normal_cons (x:α) (l r:List α) :
    wickSum κ (fun w↦normal k C A (x :: w)) l r =
      C x*wickSum κ (normal k C A) l r+((-1:k)^l.length*(-1:k)^r.length) •
        (wickSum κ (normal k C A) l r*A x):=by
  simp only [wickSum,normal,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Matching.residual_sign,smul_add,mul_smul_comm,smul_mul_assoc,smul_smul,smul_smul,
    mul_comm (m.weight κ) _]
theorem normal_mul_normal
    (hac:∀ x y,A x*C y+C y*A x=algebraMap k E (κ x y))
    (haa:∀ x y,A x*A y+A y*A x=0) (l r:List α) :
    normal k C A l*normal k C A r =
      ∑ p:Matching l r,p.weight κ • normal k C A p.residual:=by
  change _=wickSum κ (normal k C A) l r
  induction l generalizing r with
 |nil =>
    change (1:E)*normal k C A r = ∑ _:Unit,(1:k) • normal k C A r
    simp
 |cons x l ih =>
    rw [normal,wickSum_cons,wickSum_normal_cons,← ih]
    simp_rw [← ih]
    rw [add_mul,smul_mul_assoc,mul_assoc,mul_assoc,ann_mul_normal C A κ hac haa,mul_add,
      smul_add,Finset.mul_sum,Finset.smul_sum,mul_smul_comm,smul_smul,mul_assoc,add_assoc]
    simp only [mul_smul_comm,smul_smul]
end Fermion
end
section
namespace Fermion
variable (k:Type*) {α E:Type*} [CommRing k] [Ring E] [Algebra k E]
variable (C A:α→E)
variable (hcc:∀ x y,C x*C y+C y*C x=0)
variable (haa:∀ x y,A x*A y+A y*A x=0)
private theorem normal_prefix_smul (p l r:List α) (a:k) (hlen:l.length=r.length)
    (h:normal k C A l=a • normal k C A r) :
    normal k C A (p ++ l)=a • normal k C A (p ++ r):=by
  induction p with
 |nil=>exact h
 |cons x p ih =>
    simp only [List.cons_append,normal,ih,List.length_append,hlen,
      mul_smul_comm,smul_mul_assoc,smul_add]
    rw [smul_comm]
include hcc haa in
theorem normal_swap_adjacent (p:List α) (x y:α) (s:List α) :
    normal k C A (p ++ x :: y :: s) = -normal k C A (p ++ y :: x :: s):=by
  have hc:=eq_neg_of_add_eq_zero_left (hcc x y)
  have ha:=eq_neg_of_add_eq_zero_left (haa y x)
  rw [← neg_one_smul k]
  apply normal_prefix_smul <;> try rfl
  simp only [normal,one_smul,List.length_cons,pow_succ,mul_neg,mul_one,neg_smul,
    mul_add,add_mul,smul_add,mul_smul_comm,smul_mul_assoc,← mul_assoc (C x) (C y),hc,
    neg_mul,mul_assoc,ha,smul_neg]
  abel
include hcc haa in
private theorem normal_move_one (p:List α) (x:α) (r s:List α) :
    normal k C A (p ++ x :: (r ++ s)) =
      (-1:k) ^ r.length • normal k C A (p ++ r ++ x :: s):=by
  induction r generalizing p with
 |nil=>simp
 |cons y r ih =>
    simp only [List.cons_append,List.length_cons,pow_succ,mul_neg,mul_one,neg_smul]
    rw [normal_swap_adjacent k C A hcc haa]
    simpa [List.append_assoc] using congrArg Neg.neg (ih (p ++ [y]))
include hcc haa in
theorem normal_swap_blocks (p l r s:List α) :
    normal k C A (p ++ l ++ r ++ s) =
      (-1:k) ^ (l.length*r.length) • normal k C A (p ++ r ++ l ++ s):=by
  induction l generalizing p with
 |nil=>simp
 |cons x l ih =>
    have step₁:=ih (p ++ [x])
    have step₂:=normal_move_one k C A hcc haa p x r (l ++ s)
    simp only [List.append_assoc,List.nil_append,List.cons_append] at step₁
    simp only [List.append_assoc,List.length_cons,Nat.succ_mul,pow_add,List.cons_append] at step₂ ⊢
    rw [step₁,step₂,smul_smul]
include hcc haa in
theorem normal_append_swap (l r:List α) :
    normal k C A (l ++ r)=(-1:k) ^ (l.length*r.length) • normal k C A (r ++ l):=by
  simpa using normal_swap_blocks k C A hcc haa [] l r []
end Fermion
end
section
namespace Fermion.Matching
variable {α:Type*}
def skipCol (x:α) : {l r:List α}→Matching l r→Matching l (x :: r)
 | [],_,_=>()
 |_ :: _,_,.inl p=>.inl (skipCol x p)
 |_ :: _,_,.inr ⟨j,p⟩=>.inr ⟨j.succ,skipCol x p⟩
def pairAt (x:α) : {l r:List α}→(j:Fin l.length) →
    Matching (l.eraseIdx j.val) r→Matching l (x :: r)
 | [],_,j,_=>Fin.elim0 j
 |_ :: _,_,⟨0,_⟩,p=>.inr ⟨0,p⟩
 |_ :: l,r,⟨j+1,h⟩,p =>
    match (p:Matching (_ :: l.eraseIdx j) r) with
   |.inl q=>.inl (pairAt x ⟨j,Nat.lt_of_succ_lt_succ h⟩ q)
   |.inr ⟨k,q⟩=>.inr ⟨k.succ,pairAt x ⟨j,Nat.lt_of_succ_lt_succ h⟩ q⟩
def noCols:(l:List α)→Matching l []
 | []=>()
 |_ :: l=>.inl (noCols l)
def reverse : {l r:List α}→Matching l r→Matching r l
 | [],r,_=>noCols r
 |x :: _,_,.inl p=>skipCol x (reverse p)
 |x :: _,_,.inr ⟨j,p⟩=>pairAt x j (reverse p)
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α:Type*}
def leftRest : {l r:List α}→Matching l r→List α
 | [],_,_=>[]
 |x :: _,_,.inl p=>x :: leftRest p
 |_ :: _,_,.inr ⟨_,p⟩=>leftRest p
def rightRest : {l r:List α}→Matching l r→List α
 | [],r,_=>r
 |_ :: _,_,.inl p=>rightRest p
 |_ :: _,_,.inr ⟨_,p⟩=>rightRest p
theorem residual_eq_append {l r:List α} (p:Matching l r) :
    p.residual=p.leftRest ++ p.rightRest:=by
  induction l generalizing r with
 |nil=>rfl
 |cons x l ih =>
    rcases p with p|⟨j,p⟩ <;> simp [residual,leftRest,rightRest,ih]
private theorem rest_skipCol (x:α) {l r:List α} (p:Matching l r) :
    (skipCol x p).leftRest=p.leftRest∧(skipCol x p).rightRest=x :: p.rightRest:=by
  induction l generalizing r with
 |nil=>exact ⟨rfl,rfl⟩
 |cons y l ih =>
    rcases p with p|⟨j,p⟩ <;> simp [skipCol,leftRest,rightRest,(ih p).1,(ih p).2]
private theorem rest_pairAt (x:α) {l r:List α} (j:Fin l.length)
    (p:Matching (l.eraseIdx j.val) r) :
    (pairAt x j p).leftRest=p.leftRest∧(pairAt x j p).rightRest=p.rightRest:=by
  induction l generalizing r with
 |nil=>exact Fin.elim0 j
 |cons y l ih =>
    obtain ⟨_|j,hj⟩:=j
    · exact ⟨rfl,rfl⟩
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p|⟨k,p⟩ <;>
        simpa [pairAt,leftRest,rightRest] using ih ⟨j,Nat.lt_of_succ_lt_succ hj⟩ p
private theorem rest_noCols (l:List α) :
    (noCols l).leftRest=l∧(noCols l).rightRest = []:=by
  induction l with
 |nil=>exact ⟨rfl,rfl⟩
 |cons x l ih=>simp [noCols,leftRest,rightRest,ih]
private theorem rest_reverse {l r:List α} (p:Matching l r) :
    p.reverse.leftRest=p.rightRest∧p.reverse.rightRest=p.leftRest:=by
  induction l generalizing r with
 |nil=>exact rest_noCols r
 |cons x l ih =>
    rcases p with p|⟨j,p⟩
    · simp only [reverse,leftRest,rightRest,(rest_skipCol x p.reverse).1,
        (rest_skipCol x p.reverse).2,(ih p).1,(ih p).2,and_self]
    · simpa only [reverse,leftRest,rightRest,(rest_pairAt x j p.reverse).1,
        (rest_pairAt x j p.reverse).2] using ih p
@[simp] theorem leftRest_reverse {l r:List α} (p:Matching l r) :
    p.reverse.leftRest=p.rightRest:=(rest_reverse p).1
@[simp] theorem rightRest_reverse {l r:List α} (p:Matching l r) :
    p.reverse.rightRest=p.leftRest:=(rest_reverse p).2
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α k:Type*} [CommRing k]
def edges : {l r:List α}→Matching l r→ℕ
 | [],_,_=>0
 |_ :: _,_,.inl p=>edges p
 |_ :: _,_,.inr ⟨_,p⟩=>edges p+1
theorem edges_le {l r:List α} (p:Matching l r):edges p≤l.length∧edges p≤r.length:=by
  induction l generalizing r with
 |nil=>simp [edges]
 |cons x l ih =>
    rcases p with p|⟨j,p⟩
    · have:=ih p
      simp only [edges,List.length_cons]
      omega
    · have h:=ih p
      rw [List.length_eraseIdx_of_lt j.isLt] at h
      have:=j.isLt
      simp only [edges,List.length_cons]
      omega
@[simp] theorem edges_skipCol (x:α) {l r:List α} (p:Matching l r) :
    edges (skipCol x p)=edges p:=by
  induction l generalizing r with
 |nil=>rfl
 |cons y l ih =>
    rcases p with p|⟨j,p⟩ <;> simp [skipCol,edges,ih]
@[simp] theorem edges_pairAt (x:α) {l r:List α} (j:Fin l.length)
    (p:Matching (l.eraseIdx j.val) r):edges (pairAt x j p)=edges p+1:=by
  induction l generalizing r with
 |nil=>exact Fin.elim0 j
 |cons y l ih =>
    obtain ⟨_|j,hj⟩:=j
    · rfl
    · change Matching (y :: l.eraseIdx j) r at p
      rcases p with p|⟨k,p⟩ <;> simp [pairAt,edges,ih]
@[simp] theorem edges_noCols (l:List α):edges (noCols l)=0:=by
  induction l <;> simp [noCols,edges, *]
@[simp] theorem edges_reverse {l r:List α} (p:Matching l r):edges (reverse p)=edges p:=by
  induction l generalizing r with
 |nil=>simp [reverse,edges]
 |cons x l ih =>
    rcases p with p|⟨j,p⟩ <;> simp [reverse,edges,ih]
theorem weight_skipCol (κ:α→α→k) (x:α) {l r:List α} (p:Matching l r) :
    weight κ (skipCol x p)=(-1:k) ^ edges p*weight κ p:=by
  induction l generalizing r with
 |nil=>simp [weight,edges]
 |cons y l ih =>
    rcases p with p|⟨j,p⟩
    · simp [skipCol,weight,edges,ih]
    · simp only [skipCol,weight,edges,Fin.val_succ,List.getElem_cons_succ,List.eraseIdx_cons_succ,ih,pow_succ]
      ring
theorem weight_pairAt (κ:α→α→k) (x:α) {l r:List α} (j:Fin l.length)
    (p:Matching (l.eraseIdx j.val) r) :
    weight κ (pairAt x j p)=(-1:k) ^ (l.length-(j.val+1))*κ l[j.val] x*weight κ p:=by
  induction l generalizing r with
 |nil=>exact Fin.elim0 j
 |cons y l ih =>
    obtain ⟨_|j,hj⟩:=j
    · simp [pairAt,weight]
    · change Matching (y :: l.eraseIdx j) r at p
      have hlt:j<l.length:=Nat.lt_of_succ_lt_succ hj
      have hlen:l.length=(l.eraseIdx j).length+1:=by rw [List.length_eraseIdx_of_lt hlt];omega
      rcases p with p|⟨t,p⟩
      · simp [pairAt,weight,ih]
      · simp only [pairAt,weight,Fin.val_succ,List.getElem_cons_succ,List.length_cons,
          Nat.add_sub_add_right,List.eraseIdx_cons_succ,ih,pow_succ]
        rw [show (-1:k)^l.length=(-1)^(l.eraseIdx j).length*(-1) by rw [hlen,pow_succ]]
        ring
@[simp] theorem weight_noCols (κ:α→α→k) (l:List α):weight κ (noCols l)=1:=by
  induction l <;> simp [noCols,weight, *]
private theorem sign_skip {l r q:ℕ} (hl:q≤l) (hr:q≤r) :
    (-1:k)^q*(-1)^(l*r+(l-q)*(r-q)) =
      (-1)^((l+1)*r+(l+1-q)*(r-q)):=by
  rw [← pow_add,neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (R:=k) ((l+1)*r+_)]
  congr 1
  rw [show l+1-q=(l-q)+1 by omega,Nat.add_mul,Nat.add_mul]
  simp only [one_mul]
  omega
private theorem sign_pair {l r q j:ℕ} (hj:j≤r) :
    ((-1:k)^(r-j)*(-1))*(-1)^(l*r+(l-q)*(r-q)) =
      (-1)^((l+1)*(r+1)+(l-q)*(r-q))*((-1)^l*(-1)^j):=by
  rw [← pow_succ,← pow_add,← pow_add,← pow_add,neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (R:=k) ((l+1)*(r+1)+(l-q)*(r-q)+_)]
  congr 1
  simp only [Nat.add_mul,Nat.mul_add,one_mul,mul_one]
  omega
theorem weight_reverse (κ:α→α→k) {l r:List α} (p:Matching l r) :
    weight (fun x y↦-κ y x) (reverse p) =
      (-1:k)^(l.length*r.length+(l.length-edges p)*(r.length-edges p))*weight κ p:=by
  induction l generalizing r with
 |nil=>simp [reverse,weight,edges]
 |cons x l ih =>
    rcases p with p|⟨j,p⟩
    · simp only [reverse,weight_skipCol,edges_reverse,ih,edges,weight,List.length_cons,
        ← mul_assoc,sign_skip (edges_le p).1 (edges_le p).2]
    · simp only [reverse,weight_pairAt,ih,edges,weight,List.length_cons]
      let t:=(r.eraseIdx j.val).length
      have ht:r.length=t+1:=by
        dsimp [t]
        rw [List.length_eraseIdx_of_lt j.isLt]
        have:=j.isLt
        omega
      have hj:j.val≤t:=by have:=j.isLt;omega
      have he:=sign_pair (k:=k) (l:=l.length) (q:=edges p) hj
      have hr:r.length-(j.val+1)=t-j.val:=by omega
      have hb:r.length-(edges p+1)=t-edges p:=by omega
      rw [hr,hb,Nat.add_sub_add_right]
      rw [show (l.length+1)*r.length=(l.length+1)*(t+1) by rw [ht]]
      change (-1:k) ^ (t-↑j)*-κ x r[↑j] *
          ((-1) ^ (l.length*t+(l.length-edges p)*(t-edges p))*weight κ p)=_
      linear_combination he*κ x r[↑j]*weight κ p
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α:Type*}
private theorem length_rest_add_edges {l r:List α} (p:Matching l r) :
    p.leftRest.length+p.edges=l.length∧p.rightRest.length+p.edges=r.length:=by
  induction l generalizing r with
 |nil=>simp [leftRest,rightRest,edges]
 |cons x l ih =>
    rcases p with p|⟨j,p⟩
    · obtain ⟨hl,hr⟩:=ih p
      simp only [leftRest,rightRest,edges,List.length_cons]
      omega
    · obtain ⟨hl,hr⟩:=ih p
      rw [List.length_eraseIdx_of_lt j.isLt] at hr
      have:=j.isLt
      simp only [leftRest,rightRest,edges,List.length_cons]
      omega
theorem leftRest_length {l r:List α} (p:Matching l r) :
    p.leftRest.length=l.length-p.edges:=by
  have:=(length_rest_add_edges p).1
  omega
theorem rightRest_length {l r:List α} (p:Matching l r) :
    p.rightRest.length=r.length-p.edges:=by
  have:=(length_rest_add_edges p).2
  omega
end Fermion.Matching
end
section
namespace Fermion.Matching
variable {α:Type*}
@[simp] theorem reverse_skipCol (x:α) (l r:List α) (p:Matching l r) :
    reverse (skipCol x p)=(.inl (reverse p):Matching (x :: r) l):=by
  induction l generalizing r with
 |nil=>rfl
 |cons y l ih =>
    rcases p with p|⟨j,p⟩
    · simp only [skipCol,reverse,ih];rfl
    · exact (congrArg (pairAt (l:=x :: r) (r:=l) y j.succ) (ih _ p)).trans rfl
@[simp] theorem reverse_pairAt (x:α) (l r:List α) (j:Fin l.length)
    (p:Matching (l.eraseIdx j.val) r) :
    reverse (pairAt x j p)=(.inr ⟨j,reverse p⟩ : Matching (x :: r) l):=by
  induction l generalizing r with
 |nil=>exact Fin.elim0 j
 |cons y l ih =>
    obtain ⟨j,hj⟩:=j
    cases j with
   |zero=>rfl
   |succ j =>
      change Matching (y :: l.eraseIdx j) r at p
      rcases p with p|⟨k,p⟩
      · simp only [pairAt,reverse,skipCol,ih]
        rfl
      · exact (congrArg (pairAt (l:=x :: r) (r:=l) y k.succ)
          (ih _ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ p)).trans rfl
@[simp] theorem reverse_reverse (l r:List α) (p:Matching l r):reverse (reverse p)=p:=by
  induction l generalizing r with
 |nil=>exact Subsingleton.elim (α:=Unit) _ _
 |cons x l ih =>
    rcases p with p|⟨j,p⟩
    · simp only [reverse,reverse_skipCol,ih];rfl
    · simp only [reverse,reverse_pairAt,ih];rfl
def reverseEquiv (l r:List α):Matching l r ≃ Matching r l where
  toFun:=reverse
  invFun:=reverse
  left_inv:=reverse_reverse l r
  right_inv:=reverse_reverse r l
end Fermion.Matching
end
section
namespace Fermion
variable {α k E:Type*} [CommRing k] [Ring E] [Algebra k E]
variable (C A:α→E)
variable (hcc:∀ x y,C x*C y+C y*C x=0)
variable (haa:∀ x y,A x*A y+A y*A x=0)
include hcc haa in
theorem wickTerm_reverse (κ:α→α→k) {l r:List α} (p:Matching l r) :
    p.reverse.weight (fun x y↦-κ y x) • normal k C A p.reverse.residual =
      (-1:k)^(l.length*r.length) • (p.weight κ • normal k C A p.residual):=by
  rw [Matching.weight_reverse,p.reverse.residual_eq_append,p.residual_eq_append,
    Matching.leftRest_reverse,Matching.rightRest_reverse,
    normal_append_swap k C A hcc haa p.leftRest p.rightRest,p.leftRest_length,p.rightRest_length,
    pow_add,smul_smul,smul_smul]
  congr 1
  ring
include hcc haa in
theorem wickSum_reverse (κ:α→α→k) (l r:List α) :
    wickSum (fun x y↦-κ y x) (normal k C A) r l =
      (-1:k)^(l.length*r.length) • wickSum κ (normal k C A) l r:=by
  unfold wickSum
  rw [Finset.smul_sum,← (Matching.reverseEquiv l r).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  exact wickTerm_reverse C A hcc haa κ p
end Fermion
end
section
namespace Fermion
open Finset
variable {k E ι:Type*} [CommRing k] [Ring E] [Algebra k E] [Fintype ι]
private theorem weighted_anticommutator (a c:ι→E) (v w:ι→k) :
    (∑ i,v i • a i)*(∑ j,w j • c j)+(∑ j,w j • c j)*(∑ i,v i • a i) =
      ∑ i,∑ j,(v i*w j) • (a i*c j+c j*a i):=by
  simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul,smul_add]
  rw [Finset.sum_comm (f:=fun j i↦(w j*v i) • (a i*c j)),
    ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _↦by simp [Finset.sum_add_distrib,mul_comm]
theorem weighted_same_modes (a:ι→E) (h:∀ i j,a i*a j+a j*a i=0)
    (v w:ι→k) :
    (∑ i,v i • a i)*(∑ j,w j • a j)+(∑ j,w j • a j)*(∑ i,v i • a i)=0:=by
  rw [weighted_anticommutator]
  simp [h]
theorem weighted_mixed_modes [DecidableEq ι] (a c:ι→E)
    (h:∀ i j,a i*c j+c j*a i=if i=j then 1 else 0) (v w:ι→k) :
    (∑ i,v i • a i)*(∑ j,w j • c j)+(∑ j,w j • c j)*(∑ i,v i • a i) =
      algebraMap k E (∑ i,v i*w i):=by
  rw [weighted_anticommutator]
  simp [h,smul_ite,Algebra.algebraMap_eq_smul_one]
end Fermion
end
section
namespace Fermion
open Finset
theorem wedgeSign_insert (i:ℕ) {s:State} {j:ℕ} (hj:j ∉ s) :
    wedgeSign i (insert j s)=(if j < i then -1 else 1)*wedgeSign i s:=by
  by_cases hji:j < i
  · simp [wedgeSign,filter_insert,hji,Finset.notMem_mono (filter_subset _ _) hj,pow_succ]
  · simp [wedgeSign,filter_insert,hji]
theorem wedgeSign_erase (i:ℕ) {s:State} {j:ℕ} (hj:j∈s) :
    wedgeSign i (s.erase j)=(if j < i then -1 else 1)*wedgeSign i s:=by
  have h:=wedgeSign_insert i (s:=s.erase j) (j:=j) (notMem_erase _ _)
  rw [insert_erase hj] at h
  rw [h]
  split <;> simp
theorem wedgeSign_mul_self (i:ℕ) (s:State):wedgeSign i s*wedgeSign i s=1:=by
  simp [wedgeSign,← mul_pow]
end Fermion
end
section
namespace Fermion
open Finset
open scoped BigOperators
abbrev FockState (N:ℕ):= ↥((range N).powerset)
def FockState.erase {N:ℕ} (S:FockState N) (r:ℕ):FockState N:=
  ⟨S.val.erase r,mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩
def FockState.insert {N:ℕ} (S:FockState N) (r:Fin N):FockState N:=
  ⟨Insert.insert r.val S.val,mem_powerset.mpr <|
    insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)⟩
variable (K:Type*) [CommRing K] {N:ℕ}
def creation (r:Fin N):Matrix (FockState N) (FockState N) K:=Matrix.of fun α β ↦
  if r.val∈α.val then if α.erase r=β then (wedgeSign r α.val:K) else 0 else 0
def annihilation (r:Fin N):Matrix (FockState N) (FockState N) K:=(creation K r).transpose
theorem creation_apply (r:Fin N) (α β:FockState N) :
    creation K r α β =
      if r.val∈α.val then if α.erase r=β then (wedgeSign r α.val:K) else 0 else 0:=rfl
theorem annihilation_apply (r:Fin N) (α β:FockState N) :
    annihilation K r α β =
      if r.val∈α.val then 0 else if α.insert r=β then (wedgeSign r α.val:K) else 0:=by
  change creation K r β α=_
  rw [creation_apply]
  by_cases hβ:r.val∈β.val
  · by_cases h:β.erase r=α
    · subst α
      have he:(β.erase r).insert r=β:=Subtype.ext (insert_erase hβ)
      simp [hβ,he,show (β.erase r).val=β.val.erase r.val from rfl,wedgeSign_erase _ hβ]
    · by_cases ha:r.val∈α.val
      · simp [hβ,h,ha]
      · have hi:α.insert r≠β:=by
          intro he
          apply h
          apply Subtype.ext
          have he':=congrArg Subtype.val he
          change insert r.val α.val=β.val at he'
          change β.val.erase r.val=α.val
          rw [← he',erase_insert ha]
        simp [hβ,h,ha,hi]
  · have hi:α.insert r≠β:=by
      intro he
      apply hβ
      rw [← he]
      exact mem_insert_self _ _
    simp [hβ,hi]
theorem creation_mul_apply (r:Fin N) (B:Matrix (FockState N) (FockState N) K)
    (α β:FockState N) :
    (creation K r*B) α β =
      if r.val∈α.val then (wedgeSign r α.val:K)*B (α.erase r) β else 0:=by
  classical
  by_cases h:r.val∈α.val <;> simp [Matrix.mul_apply,creation_apply,h,ite_mul]
theorem mul_annihilation_apply (r:Fin N) (B:Matrix (FockState N) (FockState N) K)
    (α β:FockState N) :
    (B*annihilation K r) α β =
      if r.val∈β.val then B α (β.erase r)*(wedgeSign r β.val:K) else 0:=by
  classical
  by_cases h:r.val∈β.val <;>
    simp [Matrix.mul_apply,annihilation,creation_apply,h,mul_ite]
theorem annihilation_mul_apply (r:Fin N) (B:Matrix (FockState N) (FockState N) K)
    (α β:FockState N) :
    (annihilation K r*B) α β =
      if r.val∈α.val then 0 else (wedgeSign r α.val:K)*B (α.insert r) β:=by
  classical
  by_cases h:r.val∈α.val <;> simp [Matrix.mul_apply,annihilation_apply,h,ite_mul]
theorem creation_mul_creation (i j:Fin N) :
    creation K i*creation K j+creation K j*creation K i=0:=by
  ext α β
  change (creation K i*creation K j) α β+(creation K j*creation K i) α β=0
  simp only [creation_mul_apply,creation_apply]
  have herase (r s:ℕ):(α.erase r).erase s=(α.erase s).erase r:=
    Subtype.ext erase_right_comm
  have hval (r:ℕ):(α.erase r).val=α.val.erase r:=rfl
  by_cases hij:i.val=j.val
  · have h:i=j:=Fin.ext hij
    subst j
    simp [hval]
  · have hji:=Ne.symm hij
    by_cases hi:i.val∈α.val <;> by_cases hj:j.val∈α.val <;>
      simp [hi,hj,hval,hij,hji,herase i j]
    split
    · rw [wedgeSign_erase _ hi,wedgeSign_erase _ hj]
      rcases lt_or_gt_of_ne hij with h|h <;> simp [h,not_lt.mpr h.le] <;> ring
    · simp
theorem annihilation_mul_annihilation (i j:Fin N) :
    annihilation K i*annihilation K j+annihilation K j*annihilation K i=0:=by
  simpa only [annihilation,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_zero]
    using congrArg Matrix.transpose (creation_mul_creation K j i)
theorem annihilation_mul_creation (r s:Fin N) :
    annihilation K r*creation K s+creation K s*annihilation K r =
      if r=s then 1 else 0:=by
  classical
  ext α β
  rw [Matrix.add_apply,annihilation_mul_apply,creation_mul_apply]
  by_cases hrs:r=s
  · subst s
    rw [ite_eq_left (rfl:r=r),Matrix.one_apply]
    have hsq:(wedgeSign r α.val:K)*(wedgeSign r α.val:K)=1:=by
      rw [← Int.cast_mul,wedgeSign_mul_self,Int.cast_one]
    by_cases h:r.val∈α.val
    · have he:(α.erase r).insert r=α:=Subtype.ext (insert_erase h)
      simp [h,annihilation_apply,show (α.erase r).val=α.val.erase r.val from rfl,
        he,wedgeSign_erase _ h,mul_ite,hsq]
    · have he:(α.insert r).erase r=α:=Subtype.ext (erase_insert h)
      simp [h,creation_apply,show (α.insert r).val=insert r.val α.val from rfl,
        he,wedgeSign_insert _ h,mul_ite,hsq]
  · have hn:r.val≠s.val:=fun h↦hrs (Fin.ext h)
    have hins:(α.insert r).val=insert r.val α.val:=rfl
    have hera:(α.erase s).val=α.val.erase s.val:=rfl
    have hcomm:(α.insert r).erase s=(α.erase s).insert r:=Subtype.ext (erase_insert_of_ne hn)
    rw [ite_eq_right hrs,Matrix.zero_apply]
    by_cases hr:r.val∈α.val <;> by_cases hs:s.val∈α.val <;>
      simp [hr,hs,creation_apply,annihilation_apply,hins,hera,hn,hn.symm,hcomm]
    by_cases hb:(α.erase s).insert r=β
    · rw [ite_eq_left hb,ite_eq_left hb,wedgeSign_insert _ hr,wedgeSign_erase _ hs]
      rcases lt_or_gt_of_ne hn with h|h
      · simp [h,not_lt_of_gt h,mul_comm]
      · simp [h,not_lt_of_gt h,mul_comm]
    · simp [hb]
end Fermion
end
section
namespace Fermion
noncomputable def contractionPolynomial (N:ℕ) (f g:FieldLabel):LaurentPolynomial ℤ:=
  ∑ r:Fin N,annihilationCoeff f r.val*creationCoeff g r.val
end Fermion
end
section
noncomputable section
namespace Fermion
def creationField (N:ℕ) (f:FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ):=
  ∑ r:Fin N,creationCoeff f r.val • creation (LaurentPolynomial ℤ) r
def annihilationField (N:ℕ) (f:FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ):=
  ∑ r:Fin N,annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r
end Fermion
end
end
section
noncomputable section
namespace Fermion
open scoped BigOperators
theorem creationField_anticommute (N:ℕ) (f g:FieldLabel) :
    creationField N f*creationField N g+creationField N g*creationField N f=0:=
  weighted_same_modes _ (creation_mul_creation (LaurentPolynomial ℤ)) _ _
theorem annihilationField_anticommute (N:ℕ) (f g:FieldLabel) :
    annihilationField N f*annihilationField N g+annihilationField N g*annihilationField N f=0:=
  weighted_same_modes _ (annihilation_mul_annihilation (LaurentPolynomial ℤ)) _ _
theorem annihilationField_creationField (N:ℕ) (f g:FieldLabel) :
    annihilationField N f*creationField N g+creationField N g*annihilationField N f =
      algebraMap (LaurentPolynomial ℤ) _ (contractionPolynomial N f g):=
  weighted_mixed_modes _ _ (annihilation_mul_creation (LaurentPolynomial ℤ)) _ _
theorem finite_normal_mul_normal (N:ℕ) (l r:List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) l *
      normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) r =
      ∑ p:Matching l r,p.weight (contractionPolynomial N) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) p.residual:=
  normal_mul_normal _ _ _ (annihilationField_creationField N) (annihilationField_anticommute N) l r
theorem finite_normal_append_swap (N:ℕ) (l r:List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (l ++ r) =
      (-1:LaurentPolynomial ℤ) ^ (l.length*r.length) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (r ++ l):=
  normal_append_swap _ _ _ (creationField_anticommute N) (annihilationField_anticommute N) l r
end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
-- OAI.NumberTheory.RankCircuits.Lens.StencilProduct
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open Tally
open HMeasure
open ShelfModel in
theorem thin_subset {I:NSA.Obj} {S T:HFinset I} [q:SlimSupport (count T)]
   (h:S ⊆ T):SlimSupport (count S):=by
 rw [slim_iff,supp_count] at *
 obtain ⟨j,X,b⟩:=exists_rep_hy I
 obtain ⟨r,A,a⟩:=(rep_hFinset b).exists_rep S
 obtain ⟨w,B,d⟩:=(rep_hFinset (b.reidx r)).exists_rep T
 have g:=(b.reidx r).reidx w
 have l:=a.reidx w
 have k:=tr_all _ _ (fun i=>i∈S→i∈T) (fun i x=>x∈A (w i)→x∈B i) g
   (fun _ v _ x=>tr_arrow _ _ _ _ (HFinset.rep_mem (g.reidx v) (l.reidx v) x)
     (HFinset.rep_mem (g.reidx v) (d.reidx v) x))
 refine (boundedCard (trop_hnatCast _) (hnatCast_le.mpr ?_)).trans q
 exact (ple (HFinset.rep_card g l) (HFinset.rep_card g d)).mpr
   ((k.mp fun _ z=>h z).mono fun i f=>Finset.card_le_card fun _=>f _)
def hitTerm (s t:Slot) (p:HPrime) (F G:(fixed ℝ)→(fixed ℝ)):(fixed ℝ):=
 hitDim s t p*((F s.b-F s.a)/s.nu)*((G t.b-G t.a)/t.mu)
namespace Slot
variable (s:Slot)
theorem muOn_sub (x y:(fixed ℝ)):s.muOn s.a y-s.muOn s.a x=s.muOn x y:=by
 exact sub_eq_of_eq_add (by rw [add_comm];exact (s.muOn_add s.a x y).symm)
theorem nuOn_sub (x y:(fixed ℝ)):s.nuOn s.a y-s.nuOn s.a x=s.nuOn x y:=by
 exact sub_eq_of_eq_add (by rw [add_comm];exact (s.nuOn_add s.a x y).symm)
open ShelfModel Lift in
set_option maxHeartbeats 700000 in
private theorem packs:IsInternal (s.muOn s.a)∧IsInternal (s.nuOn s.a):=by
 obtain ⟨j,D,d⟩:=exists_rep_hy s
 let c i (x:ℝ):=min (D i).b (max (D i).a x)
 have a:=rep_map Band.a (rep_map Stamp.toBand d)
 have b:=rep_map Band.b (rep_map Stamp.toBand d)
 have e:=pmin b (pmax a a)
 have t:=rep_map Stamp.t d
 have pack (f:Hy ℝ→Hy ℝ) (g:Sample→ℝ→ℝ)
     (h:∀ (x:Hy ℝ) (r:Reidx j) (X:Sample→ℝ),Rep r.stage x X→
       Rep r.stage (f x) (fun i=>g (r i) (X i))):IsInternal f:=by
   obtain ⟨u,w⟩:=(rep_arr (rep_std j ℝ) (rep_std j ℝ)).exists_represented g
   refine ⟨u,funext fun x=>?_⟩
   obtain ⟨r,X,Y⟩:=(rep_std j ℝ).exists_rep x
   exact (h x r X Y).unique (rep_ieval (rep_std _ ℝ) (rep_std _ ℝ) (w.reidx r) Y)
 constructor
 · refine pack _ (fun i x=>(D i).t*(Real.log (c i x)-Real.log (c i (D i).a))) ?_
   exact fun _ r _ h=>pm (t.reidx r) (ps (rep_map Real.log
     (pmin (b.reidx r) (pmax (a.reidx r) h))) (rep_map Real.log (e.reidx r)))
 refine pack _ (fun i x=>(D i).t*((c i (D i).a)⁻¹-(c i x)⁻¹)) ?_
 exact fun _ r _ h=>pm (t.reidx r) (ps (pii (e.reidx r))
   (pii (pmin (b.reidx r) (pmax (a.reidx r) h))))
set_option maxHeartbeats 700000 in
theorem stencil_mu {E} (h:0≤E):s.StencilMass (s.muOn s.a) s.mu E where
 rep:=s.packs.1
 legalF:=s.packs.1.legal
 mono x y c:=sub_nonneg.mp (by rw [muOn_sub];exact s.muOn_nonneg c.2.1)
 density x y c:=by
   rw [muOn_sub,mul_add,← mul_div_assoc,mul_comm s.mu,mul_div_cancel_right₀ _ s.mu_pos.ne']
   exact Grow.of_abs_le ((abs_of_nonneg (s.muOn_nonneg c.2.1)).le.trans
     ((le_add_of_nonneg_right (mul_nonneg s.mu_pos.le h)).trans (le_abs_self _)))
set_option maxHeartbeats 900000 in
theorem stencil_nu {E} (h:0≤E):s.StencilMass (s.nuOn s.a) s.nu E where
 rep:=s.packs.2
 legalF:=s.packs.2.legal
 mono x y c:=sub_nonneg.mp (by rw [nuOn_sub];exact s.nuOn_nonneg c.2.1)
 density x y c:=by
   rw [nuOn_sub]
   have n:=s.nuOn_nonneg c.2.1
   have u:=s.nu_pos.le
   have d:=((div_le_iff₀ (s.a_pos.trans s.lt)).mp s.nu_bounds.1).trans
     (mul_le_mul_of_nonneg_left (s.b_le.trans (by linarith [c.1])) u : s.nu*s.b≤ s.nu*(2*x))
   have g:=Grow.refl (g:=(2:fixed ℝ)) (s.nu*(s.muOn x y/s.mu+E))
   refine Grow.trans (Grow.of_abs_le ((abs_of_nonneg n).le.trans (le_trans ?_ (le_abs_self _)))) (g.add g)
   rw [←two_mul,mul_add s.nu,mul_add,←mul_div_assoc,←mul_div_assoc]
   refine le_add_of_le_of_nonneg ((le_div_iff₀ s.mu_pos).mpr ?_) (by positivity)
   nlinarith only [mul_le_mul_of_nonneg_left d n,mul_le_mul_of_nonneg_left c.ratio.1 u]
end Slot
namespace HitSide
variable (n:HitSide) (L H:Slot)
theorem low_cell {l r} (c:(n.wide L H).Cell l r):
   L.Cell (n.pick L.a l) (n.pick L.b r):=by
 cases n
 · exact L.full
 · exact c
theorem high_cell {l r} (c:(n.wide L H).Cell l r):
   H.Cell (n.pick l H.a) (n.pick r H.b):=by
 cases n
 · exact c
 · exact H.full
def term (F G:(fixed ℝ)→(fixed ℝ)) (p:HPrime):=
 hitTerm (n.low L H p) (n.high L H p) p F G
theorem term_low (F:(fixed ℝ)→(fixed ℝ)) (p:HPrime):
   n.term L H F (H.muOn H.a) p =
     n.dim L H p*((F (n.low L H p).b-F (n.low L H p).a)/(n.low L H p).nu):=by
 rw [term,hitTerm,H.muOn_sub,(n.high_sub ..).muOn,div_self (Slot.mu_pos _).ne',mul_one,dim]
theorem term_high (G:(fixed ℝ)→(fixed ℝ)) (p:HPrime):
   n.term L H (L.nuOn L.a) G p =
     n.dim L H p*((G (n.high L H p).b-G (n.high L H p).a)/(n.high L H p).mu):=by
 rw [term,hitTerm,L.nuOn_sub,(n.low_sub ..).nuOn,div_self (Slot.nu_pos _).ne',mul_one,dim]
theorem term_dim:n.term L H (L.nuOn L.a) (H.muOn H.a)=n.dim L H:=by
 funext p
 rw [term_low,L.nuOn_sub,(n.low_sub ..).nuOn,div_self (Slot.nu_pos _).ne',mul_one]
variable {n L H}
theorem Eligible.term {p} (e:n.Eligible L H p) (F G:(fixed ℝ)→(fixed ℝ)):
   n.term L H F G p*(n.nar L H).ell =
     hitWeight p *
     (F (n.low L H p).b-F (n.low L H p).a) *
     (G (n.high L H p).b-G (n.high L H p).a):=by
 rw [HitSide.term,hitTerm,e.align.dim_wt,hitVolume,e.high_ell,hitWeight]
 have a:=(n.low L H p).nu_pos
 have b:=(n.high L H p).mu_pos
 have d:=(n.nar L H).ell_pos
 field_simp
namespace Stencil
private theorem product_error {u v a b x y δ E:(fixed ℝ)} (d:0<δ)
   (wide:(Grow 2 (v-δ*b) (y*δ*E))) (nar:(Grow 2 a x)) (eq:u*δ=a*v):
   (Grow 2 (u-a*b) (x*y*E)):=by
 have e:=nar.mul wide
 have id:(u-a*b)*δ=a*(v-δ*b):=by rw [sub_mul,eq];ring
 rw [←id] at e
 have h:=e.mul (Grow.refl δ⁻¹)
 rw [mul_assoc,mul_inv_cancel₀ d.ne',mul_one] at h
 convert h using 1
 field_simp
variable {S:HFinset hPrimes} [SlimSupport (count S)] (st:n.Stencil L H S)
private theorem weighted {U:HFinset hPrimes} [SlimSupport (count U)]
   {a d:Hy ℝ} {f:HPrime→Hy ℝ} {g:Hy ℝ→Hy ℝ} (l:Legal g) (h:0<d)
   (e:∀ p∈U,f p*d=a*(hitWeight p*(g (n.tile L H p).b-g (n.tile L H p).a))):
   hsumOn U f*d=a*hsumOn U (fun p=>hitWeight p*(g (n.tile L H p).b-g (n.tile L H p).a)):=by
 let w (p:HPrime):=hitWeight p*(g (n.tile L H p).b-g (n.tile L H p).a)
 have r:Legal w:=legalR₂ (· * ·) weight.legal (legalR₂ (· - ·)
   (legal_fun fun _ _ x=>l.map ((edge n L H false).legal.map x))
   (legal_fun fun _ _ x=>l.map ((edge n L H true).legal.map x)))
 have u:Legal (fun p=>a/d*w p):=legalR₂ (· * ·) (legalK _) r
 obtain ⟨b,v⟩:=u.on_supp (count U)
 have k:hsumOn U f=a/d*hsumOn U w:=by
   unfold hsumOn
   rw [←heval_mul _ _ r,heval_eq_eval _ _ v]
   refine heval_eq_eval _ _ fun p hp=>?_
   rw [v p hp,div_mul_eq_mul_div]
   rw [supp_count] at hp
   exact (div_eq_iff h.ne').mpr (e p hp).symm
 rw [k,div_mul_eq_mul_div,div_mul_cancel₀ _ h.ne'] <;>rfl
include st
set_option maxHeartbeats 800000 in
theorem product {F G:(fixed ℝ)→(fixed ℝ)} {x y:(fixed ℝ)}
   (m:L.StencilMass F x (n.error L H)) (k:H.StencilMass G y (n.error L H))
   {l r} (c:(n.wide L H).Cell l r):
   (Grow 2 (hsumOn (n.inside L H S l r) (n.term L H F G)-(F (n.pick L.b r)-F (n.pick L.a l))*(G (n.pick r H.b)-G (n.pick l H.a))) (x*y*n.error L H)):=by
 have:SlimSupport (count (n.inside L H S l r)):=
   thin_subset (T:=S) fun _ h=>(mem_inside.mp h).1
 have lf:Legal F:=m.legalF
 have lg:Legal G:=k.legalF
 cases n
 · simp only [pick_lo]
   refine product_error (Slot.ell_pos _) (st.estimate k c) (m.bound st.small L.full) ?_
   refine weighted (n:=lo) (L:=L) (H:=H) lg (Slot.ell_pos _) ?_
   intro p hp
   rw [(st.hit (mem_inside.mp hp).1).term]
   simp only [lo_low,lo_tile]
   ring
 · simp only [pick_hi]
   rw [mul_comm (F r-F l),mul_comm x]
   refine product_error (Slot.ell_pos _) (st.estimate m c) (k.bound st.small H.full) ?_
   refine weighted (n:=hi) (L:=L) (H:=H) lf (Slot.ell_pos _) ?_
   intro p hp
   rw [(st.hit (mem_inside.mp hp).1).term]
   simp only [hi_high,hi_tile]
   ring
theorem dim_inside {l r} (c:(n.wide L H).Cell l r):
   (Grow 2 (hsumOn (n.inside L H S l r) (n.dim L H)-L.nuOn (n.pick L.a l) (n.pick L.b r)*H.muOn (n.pick l H.a) (n.pick r H.b)) (hitVolume L H*n.error L H)):=by
 have e:=(n.error_pos L H).le
 have v:=st.product (L.stencil_nu e) (H.stencil_mu e) c
 rw [term_dim,L.nuOn_sub,H.muOn_sub] at v
 exact v
theorem dim_total:
   (Grow 2 (hsumOn S (n.dim L H)-hitVolume L H) (hitVolume L H*n.error L H)):=by
 have e:=st.dim_inside (Slot.full _)
 rw [inside_full] at e
 cases n <;>
   simp only [pick_lo,pick_hi,lo_wide,hi_wide,L.nuOn_full,H.muOn_full] at e <;>
   exact e
theorem dim_inside_bound {l r} (c:(n.wide L H).Cell l r):
   (Grow 2 (hsumOn (n.inside L H S l r) (n.dim L H)) (hitVolume L H)):=by
 have h:=(n.error_pos L H).le
 have a:=(L.stencil_nu h).bound st.small (n.low_cell L H c)
 have b:=(H.stencil_mu h).bound st.small (n.high_cell L H c)
 rw [Slot.nuOn_sub] at a
 rw [Slot.muOn_sub] at b
 have d:Grow 2 (hitVolume L H*n.error L H) (hitVolume L H):=by
   simpa only [mul_one] using (Grow.refl _).mul (Much.grow st.small)
 simpa only [sub_add_cancel] using ((st.dim_inside c).trans d).add (a.mul b)
end Stencil
set_option maxHeartbeats 1000000 in
theorem Eligible.dim_weight {p:HPrime} (e:n.Eligible L H p):
   (Grow 2 (n.dim L H p) ((hitVolume L H/(n.wide L H).ell)*hitWeight p)) ∧
   (Grow 2 ((hitVolume L H/(n.wide L H).ell)*hitWeight p) (n.dim L H p)):=by
 have b (s:Slot) (k:s.RadSub L):
     Grow 2 (s.nu/s.ell) (L.t/L.a)∧Grow 2 (L.t/L.a) (s.nu/s.ell):=by
   have u:Grow 2 (s.nu/s.ell) (s.nu/s.ell):=Grow.refl _
   constructor
   · apply Grow.of_abs_le
     rw [abs_of_pos (div_pos s.nu_pos s.ell_pos),abs_of_pos (div_pos L.t_pos L.a_pos),
       div_le_div_iff₀ s.ell_pos L.a_pos,←k.t]
     exact (mul_le_mul_of_nonneg_left k.1 s.nu_pos.le).trans
       ((le_div_iff₀ s.a_pos).mp s.nu_bounds.2)
   refine Grow.trans (Grow.of_abs_le ?_) (u.add u)
   rw [abs_of_pos (div_pos L.t_pos L.a_pos),←add_div,
     abs_of_pos (div_pos (add_pos s.nu_pos s.nu_pos) s.ell_pos),
     div_le_div_iff₀ L.a_pos s.ell_pos,←k.t]
   refine ((div_le_iff₀ (s.a_pos.trans s.lt)).mp s.nu_bounds.1).trans ?_
   nlinarith only [mul_le_mul_of_nonneg_left (k.2.1.trans L.b_le) s.nu_pos.le]
 obtain ⟨a,c⟩:=b _ (n.low_sub L H p)
 obtain ⟨d,f⟩:=b L (.refl L)
 let w:=H.t*(n.nar L H).ell*hitWeight p
 have i:(n.nar L H).ell*(n.wide L H).ell=L.ell*H.ell:=by cases n; rfl;exact mul_comm ..
 have X:n.dim L H p=(n.low L H p).nu/(n.low L H p).ell*w:=by
   rw [dim,e.align.dim_wt,hitVolume,Slot.mu,(n.high_sub ..).t,e.low_ell,e.high_ell]
   unfold w hitWeight
   field_simp [(n.nar L H).ell_pos.ne']
 have Y:hitVolume L H/(n.wide L H).ell*hitWeight p=L.nu/L.ell*w:=by
   unfold w hitVolume Slot.mu
   field_simp [L.ell_pos.ne',(n.wide L H).ell_pos.ne']
   linear_combination -L.nu*H.t*hitWeight p*i
 rw [X,Y]
 exact ⟨(a.trans f).mul (Grow.refl w),(d.trans c).mul (Grow.refl w)⟩
set_option maxHeartbeats 700000 in
theorem Stencil.dim_across {S:HFinset hPrimes} [SlimSupport (count S)] (st:n.Stencil L H S) (q:(fixed ℝ)):
   (Grow 2 (hsumOn (n.across L H S q) (n.dim L H)) (hitVolume L H*n.error L H)):=by
 have:SlimSupport (count (n.across L H S q)):=
   thin_subset (T:=S) fun _ h=>(mem_across.mp h).1
 let d:=hitVolume L H/(n.wide L H).ell
 have D:0<d:=div_pos (mul_pos L.nu_pos H.mu_pos) (Slot.ell_pos _)
 have V:Legal (fun p=>(n.high L H p).nu):=by
   cases n
   · have t:=H.packs.2.legal
     have h:Legal (fun p:HPrime=>H.nuOn H.a (lo.tile L H p).b-H.nuOn H.a (lo.tile L H p).a):=
       legalR₂ (· - ·) (legal_fun fun _ _ x=>t.map ((Stencil.edge lo L H false).legal.map x))
         (legal_fun fun _ _ x=>t.map ((Stencil.edge lo L H true).legal.map x))
     simpa only [lo_tile,Slot.nuOn_sub,fun p=>(lo.high_sub L H p).nuOn] using h
   exact legalK (X:=HPrime) H.nu
 have Y:Legal (n.dim L H):=by
   have u:n.dim L H=fun p:HPrime=>L.t*(n.high L H p).nu*p.log:=by
     funext p
     rw [dim,hitDim,(n.low_sub L H p).t]
   rw [u]
   exact legalR₂ (· * ·) (legalR₂ (· * ·) (legalK L.t) V)
     (legal_fun fun _ _ x=>Lift.plot_map Real.log (Lift.plot_map (fun i:ℕ=>(i:ℝ))
       (Lift.plot_map (fun p:Nat.Primes=>p.val) x)))
 have W:=Stencil.weight.legal
 have E:Legal (fun p=>d*hitWeight p):=legalR₂ (· * ·) (legalK _) W
 have c:=PlusBound.cone (2:Hy ℝ)
 have b:PlusBound 2 (hsumOn (n.across L H S q) (n.dim L H)) (d*hsumOn (n.across L H S q) hitWeight):=by
   unfold hsumOn
   rw [←heval_mul _ _ W]
   rcases heval_cone_pair (count (n.across L H S q)) Y E with ⟨a,b⟩|u
   · rw [a,b];exact c.zero
   obtain ⟨i,u,j,v,a,b,h,k,_,x,y⟩:=u
   rw [supp_count] at u v
   have p (i) (w:i∈n.across L H S q):PlusBound 2 (n.dim L H i) (d*hitWeight i):=
     ⟨(st.hit (mem_across.mp w).1).dim_weight.1,(mul_pos D (div_pos (HPrime.log_pos i) (HPrime.num_pos i))).le⟩
   rw [x,y];exact c.add (c.scale h (p i u)) (c.scale k (p j v))
 refine b.1.trans (((Grow.refl d).mul (st.across_weight q)).trans ?_)
 unfold d
 rw [div_mul_eq_mul_div,mul_div_assoc]
 exact (Grow.refl _).mul (Grow.of_abs_le ((abs_of_pos (div_pos (Slot.ell_pos _) (Slot.ell_pos _))).le.trans
   ((n.error37 L H).2.1.trans (le_abs_self _))))
end HitSide
end OAI.NumberTheory.RankCircuits.Square
end
end
