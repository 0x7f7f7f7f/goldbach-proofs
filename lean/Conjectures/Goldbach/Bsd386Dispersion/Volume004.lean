import Conjectures.Goldbach.Bsd386Dispersion.Volume001
import Conjectures.Goldbach.Bsd386Dispersion.Volume003
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD
open Flat H
variable {P Q K I J Λ:Type} [Field K]
namespace H
def wbIncl:WithBot ℝ ↪o EReal:=
 let f:WithBot ℝ → EReal:=WithBot.map (WithTop.some:ℝ → WithTop ℝ)
 OrderEmbedding.ofStrictMono f (StrictMono.withBot_map WithTop.coe_strictMono)
@[simp] lemma wbIncl_bot:wbIncl ⊥=⊥:=rfl
@[simp] lemma wbIncl_coe (x:ℝ):wbIncl x=x:=rfl
@[simp] lemma wbIncl_zero:wbIncl 0=0:=rfl
@[simp] lemma wbIncl_add (x y:WithBot ℝ):
  wbIncl (x+y)=wbIncl x+wbIncl y:=by
 induction x <;> induction y <;> simp [←WithBot.coe_add]
@[simp] lemma wbIncl_ne_top (x:WithBot ℝ):
  wbIncl x≠⊤:=by induction x <;> simp
@[simp] lemma wbIncl_le_coe {x:WithBot ℝ} {y:ℝ}:wbIncl x≤y ↔ x≤y:=
 wbIncl.le_iff_le (b := ↑y)
@[simp] lemma coe_le_wbIncl {x:WithBot ℝ} {y:ℝ}:(y:EReal)≤wbIncl x ↔ (y:WithBot ℝ)≤x:=
 wbIncl.le_iff_le (a := ↑y)
end H
namespace Flat.TF
def Test (p:TF P K) {I:Type} [Finite I] (L:Layout P I)
  (a:I → K) (z:WithBot ℝ):Prop:=
 ∃ (N:Type) (_:Fintype N) (_:Nonempty N)
  (s:Set (N → I)) (c:ℝ),
  (Format.pi fun _ => L.fmt).Rect s ∧
  (∀ i∈s,c ≤ ∑ n,L.score (i n)) ∧
  Fintype.card N•z ≤
   p.on (Format.pi fun _ => L.fmt) (s.indicator fun i => ∏ n,a (i n))+c
def eval (p:TF P K) {I:Type} [Finite I] (L:Layout P I) (a:I → K):WithBot ℝ:=
 sSup {z | p.Test L a z}
def price (p:TF P K) (L:Layout P I) (a:I → K):EReal:=
 ⨆ (s:Set I) (_:Finite s) (hs:L.fmt.Rect s),
  wbIncl (p.eval (L.sub hs) (fun i => a i))
lemma eval_sub_le_price (p:TF P K) (L:Layout P I) (a:I → K)
  {s:Set I} [Finite s] (hs:L.fmt.Rect s):
  wbIncl (p.eval (L.sub hs) (fun i => a i))≤p.price L a:=
 le_iSup_of_le s (le_iSup_of_le inferInstance (le_iSup_of_le hs le_rfl))
lemma price_le {p:TF P K} {L:Layout P I} {a:I → K} {z:EReal}
  (h : ∀ (s:Set I) [Finite s] (hs:L.fmt.Rect s),
   wbIncl (p.eval (L.sub hs) (fun i => a i))≤z):
  p.price L a≤z:=
 iSup_le fun _ => iSup_le fun _ => iSup_le (h _)
end Flat.TF
namespace H
namespace Factor
def price [Finite Λ] (A:Factor P K Λ) (p:TF P K):EReal:=
 p.price A.repr.layout (fun i => ∑ᶠ l,A.repr.entry l i)
variable [Finite Λ]
def cost (A:Factor P K Λ) (p:TF P K):ℝ:=(A.price p).toReal
structure Bdd (A:Factor P K Λ) (p:TF P K):Prop where
 ne_bot:A.price p≠⊥
 ne_top:A.price p≠⊤
variable {A B:Factor P K Λ} {p:TF P K}
lemma Bdd.price_eq (h:A.Bdd p):A.price p=(A.cost p:EReal):=
 (EReal.coe_toReal h.ne_top h.ne_bot).symm
lemma bdd_of_eq {c:ℝ} (h:A.price p=c):A.Bdd p:=
 ⟨by simp [h],by simp [h]⟩
lemma cost_of_eq {c:ℝ} (h:A.price p=c):A.cost p=c:=by simp [cost,h]
lemma Bdd.le_iff (h:A.Bdd p) {c:ℝ}:A.price p≤c ↔ A.cost p≤c:=by
 rw [h.price_eq,EReal.coe_le_coe_iff]
lemma Bdd.ge_iff (h:A.Bdd p) {c:ℝ}:(c:EReal)≤A.price p ↔ c≤A.cost p:=by
 rw [h.price_eq,EReal.coe_le_coe_iff]
lemma Bdd.transfer (h:A.Bdd p) {a b:ℝ}
  (lo:A.price p+a≤B.price p) (hi:B.price p≤A.price p+b):
  B.Bdd p∧B.cost p-A.cost p∈Set.Icc a b:=by
 rw [h.price_eq,←EReal.coe_add] at lo hi
 have hb:B.Bdd p:=
  ⟨(lt_of_lt_of_le (by simp) lo).ne',(lt_of_le_of_lt hi (by simp [-EReal.coe_add])).ne⟩
 exact ⟨hb,le_sub_iff_add_le'.mpr (hb.ge_iff.mp lo),
  sub_le_iff_le_add'.mpr (hb.le_iff.mp hi)⟩
end Factor
end H
end CurveBSD.BSD
section
open Filter
namespace CurveBSD.BSD.Flat.TF
open BSD.H
variable {P Q K I J:Type} [Field K]
variable (p:TF P K)
lemma ep_on_bot [Finite I] (F:Format P I) (a:I → K):
  p.on F a=⊥ ↔ a=0:=
 (p.eq_bot_iff _).trans not_not
lemma ep_on_read [Finite I] [Finite J] (F:Format P I) (a:I → K)
  (G:Format P J) (b:J → K)
  (f:I → J) (hf:F.Morph G f) (ha : ∀ i,a i=b (f i)):
  p.on F a≤p.on G b:=by
 rw [funext ha]
 exact p.read_le (b:=Box.of F) (c:=Box.of G) b f hf
lemma ep_on_pi {N:Type} [Fintype N] {ι:N → Type} [∀ n,Finite (ι n)]
  (F : ∀ n,Format P (ι n)) (a : ∀ n,ι n → K):
  p.on (Format.pi F) (fun i => ∏ n,a n (i n)) = ∑ n,p.on (F n) (a n):=by
 simp_rw [← finprod_eq_prod_of_fintype, ← finsum_eq_sum_of_fintype]
 exact p.pi (fun n => Ten.of (F n) (a n))
lemma ep_on_sub [Finite I] (F:Format P I) (a:I → K)
  {s:Set I} (hs:F.Rect s):
  p.on (F.sub hs) (fun i => a i)=p.on F (s.indicator a):=by
 let e:Box.Emb (Box.of (F.sub hs)) (Box.of F):=
  ⟨Subtype.val,Iff.rfl⟩
 let u (i:s):=a i
 have h:s.indicator a=e.extend u:=by
  funext i
  by_cases hi:i∈s
  · rw [Set.indicator_of_mem hi]
    exact (e.extend_apply u ⟨_,hi⟩).symm
  · rw [Set.indicator_of_notMem hi]
    exact (e.extend_of_not_mem u (by rintro ⟨i,rfl⟩; exact hi i.2)).symm
 rw [h]
 exact (p.apply_extend e u).symm
lemma ep_scale_nat {n:ℕ} (hn:0<n) (x):
  wbScale n x=n•x:=by
 induction x
 · obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
   simp [succ_nsmul]
 · rw [wbScale_coe, ← WithBot.coe_nsmul,nsmul_eq_mul]
lemma ep_cancel_nat {n:ℕ} (hn:0<n) {x y:WithBot ℝ}:
  n•x≤n•y ↔ x≤y:=by
 rw [← ep_scale_nat hn, ← ep_scale_nat hn,wbScale_le (by positivity)]
variable [Finite I] [Finite J] (L:Layout P I) (a:I → K)
def Trial (N:Type) [Fintype N] (z:WithBot ℝ):Prop:=
 ∃ (J:Type) (_:Finite J) (G:Format P J) (f:J → N → I) (c:ℝ),
  G.Morph (Format.pi fun _ => L.fmt) f ∧
  (∀ j,c ≤ ∑ n,L.score (f j n)) ∧
  Fintype.card N•z≤p.on G (fun j => ∏ n,a (f j n))+c
variable {p L a} {z:WithBot ℝ} {N:Type} [Fintype N]
lemma Trial.rect (h:p.Trial L a N z):
  ∃ (s:Set (N → I)) (c:ℝ),
   (Format.pi fun _ => L.fmt).Rect s ∧
   (∀ i∈s,c ≤ ∑ n,L.score (i n)) ∧
   Fintype.card N•z≤p.on (Format.pi fun _ => L.fmt)
    (s.indicator fun i => ∏ n,a (i n))+c:=by
 obtain ⟨J,_,G,f,c,hf,hc,h⟩:=h
 refine ⟨_,c,G.rect_univ.image hf, ?_,h.trans (add_le_add_left
  (p.ep_on_read _ _ _ _ _ hf (fun j => by rw [Set.indicator_of_mem]; exact ⟨_,True.intro,rfl⟩)) _)⟩
 rintro _ ⟨j,_,rfl⟩
 exact hc j
lemma Trial.test [Nonempty N] (h:p.Trial L a N z):p.Test L a z:=
 ⟨N,inferInstance,inferInstance,h.rect⟩
lemma Test.trial (h:p.Test L a z):
  ∃ (N:Type) (_:Fintype N) (_:Nonempty N),p.Trial L a N z:=by
 obtain ⟨N,_,_,s,c,hs,hc,h⟩:=h
 rw [← p.ep_on_sub _ _ hs] at h
 exact ⟨N,_,inferInstance,s,inferInstance,_,Subtype.val,c,Format.morph_sub hs,fun i => hc _ i.2,h⟩
lemma Test.bound (h:p.Test L a z) (d:ℝ) (hd : ∀ i,L.score i≤d):
  z≤p.on L.fmt a+d:=by
 obtain ⟨N,_,_,J,_,G,f,c,hf,hc,h⟩:=h.trial
 refine (ep_cancel_nat (Fintype.card_pos (α:=N))).mp (h.trans ?_)
 cases isEmpty_or_nonempty J with
 | inl _ =>
   rw [(p.ep_on_bot _ _).mpr (by ext i; exact isEmptyElim i),WithBot.bot_add]
   exact bot_le
 | inr hJ =>
   rw [smul_add, ← WithBot.coe_nsmul]
   obtain ⟨j⟩:=hJ
   apply add_le_add
   · refine (p.ep_on_read _ _ _ (fun i => ∏ n,a (i n)) _ hf (fun _ => rfl)).trans ?_
     rw [p.ep_on_pi]; simp
   · apply WithBot.coe_le_coe.mpr
     apply (hc j).trans
     simpa using Finset.sum_le_sum (s:=Finset.univ) (fun n _ => hd (f j n))
variable (p L a)
lemma test_bddAbove:BddAbove {z | p.Test L a z}:=by
 obtain ⟨d,hd⟩:=(Set.finite_range L.score).bddAbove
 exact ⟨_,fun _ h => Test.bound h d (fun i => hd ⟨i,rfl⟩)⟩
lemma ep_eval_le {z} (h : ∀ x,p.Test L a x → x≤z):p.eval L a≤z:=
 csSup_le' h
lemma ep_trial_gain (G:Format P J) (f:J → N → I) [Nonempty N]
  (hf:G.Morph (Format.pi fun _ => L.fmt) f)
  {c:ℝ} (hc : ∀ j,c ≤ ∑ n,L.score (f j n)):
  p.on G (fun j => ∏ n,a (f j n))+c≤Fintype.card N•p.eval L a:=by
 let u:=wbScaleIso (Fintype.card N) (Nat.cast_pos.mpr Fintype.card_pos)
 let b:=p.on G (fun j => ∏ n,a (f j n))+c
 rw [← ep_scale_nat Fintype.card_pos]
 change b≤u _
 apply u.symm_apply_le.mp
 apply le_csSup (test_bddAbove ..)
 refine Trial.test (N:=N) ⟨J,inferInstance,_,_,_,hf,hc,?_⟩
 rw [← ep_scale_nat Fintype.card_pos]
 exact (u.apply_symm_apply b).le
lemma ep_rect_gain [Nonempty N] {s:Set (N → I)}
  (hs:(Format.pi fun _ => L.fmt).Rect s)
  {c:ℝ} (hc : ∀ i∈s,c ≤ ∑ n,L.score (i n)):
  p.on (Format.pi fun _ => L.fmt) (s.indicator fun i => ∏ n,a (i n))+c ≤
   Fintype.card N•p.eval L a:=by
 rw [← ep_on_sub _ _ _ hs]
 exact p.ep_trial_gain L a _ _ (Format.morph_sub hs) fun i => hc _ i.2
lemma ep_single_gain (G:Format P J) (f:J → I) (hf:G.Morph L.fmt f)
  {c:ℝ} (hc : ∀ j,c≤L.score (f j)):
  p.on G (fun j => a (f j))+c≤p.eval L a:=by
 simpa using p.ep_trial_gain L a G (fun j (_:Unit) => f j)
  (fun _ _ _ e _ => hf e) (c:=c) (by simpa)
lemma eval_const_impl (F:Format P I) (c:ℝ):
  p.eval (F.layout c) a=p.on F a+c:=
 le_antisymm (p.ep_eval_le _ _ fun _ h => h.bound _ (fun _ => le_rfl))
  (p.ep_single_gain (F.layout c) a F id F.morph_id (fun _ => le_rfl))
lemma entry_le_eval_impl (i):
  p.logVal (a i)+L.score i≤p.eval L a:=by
 rw [← p.scalar]
 exact p.ep_single_gain L a (Format.tiny P Unit) (fun _ => i)
  (Format.morph_const i) (fun _ => le_rfl)
lemma eval_eq_bot_impl:p.eval L a=⊥ ↔ a=0:=by
 constructor
 · intro h
   funext i
   simpa [h] using p.entry_le_eval_impl L a i
 · rintro rfl
   obtain ⟨d,hd⟩:=(Set.finite_range L.score).bddAbove
   apply le_bot_iff.mp
   refine p.ep_eval_le L 0 fun _ h => (h.bound d (fun i => hd ⟨i,rfl⟩)).trans ?_
   rw [(p.ep_on_bot _ _).mpr rfl,WithBot.bot_add]
variable {p L a}
omit [Finite I] in
lemma Trial.amplify (h:p.Trial L a N z) (M:Type) [Fintype M]
  (hm:Fintype.card N∣Fintype.card M):
  p.Trial L a M z:=by
 obtain ⟨J,_,G,f,c,hf,hc,h⟩:=h
 obtain ⟨k,hk⟩:=hm
 let e:M ≃ Fin k×N:=Fintype.equivOfCardEq (by simp [hk,mul_comm])
 refine ⟨Fin k → J,inferInstance,Format.pi fun _ => G,
  fun x m => f (x (e m).1) (e m).2,k•c,?_,?_,?_⟩
 · intro _ _ _ hx m
   exact hf (hx _) _
 · intro x
   rw [e.sum_comp (fun w => L.score (f (x w.1) w.2)),Fintype.sum_prod_type]
   simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc (x i))
 · simp_rw [fun (x:Fin k → J) => e.prod_comp (fun w => a (f (x w.1) w.2)),Fintype.prod_prod_type]
   rw [p.ep_on_pi (fun _:Fin k => G) (fun _ j => ∏ n,a (f j n)),hk,mul_comm,mul_smul,WithBot.coe_nsmul]
   simpa [smul_add] using nsmul_le_nsmul_right h k
open Filter Topology
lemma ep_le_of_log_loss {x y:WithBot ℝ} (C:ℝ) {k:ℕ} (hk:0<k)
  (h : ∀ n:ℕ,0<n → k∣n →
   n•x≤n•y + ↑(C*Real.log (n+1))):
  x≤y:=by
 induction x
 · exact bot_le
 rename_i x
 induction y
 · have:=h k hk dvd_rfl
   rw [← WithBot.coe_nsmul, ← ep_scale_nat hk] at this
   simp [-WithBot.coe_mul] at this
 rename_i y
 rw [WithBot.coe_le_coe]
 let f (n:ℕ):=k*(n+1)
 have hf:Tendsto (fun n => (f n:ℝ)+1) atTop atTop:=by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast show n≤f n+1 from by dsimp [f]; nlinarith
 have hh:Tendsto (fun n => C*(Real.log ((f n:ℝ)+1)/((f n:ℝ)+1)) +
   (x-y)/((f n:ℝ)+1)) atTop (𝓝 0):=by
  simpa [Function.comp_def] using
   ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf).const_mul C).add
    (tendsto_const_nhds.div_atTop (a:=x-y) hf)
 apply sub_nonpos.mp
 apply ge_of_tendsto' hh
 intro n
 rw [← mul_div_assoc, ← add_div,le_div_iff₀ (by positivity)]
 have:=h (f n) (by dsimp [f]; positivity) (dvd_mul_right ..)
 simp only [← WithBot.coe_nsmul, ← WithBot.coe_add,WithBot.coe_le_coe,nsmul_eq_mul] at this
 linarith
lemma ep_eval_cap (p:TF P K) (L:Layout P I) (a:I → K) (C:ℝ) {z:WithBot ℝ}
  (h : ∀ (n:ℕ) [NeZero n] (s:Set (Fin n → I)) (c:ℝ),
   (Format.pi fun _ => L.fmt).Rect s → (∀ i∈s,c ≤ ∑ k,L.score (i k)) →
   p.on (Format.pi fun _ => L.fmt) (s.indicator fun i => ∏ k,a (i k))+c ≤
    n•z + ↑(C*Real.log (n+1))):
  p.eval L a≤z:=by
 apply p.ep_eval_le
 intro x hx
 obtain ⟨N,_,_,hx⟩:=hx.trial
 refine ep_le_of_log_loss C (Fintype.card_pos (α:=N)) fun n hn hd => ?_
 have:NeZero n:=⟨hn.ne'⟩
 obtain ⟨s,c,hs,hc,hx⟩:=(hx.amplify (Fin n) (by simpa)).rect
 rw [Fintype.card_fin] at hx
 exact hx.trans (h n s c hs hc)
variable (p L a)
lemma ep_test_closed {s:Set (WithBot ℝ)} (hs:IsClosed s)
  (h : ∀ x,p.Test L a x → x∈s):
  p.eval L a∈s:=by
 refine closure_minimal (s:={x | p.Test L a x}) (fun _ => h _) hs
  (csSup_mem_closure ?_ (test_bddAbove ..))
 exact ⟨⊥,Unit,inferInstance,inferInstance,∅,0,fun _ _ _ _ h => h.elim,
  fun _ h => h.elim,by simp⟩
lemma Test.le {p:TF P K} {L:Layout P I} {a} (h:p.Test L a z):z≤p.eval L a:=
 le_csSup (test_bddAbove ..) h
private lemma eval_shift_lower (d:ℝ):
  p.eval L a+d≤p.eval (L.shift d) a:=by
 refine p.ep_test_closed L a (isClosed_le (continuous_id'.add continuous_const) continuous_const)
  (fun x hx => Test.le ?_)
 obtain ⟨N,_,_,s,c,hs,hc,h⟩:=hx
 change p.Test _ _ (x+d)
 refine ⟨N,inferInstance,inferInstance,s,c+Fintype.card N•d,hs,fun i hi => ?_,?_⟩
 · simpa [Finset.sum_add_distrib] using add_le_add_left (hc i hi) (Fintype.card N•d)
 · rw [smul_add,WithBot.coe_add,WithBot.coe_nsmul, ← add_assoc]
   exact add_le_add_left h _
lemma eval_shift_impl (d:ℝ):
  p.eval (L.shift d) a=p.eval L a+d:=by
 refine le_antisymm ?_ (p.eval_shift_lower ..)
 have h:=p.eval_shift_lower (L.shift d) a (-d)
 rw [show (L.shift d).shift (-d)=L from Layout.ext rfl (by ext; simp)] at h
 simpa [add_assoc, ← WithBot.coe_add] using add_le_add_left h ↑d
lemma ep_scale_nsmul (u:ℝ) (n:ℕ) (x):
  wbScale u (n•x)=n•wbScale u x:=by
 induction n with
 | zero => simp
 | succ n ih => rw [succ_nsmul,wbScale_add,ih,succ_nsmul]
private lemma eval_scale_lower (u:ℝ) (hu:0<u):
  wbScale u (p.eval L a)≤(p.scale u hu).eval (L.scale u) a:=by
 refine p.ep_test_closed L a (isClosed_le (continuous_wbScale hu) continuous_const)
  (fun x hx => Test.le ?_)
 obtain ⟨N,_,_,s,c,hs,hc,h⟩:=hx
 refine ⟨N,inferInstance,inferInstance,s,u*c,hs,fun i hi => ?_,?_⟩
 · simp only [Layout.scale_score, ← Finset.mul_sum]
   exact mul_le_mul_of_nonneg_left (hc i hi) hu.le
 · have:=wbScale_mono hu.le h
   rw [ep_scale_nsmul,wbScale_add,wbScale_coe] at this
   exact this
lemma ep_eval_scale (u:ℝ) (hu:0<u):
  (p.scale u hu).eval (L.scale u) a=wbScale u (p.eval L a):=by
 refine le_antisymm ?_ (p.eval_scale_lower ..)
 rw [← wbScale_le (inv_pos.mpr hu), ← wbScale_mul,inv_mul_cancel₀ hu.ne',wbScale_one]
 simpa [scale_scale,hu.ne',
  show (L.scale u).scale u⁻¹=L from Layout.ext rfl (by ext; simp [hu.ne'])] using
  (p.scale u hu).eval_scale_lower (L.scale u) a u⁻¹ (inv_pos.mpr hu)
lemma ep_eval_pullCoeff {k:Type} [Field k] (f:k →+* K) (a:I → k):
  (p.pullCoeff f).eval L a=p.eval L (fun i => f (a i)):=by
 have key {N:Type} [Fintype N] (s:Set (N → I)):
   (p.pullCoeff f).on (Format.pi fun _ => L.fmt)
    (s.indicator fun i => ∏ n,a (i n)) =
   p.on (Format.pi fun _ => L.fmt) (s.indicator fun i => ∏ n,f (a (i n))):=by
  change p.on _ (fun i => f ((s.indicator fun i => ∏ n,a (i n)) i))=_
  congr 1
  funext i
  by_cases h:i∈s <;> simp [h]
 simp_rw [eval,Test,key]
variable (M:Layout P J) (b:J → K)
lemma ep_on_prod (F:Format P I) (G:Format P J):
  p.on (F.prod G) (fun x => a x.1*b x.2)=p.on F a+p.on G b:=
 p.mul (Ten.of F a) (Ten.of G b)
lemma ep_eval_prod_lower:
  p.eval L a+p.eval M b≤p.eval (L.prod M) (fun x => a x.1*b x.2):=by
 refine p.ep_test_closed L a (isClosed_le (continuous_id'.add continuous_const) continuous_const)
  fun x hx => p.ep_test_closed M b (isClosed_le (continuous_const.add continuous_id') continuous_const)
   fun y hy => Test.le ?_
 change p.Test _ _ (x+y)
 obtain ⟨N,_,_,hx⟩:=hx.trial
 obtain ⟨N',_,_,hy⟩:=hy.trial
 obtain ⟨U,_,F,f,c,hf,hc,hx⟩:=hx.amplify (N×N') (by simp)
 obtain ⟨V,_,G,g,d,hg,hd,hy⟩:=hy.amplify (N×N') (by simp)
 refine Trial.test (N:=N×N')
  ⟨U×V,inferInstance,F.prod G,fun w n => (f w.1 n,g w.2 n),c+d,?_,?_,?_⟩
 · intro _ _ _ h n
   exact ⟨hf h.1 n,hg h.2 n⟩
 · intro w
   simp only [Layout.prod_score,Finset.sum_add_distrib]
   exact add_le_add (hc _) (hd _)
 · rw [smul_add,WithBot.coe_add]
   refine (add_le_add hx hy).trans ?_
   simp only [Finset.prod_mul_distrib]
   rw [add_add_add_comm, ← p.ep_on_prod]
end CurveBSD.BSD.Flat.TF
end
namespace CurveBSD.BSD.Flat.TF
section
open BSD.H
variable {P Q K I J:Type} [Field K]
variable (p:TF P K)
variable {n:ℕ}
def SameTotal (F:Format P I) (x y:Fin n → I):Prop:=
 ∀ {G:Type} [AddCommMonoid G] [IsCancelAdd G] {v:I → G},
  F.ASep v → ∑ i,v (x i) = ∑ i,v (y i)
def stampRel (F:Format P I) (n:ℕ):Setoid (Fin n → I) where
 r:=SameTotal F
 iseqv:={
  refl:=by intro x G _ _ v _; rfl
  symm:=by intro _ _ h G _ _ v hv; exact (h hv).symm
  trans:=by intro _ _ _ h g G _ _ v hv; exact (h hv).trans (g hv)
 }
abbrev Stamps (F:Format P I) (n:ℕ):=Quotient (stampRel F n)
def ep_fiber (F:Format P I) (c:Stamps F n):Set (Fin n → I):=
 {x | Quotient.mk _ x=c}
lemma ep_same_fiber {F:Format P I} {c:Stamps F n} {x y}
  (hx:x∈ep_fiber F c) (hy:y∈ep_fiber F c):
  SameTotal F x y:=
 Quotient.exact (s:=stampRel F n) (Eq.trans hx (Eq.symm hy))
lemma ep_mix_morph (F:Format P I) (s) (b):
  F.Morph F (fun i => F.mix s i b):=by
 intro p i j h
 by_cases hp:p∈s
 · exact F.trans (F.mix_in hp) (F.trans h (F.symm (F.mix_in hp)))
 · exact F.trans (F.mix_out hp) (F.symm (F.mix_out hp))
lemma ep_fiber_rect (F:Format P I) (c:Stamps F n):
  (Format.pi fun _ => F).Rect (ep_fiber F c):=by
 intro s x y hx hy
 refine Eq.trans (Quotient.sound ?_) hy
 intro G _ _ v hv
 cases isEmpty_or_nonempty I with
 | inl _ =>
   exact Finset.sum_congr rfl fun i _ => isEmptyElim (x i)
 | inr hb =>
   obtain ⟨b⟩:=hb
   have he:=ep_same_fiber hx hy (hv.comp _ (ep_mix_morph F s b))
   refine add_right_cancel (b := ∑ i,v (F.mix s (y i) b)) ?_
   conv => rhs; rw [← he]
   simp_rw [← Finset.sum_add_distrib,Format.pi_mix]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [← hv s,add_comm]
   congr 2
   · refine F.sep fun p => ?_
     by_cases hp:p∈s
     · exact F.trans (F.mix_in hp) (F.mix_in hp)
     · exact F.trans (F.mix_out hp) (F.mix_out hp)
   · refine F.eq_mix (fun p hp => F.trans (F.mix_in hp) (F.mix_in hp))
      (fun p hp => F.trans (F.mix_out hp) (F.mix_out hp))
lemma card_stamps [Finite I] (F:Format P I):
  Nat.card (Stamps F n)≤(n+1)^Nat.card I:=by
 let e (c:Stamps F n):=hist c.out
 rw [← Nat.card_fin (n+1), ← Nat.card_fun]
 apply Nat.card_le_card_of_injective e
 intro c d h
 apply Eq.trans (Quotient.out_eq c).symm
 apply Eq.trans _ (Quotient.out_eq d)
 apply Quotient.sound
 intro G _ _ v _
 let:=Fintype.ofFinite I
 rw [← (histSort c.out (e d) h).sum_comp (fun i => v (c.out i)),
   ← (histSort d.out (e d) rfl).sum_comp (fun i => v (d.out i))]
 apply Finset.sum_congr rfl
 rintro ⟨i,k⟩ -
 rw [histSort_ok c.out,histSort_ok d.out]
lemma ep_fiber_sum (F:Format P I) [Fintype (Stamps F n)]
  (a:(Fin n → I) → K) (x):
  a x = ∑ c:Stamps F n,(ep_fiber F c).indicator a x:=by
 classical
 rw [Finset.sum_eq_single (Quotient.mk _ x)]
 · exact (Set.indicator_of_mem (show x∈ep_fiber F (Quotient.mk _ x) from rfl) _).symm
 · exact fun _ _ h => Set.indicator_of_notMem (show x∉ep_fiber F _ from Ne.symm h) _
 · simp
lemma lse_stamps_le [Finite I] (F:Format P I) {w:ℝ} (hw:0≤w)
  (f:Stamps F n → WithBot ℝ) {z} (h : ∀ c,f c≤z):
  lse w f≤z + ↑(w*Nat.card I*Real.log (n+1)):=by
 cases isEmpty_or_nonempty (Stamps F n) with
 | inl _ => simp
 | inr _ =>
   refine (lse_le hw h).trans (add_le_add_right (WithBot.coe_le_coe.mpr ?_) _)
   rw [mul_assoc, ← Real.log_pow]
   exact mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (by exact_mod_cast card_stamps F)) hw
lemma ep_on_sum_le [Finite I] (F:Format P I) {t:Finset P} (ht:F.On t)
  (a:I → K) {T:Type} [Fintype T] (b:T → I → K)
  (h : ∀ i,a i = ∑ c,b c i):
  p.on F a≤lse (p.width t) (fun c => p.on F (b c)):=by
 have:a = ∑ᶠ c,b c:=by ext i; simp [h,finsum_eq_sum_of_fintype]
 rw [this]
 exact p.finsum_le_lse (b:=Box.of F) ht _
variable [Finite I]
lemma ep_on_mask [Finite J] (G:Format P J) (a b:J → K)
  {s} (hs:G.Rect s) (h:a=s.indicator b):
  p.on G a≤p.on G b:=by
 rw [h, ← p.ep_on_sub _ _ hs]
 exact p.ep_on_read _ _ _ _ _ (Format.morph_sub hs) (fun _ => rfl)
variable (L:Layout P I) (a:I → K)
lemma eval_refined (F:Format Q I) {z:WithBot ℝ}
  (h : ∀ (n:ℕ) [NeZero n] (c:Stamps F n) (i:ep_fiber F c),
   (∏ k,a (i.val k))≠0 →
   p.on (Format.pi fun _ => L.fmt) ((ep_fiber F c).indicator fun j => ∏ k,a (j k)) +
    ↑(∑ k,L.score (i.val k))≤n•z):
  p.eval L a≤z:=by
 let t:=(Box.of L.fmt).support
 have ht:L.fmt.On t:=(Box.of L.fmt).on_support
 refine p.ep_eval_cap L a (p.width t*Nat.card I) ?_
 intro n hn s d hs hd
 let G:=Format.pi (fun _:Fin n => L.fmt)
 let b:=s.indicator (fun i => ∏ k,a (i k))
 let:=Fintype.ofFinite (Stamps F n)
 refine (add_le_add_left (p.ep_on_sum_le G (Format.pi_on fun _ => ht) b _
  (ep_fiber_sum F b)) _).trans ?_
 rw [← lse_add]
 apply lse_stamps_le _ (p.width_nonneg t)
 intro c
 by_cases hzero:(ep_fiber F c).indicator b=0
 · rw [(p.ep_on_bot _ _).mpr hzero,WithBot.bot_add]
   exact bot_le
 obtain ⟨i,hi⟩:=Function.ne_iff.mp hzero
 have hic:i∈ep_fiber F c:=of_not_not fun g => hi (Set.indicator_of_notMem g _)
 rw [Set.indicator_of_mem hic] at hi
 have his:i∈s:=of_not_not fun g => hi (Set.indicator_of_notMem g _)
 dsimp [b] at hi
 rw [Set.indicator_of_mem his] at hi
 refine le_trans ?_ (h n c ⟨i,hic⟩ hi)
 refine add_le_add (p.ep_on_mask _ _ _ hs ?_) (WithBot.coe_le_coe.mpr (hd i his))
 ext j; by_cases hj:j∈ep_fiber F c <;> by_cases hj':j∈s <;> simp [b,hj,hj']
lemma eval_homog {z:WithBot ℝ}
  (h : ∀ (n:ℕ) [NeZero n] (J:Type) [Finite J] (G:Format P J) (f:J → Fin n → I)
   (i:J),G.Morph (Format.pi fun _ => L.fmt) f →
   (∀ j,SameTotal L.fmt (f j) (f i)) →
   (∀ k,a (f i k)≠0) →
   p.on G (fun j => ∏ k,a (f j k)) + ↑(∑ k,L.score (f i k))≤n•z):
  p.eval L a≤z:=by
 apply p.eval_refined L a L.fmt
 intro n _ c i hi
 rw [← p.ep_on_sub _ _ (ep_fiber_rect _ c)]
 exact h n _ _ _ i (Format.morph_sub _) (fun j => ep_same_fiber j.2 i.2)
  fun k => Finset.prod_ne_zero_iff.mp hi k (Finset.mem_univ k)
lemma trial_fin [NeZero n] [Finite J] {G:Format P J} (f:J → Fin n → I)
  (hf:G.Morph (Format.pi fun _ => L.fmt) f)
  {c:ℝ} (hc : ∀ j,c ≤ ∑ k,L.score (f j k)):
  p.on G (fun j => ∏ k,a (f j k))+c≤n•p.eval L a:=by
 simpa only [Fintype.card_fin] using p.ep_trial_gain L a _ f hf hc
lemma eval_prod_impl [Finite J] (M:Layout P J) (b:J → K):
  p.eval (L.prod M) (fun x => a x.1*b x.2)=p.eval L a+p.eval M b:=by
 refine le_antisymm ?_ (ep_eval_prod_lower ..)
 apply p.eval_homog
 intro n _ V _ G f i hf h _
 simp only [Layout.prod_score,Finset.sum_add_distrib,Finset.prod_mul_distrib,
  WithBot.coe_add,smul_add]
 have ha:=p.trial_fin L a (G:=G) (fun j k => (f j k).1)
  (fun _ _ _ e k => (hf e k).1) (fun j => (h j L.sep.fst).ge)
 have hb:=p.trial_fin M b (G:=G) (fun j k => (f j k).2)
  (fun _ _ _ e k => (hf e k).2) (fun j => (h j M.sep.snd).ge)
 refine le_trans ?_ (add_le_add ha hb)
 rw [add_add_add_comm (p.on G _) ↑_ _ ↑_, ← p.ep_on_prod]
 apply add_le_add_left
 exact p.ep_on_read _ _ _ _ (fun j => (j,j))
  (fun _ _ _ e => ⟨e,e⟩) (fun _ => rfl)
lemma eval_select_impl [Finite J] {L:Layout P I} {M:Layout P J}
  {a:I → K} {b:J → K}
  (g:J → I) (hg:M.fmt.Morph L.fmt g)
  (hb : ∀ j,b j=a (g j))
  (hc : ∀ j,b j≠0 → M.score j≤L.score (g j)):
  p.eval M b≤p.eval L a:=by
 apply p.eval_homog
 intro n _ V _ G f i hf h hi
 simp only [hb]
 refine p.trial_fin L a (fun j k => g (f j k)) (fun _ _ _ e k => hg (hf e k)) fun j => ?_
 rw [h j (L.sep.comp _ hg)]
 exact Finset.sum_le_sum fun _ _ => hc _ (hi _)
lemma eval_mono_impl {L L':Layout P I} {a:I → K}
  (he:L.fmt=L'.fmt)
  (h : ∀ i,a i≠0 → L.score i≤L'.score i):
  p.eval L a≤p.eval L' a:=
 p.eval_select_impl id (by rw [he]; exact L'.fmt.morph_id) (fun _ => rfl) h
lemma ep_eval_on {c:ℝ} (hc : ∀ i,a i≠0 → L.score i=c):
  p.eval L a=p.on L.fmt a+c:=by
 rw [← p.eval_const_impl]
 exact le_antisymm (p.eval_mono_impl rfl fun _ h => (hc _ h).le)
  (p.eval_mono_impl rfl fun _ h => (hc _ h).ge)
lemma ep_eval_face {R:Type} [AddCommMonoid R] [LinearOrder R]
  [IsOrderedCancelAddMonoid R]
  (d:I → R) (c:R) (hd:L.fmt.ASep d) (hs : ∀ i,a i≠0 → d i≤c):
  p.eval L ({i | d i=c}.indicator a)≤p.eval L a:=by
 apply p.eval_homog
 intro n _ V _ G f i hf h hi
 have hmem : ∀ k,d (f i k)=c:=
  fun k => of_not_not fun g => hi k (Set.indicator_of_notMem
   (show f i k∉{i | d i=c} from g) _)
 have he (j:V):
   ∏ k,{i | d i=c}.indicator a (f j k) = ∏ k,a (f j k):=by
  by_cases hne : ∀ k,a (f j k)≠0
  · refine Finset.prod_congr rfl fun k hk => Set.indicator_of_mem ?_ _
    by_contra hbad
    have hlt : ∑ l,d (f j l) < ∑ l,d (f i l):=Finset.sum_lt_sum
     (fun l _ => (hs _ (hne l)).trans (hmem l).ge)
     ⟨k,hk,(lt_of_le_of_ne (hs _ (hne k)) hbad).trans_le (hmem k).ge⟩
    exact hlt.ne (h j hd)
  push Not at hne
  obtain ⟨k,hk⟩:=hne
  rw [Finset.prod_eq_zero (Finset.mem_univ k),Finset.prod_eq_zero (Finset.mem_univ k) hk]
  simp [Set.indicator,hk]
 simp_rw [he]
 exact p.trial_fin L a f hf fun j => (h j L.sep).ge
lemma ep_eval_pull (L:Layout Q I) (g:Q → P):
  (p.pull g).eval L a=p.eval (L.map g) a:=by
 apply le_antisymm
 · apply (p.pull g).eval_homog
   intro n _ V _ G f i hf h _
   refine p.trial_fin (L.map g) a (G:=G.map g) f ?_ fun j => (h j L.sep).ge
   simpa using hf.map g
 · apply p.eval_refined (L.map g) a L.fmt
   intro n _ c i _
   simp only [Layout.map_fmt,Layout.map_score, ← Format.map_pi]
   have:=(p.pull g).ep_rect_gain L a (ep_fiber_rect _ c)
    (fun _ hj => (ep_same_fiber hj i.2 L.sep).ge)
   rw [Fintype.card_fin] at this
   exact this
lemma ep_on_kernel [Finite J] (F:Format P I) (G:Format P J) (b:J → K)
  {δ:WithBot ℝ} (k:I → J → K)
  (hs:(F.prod G).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j)≤δ)
  (hb : ∀ j,b j = ∑ᶠ i,a i*k i j):
  p.on G b≤p.on F a+δ:=by
 rw [funext hb]
 exact p.act_bound (b:=Box.of F) (c:=Box.of G) ⟨k,hs⟩ _ hc
lemma ep_lv_prod {α:Type} (v:LogVal K) (s:Finset α) (f:α → K):
  v (∏ i∈s,f i) = ∑ i∈s,v (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s h ih => simp [h,ih]
omit [Finite I] in
lemma stamp_split (F:Format P I) [Fintype I] [Fintype (Stamps F n)]
  (a:(Fin n → I) → K):
  ∑ i,a i = ∑ c:Stamps F n, ∑ᶠ i:ep_fiber F c,a i:=by
 classical
 change _ = ∑ c:Stamps F n,
  ∑ᶠ i:{x:Fin n → I // Quotient.mk (stampRel F n) x=c},a i
 simp only [finsum_eq_sum_of_fintype]
 exact (Fintype.sum_fiberwise _ _).symm
lemma eval_kernel_impl [Finite J] (M:Layout P J) (b:J → K) {δ:ℝ} (k:I → J → K)
  (hs:(L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(δ+L.score i-M.score j))
  (hb : ∀ j,b j = ∑ᶠ i,a i*k i j):
  p.eval M b≤p.eval L a+δ:=by
 let t:=(Box.of M.fmt).support
 have ht:M.fmt.On t:=(Box.of M.fmt).on_support
 refine p.ep_eval_cap M b (p.width t*Nat.card I) ?_
 intro n hn s d hrect hd
 rw [← p.ep_on_sub _ _ hrect]
 let:=Fintype.ofFinite I
 let:=Fintype.ofFinite (Stamps L.fmt n)
 let v (c:Stamps L.fmt n) (j:s):=
  ∑ᶠ i:ep_fiber L.fmt c,(∏ l,a (i.val l)) * ∏ l,k (i.val l) (j.val l)
 have hv (j:s) : ∏ l,b (j.val l) = ∑ c,v c j:=by
  simp only [hb,finsum_eq_sum_of_fintype,Fintype.prod_sum,Finset.prod_mul_distrib]
  exact stamp_split L.fmt _
 refine (add_le_add_left (p.ep_on_sum_le ((Format.pi fun _ => M.fmt).sub hrect) (t:=t)
  (fun _ h _ _ _ => ht _ h _ _) _ v hv) _).trans ?_
 rw [← lse_add]
 apply lse_stamps_le _ (p.width_nonneg t)
 intro c
 let G:=(Format.pi fun _ => L.fmt).sub (ep_fiber_rect _ c)
 let w := ∑ l,L.score (c.out l)
 have he (i:ep_fiber L.fmt c) : ∑ l,L.score (i.val l)=w:=
  ep_same_fiber i.2 (show c.out∈ep_fiber L.fmt c from c.out_eq) L.sep
 refine (add_le_add_left (p.ep_on_kernel _ G _ (v c) (δ := ↑(w+n•δ-d))
  (fun i j => ∏ l,k (i.val l) (j.val l)) ?_ ?_ (fun _ => rfl)) _).trans ?_
 · apply Format.Sep.prod
   intro l _
   exact hs.comp (F:=G.prod ((Format.pi fun _ => M.fmt).sub hrect))
     (fun x => (x.1.val l,x.2.val l)) (fun _ _ _ e => ⟨e.1 l,e.2 l⟩)
 · intro i j
   rw [ep_lv_prod]
   refine (Finset.sum_le_sum fun _ _ => hc _ _).trans ?_
   rw [← WithBot.coe_sum,WithBot.coe_le_coe,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,add_comm _ w]
   exact sub_le_sub_left (hd _ j.2) _
 · rw [add_assoc,← WithBot.coe_add,sub_add_cancel,WithBot.coe_add,← add_assoc,
    WithBot.coe_nsmul,smul_add]
   apply add_le_add_left
   exact p.trial_fin L a _ (Format.morph_sub _) (fun i => (he i).ge)
end
section
open BSD.H
variable {P Q K I J:Type} [Field K]
variable (p:TF P K)
variable {L:Layout P I} {M:Layout P J} {a:I → K} {b:J → K}
lemma ep_eval_select_price [Finite J] (f:J → I) (hf:M.fmt.Morph L.fmt f)
  (hb : ∀ j,b j=a (f j))
  (hc : ∀ j,b j≠0 → M.score j≤L.score (f j)):
  wbIncl (p.eval M b)≤p.price L a:=by
 let s:=f '' Set.univ
 have:Finite s:=(Set.finite_univ.image f).to_subtype
 refine le_trans ?_ (p.eval_sub_le_price L a (M.fmt.rect_univ.image hf))
 apply wbIncl.monotone
 exact p.eval_select_impl (fun j => ⟨_,j,True.intro,rfl⟩) (fun _ _ _ e => hf e) hb hc
lemma price_select_impl (f:J → I) (hf:M.fmt.Morph L.fmt f)
  (hb : ∀ j,b j=a (f j))
  (hc : ∀ j,b j≠0 → M.score j≤L.score (f j)):
  p.price M b≤p.price L a:=
 price_le (fun _ _ hs => p.ep_eval_select_price _ (hf.comp (Format.morph_sub hs))
  (fun _ => hb _) (fun _ => hc _))
lemma price_mono_impl {L':Layout P I} (he:L.fmt=L'.fmt)
  (h : ∀ i,a i≠0 → L.score i≤L'.score i):
  p.price L a≤p.price L' a:=
 p.price_select_impl id (by rw [he]; exact L'.fmt.morph_id) (fun _ => rfl) h
lemma ep_sum_subtype (f:I → K) {s:Set I}
  (h:Function.support f⊆s):
  ∑ᶠ i,f i = ∑ᶠ i:s,f i:=by
 rw [finsum_set_coe_eq_finsum_mem,finsum_mem_def]
 apply finsum_congr
 intro i
 by_cases hi:i∈s
 · rw [Set.indicator_of_mem hi]
 · rw [Set.indicator_of_notMem hi]
   exact of_not_not (fun g => hi (h g))
lemma price_kernel_impl {δ:ℝ} (k:I → J → K)
  (hs:(L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(δ+L.score i-M.score j))
  (hf : ∀ j,(Function.support (fun i => a i*k i j)).Finite)
  (hb : ∀ j,b j = ∑ᶠ i,a i*k i j):
  p.price M b≤p.price L a+δ:=by
 apply price_le
 intro t _ ht
 let s:=L.fmt.hull (⋃ j:t,Function.support (fun i => a i*k i j))
 have:Finite s:=(L.fmt.finite_hull (Set.finite_iUnion fun _ => hf _)).to_subtype
 have hr:L.fmt.Rect s:=L.fmt.rect_hull _
 refine le_trans ?_ (add_le_add_left (p.eval_sub_le_price L a hr) _)
 rw [← wbIncl_coe, ← wbIncl_add]
 apply wbIncl.monotone
 refine p.eval_kernel_impl _ _ _ _ (fun i j => k i j) ?_ (fun _ _ => hc _ _) ?_
 · refine hs.comp (fun x:s×t => (x.1,x.2)) ?_
   exact fun _ _ _ e => e
 · exact fun j => (hb j).trans (ep_sum_subtype _ fun _ hi =>
    L.fmt.subset_hull _ (Set.mem_iUnion.mpr ⟨j,hi⟩))
variable (L M a b)
lemma price_face_impl {G:Type} [AddCommMonoid G] [LinearOrder G]
  [IsOrderedCancelAddMonoid G]
  (d:I → G) (c:G) (hd:L.fmt.ASep d) (hs : ∀ i,a i≠0 → d i≤c):
  p.price L ({i | d i=c}.indicator a)≤p.price L a:=by
 apply price_le
 intro s _ hr
 refine le_trans ?_ (p.eval_sub_le_price L a hr)
 apply wbIncl.monotone
 exact p.ep_eval_face _ _ _ c (hd.comp _ (Format.morph_sub hr)) (fun _ => hs _)
lemma price_eq_eval_impl [Finite I]:
  p.price L a=wbIncl (p.eval L a):=by
 refine le_antisymm (price_le (fun s _ hs => wbIncl.monotone ?_))
  (p.ep_eval_select_price id (L.fmt.morph_id) (fun _ => rfl) (fun _ _ => le_rfl))
 exact p.eval_select_impl _ (Format.morph_sub hs) (fun _ => rfl) (fun _ _ => le_rfl)
lemma entry_le_price_impl (i):
  wbIncl (p.logVal (a i))+L.score i≤p.price L a:=by
 rw [← wbIncl_coe, ← wbIncl_add]
 refine le_trans ?_ (p.eval_sub_le_price L a (L.fmt.rect_singleton i))
 exact wbIncl.monotone (p.entry_le_eval_impl (L.sub (L.fmt.rect_singleton i))
  (fun j => a j) ⟨i,rfl⟩)
lemma price_eq_bot_impl:p.price L a=⊥ ↔ a=0:=by
 constructor
 · intro h
   ext i
   have:=p.entry_le_price_impl L a i
   rw [← wbIncl_coe, ← wbIncl_add,h, ← wbIncl_bot,wbIncl.le_iff_le] at this
   simpa using this
 · rintro rfl
   apply le_bot_iff.mp
   apply price_le
   intro s _ hs
   change wbIncl (p.eval _ 0)≤_
   rw [(p.eval_eq_bot_impl _ _).mpr rfl,wbIncl_bot]
lemma ep_price_single [Subsingleton I] (i:I):
  p.price L a=wbIncl (p.logVal (a i))+L.score i:=by
 refine le_antisymm ?_ (p.entry_le_price_impl ..)
 rw [price_eq_eval_impl, ← wbIncl_coe, ← wbIncl_add]
 apply wbIncl.monotone
 rw [p.ep_eval_on _ _ (c:=L.score i)
  (fun j _ => congrArg _ (Subsingleton.elim j i)), ← p.scalar]
 apply add_le_add_left
 exact p.ep_on_read _ _ (Format.tiny P Unit) (fun _ => a i)
  (fun _ => ()) (Format.morph_const ()) (fun j => congrArg _ (Subsingleton.elim j i))
lemma price_tiny_impl [Subsingleton I] (c:ℝ) (i:I):
  p.price (Layout.tiny P I c) a=wbIncl (p.logVal (a i))+c:=
 p.ep_price_single (Layout.tiny P I c) a i
lemma add_price_bound (x y:EReal)
  (h : ∀ (s:Set I) [Finite s] (hs:L.fmt.Rect s),
   wbIncl (p.eval (L.sub hs) (fun i => a i))+x≤y):
  p.price L a+x≤y:=by
 by_cases hx:x=⊥
 · simp [hx]
 by_cases hy:y=⊤
 · simp [hy]
 exact EReal.add_le_of_le_sub (price_le (fun _ _ hs =>
  (EReal.le_sub_iff_add_le (Or.inl hx) (Or.inr hy)).mpr (h _ hs)))
lemma price_prod_impl:
  p.price (L.prod M) (fun x => a x.1*b x.2)=p.price L a+p.price M b:=by
 apply le_antisymm
 · apply price_le
   intro s _ hs
   let hf:=Format.morph_fst.comp (Format.morph_sub hs)
   let hg:=Format.morph_snd.comp (Format.morph_sub hs)
   refine le_trans ?_ (add_le_add
    (p.ep_eval_select_price (M:=L.pull hf) _ hf (fun _ => rfl) (fun _ _ => le_rfl))
    (p.ep_eval_select_price (M:=M.pull hg) _ hg (fun _ => rfl) (fun _ _ => le_rfl)))
   rw [← wbIncl_add, ← eval_prod_impl]
   apply wbIncl.monotone
   exact p.eval_select_impl (fun i => (i,i)) (fun _ _ _ e => ⟨e,e⟩) (fun _ => rfl)
    (fun _ _ => le_rfl)
 · apply add_price_bound
   intro s _ hs
   rw [add_comm]
   apply add_price_bound
   intro t _ ht
   rw [add_comm, ← wbIncl_add, ← eval_prod_impl]
   exact p.ep_eval_select_price (fun x => (x.1,x.2)) (fun _ _ _ e => e)
    (fun _ => rfl) (fun _ _ => le_rfl)
lemma ep_price_equiv (e:I ≃ J)
  (he : ∀ x i j,L.fmt.agrees x i j ↔ M.fmt.agrees x (e i) (e j))
  (ha : ∀ i,a i=b (e i)) (hc : ∀ i,L.score i=M.score (e i)):
  p.price L a=p.price M b:=by
 apply le_antisymm
 · exact p.price_select_impl e (fun _ _ _ => (he ..).mp) ha (fun _ _ => (hc _).le)
 · refine p.price_select_impl e.symm ?_ (by simp [ha]) (by simp [hc])
   intro _ _ _ h
   rw [he]; simpa
lemma ep_price_scalar (x:K) (c:ℝ):
  p.price (L.shift c) (x•a)=wbIncl (p.logVal x)+c+p.price L a:=by
 rw [← p.price_tiny_impl (fun _ => x) c (), ← p.price_prod_impl]
 exact p.ep_price_equiv _ _ _ _ (Equiv.punitProd I).symm (by simp)
  (fun _ => rfl) (fun _ => add_comm ..)
lemma price_shift_impl (c:ℝ):
  p.price (L.shift c) a=p.price L a+c:=by
 rw [add_comm]
 simpa using p.ep_price_scalar L a 1 c
lemma price_pi_impl {T:Type} [inst:Fintype T] {ι:T → Type}
  (L : ∀ t,Layout P (ι t)) (a : ∀ t,ι t → K):
  p.price (Layout.pi L) (fun x => ∏ t,a t (x t)) = ∑ t,p.price (L t) (a t):=by
 revert T
 apply Fintype.induction_empty_option
 case h_empty =>
  intro ι L a
  rw [ep_price_single _ _ _ (fun t => t.elim)]
  simp
 case h_option =>
  intro T _ ih ι L a
  rw [Fintype.sum_option, ← ih (fun t => L (some t)) (fun t => a (some t)),
   ← price_prod_impl]
  refine p.ep_price_equiv _ _ _ _ Equiv.piOptionEquivProd ?_ ?_ ?_ <;>
   simp [Option.forall,Fintype.prod_option,Fintype.sum_option]
 case of_equiv =>
  intro T U _ e ih ι L a
  let:=Fintype.ofEquiv U e.symm
  rw [← e.sum_comp (fun t => p.price (L t) (a t)),
   ← ih (fun t => L (e t)) (fun t => a (e t))]
  refine p.ep_price_equiv _ _ _ _ (Equiv.piCongrLeft' ι e.symm) ?_
   (fun x => (e.prod_comp (fun t => a t (x t))).symm)
   (fun x => (e.sum_comp (fun t => (L t).score (x t))).symm)
  intro _ _ _
  exact e.surjective.forall
lemma ep_wbIncl_sum {T:Type} (s:Finset T) (f:T → WithBot ℝ):
  wbIncl (∑ t∈s,f t) = ∑ t∈s,wbIncl (f t):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s h ih => simp [h,ih]
lemma eval_pi_impl {T:Type} [Fintype T] {ι:T → Type} [∀ t,Finite (ι t)]
  (L : ∀ t,Layout P (ι t)) (a : ∀ t,ι t → K):
  p.eval (Layout.pi L) (fun x => ∏ t,a t (x t)) = ∑ t,p.eval (L t) (a t):=by
 apply wbIncl.injective
 simp only [ep_wbIncl_sum, ← price_eq_eval_impl,price_pi_impl]
lemma price_pull_impl (g:Q → P) (L:Layout Q I):
  (p.pull g).price L a=p.price (L.map g) a:=by
 apply le_antisymm
 · apply price_le
   intro s _ hs
   rw [ep_eval_pull]
   exact p.ep_eval_select_price _ ((Format.morph_sub hs).map g)
    (fun _ => rfl) (fun _ _ => le_rfl)
 · apply price_le
   intro s _ hs
   have:Finite (L.fmt.hull s):=(L.fmt.finite_hull (Set.toFinite s)).to_subtype
   refine le_trans ?_ ((p.pull g).eval_sub_le_price L a (L.fmt.rect_hull s))
   rw [ep_eval_pull]
   apply wbIncl.monotone
   exact p.eval_select_impl (fun i => ⟨_,L.fmt.subset_hull _ i.2⟩)
    (fun _ _ _ e => e) (fun _ => rfl) (fun _ _ => le_rfl)
lemma price_pullCoeff_impl {k:Type} [Field k] (f:k →+* K) (a:I → k):
  (p.pullCoeff f).price L a=p.price L (fun i => f (a i)):=by
 simp_rw [price,ep_eval_pullCoeff]
lemma ep_wbIncl_scale_le {u:ℝ} (x:WithBot ℝ):
  wbIncl (wbScale u x)≤(u:EReal)*wbIncl x:=by
 induction x <;> simp [-WithBot.coe_mul]
lemma ep_price_scale_le (u:ℝ) (hu:0<u):
  (p.scale u hu).price (L.scale u) a≤u*p.price L a:=by
 apply price_le
 intro s _ hs
 change wbIncl ((p.scale u hu).eval ((L.sub hs).scale u) _)≤_
 rw [ep_eval_scale]
 exact (ep_wbIncl_scale_le _).trans
  (mul_le_mul_of_nonneg_left (p.eval_sub_le_price L a hs) (by exact_mod_cast hu.le))
lemma price_scale_impl (u:ℝ) (hu:0<u):
  (p.scale u hu).price (L.scale u) a=u*p.price L a:=by
 refine le_antisymm (ep_price_scale_le ..) ?_
 have h:=(p.scale u hu).ep_price_scale_le (L.scale u) a u⁻¹ (inv_pos.mpr hu)
 simp [scale_scale,hu.ne',
  show (L.scale u).scale u⁻¹=L from Layout.ext rfl (by ext; simp [hu.ne'])] at h
 refine (mul_le_mul_of_nonneg_left h (show 0≤(u:EReal) by exact_mod_cast hu.le)).trans ?_
 rw [← mul_assoc, ← EReal.coe_mul,mul_inv_cancel₀ hu.ne',EReal.coe_one,one_mul]
lemma sector_le_impl {N:Type} [Fintype N]
  {s:Set (N → I)} [Finite s] (hs:(Format.pi fun _ => L.fmt).Rect s)
  {c:ℝ} (hc : ∀ j∈s,c ≤ ∑ n,L.score (j n)):
  wbIncl (p.on ((Format.pi fun _ => L.fmt).sub hs)
   (fun j => ∏ n,a (j.val n)))+c ≤
   Fintype.card N•p.price L a:=by
 rw [← wbIncl_coe, ← wbIncl_add, ← eval_const_impl]
 have:=p.price_pi_impl (fun _:N => L) (fun _ => a)
 rw [Finset.sum_const,Finset.card_univ] at this
 rw [← this]
 exact p.ep_eval_select_price _ (Format.morph_sub hs)
  (fun _ => rfl) (fun i _ => hc _ i.2)
lemma exists_sector_impl {z:ℝ} (hz:(z:EReal)<p.price L a):
  ∃ (N:Type) (_:Fintype N) (_:Nonempty N)
   (s:Set (N → I)) (_:Finite s)
   (hs:(Format.pi fun _ => L.fmt).Rect s) (i:s),
  (∀ v:I → ℝ,L.fmt.ASep v → ∀ j∈s, ∑ n,v (j n) = ∑ n,v (i.val n)) ∧
  (∏ n,a (i.val n))≠0 ∧
  (↑(Fintype.card N*z:ℝ):WithBot ℝ) <
   p.on ((Format.pi fun _ => L.fmt).sub hs) (fun j => ∏ n,a (j.val n)) +
   ↑(∑ n,L.score (i.val n)):=by
 by_contra hbad
 apply hz.not_ge
 apply price_le
 intro t _ ht
 apply wbIncl_le_coe.mpr
 apply eval_homog
 intro n _ J _ G f i hf h hi
 by_contra! hlo
 let g (j:J) (k):I:=(f j k).val
 let s:=g '' Set.univ
 have hg:G.Morph (Format.pi fun _ => L.fmt) g:=fun _ _ _ e => hf e
 have hs:(Format.pi fun _ => L.fmt).Rect s:=G.rect_univ.image hg
 refine hbad ⟨Fin n,inferInstance,inferInstance,s,
  (Set.finite_univ.image g).to_subtype,hs,⟨g i,i,True.intro,rfl⟩,?_,?_,?_⟩
 · rintro v hv _ ⟨j,_,rfl⟩
   exact h j (hv.comp _ (Format.morph_sub ht))
 · exact Finset.prod_ne_zero_iff.mpr fun k _ => hi k
 · rw [Fintype.card_fin, ← nsmul_eq_mul,WithBot.coe_nsmul]
   refine hlo.trans_le (add_le_add_left ?_ _)
   exact p.ep_on_read _ _ _ _ (fun j => ⟨g j,j,True.intro,rfl⟩)
    (fun _ _ _ e => hg e) (fun _ => rfl)
end
end CurveBSD.BSD.Flat.TF
section
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
open Filter Topology
variable [Field K]
namespace TF
section
variable {α:Type*} {l:Filter α} [l.NeBot]
private def valLimit (f:α → LogVal K) (v:K → WithBot ℝ)
  (h : ∀ x,Tendsto (fun i => f i x) l (𝓝 (v x))):LogVal K where
 toFun:=v
 map_zero:=tendsto_nhds_unique (h 0) (by simp)
 map_one:=tendsto_nhds_unique (h 1) (by simp)
 map_mul x y:=tendsto_nhds_unique (h (x*y)) (by simpa using (h x).add (h y))
 map_add_le_max x y:=le_of_tendsto_of_tendsto' (h (x+y)) ((h x).max (h y))
  (fun i => (f i).map_add_le_max ..)
lemma exists_of_tendsto (f:α → TF P K) (r:Ten P K → WithBot ℝ)
  (h : ∀ t,Tendsto (fun i => f i t) l (𝓝 (r t))):
  ∃ F:TF P K,F.toFun=r:=by
 have vh (x):Tendsto (fun i => (f i).logVal x) l (𝓝 (r (Ten.scalar x))):=by
  simpa using h (Ten.scalar x)
 let v:=valLimit (fun i => (f i).logVal) _ vh
 have hn (t:Ten P K) (ht:t.NZ):r t≠⊥:=by
  obtain ⟨j,hj⟩:=t.nz_iff.mp ht
  exact ne_bot_of_le_ne_bot (mt (v.eq_bot_iff _).mp hj)
   (le_of_tendsto_of_tendsto' (vh _) (h t) (fun i => (f i).entry_le t j))
 refine ⟨⟨r,v,?_,fun _ => rfl,?_,?_,?_⟩,rfl⟩
 · intro t
   refine ⟨fun he => by_contra fun ht => he (tendsto_nhds_unique (h t) ?_),hn t⟩
   simp_rw [fun F => (eq_bot_iff F t).mpr ht]
   exact tendsto_const_nhds
 · intro t u
   exact tendsto_nhds_unique (h (t*u)) (by simpa using (h t).add (h u))
 · intro b c k hk u
   let a:=full (b.I×c.I)
   let w (v:LogVal K):=a.sup (fun z => v (k.val z.1 z.2))
   have hw:Tendsto (fun i => w (f i).logVal) l (𝓝 (w v)):=
    Tendsto.finset_sup_nhds_apply (fun z _ => vh (k.val z.1 z.2))
   have h0:w v≤0:=Finset.sup_le (fun z _ => hk z.1 z.2)
   refine (le_of_tendsto_of_tendsto' (h _) ((h _).add hw) ?_).trans (add_le_of_nonpos_right h0)
   intro i
   exact (f i).act_bound _ _ (fun j m => Finset.le_sup
    (f:=fun z => (f i).logVal (k.val z.1 z.2)) (mem_full (j,m)))
 · intro s
   obtain ⟨c,hc⟩:=WithBot.ne_bot_iff_exists.mp (hn _ (Ten.diag_nz s Bool))
   refine ⟨c,fun b hb x y => ?_⟩
   rw [hc]
   refine le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _)) (fun i => ?_)
   rw [diag]
   simpa [Nat.card_eq_fintype_card] using (f i).add_le hb x y
end
section
variable {α:Type*} (u:Ultrafilter α) (f:α → TF P K)
lemma ultralimit_of_bdd
  (hb : ∀ t, ∃ x, ∀ᶠ i in (u:Filter α),f i t≤x):
  ∃ F,Tendsto f ↑u (𝓝 F):=by
 have each (t) : ∃ x,Tendsto (fun i => f i t) ↑u (𝓝 x):=by
  obtain ⟨b,hb⟩:=hb t
  obtain ⟨x,_,hx⟩:=isCompact_iff_ultrafilter_le_nhds.mp
   (isCompact_Icc (a:=⊥) (b:=b)) (u.map fun i => f i t)
   (le_principal_iff.mpr (hb.mono (fun _ hi => ⟨bot_le,hi⟩)))
  exact ⟨x,hx⟩
 choose r hr using each
 obtain ⟨F,rfl⟩:=exists_of_tendsto f r hr
 exact ⟨F,tendsto_iff.mpr hr⟩
lemma ultralimit
  (hv : ∀ x, ∃ y, ∀ᶠ i in (u:Filter α),(f i).logVal x≤y)
  (hd : ∀ p q, ∃ y, ∀ᶠ i in (u:Filter α),(f i).dist p q≤y):
  ∃ F,Tendsto f ↑u (𝓝 F):=by
 have hw (s:Finset P) : ∃ y, ∀ᶠ i in (u:Filter α),(f i).width s≤y:=by
  rcases s.eq_empty_or_nonempty with rfl|⟨p,_⟩
  · exact ⟨0,by simp⟩
  choose b hb using hd p
  refine ⟨∑ q∈s,b q, ?_⟩
  filter_upwards [eventually_all.mpr (fun q:s => hb q)] with i hi
  exact ((f i).width_le_sum s p).trans (Finset.sum_le_sum (fun q hq => hi ⟨q,hq⟩))
 apply ultralimit_of_bdd
 intro t
 obtain ⟨w,hw⟩:=hw t.support
 choose b hb using fun j => hv (t.val j)
 refine ⟨(full t.I).sup b + ↑(w*Real.log (Nat.card t.I)), ?_⟩
 filter_upwards [hw,eventually_all.mpr hb] with i hi hi'
 exact ((f i).entry_bound t t.on_support (fun j => (hi' j).trans (Finset.le_sup (mem_full _)))).trans <| add_le_add le_rfl (WithBot.coe_le_coe.mpr

   (mul_le_mul_of_nonneg_right hi (log_card_nonneg _)))
end
lemma isCompact_of_bdd {s:Set (TF P K)} (hs:IsClosed s)
  (hv : ∀ x, ∃ y, ∀ F∈s,logVal F x≤y)
  (hd : ∀ p q, ∃ y, ∀ F∈s,dist F p q≤y):
  IsCompact s:=by
 rw [isCompact_iff_ultrafilter_le_nhds]
 intro u hu
 have he:=eventually_mem_set.mpr (le_principal_iff.mp hu)
 obtain ⟨F,hF⟩:=ultralimit u id
  (fun x => (hv x).imp (fun _ => he.mono))
  (fun p q => (hd p q).imp (fun _ => he.mono))
 exact ⟨F,hs.mem_of_tendsto hF he,tendsto_id'.mp hF⟩
lemma isClosed_triv:IsClosed {F:TF P K | F.Triv}:=
 isClosed_eq continuous_logVal continuous_const
lemma isCompact_fiber (v:LogVal K) (d:P → P → ℝ):
  IsCompact {F:TF P K | F.logVal=v∧F.dist=d}:=
 isCompact_of_bdd
  ((isClosed_eq continuous_logVal continuous_const).inter
   (isClosed_eq (continuous_pi (fun p => continuous_pi (continuous_dist p))) continuous_const))
  (fun x => ⟨v x,fun _ h => by rw [h.1]⟩)
  (fun p q => ⟨d p q,fun _ h => by rw [h.2]⟩)
lemma isCompact_normalized [Finite P]:IsCompact {F:TF P K | F.Normalized}:=
 isCompact_of_bdd
  (isClosed_triv.inter (isClosed_eq (continuous_width _) continuous_const))
  (fun x => ⟨LogVal.trivial K x,fun _ h => by rw [h.1]⟩)
  (fun p q => ⟨1,fun F h => (F.dist_le_full p q).trans_eq h.2⟩)
instance [Finite P]:CompactSpace {F:TF P K // F.Normalized}:=
 isCompact_iff_compactSpace.mp isCompact_normalized
section
variable [Finite P] (F:TF P K)
def normalize (h:0<F.width (full P)):TF P K:=
 F.scale _ (inv_pos.mpr h)
@[simp] theorem normalize_apply (h) (t):
  F.normalize h t=wbScale (F.width (full P))⁻¹ (F t):=rfl
@[simp] theorem normalize_real (h) (t):
  (F.normalize h).real t=(F.width (full P))⁻¹*F.real t:=scale_real ..
@[simp] theorem normalize_width (h):
  (F.normalize h).width (full P)=1:=by simp [normalize,h.ne']
lemma normalized_normalize (hF:F.Triv) (h):(F.normalize h).Normalized:=
 ⟨hF.scale _ _,normalize_width ..⟩
lemma scale_normalize (h):
  (F.normalize h).scale _ h=F:=by
 apply TF.ext; intro t; simp [← wbScale_mul,h.ne']
end
lemma pull_scale (F:TF P K) (f:Q → P) (r) (hr:0<r):
  (F.scale r hr).pull f=(F.pull f).scale r hr:=by apply TF.ext; intro t; rfl
end TF
end CurveBSD.BSD.Flat
end
section
open Filter
namespace CurveBSD.BSD.Flat.Capacity
open BSD.H
variable {P Q K L M:Type}
open Set Filter Topology
open scoped Classical
variable {n:ℕ}
variable [Field K] {U C J:Type} [Fintype U] [Finite C] [Finite J]
section resource
variable (o:Q) (u:U → Q)
abbrev oldBox (C J:Type) [Finite C] [Finite J]:Box Q:=
 (Box.leg o C).prod (Box.legs u fun _ => J)
def emit (x:C×(U → J)):U → C×J:=fun i => (x.1,x.2 i)
variable (K) in
abbrev resource (C J:Type) [Finite C] [Finite J]:
  Ten (Q⊕U) K:=
 (((oldBox o u C J).push Sum.inl).prod (Box.legs Sum.inr (fun _ => C×J))).tensor
  (fun z => if z.2=emit z.1 then 1 else 0)
variable (K U) in
abbrev share (C:Type) [Finite C]:Ten (Q⊕U) K:=
 ((Box.leg (.inl o) C).prod (Box.legs Sum.inr (fun _ => C))).tensor
  (fun z => if z.2=(fun _ => z.1) then 1 else 0)
variable (U) in
def hubSet:Finset (Q⊕U):=insert (.inl o) (Finset.univ.image Sum.inr)
lemma share_stack:
  Ten.IsStack (hubSet U o) (fun _:C => 1) (share K U o C):=by
 let B:Box.Blocks (hubSet U o) (fun _:C => Box.unit _) (share K U o C).toBox:={
  ne:=by simp [hubSet]
  on:=Format.On.prod (Format.leg_on (by simp [hubSet]) _)
   (Format.legs_on (fun i => by simp [hubSet]))
  emb c:=Box.Emb.point (c,fun _ => c)
  disjoint:=by
   intro _ _ _ _ x hx h
   simp only [hubSet,Finset.mem_insert,Finset.mem_image] at hx
   rcases hx with rfl | ⟨i, -, rfl⟩
   · exact h.1 rfl
   · exact h.2 i rfl
 }
 refine Ten.IsStack.mk B (fun i _ => ite_eq_left rfl) ?_
 rintro ⟨i,j⟩ h
 by_cases e:j=fun _ => i
 · subst j; exact ⟨i,(),rfl⟩
 · exact (h (ite_eq_right e)).elim
lemma agrees_l (q:Q) (x y):
  (resource K o u C J).fmt.agrees (.inl q) x y ↔
  (o=q → x.1.1=y.1.1) ∧ ∀ i,u i=q → x.1.2 i=y.1.2 i:=by
 simp [resource,oldBox,Box.tensor,Box.prod,Box.leg,Box.legs,Box.push,Box.of]
lemma agrees_r (i:U) (x y):
  (resource K o u C J).fmt.agrees (.inr i) x y ↔ x.2 i=y.2 i:=by
 simp [resource,oldBox,Box.tensor,Box.prod,Box.leg,Box.legs,Box.push,Box.of]
def resourceIso:
  (resource K o u C J).Iso (share K U o C *
   Ten.pi (fun i => Ten.wire K (.inl (u i)) (.inr i) J)) where
 toFun z:=((z.1.1,fun i => (z.2 i).1),fun i => (z.1.2 i,(z.2 i).2))
 invFun z:=((z.1.1,fun i => (z.2 i).1),fun i => (z.1.2 i,(z.2 i).2))
 left_inv _:=rfl
 right_inv _:=rfl
 agrees_iff:=by
  intro p x y
  change (((.inl o=p → x.1.1=y.1.1) ∧
   (∀ i, .inr i=p → (x.2 i).1=(y.2 i).1)) ∧
   (∀ i,(.inl (u i)=p → x.1.2 i=y.1.2 i) ∧
      (.inr i=p → (x.2 i).2=(y.2 i).2))) ↔ _
  cases p
  · simp [agrees_l]
  · rw [agrees_r,Prod.ext_iff]
    simp
 val_eq:=by
  rintro ⟨⟨c,x⟩,y⟩
  rw [Ten.mul_val,Ten.pi_val,finprod_eq_prod_of_fintype]
  simp [share,resource,Box.tensor,Finset.prod_boole]
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h,h'⟩
    funext i; exact Prod.ext (congrFun h' i) (h i).symm
  · rintro rfl
    exact ⟨fun _ => rfl,rfl⟩
lemma resource_price [Nonempty C] [Nonempty J] (G:TF (Q⊕U) K):
  G (resource K o u C J) = ↑(G.width (hubSet U o)*Real.log (Nat.card C) +
   (∑ i,G.dist (.inl (u i)) (.inr i))*Real.log (Nat.card J)):=by
 rw [G.iso (resourceIso ..),G.mul,
  G.stack_eq (share_stack ..) (Ten.isStack_diag K (by simp [hubSet]) C),G.diag,
  G.pi,finsum_eq_sum_of_fintype,WithBot.coe_add,Finset.sum_mul,WithBot.coe_sum]
 simp_rw [G.wire]
def powerIso (k:ℕ):
  (resource K o u (Fin k → C) (Fin k → J)).Iso ((resource K o u C J)^k) where
 toFun z t:=((z.1.1 t,fun i => z.1.2 i t),fun i => ((z.2 i).1 t,(z.2 i).2 t))
 invFun z:=(((fun t => (z t).1.1),fun i t => (z t).1.2 i),
  fun i => ((fun t => ((z t).2 i).1),fun t => ((z t).2 i).2))
 left_inv _:=rfl
 right_inv _:=rfl
 agrees_iff:=by
  intro p x y
  rw [show ((resource K o u C J)^k).fmt=Format.pi (fun _:Fin k =>
   (resource K o u C J).fmt) by rfl,Format.pi_agrees]
  cases p with
  | inl q =>
    simp [resource,oldBox,Box.tensor,Box.prod,Box.leg,Box.legs,Box.push,Box.of,Prod.ext_iff]
    exact ⟨fun h => ⟨fun e => funext fun t => (h t).1 e,
     fun i e => funext fun t => (h t).2 i e⟩,
     fun h t => ⟨fun e => congrFun (h.1 e) _,fun i e => congrFun (h.2 i e) _⟩⟩
  | inr i =>
    simp [resource,oldBox,Box.tensor,Box.prod,Box.leg,Box.legs,Box.push,Box.of,Prod.ext_iff]
    exact ⟨fun h => ⟨funext fun t => (h t).1,funext fun t => (h t).2⟩,
     fun h t => ⟨congrFun h.1 _,congrFun h.2 _⟩⟩
 val_eq:=by
  rintro ⟨x,y⟩
  rw [Ten.pow_val]
  simp [resource,Box.tensor,Finset.prod_boole]
  have congrIte {p q:Prop} {da:Decidable p} {db:Decidable q} (h:p ↔ q):
    @ite K p da 1 0 = @ite K q db 1 0:=by
   by_cases hp:p
   · simp only [hp,h.mp hp,ite_true]
   · simp only [hp,mt h.mpr hp,ite_false]
  apply congrIte
  constructor
  · intro h
    funext i
    exact Prod.ext (funext fun t => congrArg Prod.fst (congrFun (h t) i))
     (funext fun t => congrArg Prod.snd (congrFun (h t) i))
  · rintro rfl; exact fun _ => rfl
end resource
lemma split_sep (o:Q) {I:Type} (F:Format Q I) (a:I×(U → L) → K)
  (ha:((F.map Sum.inl).prod (Format.legs Sum.inr)).Sep a):
  ∃ b:I → K, ∃ v:U → L → K,F.Sep b ∧ ∀ x y,
   a (x,y)=b x * ∏ i,v i (y i):=by
 by_cases h : ∀ z,a z=0
 · exact ⟨fun _ => 0,fun _ _ => 1,Format.Sep.const _,by simp [h]⟩
 push Not at h
 obtain ⟨⟨x₀,y₀⟩,h₀⟩:=h
 let φ:Q → Q⊕U:=Sum.inl
 let G:=(F.map φ).prod (Format.legs (ι:=fun _ => L) Sum.inr)
 let s:Finset (Q⊕U):=Finset.univ.image Sum.inr
 have hmix (x y x' y'):G.mix s (x,y) (x',y')=(x',y):=by
  refine (G.eq_mix ?_ ?_).symm
  all_goals rintro (_|_) <;> simp [s,G,φ,F.refl]
 let shot (p) (y):=G.mix {p} (x₀,y) (x₀,y₀)
 let v (i:U) (l:L):=(a (x₀,y₀))⁻¹*a (shot (.inr i) (fun _ => l))
 refine ⟨fun x => a (x,y₀),v, ?_, ?_⟩
 · have sep:(F.map φ).Sep (fun x => a (x,y₀)):=
    ha.comp _ fun _ _ _ h => ⟨h,fun _ _ => rfl⟩
   rw [← F.map_id]
   simpa only [Format.map_map,φ,Sum.elim_inl] using sep.map (Sum.elim id (fun _ => o))
 intro x y
 have hcross:=ha s (x,y) (x₀,y₀)
 change a (G.mix ..)*a (G.mix ..)=_ at hcross
 rw [hmix,hmix] at hcross
 have hy:a (x₀,y)=a (x₀,y₀) * ∏ i,v i (y i):=by
  rw [ha.factor _ h₀ s (x₀,y)]
  · rw [show s=Finset.univ.image Sum.inr from rfl,Finset.prod_image (by simp [Set.InjOn])]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    have ee:shot (.inr i) y=shot (.inr i) (fun _ => y i):=
     G.local_shot _ _ (by simp [G,φ])
    exact congrArg (fun z => (a (x₀,y₀))⁻¹*a z) ee
  · rintro (_|_) <;> simp [s,F.refl]
 apply mul_right_cancel₀ h₀
 rw [← hcross,hy]
 ring
lemma contract (o:Q) (u:U → Q) (X Y:Ten Q K)
  (h:Y.push Sum.inl≤X.push Sum.inl*resource K o u C J):
  ∃ v:U → C → J → K,Y≤X*tensor o u v:=by
 obtain ⟨k,hk⟩:=h
 let b:=oldBox o u C J
 let F:=(X.fmt.prod b.fmt).prod Y.fmt
 obtain ⟨a,g,ha,hg⟩:=split_sep (U:=U) (L:=C×J) o F
   (fun z => k.val (z.1.1.1,(z.1.1.2,z.2)) z.1.2)
   (k.sep.comp
    (F:=(F.map Sum.inl).prod (Format.legs (ι:=fun _:U => C×J) Sum.inr))
    (fun z => ((z.1.1.1,(z.1.1.2,z.2)),z.1.2))
    (fun _ _ _ hz => ⟨⟨fun p e => (hz.1 p e).1.1,
     fun p e => (hz.1 p e).1.2,hz.2⟩,fun p e => (hz.1 p e).2⟩))
 let v:=fun i c j => g i (c,j)
 refine ⟨v,⟨fun x y => a (x,y),ha⟩, ?_⟩
 let:=Fintype.ofFinite X.I
 let:=Fintype.ofFinite b.I
 let:=Fintype.ofFinite (U → C×J)
 funext y
 refine Eq.trans ?_ (congrFun hk y)
 change (∑ᶠ z:X.I×b.I,X.val z.1*(tensor o u v).val z.2*a (z,y)) =
  ∑ᶠ z:X.I×b.I×(U → C×J),
   X.val z.1*(resource K o u C J).val z.2*k.val z y
 simp only [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
 let y₀:U → C×J:=emit z
 rw [Finset.sum_eq_single y₀]
 · have he:k.val (x,z,y₀) y=a ((x,z),y)*(tensor o u v).val z:=by
    refine (hg ((x,z),y) _).trans ?_
    exact congrArg (_ * ·) (finprod_eq_prod_of_fintype _).symm
   rw [he,ite_eq_left rfl]
   ring
 · intro t _ ht
   rw [ite_eq_right ht]
   simp
 · simp
lemma safe {F:TF Q K} (ht:F.Triv) (o:Q) (u:U → Q) (r:ℝ)
  (bound : ∀ k:ℕ,0<k → ∀ v:U → (Fin k → C) → (Fin k → J) → K,
   F (tensor o u v) ≤ ↑((k:ℝ)*r))
  (X Y:Ten Q K) (k:ℕ)
  (h:Y.push Sum.inl≤X.push Sum.inl*(resource K o u C J)^k):
  F Y≤F X + ↑((k:ℝ)*r):=by
 rcases k.eq_zero_or_pos with rfl|hk
 · have h':=Ten.push_le ((h.trans (Ten.mul_le le_rfl (Ten.Iso.powZero _).le)).trans
    (Ten.Iso.mulOne _).le) (Sum.elim id (fun _ => o))
   rw [Ten.push_push,Ten.push_push,
    show (fun p => Sum.elim id (fun _:U => o) (.inl p))=id by rfl,
    Ten.push_id,Ten.push_id] at h'
   simpa using ht.monotone h'
 obtain ⟨v,hv⟩:=contract o u X Y
  (h.trans (Ten.mul_le le_rfl (powerIso o u k).ge))
 exact (ht.monotone hv).trans ((F.mul ..).le.trans (add_le_add le_rfl (bound k hk v)))
end CurveBSD.BSD.Flat.Capacity
end
section
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
namespace CrossingImpl
open Set Filter Topology
open scoped Classical
variable [Field K]
def side {α:Sort*} (s:Bool) (x y:α):α:=
 match s with | false => x | true => y
@[simp] theorem side_false {α:Sort*} (x y:α):side false x y=x:=rfl
@[simp] theorem side_true {α:Sort*} (x y:α):side true x y=y:=rfl
variable {I J:Type} [Finite I] [Finite J]
abbrev Plate (I J K:Type):=((I×I)×(J×J)) → K
def identity (I J K:Type) [Zero K] [One K]:Plate I J K:=
 fun ((i,i'),(j,j')) => if i=i'∧j=j' then 1 else 0
abbrev board (I J:Type) [Finite I] [Finite J]
  (x x' y y':P):Box P:=
 ((Box.leg x I).prod (Box.leg x' I)).prod ((Box.leg y J).prod (Box.leg y' J))
abbrev receipt (C:Plate I J K) (x x' y y':P):Ten P K:=
 (board I J x x' y y').tensor C
lemma receipt_identity (x x' y y':P):
  receipt (identity I J K) x x' y y'=Ten.wire K x x' I*Ten.wire K y y' J:=by
 refine congrArg (board I J x x' y y').tensor (funext fun ⟨⟨i,i'⟩,j,j'⟩ => ?_)
 by_cases h:i=i' <;> simp [identity,Ten.wire_val,h]
def logSize (A:Type) [Finite A]:=Real.log (Nat.card A)
lemma board_move (F:TF P K) (C:Plate I J K)
  (x x' y y' a b c d:P):
  F (receipt C x x' y y')≤F (receipt C a b c d) +
   ↑(logSize I*(F.dist x a+F.dist x' b)+logSize J*(F.dist y c+F.dist y' d)):=by
 let A:Bool×Bool → Type:=fun s => side s.1 I J
 let : ∀ s,Finite (A s):=by
  rintro ⟨_|_,_⟩; exact ‹Finite I›; exact ‹Finite J›
 let f (x x' y y':P) (s:Bool×Bool):=side s.1 (side s.2 x x') (side s.2 y y')
 let code (w:(I×I)×(J×J)) : ∀ s,A s
  | (false,t) => side t w.1.1 w.1.2
  | (true,t) => side t w.2.1 w.2.2
 have inj:Function.Injective code:=fun _ _ h =>
  Prod.ext (Prod.ext (congrFun h (false,false)) (congrFun h (false,true)))
   (Prod.ext (congrFun h (true,false)) (congrFun h (true,true)))
 have morph (x x' y y'):(board I J x x' y y').fmt.Morph
   (Format.legs (f x x' y y')) code:=by
  rintro _ _ _ ⟨⟨h1,h2⟩,h3,h4⟩ ⟨_|_,_|_⟩
  · exact h1
  · exact h2
  · exact h3
  · exact h4
 apply (F.teleport code inj (morph a b c d) (morph x x' y y') C).trans_eq
 refine congrArg (_ + ·) (congrArg _ ?_)
 rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
 simp only [Fintype.sum_bool,f,A,side_false,side_true,logSize]
 rw [F.dist_comm x a,F.dist_comm x' b,F.dist_comm y c,F.dist_comm y' d]
 ring
private lemma integral (v:LogVal K) (n:ℤ):v n≤0:=by
 have neg:v (-1)≤0:=by
  by_contra! h
  have:=lt_of_lt_of_le h (le_add_of_nonneg_right h.le)
  rw [← v.map_mul] at this
  simp at this
 induction n using Int.induction_on with
 | zero => simp
 | succ _ ih =>
   rw [Int.cast_add,Int.cast_one]
   exact (v.map_add_le_max ..).trans (max_le ih (by simp))
 | pred _ ih =>
   rw [Int.cast_sub,Int.cast_one,sub_eq_add_neg]
   exact (v.map_add_le_max ..).trans (max_le ih neg)
def half (s:Bool) {n:ℕ} (A B:I → J → Fin n → ℤ):Plate I J K:=
 fun ((i,i'),(j,j')) =>
  ∑ k,(A i (side s j j') k:K)*B i' (side s j' j) k
lemma half_wire (F:TF P K) (s:Bool) {n:ℕ} (A B:I → J → Fin n → ℤ) (a b:P):
  F (receipt (half s A B) a b (side s a b) (side s b a))≤F (Ten.wire K a b (Fin n)):=by
 apply F.gate_le
 let w:=Ten.wire K a b (Fin n)
 let r:=board I J a b (side s a b) (side s b a)
 let L (z:w.I×r.I):=(A z.2.1.1 (side s z.2.2.1 z.2.2.2) z.1.1:K)
 let R (z:w.I×r.I):=(B z.2.1.2 (side s z.2.2.2 z.2.2.1) z.1.2:K)
 have hl:(w.fmt.prod r.fmt).Local a L:=by
  intro z z' h
  dsimp only [L]
  rw [h.1.1 rfl,h.2.1.1 rfl,
   show side s z.2.2.1 z.2.2.2=side s z'.2.2.1 z'.2.2.2 by
    cases s; exact h.2.2.1 rfl; exact h.2.2.2 rfl]
 have hr:(w.fmt.prod r.fmt).Local b R:=by
  intro z z' h
  dsimp only [R]
  rw [h.1.2 rfl,h.2.1.2 rfl,
   show side s z.2.2.2 z.2.2.1=side s z'.2.2.2 z'.2.2.1 by
    cases s; exact h.2.2.2 rfl; exact h.2.2.1 rfl]
 refine ⟨⟨fun i j => L (i,j)*R (i,j),hl.sep.mul hr.sep⟩,
  fun _ _ => F.logVal.gate.mul (integral ..) (integral ..), ?_⟩
 funext z
 change ∑ᶠ i:Fin n×Fin n,w.val i*(L (i,z)*R (i,z))=half s A B z
 simp [w,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Ten.wire_val,L,R,half]
def Routed (F:TF P K) (s:Bool) (p:ℝ) (C:Plate I J K):Prop:=
 ∀ x x' y y' a b:P,F (receipt C x x' y y') ≤
  ↑(logSize I*(F.dist x a+F.dist x' b) +
   logSize J*(F.dist (side s y y') a+F.dist (side s y' y) b) +
   p*F.dist a b)
private lemma route_half (F:TF P K) (s:Bool) (p:ℝ)
  (A B:I → J → Fin ⌊Real.exp p⌋₊ → ℤ):
  Routed F s p (half s A B):=by
 intro x x' y y' a b
 have hw:F (Ten.wire K a b (Fin ⌊Real.exp p⌋₊)) ≤ ↑(p*F.dist a b):=by
  cases isEmpty_or_nonempty (Fin ⌊Real.exp p⌋₊)
  · rw [(F.eq_bot_iff _).mpr (by rw [Ten.wire_nz_iff]; exact not_nonempty_iff.mpr inferInstance)]
    exact bot_le
  · rw [F.wire,mul_comm p]
    apply WithBot.coe_le_coe.mpr
    refine mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mpr ?_)
     (F.dist_nonneg ..)
    rw [Nat.card_fin]
    exact Nat.floor_le (by positivity)
 apply (board_move F _ _ _ _ _ a b (side s a b) (side s b a)).trans
 apply (add_le_add ((half_wire F s A B a b).trans hw) le_rfl).trans_eq
 rw [← WithBot.coe_add]
 congr 1
 cases s <;> simp only [side_false,side_true] <;> ring
lemma routed (F:TF P K) {p q:ℝ}
  (h:Crosses I J ⌊Real.exp p⌋₊ ⌊Real.exp q⌋₊):
  ∃ C:Bool → Plate I J K,
   C false+C true=identity I J K ∧
   ∀ s,Routed F s (side s p q) (C s):=by
 obtain ⟨a,b,c,d,h⟩:=h
 refine ⟨fun s => side s (half false a b) (half true c d),?_,?_⟩
 · funext z
   rcases z with ⟨⟨i,i'⟩,j,j'⟩
   simpa [half,identity] using congrArg (Int.cast:ℤ → K) (h i i' j j').symm
 · rintro (_|_) <;> exact route_half _ _ _ _ _
abbrev Letters (r:ℝ):=Fin ⌈Real.exp r⌉₊
instance (r:ℝ):Nonempty (Letters r):=⟨⟨0,Nat.ceil_pos.mpr (by positivity)⟩⟩
lemma letters_lower (r:ℝ):r≤logSize (Letters r):=
 (Real.le_log_iff_exp_le (Nat.cast_pos.mpr Nat.card_pos)).mpr (by rw [Nat.card_fin]; exact Nat.le_ceil _)
lemma letters_tendsto {r:ℝ} (hr:0<r):
  Tendsto (fun n:ℕ => logSize (Letters (n*r))/n) atTop (𝓝 r):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
  tendsto_const_nhds (h:=fun n:ℕ => r+Real.log 2/n)
  (by
   simpa using (tendsto_const_nhds (x:=r)).add
    ((tendsto_const_nhds (x:=Real.log 2)).div_atTop tendsto_natCast_atTop_atTop)) ?_ ?_
 · filter_upwards [eventually_gt_atTop 0] with n hn
   rw [le_div_iff₀ (by positivity),mul_comm]
   exact letters_lower _
 · filter_upwards [eventually_gt_atTop 0] with n hn
   rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
   apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mpr
   rw [Nat.card_fin,Real.exp_add,Real.exp_log (by norm_num),mul_comm r]
   have:=Real.one_le_exp (show 0≤(n:ℝ)*r by positivity)
   linarith [Nat.ceil_lt_add_one (show 0≤Real.exp (n*r) by positivity)]
section
variable (F:TF P K) (x x' y y' a b c d:P)
private def lhs (t u:ℝ):=t*F.dist x x'+u*F.dist y y'
private def rhs (t u p q:ℝ):=
 max
  (t*(F.dist x a+F.dist x' b)+u*(F.dist y a+F.dist y' b)+p*F.dist a b)
  (t*(F.dist x c+F.dist x' d)+u*(F.dist y' c+F.dist y d)+q*F.dist c d)
private lemma estimate [Nonempty I] [Nonempty J] {p q:ℝ}
  (h:Crosses I J ⌊Real.exp p⌋₊ ⌊Real.exp q⌋₊):
  lhs F x x' y y' (logSize I) (logSize J) ≤
   rhs F x x' y y' a b c d (logSize I) (logSize J) p q +
    F.width {x,x',y,y'}*Real.log 2:=by
 obtain ⟨C,sum,cost⟩:=routed F h
 have he : ↑(lhs F x x' y y' (logSize I) (logSize J)) =
   F (receipt (C false+C true) x x' y y'):=by
  rw [sum,receipt_identity,F.mul,F.wire,F.wire]
  simp [lhs,logSize,mul_comm]
 rw [← WithBot.coe_le_coe,he,WithBot.coe_add]
 have hs:(board I J x x' y y').On {x,x',y,y'}:=
  Format.On.prod
   (.prod (Format.leg_on (by simp) _) (Format.leg_on (by simp) _))
   (.prod (Format.leg_on (by simp) _) (Format.leg_on (by simp) _))
 exact (F.add_le hs ..).trans (add_le_add
  (max_le ((cost false x x' y y' a b).trans (WithBot.coe_le_coe.mpr (le_max_left ..)))
   ((cost true x x' y y' c d).trans (WithBot.coe_le_coe.mpr (le_max_right ..)))) le_rfl)
private lemma limiting {t u p q:ℝ} (ht:0<t) (hu:0<u)
  (hp:0<p) (hq:0<q) (h:2*(t^2+u^2)<p^2+q^2):
  lhs F x x' y y' t u≤rhs F x x' y y' a b c d t u p q:=by
 let R (n:ℕ) (t:ℝ):=logSize (Letters (n*t))
 let L:=lhs F x x' y y'
 let H:=rhs F x x' y y' a b c d
 let E:=F.width {x,x',y,y'}*Real.log 2
 have hl:Tendsto (fun n:ℕ => L (R n t/n) (R n u/n)) atTop (𝓝 (L t u)):=
  ((letters_tendsto ht).mul_const _).add ((letters_tendsto hu).mul_const _)
 have hr:Tendsto (fun n:ℕ => H (R n t/n) (R n u/n) p q) atTop (𝓝 (H t u p q)):=by
  apply Tendsto.max <;>
   exact (((letters_tendsto ht).mul_const _).add ((letters_tendsto hu).mul_const _)).add
    tendsto_const_nhds
 rw [← add_zero (rhs ..)]
 refine le_of_tendsto_of_tendsto hl
  (hr.add ((tendsto_const_nhds (x:=E)).div_atTop tendsto_natCast_atTop_atTop)) ?_
 filter_upwards [eventually_crosses ht hu hp hq h,eventually_gt_atTop 0] with n cross hn
 have hn':0<(n:ℝ):=by positivity
 rw [← mul_le_mul_iff_right₀ hn',mul_add,mul_div_cancel₀ _ hn'.ne']
 have he (u v):n*L (u/n) (v/n)=L u v:=by
  simp [L,lhs,mul_add,← mul_assoc,mul_div_cancel₀ _ hn'.ne']
 have he' (u v):n*H (u/n) (v/n) p q=H u v (n*p) (n*q):=by
  unfold H rhs
  rw [mul_max_of_nonneg _ _ hn'.le]
  simp [mul_add,← mul_assoc,mul_div_cancel₀ _ hn'.ne']
 rw [he,he']
 exact estimate F x x' y y' a b c d (I:=Letters _) (J:=Letters _) cross
theorem price_crossing {t u p q : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hp : 0 < p) (hq : 0 < q) (h : 2 * (t^2 + u^2) < p^2 + q^2) :
    t * F.dist x x' + u * F.dist y y' ≤ max
      (t * (F.dist x a + F.dist x' b) + u * (F.dist y a + F.dist y' b) + p * F.dist a b)
      (t * (F.dist x c + F.dist x' d) + u * (F.dist y' c + F.dist y d) + q * F.dist c d) :=
  limiting F x x' y y' a b c d ht hu hp hq h
end
end CrossingImpl
end CurveBSD.BSD.Flat
end
section
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
namespace CrossingImpl
open Set Filter Topology
open scoped Classical
variable [Field K]
section
variable (t:Ten Q K) (q y y':Q) {J:Type} [Finite J]
def other (i j:t.I):Prop := ∀ p,p≠q → t.fmt.agrees p i j
omit [Field K] in
lemma other_coord (i j:t.I):other t q i j∧t.coord q i=t.coord q j ↔ i=j:=by
 constructor
 · rintro ⟨a,b⟩
   exact t.fmt.sep fun p => if h:p=q then h ▸ Box.coord_eq.mp b else a p h
 · rintro rfl
   exact ⟨fun _ _ => t.fmt.refl ..,rfl⟩
def contract (C:Plate (t.alphabet q) J K) (z:t.I×(J×J)):K:=
 ∑ᶠ i,if other t q i z.1 then
  t.val i*C ((t.coord q i,t.coord q z.1),z.2) else 0
def run (C:Plate (t.alphabet q) J K):Ten Q K:=
 (t*Ten.wire K y y' J).toBox.tensor (contract t q C)
omit [Finite J] in
lemma contract_add (C C':Plate (t.alphabet q) J K):
  contract t q (C+C')=contract t q C+contract t q C':=by
 let:=Fintype.ofFinite t.I
 funext z
 simp [contract,finsum_eq_sum_of_fintype,mul_add,ite_add_ite,← Finset.sum_add_distrib]
lemma contract_identity:
  contract t q (identity (t.alphabet q) J K)=(t*Ten.wire K y y' J).val:=by
 let:=Fintype.ofFinite t.I
 funext z
 rcases z with ⟨a,j,j'⟩
 simp only [contract,identity,finsum_eq_sum_of_fintype,Ten.mul_val,Ten.wire_val,mul_ite,mul_zero,
  mul_one,← ite_and, ← and_assoc,other_coord]
 simp [ite_and]
private lemma other_sep {f g:Q → P} (h : ∀ p,p≠q → f p=g p):
  ((t.push f).fmt.prod (t.push g).fmt).Sep
   (fun z => if other t q z.1 z.2 then (1:K) else 0):=by
 let B:=(t.push f).fmt.prod (t.push g).fmt
 let mix (z:t.I×t.I):=t.fmt.mix {q} z.1 z.2
 have hm:B.Morph (t.push f).fmt mix:=by
  intro a z w e p ep
  by_cases hp:p∈({q}:Set Q)
  · exact t.fmt.trans (t.fmt.mix_in hp) (t.fmt.trans (e.1 p ep)
     (t.fmt.symm (t.fmt.mix_in hp)))
  · exact t.fmt.trans (t.fmt.mix_out hp) (t.fmt.trans (e.2 p ((h p hp).symm.trans ep))
     (t.fmt.symm (t.fmt.mix_out hp)))
 have e (z):z.1=mix z ↔ other t q z.1 z.2:=by
  constructor
  · intro he p hp
    rw [he]; exact t.fmt.mix_out (s:={q}) hp
  · intro ho
    exact t.fmt.eq_mix (fun _ _ => t.fmt.refl ..) ho
 exact (Format.Sep.delta _ _ Format.morph_fst hm).congr (fun z => by simp [e])
lemma run_cost (F:TF P K) (C:Plate (t.alphabet q) J K)
  {f g:Q → P} (h : ∀ p,p≠q → f p=g p):
  F ((run t q y y' C).push g) ≤
   F (t.push f)+F (receipt C (f q) (g q) (g y) (g y')):=by
 let C₀:=receipt C (f q) (g q) (g y) (g y')
 let a:=t.push f*C₀
 let b:=(run t q y y' C).push g
 let D:=a.fmt.prod b.fmt
 let L (z:a.I×b.I):=if other t q z.1.1 z.2.1 then (1:K) else 0
 let check (z:a.I×b.I):C₀.I:=
  ((t.coord q z.1.1,t.coord q z.2.1),z.2.2)
 have hl:D.Sep L:=
  (other_sep t q h).comp (F:=D) (fun z => (z.1.1,z.2.1))
   (fun _ _ _ e => ⟨e.1.1,fun p hp => (e.2 p hp).1⟩)
 have hc:D.Morph C₀.fmt check:=by
  intro p z w e
  exact ⟨⟨fun he => Box.coord_eq.mpr (e.1.1 q he),
   fun he => Box.coord_eq.mpr (e.2 q he).1⟩,
   fun he => (e.2 y he).2.1 rfl,fun he => (e.2 y' he).2.2 rfl⟩
 rw [← F.mul]
 apply F.gate_le
 refine ⟨⟨fun i j => L (i,j)*if i.2=check (i,j) then 1 else 0,
  hl.mul (Format.Sep.delta (F:=D) (G:=C₀.fmt) (fun z => z.1.2) check (fun _ _ _ e => e.1.2) hc)⟩,?_,?_⟩
 · intro i j
   dsimp [L]; split <;> split <;> simp
 funext j
 let:=Fintype.ofFinite t.I
 let:=Fintype.ofFinite C₀.I
 change ∑ᶠ i:t.I×C₀.I,(t.val i.1*C i.2) *
  (L (i,j)*if i.2=check (i,j) then 1 else 0)=contract t q C j
 simp [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,contract,L,check]
lemma run_wins (G:TF Q K) {v} (ht:t.On v) (hy:y∈v) (hy':y'∈v)
  (C:Bool → Plate (t.alphabet q) J K)
  (hc:C false+C true=identity _ _ _):
  ∃ s,G (t*Ten.wire K y y' J)≤G (run t q y y' (C s)) + ↑(G.width v*Real.log 2):=by
 have e:contract t q (C false)+contract t q (C true)=(t*Ten.wire K y y' J).val:=by
  rw [← contract_add,hc,contract_identity]
 have hv:(t*Ten.wire K y y' J).On v:=
  Format.On.prod ht (.prod (Format.leg_on hy _) (Format.leg_on hy' _))
 have h:G (t*Ten.wire K y y' J) ≤
   max (G (run t q y y' (C false))) (G (run t q y y' (C true))) + ↑(G.width v*Real.log 2):=
  (G.apply_mk_congr e.symm).trans_le (G.add_le hv _ _)
 rcases max_choice (G (run t q y y' (C false))) (G (run t q y y' (C true))) with a|a
 · exact ⟨false,by rwa [a] at h⟩
 · exact ⟨true,by rwa [a] at h⟩
end
private lemma rates (t c ε:ℝ) (h:0<ε):
  ∃ u:ℝ,0<u∧0<u+(c+ε)∧0<u+(-c+ε) ∧
   2*(t^2+u^2)<(u+(c+ε))^2+(u+(-c+ε))^2:=by
 obtain ⟨u,hu⟩:=exists_gt (max |c| (t^2/ε))
 rw [max_lt_iff,abs_lt,div_lt_iff₀ h] at hu
 refine ⟨u, ?_, ?_, ?_, ?_⟩ <;> linarith [sq_nonneg c,sq_nonneg ε,sq_nonneg t]
variable (F:TF P K)
def Profile (w:(Q → P) → ℝ):Prop:=
 ∃ (t:Ten Q K) (r b:ℝ),0<r ∧ ∀ f,w f=r*F.real (t.push f)+b
private lemma power_alphabet (t:Ten Q K) (q:Q) (n:ℕ):
  Nonempty ((t^n).alphabet q ↪ Letters (n*(Nat.card t.I+1:ℝ))):=by
 apply embedding_of_card_le
 apply (Nat.card_le_card_of_surjective _ ((t^n).fmt.coord_surjective q)).trans
 change Nat.card (Fin n → t.I)≤Nat.card (Fin _)
 rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]
 apply Nat.cast_le (α:=ℝ) |>.mp
 apply le_trans _ (Nat.le_ceil _)
 rw [Real.exp_nat_mul,Nat.cast_pow]
 exact pow_le_pow_left₀ (by positivity)
  (by linarith [Real.add_one_le_exp (Nat.card t.I+1)]) _
lemma winner (t:Ten Q K) (ht:t.NZ) (q y y':Q) (z:Q → P)
  (c:ℝ) {ε:ℝ} (hε:0<ε):
  ∃ s:Bool, ∃ w,Profile F w∧F.real (t.push z)≤w z+ε ∧
   ∀ f g:Q → P,(∀ p,p≠q → f p=g p) →
    F.dist (side s (g y) (g y')) (f q) +
     F.dist (side s (g y') (g y)) (g q)+F.dist (f q) (g q) ≤
     F.dist (z y) (z y') →
    w g≤F.real (t.push f)+side s c (-c)*F.dist (f q) (g q)+ε:=by
 let D:=F.dist (z y) (z y')
 have hD:0≤D:=F.dist_nonneg ..
 let δ:=ε/(D+1)
 have hδ:0<δ:=by unfold δ; positivity
 obtain ⟨u,hu,h₁,h₂,h⟩:=rates (Nat.card t.I+1) c δ hδ
 let v:=insert y (insert y' t.support)
 let G:=F.pull z
 let loss:=G.width v*Real.log 2
 obtain ⟨n,cr,hn,hlarge⟩:=((eventually_crosses (by positivity) hu h₁ h₂ h).and
  ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈loss/ε⌉₊))).exists
 have hn':0<(n:ℝ):=by positivity
 have hl:loss≤n*ε:=(div_le_iff₀ hε).mp
  ((Nat.le_ceil _).trans (Nat.cast_le.mpr hlarge))
 let J:=Letters (n*u)
 obtain ⟨i⟩:=power_alphabet t q n
 obtain ⟨C,sum,route⟩:=routed F (cr.embedding i (Function.Embedding.refl J))
 have hv:(t^n).On v:=Box.On.pow
  (t.on_iff.mpr ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))) n
 obtain ⟨s,win⟩:=run_wins (t^n) q y y' G hv (by simp [v]) (by simp [v]) C sum
 let k:=run (t^n) q y y' (C s)
 let l:=logSize J
 change G ((t^n)*Ten.wire K y y' J)≤G k + ↑loss at win
 rw [G.mul,G.wire, ← G.coe_real (ht.pow n),G.real_pow, ← WithBot.coe_add] at win
 have hk:k.NZ:=by
  by_contra h0
  rw [(G.eq_bot_iff k).mpr h0,WithBot.bot_add,le_bot_iff] at win
  exact WithBot.coe_ne_bot win
 rw [← G.coe_real hk, ← WithBot.coe_add,WithBot.coe_le_coe,TF.pull_dist] at win
 refine ⟨s,fun g => (F.real (k.push g)-D*l)/n,
  ⟨k,(n:ℝ)⁻¹,-(D*l)/n,by positivity,fun _ => by ring⟩,?_,?_⟩
 · rw [← sub_le_iff_le_add,le_div_iff₀ hn']
   change n*F.real (t.push z)+D*l≤F.real (k.push z)+loss at win
   linarith only [win,hl]
 intro f g hfg hd
 let d:=F.dist (f q) (g q)
 let a:=F.dist (side s (g y) (g y')) (f q)+F.dist (side s (g y') (g y)) (g q)
 let c':=side s c (-c)
 change a+d≤D at hd
 have cost:F.real (k.push g) ≤
   n*F.real (t.push f)+(l*a+(n*(u+(c'+δ)))*d):=by
  have b:=(run_cost (t^n) q y y' F (C s) hfg).trans
   (add_le_add le_rfl (route s _ _ _ _ (f q) (g q)))
  simp only [TF.dist_self,add_zero,mul_zero,zero_add] at b
  rw [show side s (n*(u+(c+δ))) (n*(u+(-c+δ)))=n*(u+(c'+δ)) by cases s <;> rfl,
    ← TF.pull_apply, ← TF.pull_apply,
    ← (F.pull g).coe_real hk, ← (F.pull f).coe_real (ht.pow n),
    TF.real_pow, ← WithBot.coe_add,WithBot.coe_le_coe] at b
  exact b
 have ha:0≤a:=add_nonneg (F.dist_nonneg ..) (F.dist_nonneg ..)
 have de:δ*d≤ε:=calc
  _≤δ*(D+1):=mul_le_mul_of_nonneg_left (by linarith only [ha,hd]) hδ.le
  _=ε:=div_mul_cancel₀ ε (by positivity)
 have hlower:n*u≤l:=letters_lower _
 rw [div_le_iff₀ hn']
 linarith only [cost,
  mul_le_mul_of_nonneg_left hd (show 0≤l from le_trans (by positivity) hlower),
  mul_le_mul_of_nonneg_left de hn'.le,
  mul_le_mul_of_nonneg_right hlower (show 0≤d from F.dist_nonneg ..)]
end CrossingImpl
end CurveBSD.BSD.Flat
end
section
open Filter
namespace CurveBSD.BSD.H
section
variable {P Q K:Type} [CommSemiring K] {I J Λ Γ:Type}
lemma Match.matmul [Fintype Λ] {L:Layout P I} {a:Λ → I → K}
  {M:Layout P J} {b:Λ → J → K} {r} (h:Match L a M b r)
  (f:Matrix Γ Λ K):
  Match L (f*Matrix.of a) M (f*Matrix.of b) r where
 left {g i} hi:=by
  obtain ⟨l,-,hl⟩:=Finset.exists_ne_zero_of_sum_ne_zero hi
  exact h.left (right_ne_zero_of_mul hl)
 right {g i} hi:=by
  obtain ⟨l,-,hl⟩:=Finset.exists_ne_zero_of_sum_ne_zero hi
  exact h.right (right_ne_zero_of_mul hl)
 agrees:=h.agrees
 score:=h.score
 entry {i j} hr _:=Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (h.entry hr l)
namespace Factor
section
variable [Fintype Λ]
def matmul (f:Matrix Γ Λ K):Factor P K Λ → Factor P K Γ:=
 lift (fun L a => of L (f*Matrix.of a)) (fun h => of_eq.mpr ⟨_,h.matmul _⟩)
@[simp] theorem matmul_of (f:Matrix Γ Λ K) (L:Layout P I) (a:Λ → I → K):
  matmul f (of L a)=of L (f*Matrix.of a):=rfl
variable (A:Factor P K Λ)
@[simp] theorem matmul_one [DecidableEq Λ]:matmul 1 A=A:=by cases A using Factor.induction; simp; rfl
@[simp] theorem matmul_matmul [Fintype Γ] {Δ:Type} (f:Matrix Γ Λ K) (g:Matrix Δ Γ K):
  matmul g (matmul f A)=matmul (g*f) A:=by
 cases A using Factor.induction
 rename_i I L b
 exact congrArg (fun a:Matrix Δ I K => of L a) (Matrix.mul_assoc g f (Matrix.of b)).symm
lemma map_matmul (f:Matrix Γ Λ K) (g:P → Q):
  map g (matmul f A)=matmul f (map g A):=by cases A using Factor.induction; rfl
lemma scale_matmul (f:Matrix Γ Λ K) (c:ℝ):
  scale c (matmul f A)=matmul f (scale c A):=by cases A using Factor.induction; rfl
@[simp] theorem matmul_mul_cash (f:Matrix Γ Λ K) (c:ℝ):
  matmul f (A*cash c)=matmul f A*cash c:=by cases A using Factor.induction; simp [of_mul_cash]; erw [of_mul_cash]
lemma matmul_eq_pull [DecidableEq Λ] {f:Matrix Γ Λ K} (g:Γ → Λ)
  (h : ∀ n l,f n l=if g n=l then 1 else 0):
  matmul f A=pull g A:=by
 cases A using Factor.induction
 rw [matmul_of,pull_of]
 exact of_congr rfl fun n i => by simp [Matrix.mul_apply,h]
lemma On.matmul {A:Factor P K Λ} {s} (h:A.On s) (f:Matrix Γ Λ K):
  (Factor.matmul f A).On s:=by
 obtain ⟨_,_,_,h',rfl⟩:=h.exists_of
 exact .of h' _
end
lemma matmul_kron [Fintype Λ] [Fintype Γ] (A:Factor P K Λ) (B:Factor P K Γ)
  (f:Matrix I Λ K) (g:Matrix J Γ K) {fg:Matrix (I×J) (Λ×Γ) K}
  (h : ∀ i l,fg i l=f i.1 l.1*g i.2 l.2):
  matmul fg (pull Prod.fst A*pull Prod.snd B) =
   pull Prod.fst (matmul f A)*pull Prod.snd (matmul g B):=by
 cases A using Factor.induction; cases B using Factor.induction
 simp only [pull_of,of_mul,matmul_of]
 refine of_congr rfl fun i x => ?_
 simp only [Matrix.mul_apply,Matrix.of_apply,h,Fintype.sum_prod_type,
  Finset.sum_mul_sum]
 exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => mul_mul_mul_comm ..
end Factor
end
namespace Row
open Filter Topology
variable {J:Type} {A B:Shape J} {K:Type}
def Scroll (A:Shape J) (K:Type) [Zero K] := ∀ j,Factor Point K (A j)
namespace Scroll
section
variable [CommRing K]
def origin (A:Shape J):Scroll A K:=fun _ => .record 0 id
def shift (f:J → ℝ) (x:Scroll A K):Scroll A K:=fun j => x j * .cash (f j)
def act (f:Mat B A K) (x:Scroll A K):Scroll B K:=fun j => (x j).matmul (f j)
def tensor (x:Scroll A K) (y:Scroll B K):Scroll (A*B) K:=
 fun j => Factor.pull Prod.fst (x j)*Factor.pull Prod.snd (y j)
variable (x:Scroll A K)
@[simp] theorem origin_apply (j):
  (origin A:Scroll A K) j = .record 0 id:=rfl
@[simp] theorem shift_apply (f) (j):
  x.shift f j=x j * .cash (f j):=rfl
@[simp] theorem act_apply (f:Mat B A K) (j):
  x.act f j=(x j).matmul (f j):=rfl
@[simp] theorem tensor_apply (y:Scroll B K) (j):
  x.tensor y j=Factor.pull Prod.fst (x j)*Factor.pull Prod.snd (y j):=rfl
@[simp] theorem act_one:x.act 1=x:=by
 classical
 funext j
 simp
variable {C D:Shape J}
@[simp] theorem act_act (g:Mat C B K) (f:Mat B A K):
  (x.act f).act g=x.act ((BSD.H.Row.Mat.mm g f)):=by funext j; simp
@[simp] theorem shift_zero:x.shift 0=x:=by funext j; simp
@[simp] theorem shift_shift (a b):
  (x.shift a).shift b=x.shift (a+b):=by funext j; simp [Factor.cash_add,mul_assoc]
lemma act_tr_graph_apply (f : ∀ j,B j → A j) (j):
  x.act (Mat.graph K f).tr j=Factor.pull (f j) (x j):=by
 classical
 exact Factor.matmul_eq_pull _ _ (fun _ _ => rfl)
lemma act_reindex_apply (e:Reindex A B) (j):
  x.act (e.mat K) j=Factor.pull (e j).symm (x j):=by
 rw [← Mat.tr_tr (e.mat K),e.tr_mat]
 exact act_tr_graph_apply ..
end
end Scroll
structure Setup (J K:Type) [NormedField K] where
 u:Ultrafilter J
 e:Axis
 L:J → ℝ
 t:J → ℝ
 p:J → Flat.TF Point K
 L_pos (j):0<L j
 t_pos (j):0<t j
 scale:Tendsto (fun j => L j*t j) u atTop
 realizes (j):(p j).Realizes
 large (j):(p j).Large
 temp (j):(p j).AtTemp (t j)
 invariant (j) (f:Base → Base) (hf:Isometry f):(p j).Invariant (Space.map f)
 norm_surj {r:ℝ}:0≤r → ∃ x:K, ‖x‖ = r
namespace Setup
variable [NormedField K] (s:Setup J K)
def offset (d:ℝ) (j:J):Point → Point:=
 Space.map (· + (-(s.L j*d)•(s.e:Base)))
def test (y x:Scroll A K) (d:ℝ) (j:J):Factor Point K (A j):=
 Factor.map (s.offset d j) (y j)*x j
def bill (y x:Scroll A K) (d:ℝ) (j:J):EReal:=
 (s.test y x d j).price (s.p j)/(s.L j:EReal) -
  ((d*Real.log (A.card j):ℝ):EReal)
def quote (y x:Scroll A K) (d:ℝ):EReal:=
 limUnder s.u (s.bill y x d)
lemma tendsto_quote (y x:Scroll A K) (d):
  Tendsto (s.bill y x d) s.u (𝓝 (s.quote y x d)):=
 (s.u.map _).le_nhds_lim
def Near (x:Scroll A K):Prop:=
 ∀ ε>(0:ℝ), ∀ᶠ j in s.u,
  (x j).On {p | p∈Set.range Base.place∧dist p 0≤ε*s.L j}
structure Pair (y x:Scroll A K):Prop where
 near_left:s.Near y
 near_right:s.Near x
 paired (d:ℝ) (hd:0<d):s.quote y x d=0
 left (d:ℝ) (hd:0<d):s.quote y (.origin A) d≠⊤
 right (d:ℝ) (hd:0<d):s.quote (.origin A) x d≠⊤
def Aligned (x:Scroll A K):Prop := ∃ y,s.Pair y x
variable {s} {x x' y y':Scroll A K}
lemma Pair.aligned (h:s.Pair y x):s.Aligned x:=⟨_,h⟩
lemma Near.act (h:s.Near x) (f:Mat B A K):s.Near (x.act f):=
 fun ε hε => (h ε hε).mono fun _ hj => hj.matmul _
lemma Near.shift (h:s.Near x) (f):s.Near (x.shift f):=
 fun ε hε => (h ε hε).mono fun _ hj => hj.mul (Factor.on_cash _)
lemma Near.tensor (h:s.Near x) {z:Scroll B K} (g:s.Near z):
  s.Near (x.tensor z):=
 fun ε hε => ((h ε hε).and (g ε hε)).mono fun _ hj =>
  (hj.1.pull _).mul (hj.2.pull _)
lemma Near.congr (h:s.Near x) (e : ∀ᶠ j in s.u,x j=x' j):
  s.Near x':=fun ε hε => by
 filter_upwards [h ε hε,e] with j hj ej
 rwa [← ej]
lemma quote_congr (f : ∀ᶠ j in s.u,y j=y' j) (e : ∀ᶠ j in s.u,x j=x' j) (d):
  s.quote y x d=s.quote y' x' d:=by
 refine tendsto_nhds_unique ((s.tendsto_quote y x d).congr' ?_) (s.tendsto_quote y' x' d)
 filter_upwards [f,e] with j fj ej
 simp only [bill,test,fj,ej]
lemma Pair.congr (h:s.Pair y x)
  (f : ∀ᶠ j in s.u,y j=y' j) (e : ∀ᶠ j in s.u,x j=x' j):
  s.Pair y' x' where
 near_left:=h.near_left.congr f
 near_right:=h.near_right.congr e
 paired d hd:=(quote_congr f e _).symm.trans (h.paired d hd)
 left d hd:=(quote_congr f (.of_forall fun _ => rfl) _).symm.trans_ne (h.left d hd)
 right d hd:=(quote_congr (.of_forall fun _ => rfl) e _).symm.trans_ne (h.right d hd)
lemma quote_eq_coe_iff (d z:ℝ):
  s.quote y x d=z ↔
   (∀ᶠ j in s.u,(s.test y x d j).Bdd (s.p j)) ∧
   Tendsto (fun j => (s.test y x d j).cost (s.p j)/s.L j-d*Real.log (A.card j))
    s.u (𝓝 z):=by
 rw [← EReal.tendsto_coe]
 have f (j) (h:(s.test y x d j).Bdd (s.p j)):
   s.bill y x d j =
   (((s.test y x d j).cost (s.p j)/s.L j-d*Real.log (A.card j):ℝ):EReal):=by
  rw [bill,h.price_eq,EReal.coe_sub,EReal.coe_div]
 constructor
 · intro h
   have q:=s.tendsto_quote y x d
   rw [h] at q
   have hb : ∀ᶠ j in s.u,(s.test y x d j).Bdd (s.p j):=by
    filter_upwards [q.eventually (Ioo_mem_nhds (EReal.bot_lt_coe z) (EReal.coe_lt_top z))] with j hj
    constructor
    · intro e
      exact hj.1.ne' (by
       rw [bill,e,div_eq_mul_inv,← EReal.coe_inv,
        EReal.bot_mul_coe_of_pos (inv_pos.mpr (s.L_pos _)),EReal.bot_sub])
    · intro e
      exact hj.2.ne (by
       rw [bill,e,div_eq_mul_inv,← EReal.coe_inv,
        EReal.top_mul_coe_of_pos (inv_pos.mpr (s.L_pos _)),EReal.top_sub_coe])
   exact ⟨hb,q.congr' (hb.mono f)⟩
 · rintro ⟨hb,h⟩
   exact tendsto_nhds_unique ((s.tendsto_quote ..).congr' (hb.mono f)) h
end Setup
end Row
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Flat Filter MeasureTheory
open scoped RealInnerProductSpace
structure Clause (E:Type) where
 head:Pair E
 tail:List (Pair E)
lemma Clause.ext {E:Type} {a₁ a₂:Clause E}
  (h1:a₁.head=a₂.head) (h2:a₁.tail=a₂.tail):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Clause.mk.injEq]
 exact ⟨h1,h2⟩
structure Mask (E I:Type) where
 test:Clause E
 row:I → Clause E
lemma Mask.ext {E I:Type} {a₁ a₂:Mask E I}
  (h1:a₁.test=a₂.test) (h2:a₁.row=a₂.row):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Mask.mk.injEq]
 exact ⟨h1,h2⟩
variable {E F I K R Λ P:Type}
def Pair.Beats (b a:Pair E):Prop:=a.2<b.2∨a=b
namespace Clause
def single (a:Pair E):Clause E:=⟨a,[]⟩
@[simp] lemma single_head (a:Pair E):(single a).head=a:=rfl
@[simp] lemma single_tail (a:Pair E):(single a).tail=[]:=rfl
variable (c:Clause E)
def pairs:List (Pair E):=c.head :: c.tail
@[simp] lemma single_pairs (a:Pair E):(single a).pairs=[a]:=rfl
@[simp] lemma mem_pairs (a):a∈c.pairs ↔ a=c.head∨a∈c.tail:=List.mem_cons
open Classical in
def set:Finset (Pair E):=c.pairs.toFinset
@[simp] lemma mem_set (a):a∈c.set ↔ a∈c.pairs:=by classical simp [set]
lemma nonempty:c.set.Nonempty:=⟨c.head,by simp⟩
def Proper:Prop := ∀ a∈c.tail,c.head.Beats a
@[simp] lemma proper_single (a:Pair E):(single a).Proper:=by simp [Proper]
def map (f:Pair E → Pair F) (c:Clause E):Clause F:=
 ⟨f c.head,c.tail.map f⟩
@[simp] lemma map_head (f:Pair E → Pair F):(c.map f).head=f c.head:=rfl
@[simp] lemma map_tail (f:Pair E → Pair F):(c.map f).tail=c.tail.map f:=rfl
@[simp] lemma map_pairs (f:Pair E → Pair F):(c.map f).pairs=c.pairs.map f:=rfl
@[simp] lemma map_single (f:Pair E → Pair F) (a):map f (single a)=single (f a):=rfl
def Interp [PseudoMetricSpace E] (u:ℝ) (a b c:Clause E):Prop:=
 Pair.Interp u a.head b.head c.head∧Zip3 (Pair.Interp u) a.tail b.tail c.tail
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def profile (q:E):ℝ:=c.set.sup' c.nonempty (fun a => a.eval q)
lemma profile_le (q) (x):c.profile q≤x ↔ ∀ a∈c.pairs,a.eval q≤x:=by
 simp only [profile,Finset.sup'_le_iff,mem_set]
lemma le_profile (q) (x):x≤c.profile q ↔ ∃ a∈c.pairs,x≤a.eval q:=by
 simp only [profile,Finset.le_sup'_iff,mem_set]
lemma head_le (q):c.head.eval q≤c.profile q:=
 (le_profile ..).mpr ⟨_,by simp,le_rfl⟩
lemma exists_profile (q) : ∃ a∈c.pairs,c.profile q=a.eval q:=by
 simpa only [profile,mem_set] using Finset.exists_mem_eq_sup' c.nonempty (fun a => a.eval q)
@[simp] lemma single_profile (a:Pair E) (q):(single a).profile q=a.eval q:=by
 obtain ⟨b,h,e⟩:=(single a).exists_profile q
 simpa [show b=a by simpa using h] using e
lemma continuous_profile:Continuous c.profile:=
 Continuous.finset_sup'_apply _ (fun _ _ => Pair.continuous_eval _)
lemma Proper.profile_zero {c:Clause E} (h:c.Proper):c.profile 0=c.head.2:=by
 rw [←Pair.eval_zero]
 refine le_antisymm ((profile_le ..).mpr (fun a ha => ?_)) (c.head_le _)
 rcases (mem_pairs ..).mp ha with rfl|ha
 · exact le_rfl
 rcases h a ha with h|rfl
 · simpa using h.le
 exact le_rfl
end Clause
namespace Mask
def map (f:Pair E → Pair F) (M:Mask E I):Mask F I:=
 ⟨M.test.map f,fun i => (M.row i).map f⟩
variable (M:Mask E I)
@[simp] lemma map_test (f:Pair E → Pair F):(map f M).test=M.test.map f:=rfl
@[simp] lemma map_row (f:Pair E → Pair F) (i):(map f M).row i=(M.row i).map f:=rfl
structure Proper:Prop where
 row (i):(M.row i).Proper
 beats (i) : ∀ a∈M.test.pairs,(M.row i).head.Beats a
def Interp [PseudoMetricSpace E] (u:ℝ) (a b c:Mask E I):Prop:=
 Clause.Interp u a.test b.test c.test ∧ ∀ i,Clause.Interp u (a.row i) (b.row i) (c.row i)
def clause:Option I → Clause E
 | none => M.test
 | some i => M.row i
@[simp] lemma clause_none:M.clause none=M.test:=rfl
@[simp] lemma clause_some (i):M.clause (some i)=M.row i:=rfl
@[simp] lemma map_clause (f:Pair E → Pair F) (i):
  (map f M).clause i=(M.clause i).map f:=by cases i <;> rfl
section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
def profile (q:E):ℝ:=
 Finset.univ.inf' Finset.univ_nonempty fun i => (M.clause i).profile q
lemma le_profile (q) (x):x≤M.profile q ↔ ∀ i,x≤(M.clause i).profile q:=by
 simp only [profile,Finset.le_inf'_iff,Finset.mem_univ,true_implies]
lemma le_profile' (q) (x):
  x≤M.profile q ↔ x≤M.test.profile q ∧ ∀ i,x≤(M.row i).profile q:=by
 simp [le_profile,Option.forall]
lemma profile_le (q) (x):M.profile q≤x ↔ ∃ i,(M.clause i).profile q≤x:=by
 simp only [profile,Finset.inf'_le_iff,Finset.mem_univ,true_and]
lemma le_clause (q) (i):M.profile q≤(M.clause i).profile q:=
 (le_profile ..).mp le_rfl _
lemma le_test (q):M.profile q≤M.test.profile q:=M.le_clause q none
lemma le_row (q) (i):M.profile q≤(M.row i).profile q:=M.le_clause q (some i)
lemma continuous_profile:Continuous M.profile:=
 Continuous.finset_inf'_apply _ (fun i _ => (M.clause i).continuous_profile)
lemma Proper.profile_zero {M:Mask E I} (h:M.Proper):
  M.profile 0=M.test.profile 0:=by
 refine le_antisymm (M.le_test _) ((le_profile' ..).mpr ⟨le_rfl,fun i => ?_⟩)
 rw [(h.row i).profile_zero]
 refine (Clause.profile_le ..).mpr (fun a ha => ?_)
 rw [Pair.eval_zero]
 rcases h.beats i a ha with h|rfl
 · exact h.le
 exact le_rfl
def beta (q:E):ℝ:=
 (M.test.profile q-M.profile q) +
 ∑ i,((M.row i).profile q-(M.row i).head.eval q)
lemma continuous_beta:Continuous M.beta:=by  
 exact (M.test.continuous_profile.sub M.continuous_profile).add
  (continuous_finsetSum _ fun i _ => ((M.row i).continuous_profile.sub
   ((M.row i).head.continuous_eval)))
def base [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (t:ℝ) (M:Mask E I):ℝ:=
 ∫ q,M.beta q ∂nu t
end
section
variable [CommSemiring K] [Fintype I]
def tested (r:I → R) (z:Signal R K Λ):Signal R K Λ:=
 z + ∑ i,Signal.X (r i)
def loc (f:E → P) (i:I):Pair P:=(M.row i).head.mapX f
def taps (f:E → P) (r:I → R) (z:Signal R K Λ):Bose P R K Λ:=
 M.test.pairs.map (fun a => (tested r z,a.mapX f)) ++
 Finset.univ.toList.flatMap (fun i =>
  (M.row i).tail.map (fun a => (Signal.X (r i),a.mapX f)))
def raw (t:ℝ) (M:Mask E I) (f:E → P) (z:Λ → K):Factor P K Λ:=
 Bose.fac t (M.loc f) (M.taps f id (Signal.C z))
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
def fac (t:ℝ) (M:Mask E I) (f:E → P) (z:Λ → K):Factor P K Λ:=
 M.raw t f z*Factor.cash (-M.base t)
def shift (M:Mask E I) (d:E):Mask E I:=
 M.map (Pair.mapX (· + d))
end
inductive Avail [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Field K] (p:TF P K) (t:ℝ) (f:E → P)
  (A:Factor P K Λ) (z:Λ → K):(E → ℝ) → Prop
 | held (a:Pair E) (h:A.Holds (f a.1) z) (hz : ∀ l,p.logVal (z l) ≤ ↑(-a.2/t)):
    Avail p t f A z a.eval
 | mask {J:Type} [Fintype J] {N:Mask E J}
    (h:N.Proper) (hd:N.fac t f z∣A):
    Avail p t f A z N.profile
def tent (a b:Pair E):Mask E Unit:=⟨.single a,fun _ => .single b⟩
variable (a b:Pair E)
@[simp] lemma tent_test:(tent a b).test=Clause.single a:=rfl
@[simp] lemma tent_row (i):(tent a b).row i=Clause.single b:=rfl
@[simp] lemma map_tent (f:Pair E → Pair F):
  map f (tent a b)=tent (f a) (f b):=rfl
@[simp] lemma tent_proper:(tent a b).Proper ↔ b.Beats a:=by
 constructor
 · intro h; exact h.beats () a (by simp)
 · intro h; exact ⟨by simp,by simpa⟩
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
@[simp] lemma tent_profile (q):(tent a b).profile q=min (a.eval q) (b.eval q):=
 eq_of_forall_le_iff fun _ => by simp [le_profile']
@[simp] lemma tent_beta (q):(tent a b).beta q=(a.eval q-b.eval q)⁺ := by
 simp [beta,posPart_def]; grind
end Mask
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H.Frequency
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t:ℝ}
namespace Moments
open scoped CompactlySupported
section
variable {V:Type} [AddCommGroup V] [Module ℝ V]
lemma cone_functional (s:PointedCone ℝ (V×ℝ))
  (hs : ∀ r,(0,r)∈s → 0≤r)
  (hd : ∀ v, ∃ r,(v,r)∈s):
  ∃ f:V →ₗ[ℝ] ℝ, ∀ v r,(v,r)∈s → f v≤r:=by
 let p:=(LinearMap.snd ℝ V ℝ).toPMap ((⊥:Submodule ℝ V).prod ⊤)
 have hn : ∀ x:p.domain,x.1∈s → 0≤p x:=by
  rintro ⟨⟨v,r⟩,hv,_⟩ h
  have:v=0:=hv
  subst v
  exact hs r h
 have hp : ∀ y, ∃ x:p.domain,x.1+y∈s:=by
  rintro ⟨v,r⟩
  obtain ⟨r',hr'⟩:=hd v
  exact ⟨⟨(0,r'-r),rfl,trivial⟩,by simpa⟩
 obtain ⟨f,hf,hm⟩:=riesz_extension s p hn hp
 refine ⟨-f.comp (LinearMap.inl ..),fun v r h => ?_⟩
 change -f (v,0)≤r
 have hr:f (0,r)=r:=hf ⟨(0,r),rfl,trivial⟩
 have h':=hm _ h
 rw [show (v,r)=(v,0)+(0,r) by simp,map_add,hr] at h'
 linarith
end
def h (a:E) (b:ℝ) (x:E):=max (⟪x,a⟫-b) 0
structure Good (μ:Measure E) (P:(E → ℝ) → ℝ → Prop):Prop where
 sq:Integrable (fun x => ‖x‖^2) μ
 zero:P 0 0
 add {f g u v}:P f u → P g v → P (f+g) (u+v)
 smul {f u} (c:ℝ):P f u → P (c•f) (c*u)
 hinge (a:E) {b:ℝ}:0<b → P (h a b) (∫ x,h a b x ∂μ)
 sound {f u}:P f u → 0≤f → 0≤u
 at_zero {f u}:P f u → f 0=0
variable {μ:Measure E} {P:(E → ℝ) → ℝ → Prop} (H:Good μ P)
namespace Good
include H
section
omit [FiniteDimensional ℝ E] [BorelSpace E]
lemma neg {f u} (hf:P f u):P (-f) (-u):=by
 simpa using H.smul (-1) hf
lemma sum (s:Finset E) {b} (hb:0<b):
  P (∑ a∈s,h a b) (∑ a∈s, ∫ x,h a b x ∂μ):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using H.zero
 | insert a s ha ih =>
   rw [Finset.sum_insert ha,Finset.sum_insert ha]
   exact H.add (H.hinge _ hb) ih
omit H
variable (E) in
abbrev X:=({0}ᶜ:Set E)
include H
lemma cover (g:C_c(↥(X E),ℝ)) : ∃ f u,P f u ∧ ∀ x,g x≤f x:=by
 let S (a:E):={x:X E | g x<⟪x.1,a⟫-1}
 have hs:tsupport g ⊆ ⋃ a,S a:=by
  intro x _
  refine Set.mem_iUnion.mpr ⟨((g x+2) / ‖x.1‖^2)•x.1, ?_⟩
  have:x.1≠0:=x.2
  unfold S; rw [Set.mem_ofPred_eq,real_inner_smul_right,real_inner_self_eq_norm_sq,
   div_mul_cancel₀ _ (by positivity)]
  linarith
 obtain ⟨s,hc⟩:=g.hasCompactSupport.elim_finite_subcover S
  (fun a => isOpen_lt g.continuous (by fun_prop)) hs
 refine ⟨_,_,H.sum s (by norm_num:(0:ℝ)<1),fun x => ?_⟩
 rw [Finset.sum_apply]
 by_cases hx:x∈tsupport g
 · obtain ⟨a,ha,he⟩:=Set.mem_iUnion₂.mp (hc hx)
   apply le_trans _ (Finset.single_le_sum (fun _ _ => le_max_right ..) ha)
   exact le_max_of_le_left (le_of_lt he)
 rw [image_eq_zero_of_notMem_tsupport hx]
 exact Finset.sum_nonneg fun _ _ => le_max_right ..
end
def Sandwich (ρ:Measure (X E)) (P:(E → ℝ) → ℝ → Prop):Prop:=
 ∀ (g:C_c(↥(X E),ℝ)) {f u},P f u → (∀ x,g x≤f x) → ∫ x,g x ∂ρ≤u
lemma exists_measure : ∃ ρ:Measure (X E),IsFiniteMeasureOnCompacts ρ∧Sandwich ρ P:=by
 have:LocallyCompactSpace (X E):=isOpen_compl_singleton.locallyCompactSpace
 let s:PointedCone ℝ (C_c(↥(X E),ℝ)×ℝ):=
  { carrier:={p | ∃ f,P f p.2 ∧ ∀ x,p.1 x≤f x}
    , zero_mem':=⟨_,H.zero,fun _ => le_rfl⟩
    , add_mem':=by
       rintro _ _ ⟨_,hf,hf'⟩ ⟨_,hg,hg'⟩
       exact ⟨_,H.add hf hg,fun x => add_le_add (hf' x) (hg' x)⟩
    , smul_mem':=by
       rintro ⟨c,hc⟩ _ ⟨_,hf,hf'⟩
       exact ⟨_,H.smul c hf,fun x => mul_le_mul_of_nonneg_left (hf' x) hc⟩ }
 have hs : ∀ r,(0,r)∈s → 0≤r:=by
  rintro r ⟨f,hf,hf'⟩
  refine H.sound hf (fun x => ?_)
  by_cases hx:x=0
  · exact le_of_eq (by rw [hx,H.at_zero hf]; rfl)
  exact hf' ⟨x,hx⟩
 obtain ⟨p,hp⟩:=cone_functional s hs (fun v =>
  let ⟨f,u,hf,hf'⟩:=H.cover v
  ⟨u,f,hf,hf'⟩)
 have hm:Monotone p:=by
  intro a b hab
  rw [← sub_nonpos, ← map_sub]
  exact hp _ _ ⟨_,H.zero,fun x => sub_nonpos.mpr (hab x)⟩
 refine ⟨RealRMK.rieszMeasure ⟨p,hm⟩,inferInstance, ?_⟩
 intro g f u hf h
 rw [RealRMK.integral_rieszMeasure]
 exact hp g u ⟨_,hf,h⟩
omit H in
lemma of_inc {Y:Type} [MeasurableSpace Y] {ρ:Measure Y}
  {g:ℕ → Y → ℝ} {f:Y → ℝ} {v:ℝ} (hf:Measurable f)
  (fn:0≤f) (gi : ∀ n,Integrable (g n) ρ) (gn : ∀ n,0≤g n)
  (gm:Monotone g) (gt : ∀ y,Tendsto (fun n => g n y) atTop (𝓝 (f y)))
  (hv:Tendsto (fun n => ∫ y,g n y ∂ρ) atTop (𝓝 v)):
  Integrable f ρ ∧ ∫ y,f y ∂ρ=v:=by
 have eq:(∫⁻ y,ENNReal.ofReal (f y) ∂ρ)=ENNReal.ofReal v:=by
  refine tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
   (fun n => (gi n).aemeasurable.ennreal_ofReal)
   (.of_forall fun x _ _ h => ENNReal.ofReal_le_ofReal (gm h x))
   (.of_forall fun x => (ENNReal.continuous_ofReal.tendsto _).comp (gt x))) ?_
  exact ((ENNReal.continuous_ofReal.tendsto _).comp hv).congr (fun n =>
   ofReal_integral_eq_lintegral_ofReal (gi n) (.of_forall (gn n)))
 have hi:Integrable f ρ:=by
  refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (.of_forall fn)).mpr ?_⟩
  rw [eq]; exact ENNReal.ofReal_lt_top
 rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fn)] at eq
 exact ⟨hi,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fn)
  (ge_of_tendsto' hv fun n => integral_nonneg (gn n))).mp eq⟩
omit H [MeasurableSpace E] [BorelSpace E] in
lemma dirs (C:ℝ) : ∃ s:Finset E, ∀ x≠0, ∃ a∈s,C * ‖x‖ < ⟪x,a⟫:=by
 let U (a:E):={x | C<⟪x,a⟫}
 have hc:Metric.sphere (0:E) 1 ⊆ ⋃ a,U a:=by
  intro x hx
  have h : ‖x‖ = 1:=by simpa using hx
  refine Set.mem_iUnion.mpr ⟨(C+1)•x, ?_⟩
  simp [U,real_inner_smul_right,h]
 obtain ⟨s,hs⟩:=(isCompact_sphere _ _).elim_finite_subcover U
  (fun _ => isOpen_lt continuous_const (by fun_prop)) hc
 refine ⟨s,fun x hx => ?_⟩
 have h : ‖x‖⁻¹•x∈Metric.sphere (0:E) 1:=by simp [norm_smul,hx]
 obtain ⟨a,ha,h⟩:=Set.mem_iUnion₂.mp (hs h)
 refine ⟨a,ha,(lt_div_iff₀ (by positivity)).mp ?_⟩
 rwa [div_eq_inv_mul, ← real_inner_smul_left]
omit H [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma h_limit (a x:E):Tendsto (fun n:ℕ => h a (n+1) x) atTop (𝓝 0):=by
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
  (eventually_ge_atTop ⟪x,a⟫)] with n hn
 exact (max_eq_right (by linarith)).symm
omit [FiniteDimensional ℝ E] in
lemma integral_limit (a:E):
  Tendsto (fun n:ℕ => ∫ x,h a (n+1) x ∂μ) atTop (𝓝 0):=by
 rw [show (0:ℝ) = ∫ _:E,0 ∂μ by simp]
 refine tendsto_integral_of_dominated_convergence _
  (fun n => by unfold h; fun_prop) (H.sq.mul_const (‖a‖^2)) (fun n => .of_forall fun x => ?_)
  (.of_forall (h_limit a))
 rw [Real.norm_eq_abs,h,abs_of_nonneg (le_max_right ..), ← mul_pow]
 exact max_le (by nlinarith [le_of_abs_le (abs_real_inner_le_norm x a),
              sq_nonneg (‖x‖*‖a‖-1/2)]) (by positivity)
lemma capture {ρ:Measure (X E)} [IsFiniteMeasureOnCompacts ρ] (hs:Sandwich ρ P)
  {f:E → ℝ} {u} (hf:P f u)
  (fc:Continuous f) (fz : ∀ᶠ x in 𝓝 0,f x=0) (fn:0≤f)
  {C:ℝ} (fb : ∀ x,f x≤C * ‖x‖):
  Integrable f (ρ.map Subtype.val) ∧ ∫ x,f x ∂ρ.map Subtype.val=u:=by
 obtain ⟨s,hd⟩:=dirs (E:=E) (C+1)
 let B (n:ℕ) (x:E) := ∑ a∈s,h a (n+1) x
 have bn (n x):0≤B n x:=Finset.sum_nonneg fun _ _ => le_max_right ..
 let g (n:ℕ):C_c(↥(X E),ℝ):=
  { toFun:=fun x => max (f x-B n x) 0
    continuous_toFun:=by unfold B h; fun_prop
    hasCompactSupport':=by
     obtain ⟨r,hr,hz⟩:=Metric.eventually_nhds_iff.mp fz
     let D:=Metric.closedBall (0:E) (n+1) \ Metric.ball 0 r
     have hD:D⊆Set.range (@Subtype.val E (· ∈ X E)):=by
      simp only [Subtype.range_val]
      rintro x ⟨_,hx⟩ (he:x=0)
      exact hx (by simpa [he] using hr)
     have hc:IsCompact ((Subtype.val:X E → E) ⁻¹' D):=by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,Set.image_preimage_eq_of_subset hD]
      exact (isCompact_closedBall ..).diff Metric.isOpen_ball
     refine HasCompactSupport.of_support_subset_isCompact hc ?_
     intro x hx
     have hpos:B n x<f x:=
      not_le.mp fun h => hx (max_eq_right (sub_nonpos.mpr h))
     constructor
     · rw [Metric.mem_closedBall,dist_zero_right]
       obtain ⟨a,ha,ha'⟩:=hd x x.2
       have:h a (n+1) x≤B n x:=
        Finset.single_le_sum (fun a _ => show 0≤h a (n+1) x.val from le_max_right ..) ha
       have:=(le_max_left ..).trans this
       linarith [fb x]
     · intro hx
       rw [hz hx] at hpos
       exact (bn n x).not_gt hpos }
 rw [integrable_map_measure (by fun_prop) (by fun_prop),integral_map (by fun_prop) (by fun_prop)]
 refine of_inc (g:=fun n x => g n x) (by fun_prop) (fun x => fn x)
  (fun n => (g n).integrable) (fun _ _ => le_max_right ..) ?_ ?_ ?_
 · intro m n hmn x
   change max (_-B m _) 0≤max (_-B n _) 0
   unfold B h
   gcongr
 · intro x
   have hB:Tendsto (fun n => B n x) atTop (𝓝 0):=by
    simpa using tendsto_finsetSum s (fun a _ => h_limit a x)
   simpa only [sub_zero,max_eq_left (show 0≤f x from fn x)]
    using! (hB.const_sub (f x)).max (tendsto_const_nhds (x:=0))
 · let L (n:ℕ) := ∑ a∈s, ∫ x,h a (n+1) x ∂μ
   have hL:Tendsto L atTop (𝓝 0):=by
    simpa using tendsto_finsetSum s (fun a _ => H.integral_limit a)
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun n => u-L n)
    (by simpa using hL.const_sub u) tendsto_const_nhds (fun n => ?_)
    (fun n => hs _ hf fun x => max_le (sub_le_self _ (bn ..)) (fn x))
   have hb:P (B n) (L n):=by
    simpa [B,L, ← Finset.sum_apply] using H.sum s (by positivity:(0:ℝ)<n+1)
   rw [← neg_le_neg_iff, ← integral_neg]
   simpa [sub_eq_add_neg,add_comm] using hs (-g n) (H.add hb (H.neg hf))
    (fun x => by
     change -(max (f x-B n x) 0)≤B n x + -f x
     linarith [le_max_left (f x-B n x) 0])
lemma price [SFinite μ] (hμ:μ.restrict {0}ᶜ=μ)
  {f:E → ℝ} {u} (hf:P f u)
  (fc:Continuous f) (fz : ∀ᶠ x in 𝓝 0,f x=0) (fn:0≤f)
  {C:ℝ} (fb : ∀ x,f x≤C * ‖x‖):
  Integrable f μ ∧ ∫ x,f x ∂μ=u:=by
 obtain ⟨ρ,_,hs⟩:=H.exists_measure
 suffices μ=ρ.map Subtype.val by rw [this]; exact H.capture hs hf fc fz fn fb
 have:LocallyCompactSpace (X E):=isOpen_compl_singleton.locallyCompactSpace
 have hρ:(ρ.map Subtype.val).restrict {0}ᶜ=ρ.map Subtype.val:=by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (mem_ae_map_iff (by fun_prop) (measurableSet_singleton 0).compl).mpr
  filter_upwards with x; exact x.2
 rw [← hμ, ← hρ]
 refine CW.restrict_ne_zero (CW.same_of_hinge H.sq ?_)
 intro a b hb
 rw [eq_comm]
 refine H.capture (C := ‖a‖) hs (H.hinge a hb) (by fun_prop) ?_
  (fun _ => le_max_right ..) ?_
 · have hc:Continuous fun x => ⟪x,a⟫:=by fun_prop
   filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show ⟪0,a⟫<b by simpa using hb))] with x hx
   exact max_eq_right (sub_nonpos.mpr hx.le)
 intro x
 rw [mul_comm]
 exact max_le (le_trans (sub_le_self _ hb.le)
  (le_of_abs_le (abs_real_inner_le_norm ..))) (by positivity)
end CurveBSD.BSD.H.Frequency.Moments.Good
end
section
open Filter
namespace CurveBSD.BSD.H.Frequency
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t:ℝ}
def coeff (t:ℝ) (n:ℕ):ℝ:=t/(n+1:ℝ)
lemma coeff_pos (ht:0<t) (n:ℕ):0<coeff t n:=by unfold coeff; positivity
def slice (t:ℝ) (n:ℕ):Measure E:=mapOrZero packet (coeff t n • ·)
lemma slice_eq_map (t:ℝ) (n:ℕ):
  (slice t n:Measure E)=packet.map (coeff t n • ·):=
 mapOrZero_eq _ _ (by fun_prop)
instance (t:ℝ) (n:ℕ):IsProbabilityMeasure (slice t n:Measure E):=by
 rw [slice_eq_map]
 exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
omit [BorelSpace E] in
lemma nu_zero [Subsingleton E]:(nu t:Measure E)=0:=by
 rw [nu,show {(0:E)}=Set.univ by ext; simp [Subsingleton.elim _ (0:E)],Set.compl_univ,Measure.restrict_empty]
omit [BorelSpace E] in
lemma nu_neg (ht:t≤0):(nu t:Measure E)=0:=by
 simp [nu,ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num:(0:ℝ)≤2) ht)]
lemma nu_eq [Nontrivial E]:(nu t:Measure E) =
  ENNReal.ofReal (2/t)•Measure.sum (slice t):=by
 rcases le_or_gt t 0 with ht | ht
 · rw [nu_neg ht,ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num) ht),zero_smul]
 change (ENNReal.ofReal (2/t)•Measure.sum (slice t)).restrict _=_
 rw [Measure.restrict_smul,Measure.restrict_eq_self_of_ae_mem]
 apply Measure.ae_sum_iff.mpr
 intro n
 rw [slice_eq_map]
 apply (mem_ae_map_iff (by fun_prop) (measurableSet_singleton 0).compl).mpr
 exact packet_nonzero.mono fun _ h => smul_ne_zero (coeff_pos ht n).ne' h
lemma mp_nu_impl [Nontrivial E] (f:E →ₗᵢ[ℝ] F) (t:ℝ):
  MeasurePreserving (adj f) (nu t) (nu t):=by
 have:Nontrivial F:=f.injective.nontrivial
 refine ⟨by fun_prop, ?_⟩
 rw [nu_eq,nu_eq,Measure.map_smul _ (by fun_prop),Measure.map_sum (by fun_prop)]
 congr 2
 ext1 n
 rw [slice_eq_map,slice_eq_map, ← map_packet f,Measure.map_map (by fun_prop) (by fun_prop),
  Measure.map_map (by fun_prop) (by fun_prop)]
 simp [Function.comp_def]
lemma nu_infinite [Nontrivial E] (ht:0<t):(nu t:Measure E) Set.univ = ∞ := by
 simp [nu_eq,Measure.sum_apply,ht]
lemma hasSum_nu [Nontrivial E] (ht:0<t) {f:E → ℝ}
  (hf:Integrable f (nu t)) (hm:Measurable f):
  HasSum (fun n => 2/t * ∫ x,f (coeff t n•x) ∂packet)
   (∫ x,f x ∂nu t):=by
 rw [nu_eq,integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at hf
 rw [nu_eq,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
 refine ((hasSum_integral_measure hf).mul_left (2/t)).congr_fun fun n => ?_
 rw [slice_eq_map,integral_map (by fun_prop) (by fun_prop)]
lemma integrable_sq_nu_impl (t:ℝ):
  Integrable (fun x:E => ‖x‖^2) (nu t):=by
 cases subsingleton_or_nontrivial E
 · simp [nu_zero]
 rw [nu_eq]
 refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
 apply integrable_sum_measure
 · intro n
   rw [slice_eq_map,integrable_map_measure (by fun_prop) (by fun_prop)]
   simpa only [Function.comp_def,norm_smul,mul_pow]
    using packet_sq.const_mul (‖coeff t n‖^2)
 refine ((((summable_nat_add_iff 1).mpr
  (Real.summable_one_div_nat_pow.mpr (by decide:1<2))).mul_left (t^2)).mul_right
   (∫ x:E, ‖x‖^2 ∂packet)).congr fun n => ?_
 rw [slice_eq_map,integral_map (by fun_prop) (by fun_prop)]
 simp [norm_smul,coeff,mul_pow,integral_const_mul,div_eq_mul_inv]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sq_bound {f:E → ℝ} (hz : ∀ᶠ x in 𝓝 0,f x=0)
  (hb : ∃ C:ℝ, ∀ x, |f x| ≤ C*(1 + ‖x‖)):
  ∃ C:ℝ, ∀ x, ‖f x‖ ≤ C * ‖x‖^2:=by
 obtain ⟨C,hC⟩:=hb
 have:0≤C:=le_trans (abs_nonneg _) (by simpa using hC 0)
 obtain ⟨ε,hε,he⟩:=Metric.eventually_nhds_iff.mp hz
 refine ⟨C*((ε^2)⁻¹+ε⁻¹),fun x => ?_⟩
 rcases lt_or_ge ‖x‖ ε with hx | hx
 · rw [he (by simpa using hx),norm_zero]
   positivity
 have:0 < ‖x‖ := lt_of_lt_of_le hε hx
 calc
  _≤C*(1 + ‖x‖):=hC x
  _=C*((‖x‖^2)⁻¹ + ‖x‖⁻¹) * ‖x‖^2:=by field_simp
  _≤_:=by gcongr
lemma integrable_nu_of_impl (t:ℝ) {f:E → ℝ}
  (hf:Measurable f) (hz : ∀ᶠ x in 𝓝 0,f x=0)
  (hb : ∃ C:ℝ, ∀ x, |f x| ≤ C*(1 + ‖x‖)):
  Integrable f (nu t):=by
 obtain ⟨C,hC⟩:=sq_bound hz hb
 exact ((integrable_sq_nu_impl t).const_mul C).mono' (by fun_prop) (.of_forall hC)
lemma hinge_integrable_impl (a:Pair E) (ha:a.2<0) (t:ℝ):
  Integrable (fun q => max (a.eval q) 0) (nu t):=by
 unfold Pair.eval
 apply integrable_nu_of_impl t (by fun_prop)
 · have h:Continuous a.eval:=by unfold Pair.eval; fun_prop
   filter_upwards [h.continuousAt.eventually (gt_mem_nhds (by simpa [Pair.eval] using ha:a.eval 0<0))]
    with x hx
   exact max_eq_right hx.le
 refine ⟨‖a.1‖, fun x => ?_⟩
 rw [abs_of_nonneg (le_max_right ..),mul_add,mul_one]
 exact max_le (by linarith [le_of_abs_le (abs_real_inner_le_norm a.1 x),norm_nonneg a.1]) (by positivity)
lemma hinge_formula_impl (a:Pair E) (ha:a.2<0) (ht:0<t):
  (∫ q,max (a.eval q) 0 ∂nu t) =
   -‖a.1‖ * Real.log (1-Real.exp (a.2/(t * ‖a.1‖))):=by
 by_cases h:a.1=0
 · simp [Pair.eval,h,ha.le]
 have:Nontrivial E:=nontrivial_of_ne _ _ h
 have:0 < ‖a.1‖ := norm_pos_iff.mpr h
 refine (hasSum_nu ht (hinge_integrable_impl a ha t) (by unfold Pair.eval; fun_prop)).unique ?_
 have e : |Real.exp (a.2/(t * ‖a.1‖))| < 1:=by
  rw [abs_of_pos (by positivity),Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos ha (by positivity)
 rw [neg_mul,neg_mul_eq_mul_neg]
 refine ((Real.hasSum_pow_div_log_of_abs_lt_one e).mul_left _).congr_fun fun n => ?_
 obtain ⟨f,hf⟩:=project_vec h
 have hc:=coeff_pos ht n
 let b := -a.2/(coeff t n * ‖a.1‖)
 have hb:0≤b:=div_nonneg (neg_nonneg.mpr ha.le) (by positivity)
 have H (x):max (a.eval (coeff t n•x)) 0 =
   (coeff t n * ‖a.1‖)*max (adj f x-b) 0:=by
  rw [mul_max_of_nonneg _ _ (by positivity),mul_zero,Pair.eval,real_inner_smul_right,hf]
  congr 1
  unfold b
  field_simp
  ring
 have H':=packet_tail hb
 rw [← map_packet f,integral_map (by fun_prop) (by fun_prop)] at H'
 simp_rw [H]
 rw [integral_const_mul,H', ← Real.exp_nat_mul,
  show ((n+1:ℕ):ℝ)*(a.2/(t * ‖a.1‖)) = -b by
   unfold b coeff
   push_cast
   field_simp]
 unfold coeff
 field_simp
lemma density_sum {X:Type} [MeasurableSpace X] {μ:Measure X}
  {c:ℝ} (hc:0≤c) {d:ℕ → X → ℝ} {w:X → ℝ}
  (hm : ∀ n,Measurable (d n))
  (h : ∀ᵐ x ∂μ,(∀ n,0≤d n x)∧HasSum (fun n => c*d n x) (w x)):
  ENNReal.ofReal c•Measure.sum (fun n =>
   μ.withDensity (fun x => ENNReal.ofReal (d n x))) =
  μ.withDensity (fun x => ENNReal.ofReal (w x)):=by
 let f (n) (x):=ENNReal.ofReal (d n x)
 have hf (n):Measurable (f n):=(hm n).ennreal_ofReal
 rw [← withDensity_tsum hf, ← withDensity_smul]
 · refine withDensity_congr_ae ?_
   filter_upwards [h] with x hx
   rw [Pi.smul_apply,smul_eq_mul,ENNReal.tsum_apply,
    ← hx.2.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg hc (hx.1 _)) hx.2.summable]
   simp_rw [ENNReal.ofReal_mul hc,ENNReal.tsum_mul_left]
   rfl
 rw [show (∑' n,f n)=fun x => ∑' n,f n x from funext fun x => ENNReal.tsum_apply]
 exact Measurable.tsum hf
lemma sq_sinh_abs (x c:ℝ):
  (c*Real.sinh (x/c))^2=(c*Real.sinh (|x|/c))^2:=by
 rcases le_total 0 x with h | h
 · rw [abs_of_nonneg h]
 rw [abs_of_nonpos h,neg_div,Real.sinh_neg,mul_neg,even_two.neg_pow]
lemma sinh_geom (y t:ℝ):
  let q:=Real.exp (-y + -y)
  1/(2*t*Real.sinh y)^2=1/t^2*(q/(1-q)^2):=by
 dsimp only
 have h:1-Real.exp (-y + -y)=Real.exp (-y)*(2*Real.sinh y):=by
  rw [Real.exp_add,Real.sinh_eq,Real.exp_neg]
  field_simp
 rw [h,Real.exp_add, ← pow_two,mul_pow (Real.exp (-y)),
   div_mul_eq_div_div,div_self (by positivity)]
 simp only [mul_pow,div_eq_mul_inv,mul_inv_rev]
 ring
lemma nu_real_impl (ht:0<t):
  (nu t:Measure ℝ)=volume.withDensity
    (fun x => ENNReal.ofReal (1/(2*t*Real.sinh (x/(2*t)))^2)):=by
 let d (n) (x:ℝ):=(coeff t n)⁻¹*(Real.exp (-((coeff t n)⁻¹*|x|))/2)
 have hs:slice t=fun n => volume.withDensity (fun x => ENNReal.ofReal (d n x)):=by
  funext n
  rw [slice_eq_map,packet_real,density_scale (by fun_prop) (coeff_pos ht n)]
  simp [d,abs_mul,abs_of_pos (coeff_pos ht n)]
 rw [nu_eq,hs]
 apply density_sum (by positivity) (fun _ => by unfold d; fun_prop)
 filter_upwards [volume.ae_ne 0] with x hx
 constructor
 · intro n
   have:=coeff_pos ht n
   unfold d; positivity
 rw [sq_sinh_abs]
 set y := |x|/(2*t)
 have hy:0<y:=by unfold y; positivity
 let q:=Real.exp (-y + -y)
 have hq : ‖q‖ < 1:=by
  unfold q
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
  linarith
 have hs:HasSum (fun n:ℕ => ((n+1:ℕ):ℝ)*q^(n+1)) (q/(1-q)^2):=by
  apply (hasSum_nat_add_iff (f:=fun n:ℕ => n*q^n) 1).mpr
  simpa using hasSum_coe_mul_geometric_of_norm_lt_one hq
 rw [sinh_geom y t]
 refine (hs.mul_left (1/t^2)).congr_fun fun n => ?_
 unfold d q
 rw [← Real.exp_nat_mul,
  show ((n+1:ℕ):ℝ)*(-y + -y) = -((coeff t n)⁻¹ * |x|) by
   unfold coeff y; push_cast; field_simp; ring]
 unfold coeff; push_cast; field_simp
lemma nu_real_le_impl (t:ℝ):(nu t:Measure ℝ)≤Lam:=by
 rcases le_or_gt t 0 with ht | ht
 · rw [nu_neg ht]; exact bot_le
 rw [nu_real_impl ht,Lam_real_impl]
 apply withDensity_mono
 filter_upwards [volume.ae_ne 0] with x hx
 refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
 rw [sq_sinh_abs, ← sq_abs x]
 gcongr
 rw [← div_le_iff₀' (by positivity)]
 exact Real.self_le_sinh_iff.mpr (by positivity)
end CurveBSD.BSD.H.Frequency
end
section
open Filter
namespace CurveBSD.BSD.H.Frequency
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t:ℝ}
def g (x:ℝ):ℝ:=x^2*Real.exp (-(1/2)*x^2)
def up (h x:ℝ):ℝ := ⌈x/h⌉₊ * h
def w (h:ℝ):ℝ := ∫ x,g (up h x) ∂posVol
variable {h:ℝ}
lemma up_bounds (hh:0<h) {x:ℝ} (hx:0<x):
  x≤up h x∧up h x≤x+h:=
 ⟨(div_le_iff₀ hh).mp (Nat.le_ceil _),
  calc
   _≤(x/h+1)*h:=mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hh.le
   _=_:=by field_simp⟩
lemma g_nonneg (x):0≤g x:=by unfold g; positivity
lemma g_bound {x y} (hx:0≤x) (hxy:x≤y):
  ‖g y‖ ≤ 4*Real.exp (-(1/4)*x^2):=by
 have H:=Real.add_one_le_exp (y^2/4)
 rw [Real.norm_eq_abs,abs_of_nonneg (g_nonneg _)]
 calc
  _≤(4*Real.exp (y^2/4))*Real.exp (-(1/2)*y^2):=
   mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  _=4*Real.exp (-(1/4)*y^2):=by rw [mul_assoc, ← Real.exp_add]; ring_nf
  _≤_:=by
   simp only [neg_mul]
   gcongr
lemma g_up_bound (hh:0<h) : ∀ᵐ x ∂posVol,
  ‖g (up h x)‖ ≤ 4*Real.exp (-(1/4)*x^2):=
 posVol_ae.mono fun _ hx => g_bound hx.le (up_bounds hh hx).1
lemma int_four:Integrable (fun x => 4*Real.exp (-(1/4)*x^2)) posVol:=
 ((integrable_exp_neg_mul_sq (by norm_num)).const_mul 4).restrict
lemma g_cont:Continuous g:=by unfold g; fun_prop
lemma g_up_meas {X:Type} [MeasurableSpace X] {f r:X → ℝ}
  (hf:Measurable f) (hr:Measurable r):Measurable (fun x => g (up (r x) (f x))):=by
 have H:Monotone (fun x:ℝ => (⌈x⌉₊ : ℝ)):=
  fun _ _ h => Nat.cast_le.mpr (Nat.ceil_mono h)
 exact g_cont.measurable.comp ((H.measurable.comp (hf.div hr)).mul hr)
lemma g_up_int (hh:0<h):Integrable (fun x => g (up h x)) posVol:=
 int_four.mono' (g_up_meas measurable_id measurable_const).aestronglyMeasurable (g_up_bound hh)
lemma w_meas:Measurable w:=by
 unfold w
 apply StronglyMeasurable.measurable
 apply StronglyMeasurable.integral_prod_right
 exact (g_up_meas measurable_snd measurable_fst).stronglyMeasurable
lemma w_bound : ∃ C:ℝ, ∀ h,0<h → ‖w h‖ ≤ C:=
 ⟨_,fun _ hh => norm_integral_le_of_norm_le int_four (g_up_bound hh)⟩
lemma w_limit:Tendsto w (𝓝[>] 0) (𝓝 (zed ℝ/2)):=by
 rw [← rg_mean]
 have hp : ∀ᶠ h:ℝ in 𝓝[>] 0,0<h:=self_mem_nhdsWithin
 change Tendsto (fun h => ∫ x,g (up h x) ∂posVol) _ (𝓝 (∫ x,g x ∂posVol))
 refine tendsto_integral_filter_of_dominated_convergence _
  (hp.mono fun _ hh => (g_up_int hh).1) (hp.mono fun _ => g_up_bound) int_four ?_
 filter_upwards [posVol_ae] with x hx
 refine g_cont.continuousAt.tendsto.comp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
  tendsto_const_nhds ?_ (hp.mono fun _ hh => (up_bounds hh hx).1)
  (hp.mono fun _ hh => (up_bounds hh hx).2))
 simpa using ((show Tendsto (fun h:ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_add x)
lemma w_sum (hh:0<h):
  HasSum (fun n:ℕ => h*g ((n+1)*h)) (w h):=by
 let s (n:ℕ):=Set.Ioc ((n:ℝ)*h) ((n+1)*h)
 have hm (n) (x):x∈s n ↔ ⌈x/h⌉₊ = n+1:=by
  rw [Nat.ceil_eq_iff (by omega)]
  simp [s,lt_div_iff₀ hh,div_le_iff₀ hh]
 have hd:Pairwise (Function.onFun Disjoint s):=by
  intro m n hne
  refine Set.disjoint_left.mpr fun x hx hy => hne ?_
  exact Nat.succ.inj (((hm _ _).mp hx).symm.trans ((hm _ _).mp hy))
 have hu : ⋃ n,s n=Set.Ioi 0:=by
  ext x
  rw [Set.mem_iUnion,Set.mem_Ioi]
  simp_rw [hm]
  rw [← div_pos_iff_of_pos_right hh, ← Nat.ceil_pos]
  cases ⌈x/h⌉₊ <;> simp
 have H:IntegrableOn (fun x => g (up h x)) (⋃ n,s n):=hu.symm ▸ g_up_int hh
 have S:=hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hd H
 rw [hu] at S
 refine S.congr_fun fun n => ?_
 rw [setIntegral_congr_fun measurableSet_Ioc (g:=fun _ => g ((n+1)*h)) ?_,
  setIntegral_const,smul_eq_mul,Real.volume_real_Ioc]
 · ring_nf; simp [hh.le,mul_comm]
 intro x hx
 simp [up,(hm _ _).mp hx]
lemma w_pos (hh:0<h):0<w h:=by
 rw [← (w_sum hh).tsum_eq]
 exact (w_sum hh).summable.tsum_pos (fun _ => mul_nonneg hh.le (g_nonneg _)) 0
  (by unfold g; positivity)
lemma ray_transport {a:ℝ} (ha:0<a) {f:ℝ → ℝ≥0∞} (hf:Measurable f):
  (∫⁻ r,f r ∂ray) =
   ∫⁻ y,ENNReal.ofReal (g (a/y)/y)*f (a/y) ∂posVol:=by
 let s:=Set.Ioi (0:ℝ)
 have hd (x) (hx:x∈s):HasDerivWithinAt (fun y => a/y) (-a/x^2) s x:=by
  simpa using! ((hasDerivAt_const x a).div (hasDerivAt_id' x)
   (ne_of_gt hx)).hasDerivWithinAt (s:=s)
 have hi:(fun y => a/y) '' s=s:=
  Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx => div_pos ha hx)
   (fun x hx => ⟨a/x,div_pos ha hx,div_div_cancel₀ ha.ne'⟩)
 have hanti:AntitoneOn (fun y => a/y) s:=
  fun _ hx _ _ h => div_le_div_of_nonneg_left ha.le hx h
 rw [ray_eq,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
 subst s
 conv_lhs =>
  unfold posVol
  rw [← hi,lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi hd hanti]
 apply lintegral_congr_ae
 filter_upwards [posVol_ae] with y hy
 rw [neg_div,neg_neg,Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
 unfold g
 ring_nf
def dens (t:ℝ) (n:ℕ) (p:ℝ×E):ℝ:=
 g ((coeff t n)⁻¹/p.1)/p.1
lemma slice_mix (ht:0<t) (n:ℕ):
  (slice t n:Measure E) =
   (space.withDensity fun p => ENNReal.ofReal (dens t n p)).map emit:=by
 suffices ∀ f:E → ℝ≥0∞, Measurable f →
   (∫⁻ q,f q ∂slice t n) = ∫⁻ q,f q
    ∂((space.withDensity fun p => ENNReal.ofReal (dens t n p)).map emit) by
  ext s hs
  simpa [lintegral_indicator hs] using this (s.indicator (fun _ => 1)) (measurable_const.indicator hs)
 intro f hf
 rw [slice_eq_map,packet_eq_map,space_eq,lintegral_map hf (by fun_prop),
  lintegral_map (by fun_prop) (by fun_prop),lintegral_prod _ (by fun_prop),
  lintegral_map hf (by fun_prop),
  lintegral_withDensity_eq_lintegral_mul _ (by unfold dens g; fun_prop) (by fun_prop),
  lintegral_prod _ (Measurable.aemeasurable (Measurable.mul (by unfold dens g; fun_prop) (by fun_prop)))]
 have hc:=coeff_pos ht n
 rw [ray_transport (inv_pos.mpr hc) (by fun_prop)]
 refine lintegral_congr fun y => ?_
 have H:coeff t n*((coeff t n)⁻¹/y)=y⁻¹:=by
  rw [← mul_div_assoc,mul_inv_cancel₀ hc.ne',one_div]
 rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 simp [smul_smul,H,emit,dens]
def weight (t:ℝ) (p:ℝ×E):ℝ:=2*w (t*p.1)⁻¹
omit [BorelSpace E] in
lemma space_ae : ∀ᵐ p:ℝ×E ∂space,0<p.1:=by
 have:IsFiniteMeasure (coordinateGaussian:Measure E):=by
  unfold coordinateGaussian mapOrZero
  split
  · rename_i h
    rw [Measure.mapₗ_mk_apply_of_aemeasurable h]
    infer_instance
  · infer_instance
 exact Measure.quasiMeasurePreserving_fst.ae posVol_ae
lemma nu_mix [Nontrivial E] (ht:0<t):(nu t:Measure E) =
  (space.withDensity fun p => ENNReal.ofReal (weight t p)).map emit:=by
 rw [nu_eq,funext (slice_mix ht), ← Measure.map_sum (by fun_prop), ← Measure.map_smul _ (f:=emit (E:=E)) (by fun_prop)]
 congr 1
 refine density_sum (by positivity) (fun n => by unfold dens g; fun_prop) ?_
 filter_upwards [space_ae] with p hp
 refine ⟨fun _ => div_nonneg (g_nonneg _) hp.le, ?_⟩
 refine ((w_sum (by positivity:0<(t*p.1)⁻¹)).mul_left 2).congr_fun fun n => ?_
 rw [dens,show (coeff t n)⁻¹/p.1=(n+1)*(t*p.1)⁻¹ by unfold coeff; field_simp]
 field_simp
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma weight_meas:Measurable (weight t:ℝ×E → ℝ):=
 measurable_const.mul (w_meas.comp (by fun_prop))
omit [BorelSpace E] in
lemma weight_pos (ht:0<t) : ∀ᵐ p:ℝ×E ∂space,0<weight t p:=
 space_ae.mono fun _ hp => mul_pos (by norm_num) (w_pos (by positivity))
lemma ae_nu_impl [Nontrivial E] (ht:0<t):
  ae (nu t:Measure E)=ae volume:=by
 have hz:0<zed ℝ:=zed_pos
 rw [← ae_Lam_impl,Lam_eq,nu_mix ht, ← Measure.map_smul _ (f:=emit (E:=E)) (by fun_prop)]
 apply le_antisymm
 all_goals
  rw [Measure.ae_le_iff_absolutelyContinuous]
  apply Measure.AbsolutelyContinuous.map _ (by fun_prop)
  rw [← Measure.ae_le_iff_absolutelyContinuous,density_ae weight_meas (weight_pos ht),
   ← withDensity_const,density_ae measurable_const (.of_forall fun _ => hz)]
omit [BorelSpace E] in
lemma weight_bound : ∃ C:ℝ, ∀ t,0<t →
  ∀ᵐ p:ℝ×E ∂space, ‖weight t p‖ ≤ C:=by
 obtain ⟨C,hC⟩:=w_bound
 refine ⟨2*C,fun t ht => space_ae.mono fun p hp => ?_⟩
 rw [weight,norm_mul,Real.norm_of_nonneg (by norm_num:(0:ℝ)≤2)]
 exact mul_le_mul_of_nonneg_left (hC _ (by positivity)) (by norm_num)
lemma nu_bound_impl : ∃ C:ℝ≥0, ∀ t,(nu t:Measure E)≤C•Lam:=by
 obtain ⟨C,hC⟩:=weight_bound (E:=E)
 have hz:0<zed ℝ:=zed_pos
 refine ⟨(C/zed ℝ).toNNReal,fun t => ?_⟩
 change _≤ENNReal.ofReal (C/zed ℝ)•Lam
 cases subsingleton_or_nontrivial E
 · rw [nu_zero]; exact bot_le
 rcases le_or_gt t 0 with ht | ht
 · rw [nu_neg ht]; exact bot_le
 rw [nu_mix ht,Lam_eq,smul_smul, ← ENNReal.ofReal_mul' hz.le,div_mul_cancel₀ _ hz.ne',
  ← Measure.map_smul _ (f:=emit (E:=E)) (by fun_prop), ← withDensity_const]
 refine Measure.map_mono (withDensity_mono ?_) (by fun_prop)
 filter_upwards [hC t ht] with p hp
 exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hp)
lemma integrable_nu_impl (t:ℝ) {f:E → ℝ} (hf:Integrable f Lam):
  Integrable f (nu t):=
 hf.smul_measure_nnreal.mono_measure (nu_bound_impl.choose_spec t)
lemma tendsto_nu_impl {f:E → ℝ} (hf:Integrable f Lam):
  Tendsto (fun t => ∫ x,f x ∂nu t) atTop (𝓝 (∫ x,f x ∂Lam)):=by
 cases subsingleton_or_nontrivial E
 · simp [nu_zero,Lam_zero]
 have hz:0<zed ℝ:=zed_pos
 have hi:Integrable f (space.map emit):=by
  rwa [Lam_eq,integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at hf
 have hf':Integrable (fun p => f (emit p)) space:=
  (integrable_map_measure hi.1 (by fun_prop)).mp hi
 rw [Lam_eq,integral_smul_measure,ENNReal.toReal_ofReal hz.le,smul_eq_mul,
  integral_map (by fun_prop) hi.1, ← integral_const_mul]
 refine Tendsto.congr' (f₁:=fun t => ∫ p,weight t p*f (emit p) ∂space) ?_ ?_
 · filter_upwards [eventually_gt_atTop 0] with t ht
   have hm:=(integrable_nu_impl t hf).1
   rw [nu_mix ht] at hm ⊢
   rw [integral_map (by fun_prop) hm,density_int weight_meas
    ((weight_pos ht).mono fun _ hp => hp.le)]
   rfl
 obtain ⟨C,hC⟩:=weight_bound (E:=E)
 apply tendsto_integral_filter_of_dominated_convergence (fun p => C * ‖f (emit p)‖)
  (.of_forall fun _ => weight_meas.aestronglyMeasurable.mul hf'.1)
  _ (hf'.norm.const_mul C)
 · filter_upwards [space_ae] with p hp
   change Tendsto (fun t => weight t p*_) _ _
   apply Tendsto.mul_const
   rw [show zed ℝ=2*(zed ℝ/2) by ring]
   exact (w_limit.comp (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_id.atTop_mul_const hp))).const_mul 2
 · filter_upwards [eventually_gt_atTop 0] with t ht
   filter_upwards [hC t ht] with p hp
   rw [Pi.mul_apply,norm_mul]
   exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
end CurveBSD.BSD.H.Frequency
end
section
open Filter
namespace CurveBSD.BSD.H
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t:ℝ}
lemma gwidth_nonneg (s:Finset E):0≤gwidth s:=by
 exact Frequency.gwidth_nonneg_impl s
lemma gwidth_pair [DecidableEq E] (x y:E):
  gwidth {x,y}=dist x y:=by
 exact Frequency.gwidth_pair_impl x y
lemma gwidth_image [DecidableEq F] (s:Finset E) (f:E →ₗᵢ[ℝ] F):
  gwidth (s.image f)=gwidth s:=by
 exact Frequency.gwidth_image_impl s f
lemma mp_Lam [Nontrivial E] (f:E →ₗᵢ[ℝ] F):
  MeasurePreserving (adj f) Lam Lam:=by
 exact Frequency.mp_Lam_impl f
lemma ae_nu [Nontrivial E] (ht:0<t):
  ae (nu t:Measure E)=ae volume:=by
 exact Frequency.ae_nu_impl ht
lemma ae_Lam [Nontrivial E]:ae (Lam:Measure E)=ae volume:=by
 exact Frequency.ae_Lam_impl
lemma Lam_real:
  (Lam:Measure ℝ)=volume.withDensity (fun x => ENNReal.ofReal (1/x^2)):=by
 exact Frequency.Lam_real_impl
lemma nu_real_le (t:ℝ):(nu t:Measure ℝ)≤Lam:=by
 exact Frequency.nu_real_le_impl t
lemma integrable_nu_of (t:ℝ) {f:E → ℝ}
  (hf:Measurable f) (hz : ∀ᶠ x in 𝓝 0,f x=0)
  (hb : ∃ C:ℝ, ∀ x, |f x| ≤ C*(1 + ‖x‖)):
  Integrable f (nu t):=by
 exact Frequency.integrable_nu_of_impl t hf hz hb
lemma Lam_finite {s:Set E} (h:sᶜ∈𝓝 0):Lam s < ∞ := by
 exact Frequency.Lam_finite_impl h
lemma integrable_nu (t:ℝ) {f:E → ℝ} (hf:Integrable f Lam):
  Integrable f (nu t):=by
 exact Frequency.integrable_nu_impl t hf
lemma tendsto_nu {f:E → ℝ} (hf:Integrable f Lam):
  Tendsto (fun t => ∫ x,f x ∂nu t) atTop (𝓝 (∫ x,f x ∂Lam)):=by
 exact Frequency.tendsto_nu_impl hf
lemma Lam_dilate {c:ℝ} (hc:0<c):
  MeasurePreserving (fun x:E => c•x) Lam (ENNReal.ofReal c•Lam):=by
 exact Frequency.Lam_dilate_impl hc
lemma shell_integral {a b:ℝ} (ha:0<a) (hab:a≤b)
  {e:E} (he:e≠0) {f:E → ℝ} (hf:Continuous f)
  (hhom : ∀ (c:ℝ) x,0≤c → f (c•x)=c*f x):
  (∫ q in {q | |⟪e,q⟫| ∈ Set.Ioc a b},f q ∂Lam) =
   Real.log (b/a)*Real.sqrt (2*Real.pi) *
    ∫ q,f q ∂stdGaussian E:=by
 exact (Frequency.shell_result ha hab he hf hhom).2
lemma shell_integrable {a b:ℝ} (ha:0<a) (e:E):
  IntegrableOn (‖·‖) {q | |⟪e,q⟫| ∈ Set.Icc a b} Lam:=by
 exact Frequency.shell_integrable_impl ha e
lemma Lam_density:
  ∃ c:ℝ,0<c ∧
   Lam=volume.withDensity (fun x:E =>
    ENNReal.ofReal (c / ‖x‖ ^ (Module.finrank ℝ E+1))):=by
 exact Frequency.Lam_density_impl
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
lemma setIntegral_Lam {s:Set ℝ} (hs:MeasurableSet s) (f:ℝ → ℝ):
  (∫ r in s,f r ∂Lam) = ∫ r in s,f r/r^2:=by
 rw [Lam_real,setIntegral_withDensity_eq_setIntegral_toReal_smul
  (by fun_prop) (by simp) _ hs]
 refine integral_congr_ae (Eventually.of_forall fun r => ?_)
 dsimp
 rw [ENNReal.toReal_ofReal (by positivity)]
 ring
lemma Lam_Ioi_finite {a:ℝ} (ha:0<a):Lam (Set.Ioi a) < ∞ :=
 Lam_finite (by simpa using Iic_mem_nhds ha)
lemma LamReal_Ioi {a:ℝ} (ha:0<a):Lam.real (Set.Ioi a)=1/a:=by
 calc
  _ = ∫ _ in Set.Ioi a,(1:ℝ) ∂Lam:=by simp
  _ = ∫ r in Set.Ioi a,r^(-2:ℝ):=by
   rw [setIntegral_Lam measurableSet_Ioi]
   apply setIntegral_congr_fun measurableSet_Ioi
   intro r hr
   dsimp
   rw [Real.rpow_neg (ha.trans hr).le,Real.rpow_two,one_div]
  _=_:=by
   rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
   norm_num
   rw [Real.rpow_neg ha.le,Real.rpow_one]
lemma LamReal_Ioc {a b:ℝ} (ha:0<a) (h:a≤b):
  Lam.real (Set.Ioc a b)=1/a-1/b:=by
 rw [← Set.Ioi_sdiff_Ioi,measureReal_sdiff (Set.Ioi_subset_Ioi h) measurableSet_Ioi
  (Lam_Ioi_finite ha).ne,LamReal_Ioi ha,LamReal_Ioi (ha.trans_le h)]
lemma Lam_integral_id {a b:ℝ} (ha:0<a) (h:a≤b):
  (∫ r in Set.Ioc a b,r ∂Lam)=Real.log (b/a):=by
 rw [setIntegral_Lam measurableSet_Ioc,
  ← integral_one_div_of_pos ha (ha.trans_le h),intervalIntegral.integral_of_le h]
 apply setIntegral_congr_fun measurableSet_Ioc
 intro r hr
 dsimp
 have hr:=ha.trans hr.1
 field_simp
lemma Lam_integrableOn_Icc {a b:ℝ} (ha:0<a) {f:ℝ → ℝ} (hf:Continuous f):
  IntegrableOn f (Set.Icc a b) Lam:=by
 have fin:Lam (Set.Icc a b) < ∞ :=
  lt_of_le_of_lt (measure_mono (fun _ hx => (half_lt_self ha).trans_le hx.1))
   (Lam_Ioi_finite (half_pos ha))
 have:=isFiniteMeasure_restrict.mpr fin.ne
 have h:IntegrableOn f (Set.Icc a b) (Lam.restrict (Set.Icc a b)):=
  hf.continuousOn.integrableOn_Icc
 simpa [IntegrableOn,Measure.restrict_restrict] using h
namespace Band
variable (b:Band)
lemma lam_mass:Lam.real (Set.Ioc b.a b.b)=b.mass:=
 LamReal_Ioc b.pos b.lt.le
lemma lam_len:(∫ r in Set.Ioc b.a b.b,r ∂Lam)=b.len:=
 Lam_integral_id b.pos b.lt.le
lemma lam_int {f:ℝ → ℝ} (hf:Continuous f):
  IntegrableOn f (Set.Ioc b.a b.b) Lam:=
 (Lam_integrableOn_Icc b.pos hf).mono_set Set.Ioc_subset_Icc_self
def spread (z:ℝ) := ∫ r in Set.Ioc b.a b.b,max (r-z) 0 ∂Lam
lemma spread_left {z} (hz:z≤b.a):b.spread z=b.len-z*b.mass:=by
 have e:b.spread z = ∫ r in Set.Ioc b.a b.b,r-z ∂Lam:=
  setIntegral_congr_fun measurableSet_Ioc fun _ hr => max_eq_left
   (sub_nonneg.mpr (hz.trans hr.1.le))
 rw [e,integral_sub (b.lam_int continuous_id') (b.lam_int continuous_const),
  b.lam_len,setIntegral_const,b.lam_mass,smul_eq_mul,mul_comm]
@[simp] lemma spread_zero:b.spread 0=b.len:=by simp [b.spread_left b.pos.le]
@[simp] lemma spread_a:b.spread b.a=b.len-b.a*b.mass:=b.spread_left le_rfl
@[simp] lemma spread_b:b.spread b.b=0:=by
 rw [← show (∫ _ in Set.Ioc b.a b.b,(0:ℝ) ∂Lam)=0 by simp]
 exact setIntegral_congr_fun measurableSet_Ioc fun _ hr => max_eq_right (sub_nonpos.mpr hr.2)
end Band
end CurveBSD.BSD.H
end
end
