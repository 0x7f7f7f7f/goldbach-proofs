import Conjectures.Goldbach.Bsd386Dispersion.Volume004
import Conjectures.Goldbach.Bsd386Dispersion.Volume005
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Padics.PadicIntegers
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
namespace CrossingImpl
open Set Filter Filter Topology
open scoped Classical
variable [Field K]
section
private def fixed (v:Q → P):Q⊕P → P:=Sum.elim v id
private def slot (q:Q) (x:Q → P) (a:P):Q → P:=Function.update x q a
@[local simp] private theorem here (q:Q) (x:Q → P) (a:P):
  slot q x a q=a:=Function.update_self ..
@[local simp] private theorem same (q:Q) (x:Q → P):
  slot q x (x q)=x:=Function.update_eq_self ..
private lemma elsewhere {p q:Q} (hne:p≠q) (x:Q → P) (a:P):
  slot q x a p=x p:=Function.update_of_ne hne ..
variable (F:TF P K)
private def cost (t:Ten (Q⊕P) K) (x:Q → P):ℝ:=
 F.real (t.push (fixed x))
private def Bid (f:(Q → P) → ℝ):Prop:=
 ∃ (t:Ten (Q⊕P) K) (r b:ℝ),0<r ∧ ∀ x,f x=r*cost F t x+b
private lemma cost_null {t:Ten (Q⊕P) K} (h : ¬t.NZ) (x:Q → P):
  cost F t x=0:=F.real_eq_zero h
private lemma cost_eq {t:Ten (Q⊕P) K} {x y:Q → P}
  (h : ∀ q,F.dist (x q) (y q)=0):cost F t x=cost F t y:=
 congrArg (fun G => TF.real G t) (F.pull_eq (fixed x) (fixed y)
  (by rintro (q|p); exact h q; exact F.dist_self p))
private lemma bid (t:Ten (Q⊕P) K) (ht:t.NZ) (q:Q) (l r:P)
  (z:Q → P) (c:ℝ) {ε:ℝ} (hε:0<ε):
  ∃ s:Bool, ∃ f,Bid F f∧cost F t z<f z+ε ∧
   ∀ x a b,F.dist (side s l r) a+F.dist (side s r l) b+F.dist a b≤F.dist l r →
    f (slot q x b)≤cost F t (slot q x a)+side s c (-c)*F.dist a b:=by
 obtain ⟨s,w,⟨u,k,d,hk,e⟩,h,step⟩:=
  winner F t ht (.inl q) (.inr l) (.inr r) (fixed z) c (show 0<ε/3 by positivity)
 refine ⟨s,fun x => w (fixed x)-ε/3,⟨u,k,d-ε/3,hk,?_⟩, ?_, ?_⟩
 · intro x; dsimp only [cost]; rw [e]; ring
 · unfold cost; linarith only [h,hε]
 intro x a b hd
 have hb:=step (fixed (slot q x a)) (fixed (slot q x b)) (by
  rintro (p|p) h
  · have hp:p≠q:=fun h' => h (by rw [h'])
    exact (elsewhere hp ..).trans (elsewhere hp ..).symm
  · rfl)
 simp only [fixed,Sum.elim_inl,Sum.elim_inr,id_eq,here] at hb
 exact sub_le_iff_le_add.mpr (hb hd)
private lemma one (t:Ten (Q⊕P) K) (q:Q) (z:Q → P) (l r:P)
  (a:ℝ) (hl:F.dist l (z q)=a*F.dist l r)
  (hr:F.dist r (z q)=(1-a)*F.dist l r) (hd:0<F.dist l r):
  cost F t z≤(1-a)*cost F t (slot q z l)+a*cost F t (slot q z r):=by
 by_cases ht : ¬ t.NZ
 · simp [cost_null F ht]
 let c:=(cost F t (slot q z r)-cost F t (slot q z l))/F.dist l r
 have e:c*F.dist l r=_:=div_mul_cancel₀ _ hd.ne'
 apply le_of_forall_pos_lt_add
 intro ε hε
 obtain ⟨s,f,_,h,step⟩:=bid F t (not_not.mp ht) q l r z c hε
 refine h.trans_le (add_le_add ?_ le_rfl)
 cases s
 · have h:=step z l (z q) (by simp only [side_false,TF.dist_self,hl,hr]; linarith)
   rw [same,side_false,hl,mul_left_comm c a,e] at h
   linarith
 · have h:=step z r (z q) (by simp only [side_true,TF.dist_self,hl,hr]; linarith)
   rw [same,side_true,hr,neg_mul,mul_left_comm c,e] at h
   linarith
private def corners (q:Q) (x y:Q → P) (a b:ℝ) (f:(Q → P) → ℝ):=
 (1-a-b)*f x+(a-b)*f y +
  b*(f (slot q x (y q))+f (slot q y (x q)))
private def Good (q:Q) (x y z:Q → P) (a b:ℝ):Prop:=
 ∀ t,cost F t z≤corners q x y a b (cost F t)
private lemma corners_bid {q:Q} {x y z:Q → P} {a b:ℝ}
  (h:Good F q x y z a b) {f} (hf:Bid F f):
  f z≤corners q x y a b f:=by
 obtain ⟨t,r,d,hr,e⟩:=hf
 rw [e]
 apply (add_le_add (mul_le_mul_of_nonneg_left (h t) hr.le) le_rfl).trans_eq
 unfold corners
 simp_rw [e]
 ring
private lemma halve {q:Q} {x y z:Q → P} {a b:ℝ}
  (hd:0<F.dist (x q) (y q))
  (hb:0≤b) (hb₁:b≤1-a) (hb₂:b≤a)
  (h:Good F q x y z a b):
  Good F q x y z a (b/2):=by
 intro t
 by_cases ht : ¬ t.NZ
 · simp [corners,cost_null F ht]
 let X:=slot q x (y q)
 let Y:=slot q y (x q)
 let g:=cost F t
 let c:=((g X-g x)+(g y-g Y))/2/F.dist (x q) (y q)
 have e:c*F.dist (x q) (y q)=_:=div_mul_cancel₀ _ hd.ne'
 apply le_of_forall_pos_lt_add
 intro ε hε
 obtain ⟨s,f,hf,hz,step⟩:=bid F t (not_not.mp ht) q (x q) (y q) z c hε
 refine hz.trans_le (add_le_add ((corners_bid F h hf).trans ?_) le_rfl)
 have left (w):f (slot q w (x q))≤g (slot q w (x q)):=by
  simpa using step w (x q) (x q) (by cases s <;> simp [F.dist_comm (y q) (x q)])
 have right (w):f (slot q w (y q))≤g (slot q w (y q)):=by
  simpa using step w (y q) (y q) (by cases s <;> simp)
 have hx:f x≤g x:=by simpa using left x
 have hy:f y≤g y:=by simpa using right y
 have pair:f X+f Y≤(g X+g Y+g x+g y)/2:=by
  cases s
  · have p:=step x (x q) (y q) (by simp)
    rw [same,side_false,e] at p
    change f X≤g x+_ at p
    linarith only [p,show f Y≤g Y from left y]
  · have p:=step y (y q) (x q) (by simp [F.dist_comm (y q) (x q)])
    rw [same,side_true,F.dist_comm (y q),neg_mul,e] at p
    change f Y≤g y+_ at p
    linarith only [p,show f X≤g X from right x]
 apply (add_le_add (add_le_add
  (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb₁))
  (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb₂)))
   (mul_le_mul_of_nonneg_left pair hb)).trans_eq
 simp only [corners,X,Y,g]
 ring
private lemma halve_limit {q:Q} {x y z:Q → P} {a:ℝ}
  (hd:0<F.dist (x q) (y q))
  (ha:a∈Icc (0:ℝ) 1)
  (h:Good F q x y z a (a*(1-a))):
  Good F q x y z a 0:=by
 let b:=a*(1-a)
 have hb:0≤b:=mul_nonneg ha.1 (sub_nonneg.mpr ha.2)
 have all (n:ℕ):Good F q x y z a (b/2^n):=by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ,show b/(2^n*2)=b/2^n/2 by ring]
    have hb':=div_le_self hb (one_le_pow₀ (n:=n) (show (1:ℝ)≤2 by norm_num))
    exact halve F hd (by positivity)
     (hb'.trans (by unfold b; nlinarith [sq_nonneg (1-a)]))
     (hb'.trans (by unfold b; nlinarith [sq_nonneg a])) ih
 intro t
 have cont:Continuous (fun v => corners q x y a v (cost F t)):=by
  unfold corners
  fun_prop
 exact ge_of_tendsto' ((cont.tendsto 0).comp (tendsto_const_nhds.div_atTop
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))) (fun n => all n t)
private lemma joint (s:Finset Q) (x y z:Q → P)
  {a:ℝ} (ha:a∈Icc (0:ℝ) 1)
  (hx : ∀ p,F.dist (x p) (z p)=a*F.dist (x p) (y p))
  (hy : ∀ p,F.dist (y p) (z p)=(1-a)*F.dist (x p) (y p))
  (hs : ∀ p∉s,F.dist (x p) (y p)=0):
  ∀ t,cost F t z≤(1-a)*cost F t x+a*cost F t y:=by
 induction s using Finset.induction generalizing x y z with
 | empty =>
   intro t
   simp only [Finset.notMem_empty] at hs
   rw [cost_eq F (x:=x) (y:=z) (by simp [hx,hs]),
     cost_eq F (x:=y) (y:=z) (by simp [hy,hs])]
   exact le_of_eq (by ring)
 | @insert q s _ ih =>
   have rest (p:Q) (hne:p≠q) (hp:p∉s):=hs p (by simp [hne,hp])
   rcases (F.dist_nonneg (x q) (y q)).eq_or_lt with hd|hd
   · exact ih x y z hx hy (by
      intro p hp
      by_cases h:p=q
      · rw [h,← hd]
      · exact rest p h hp)
   suffices init:Good F q x y z a (a*(1-a)) from
    fun t => by simpa [corners] using halve_limit F hd ha init t
   intro t
   have edge (r):=ih (slot q x r) (slot q y r) (slot q z r)
    (by intro p; by_cases h:p=q; simp [h]; simp [elsewhere h,hx])
    (by intro p; by_cases h:p=q; simp [h]; simp [elsewhere h,hy])
    (by intro p hp; by_cases h:p=q; simp [h]; simp [elsewhere h,rest p h hp]) t
   apply (one F t q z (x q) (y q) a (hx q) (hy q) hd).trans
   apply (add_le_add (mul_le_mul_of_nonneg_left (edge (x q)) (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left (edge (y q)) ha.1)).trans_eq
   rw [same,same]
   unfold corners
   ring
end
lemma convex (F:TF P K) (t:Ten Q K) (x y z:Q → P)
  {r:ℝ} (hr:r∈Icc (0:ℝ) 1)
  (hx : ∀ q,F.dist (x q) (z q)≤r*F.dist (x q) (y q))
  (hy : ∀ q,F.dist (z q) (y q)≤(1-r)*F.dist (x q) (y q)):
  F.real (t.push z)≤(1-r)*F.real (t.push x)+r*F.real (t.push y):=by
 have eq (p):F.dist (x p) (z p)=r*F.dist (x p) (y p) ∧
   F.dist (y p) (z p)=(1-r)*F.dist (x p) (y p):=by
  rw [F.dist_comm (y p)]
  constructor <;> linarith only [hx p,hy p,F.dist_triangle (x p) (z p) (y p)]
 let clip (w:Q → P) (p):=if p∈t.support then w p else z p
 have same (w):cost F (t.push Sum.inl) (clip w)=F.real (t.push w):=by
  unfold cost
  rw [Ten.push_push]
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact (F.abs_real_push_sub t t.on_support (clip w) w).trans_eq
   (Finset.sum_eq_zero fun p hp => by simp [clip,hp])
 rw [← same, ← same, ← same]
 refine joint F t.support _ _ _ hr ?_ ?_ ?_ _
 · intro p; by_cases h:p∈t.support <;> simp [clip,h,(eq p).1]
 · intro p; by_cases h:p∈t.support <;> simp [clip,h,(eq p).2]
 · intro p hp; simp [clip,hp]
lemma crossing [PseudoMetricSpace P] (F:TF P K) (h:F.Realizes):
  CAT.CrossingIneq P:=by
 unfold TF.Realizes at h
 intro t u p q ht hu hp hq hc x x' y y' a b c d
 simpa only [h] using price_crossing F x x' y y' a b c d ht hu hp hq hc
end CrossingImpl
end CurveBSD.BSD.Flat
end
section
private alias continuousProjectionTF:=continuous_apply
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
open Filter Filter Topology Set CAT
variable [Field K]
namespace TF
lemma convex (F:TF P K) (t:Ten Q K) (x y z:Q → P)
  {r:ℝ} (hr:r∈Icc (0:ℝ) 1)
  (hx : ∀ q,F.dist (x q) (z q)≤r*F.dist (x q) (y q))
  (hy : ∀ q,F.dist (z q) (y q)≤(1-r)*F.dist (x q) (y q)):
  F.real (t.push z)≤(1-r)*F.real (t.push x)+r*F.real (t.push y):=by
 exact CrossingImpl.convex F t x y z hr hx hy
def Between (F:TF P K) (r:ℝ) (x y z:P):Prop:=
 F.dist x z≤r*F.dist x y∧F.dist z y≤(1-r)*F.dist x y
lemma convex_of_between (F:TF P K) (t:Ten Q K) {x y z:Q → P}
  {r} (hr:r∈Icc (0:ℝ) 1) (h : ∀ q,F.Between r (x q) (y q) (z q)):
  F.real (t.push z)≤(1-r)*F.real (t.push x)+r*F.real (t.push y):=
 F.convex t x y z hr (fun q => (h q).1) (fun q => (h q).2)
lemma dist_convex (F:TF P K) {x y z x' y' z':P}
  {r} (hr:r∈Icc (0:ℝ) 1) (h:F.Between r x y z) (h':F.Between r x' y' z'):
  F.dist z z'≤(1-r)*F.dist x x'+r*F.dist y y':=by
 let f (p q:P) (i:Bool):P:=cond i p q
 have e:=F.convex_of_between (Ten.wire K true false Bool)
  (x:=f x x') (y:=f y y') (z:=f z z') hr
  (by rintro (_|_); exact h'; exact h)
 unfold dist
 rw [← mul_div_assoc,← mul_div_assoc,← add_div]
 exact div_le_div_of_nonneg_right (by simpa [f] using e) log_two_pos.le
lemma width_convex [DecidableEq P] (F:TF P K) (s:Finset Q)
  {x y z:Q → P} {r} (hr:r∈Icc (0:ℝ) 1)
  (h : ∀ q,F.Between r (x q) (y q) (z q)):
  F.width (s.image z)≤(1-r)*F.width (s.image x)+r*F.width (s.image y):=by
 rw [← pull_width,← pull_width,← pull_width]
 unfold width
 rw [← mul_div_assoc,← mul_div_assoc,← add_div]
 exact div_le_div_of_nonneg_right (F.convex_of_between _ hr h) log_two_pos.le
lemma between_half (F:TF P K) (x y z:P):
  F.Between (1/2) x y z ↔
  F.dist x z≤F.dist x y/2∧F.dist z y≤F.dist x y/2:=by
 unfold Between
 rw [show (1:ℝ)-1/2=1/2 by norm_num,one_div_mul_eq_div]
@[simp] theorem between_self (F:TF P K) (r) (p):F.Between r p p p:=by simp [Between]
lemma pull_between (F:TF P K) (f:Q → P) (r x y z):
  (F.pull f).Between r x y z ↔ F.Between r (f x) (f y) (f z):=by simp [Between]
lemma scale_between (F:TF P K) (s) (hs:0<s) (r x y z):
  (F.scale s hs).Between r x y z ↔ F.Between r x y z:=by
 simp only [Between,scale_dist,mul_left_comm r s,mul_left_comm (1-r) s]
 simp [hs]
lemma isClosed_between (r:ℝ) (x y z:P):
  IsClosed {F:TF P K | F.Between r x y z}:=
 (isClosed_le (continuous_dist ..) ((continuous_dist ..).const_mul _)).inter
  (isClosed_le (continuous_dist ..) ((continuous_dist ..).const_mul _))
namespace Realizes
section
variable [PseudoMetricSpace P] {F:TF P K} (h:F.Realizes)
include h
lemma crossing:CrossingIneq P:=by
 exact CrossingImpl.crossing F h
lemma continuous_pull:
  Continuous (fun f:Q → P => F.pull f):=by
 refine continuous_iff_continuousAt.mpr fun f => TF.tendsto_pull tendsto_const_nhds fun q => ?_
 unfold Realizes at h
 simp_rw [h]
 simpa using (((continuousProjectionTF q).dist (continuous_const (y:=f q))).tendsto f)
lemma continuous_push (t:Ten Q K):
  Continuous (fun f:Q → P => F.real (t.push f)):=
 (continuous_real t).comp h.continuous_pull
end
section
variable [MetricSpace P] {F:TF P K} (h:F.Realizes)
include h
lemma between_iff (r x y z):F.Between r x y z ↔ IsMix r x y z:=by
 unfold Realizes at h
 simp only [Between,IsMix,h]
lemma convex (t:Ten Q K) {x y z:Q → P}
  {r} (hr:r∈Icc (0:ℝ) 1) (hm : ∀ q,IsMix r (x q) (y q) (z q)):
  F.real (t.push z)≤(1-r)*F.real (t.push x)+r*F.real (t.push y):=
 F.convex_of_between t hr (fun q => (h.between_iff ..).mpr (hm q))
lemma busemann
  (hm : ∀ {r:ℝ},r∈Icc (0:ℝ) 1 → ∀ x y:P, ∃ z,IsMix r x y z):
  Busemann P where
 exists_mix:=hm
 dist_mix_mix_le hr _ _ _ _ _ _ h₁ h₂:=by
  have:=F.dist_convex hr ((h.between_iff ..).mpr h₁) ((h.between_iff ..).mpr h₂)
  unfold Realizes at h
  simpa only [h] using this
variable [Busemann P]
lemma mix_le (t:Ten Q K) (x y:Q → P) {r} (hr:r∈Icc (0:ℝ) 1):
  F.real (t.push fun q => mix r (x q) (y q)) ≤
   (1-r)*F.real (t.push x)+r*F.real (t.push y):=
 h.convex t hr (fun _ => isMix_mix hr ..)
end
end Realizes
end TF
end CurveBSD.BSD.Flat
end
section
private alias metricSymmTF:=dist_comm
namespace CurveBSD.BSD.Flat.TF
open BSD.H
variable {P Q K I J:Type} [Field K]
variable (p:TF P K)
variable {T:Type} [Fintype T]
section
variable [Finite I] {L:Layout P I}
lemma eval_sum_le_impl (s:Finset P) (hs:L.fmt.On s)
  (a:T → I → K):
  p.eval L (fun i => ∑ t,a t i)≤lse (p.width s) (fun t => p.eval L (a t)):=by
 classical
 apply p.ep_eval_cap _ _ 0
 intro n _ r c hr hc
 rw [zero_mul,WithBot.coe_zero,add_zero, ← p.ep_on_sub _ _ hr]
 let G:=(Format.pi fun _ => L.fmt).sub hr
 have hG:G.On s:=fun _ h _ _ _ => hs _ h _ _
 let b (w:Fin n → T) (i:r) := ∏ k,a (w k) (i.val k)
 refine (add_le_add_left (p.ep_on_sum_le G hG _ b (fun _ => Fintype.prod_sum _)) _).trans ?_
 rw [← lse_add, ← lse_words]
 apply lse_mono
 intro w
 rw [← p.eval_pi_impl (fun _ => L) (fun k => a (w k))]
 refine p.ep_single_gain (Layout.pi fun _ => L)
  (fun i => ∏ k,a (w k) (i k)) G Subtype.val (Format.morph_sub hr) ?_
 exact fun i => hc _ i.2
lemma ep_lse_flip {S:Type} [Finite S] (w:ℝ) (a:S → T → WithBot ℝ):
  lse w (fun s => lse w (fun t => a s t)) =
   lse w (fun t => lse w (fun s => a s t)):=by
 rw [← lse_prod w (fun i:S×T => a i.1 i.2),
   ← lse_prod w (fun i:T×S => a i.2 i.1)]
 exact lse_equiv _ _ _ (Equiv.prodComm ..) (fun _ => rfl)
lemma lse_sector_le (s:Finset P) (hn:s.Nonempty) (hs:L.fmt.On s)
  (a:T → I → K)
  (hd : ∀ x∈s, ∀ i j,L.fmt.agrees x i j →
   ∀ r t,a r i≠0 → a t j≠0 → r=t)
  (v:Set I) (hv:L.fmt.Rect v)
  (c:ℝ) (hc : ∀ i∈v,L.score i=c):
  lse (p.width s) (fun t => p.eval L (v.indicator (a t))) ≤
   p.eval L (fun i => ∑ t,a t i):=by
 let G:=L.fmt.sub hv
 have hG:G.On s:=fun _ h _ _ => hs _ h _ _
 have he (t:T):
   p.eval L (v.indicator (a t))=p.on G (fun i => a t i)+c:=by
  rw [p.ep_on_sub _ _ hv]
  exact p.ep_eval_on _ _ (fun i h => hc i (of_not_not (fun g => h (Set.indicator_of_notMem g _))))
 have key:
   p.on G (fun i => ∑ t,a t i) =
   lse (p.width s) (fun t => p.on G (fun i => a t i)):=by
  have:(fun i:v => ∑ t,a t i) = ∑ᶠ t,fun i:v => a t i:=by
   ext; simp [finsum_eq_sum_of_fintype]
  rw [this]
  exact p.finsum_eq_lse (b:=Box.of G) hn hG _
   (fun x hx _ _ _ _ ha hb e => hd x hx _ _ e _ _ ha hb)
 simp only [he,lse_add, ← key]
 exact p.ep_single_gain L (fun i => ∑ t,a t i) _ _ (Format.morph_sub hv)
  (fun i => (hc _ i.2).ge)
lemma eval_sum_impl (s:Finset P) (hn:s.Nonempty) (hs:L.fmt.On s)
  (a:T → I → K)
  (hd : ∀ x∈s, ∀ i j,L.fmt.agrees x i j →
   ∀ r t,a r i≠0 → a t j≠0 → r=t):
  p.eval L (fun i => ∑ t,a t i)=lse (p.width s) (fun t => p.eval L (a t)):=by
 classical
 refine le_antisymm (p.eval_sum_le_impl s hs a)
  (ep_le_of_log_loss (p.width s*Nat.card I) (Nat.zero_lt_succ 0) ?_)
 intro n _ _
 let M:=Layout.pi (fun _:Fin n => L)
 have hM:M.fmt.On s:=Format.pi_on fun _ => hs
 let b (w:Fin n → T) (i:Fin n → I) := ∏ k,a (w k) (i k)
 let:=Fintype.ofFinite (Stamps L.fmt n)
 rw [← lse_words]
 have hsplit (w:Fin n → T):
   ∑ k,p.eval L (a (w k)) ≤
    lse (p.width s) (fun c:Stamps L.fmt n => p.eval M ((ep_fiber L.fmt c).indicator (b w))):=by
  calc
   _=p.eval M (b w):=(p.eval_pi_impl (fun _ => L) (fun k => a (w k))).symm
   _=p.eval M (fun i => ∑ c,(ep_fiber L.fmt c).indicator (b w) i):=
    congrArg _ (funext (ep_fiber_sum L.fmt _))
   _≤_:=p.eval_sum_le_impl s hM _
 refine (lse_mono _ hsplit).trans ?_
 rw [ep_lse_flip]
 apply lse_stamps_le _ (p.width_nonneg s)
 intro c
 refine (p.lse_sector_le s hn hM b ?_ _ (ep_fiber_rect L.fmt c) (M.score c.out)
  (fun i hi => ep_same_fiber hi (show c.out∈ep_fiber L.fmt c from c.out_eq) L.sep)).trans ?_
 · intro x hx i j e r t hi hj
   exact funext fun k => hd x hx _ _ (e k) _ _
    (Finset.prod_ne_zero_iff.mp hi k (Finset.mem_univ k))
    (Finset.prod_ne_zero_iff.mp hj k (Finset.mem_univ k))
 · have hsum:=p.eval_pi_impl (fun _:Fin n => L) (fun _ i => ∑ t,a t i)
   simp only [Fintype.prod_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hsum
   exact hsum.le
lemma ep_eval_singleton [DecidableEq I] (L:Layout P I) (i:I):
  p.eval L (fun j => if i=j then 1 else 0) = ↑(L.score i):=by
 apply le_antisymm
 · let F:=Format.tiny P Unit
   have h:p.eval (F.layout (L.score i)) (fun _ => 1) = ↑(L.score i):=by
    rw [eval_const_impl]
    change p (Ten.scalar 1)+_=_
    simp
   rw [← h]
   refine (p.eval_kernel_impl (F.layout (L.score i)) (fun _ => 1) _ _ (δ:=0)
    (fun _ j => if i=j then 1 else 0) ?_ ?_ ?_).trans (by simp)
   · exact Format.Sep.delta _ _ (Format.morph_const _) Format.morph_snd
   · intro _ j
     by_cases e:i=j <;> simp [e]
   · simp [finsum_eq_sum_of_fintype]
 · simpa using p.entry_le_eval_impl L (fun j => if i=j then 1 else 0) i
lemma eval_wire_impl [DecidableEq I] (x y:P) (c d:I → ℝ):
  p.eval ((Layout.leg x c).prod (Layout.leg y d))
   (fun i => if i.1=i.2 then 1 else 0) =
  lse (p.dist x y) (fun i => ↑(c i+d i)):=by
 classical
 let:=Fintype.ofFinite I
 have he:(fun i:I×I => if i.1=i.2 then (1:K) else 0) =
   (fun i:I×I => ∑ t,if (t,t)=i then (1:K) else 0):=by
  ext ⟨r,t⟩
  simp [ite_and]
 rw [he,p.eval_sum_impl {x,y} (by simp) _ (fun t i => if (t,t)=i then 1 else 0)]
 · simp only [width_pair,ep_eval_singleton]; rfl
 · intro z hz i j e r t hi hj
   simp at hi hj
   subst i j
   simp at hz
   rcases hz with rfl | rfl
   · exact e.1 rfl
   · exact e.2 rfl
 · exact (Format.leg_on (by simp) _).prod (Format.leg_on (by simp) _)
end
section
variable [PseudoMetricSpace P] (hp:p.Realizes) {u:ℝ} (hu:u∈Set.Icc (0:ℝ) 1)
include hp hu
lemma pull_interp_on [Finite I] (F:Format (Ride P u) I) (a:I → K):
  (p.pull Ride.z).on F a ≤
   wbScale (1-u) ((p.pull Ride.x).on F a)+wbScale u ((p.pull Ride.y).on F a):=by
 unfold TF.on
 simp only [pull_apply]
 by_cases h:(Ten.of F a).NZ
 · rw [← p.coe_real (by simpa:((Ten.of F a).push Ride.z).NZ),
    ← p.coe_real (by simpa:((Ten.of F a).push Ride.x).NZ),
    ← p.coe_real (by simpa:((Ten.of F a).push Ride.y).NZ),
    wbScale_coe,wbScale_coe, ← WithBot.coe_add,WithBot.coe_le_coe]
   refine p.convex _ _ _ _ hu (fun r => ?_) (fun r => ?_)
   · rw [hp,hp,r.step.1]
   · rw [hp,hp,metricSymmTF,r.step.2]
 · rw [(p.eq_bot_iff _).mpr (by simpa)]
   exact bot_le
variable (F:Format (Ride P u) I) {x y z:I → ℝ}
 (hx:F.ASep x) (hy:F.ASep y) (hz:F.ASep z)
 (h : ∀ i,z i=(1-u)*x i+u*y i)
include h
lemma pull_interp_eval [Finite I] (a:I → K):
  (p.pull Ride.z).eval ⟨F,z,hz⟩ a ≤
   wbScale (1-u) ((p.pull Ride.x).eval ⟨F,x,hx⟩ a) +
   wbScale u ((p.pull Ride.y).eval ⟨F,y,hy⟩ a):=by
 apply eval_homog
 intro n _ J _ G f i hf hs _
 have ha:=wbScale_mono (sub_nonneg.mpr hu.2)
  ((p.pull Ride.x).trial_fin ⟨F,x,hx⟩ a f hf (fun j => (hs j hx).ge))
 have hb:=wbScale_mono hu.1
  ((p.pull Ride.y).trial_fin ⟨F,y,hy⟩ a f hf (fun j => (hs j hy).ge))
 rw [smul_add, ← ep_scale_nsmul, ← ep_scale_nsmul]
 refine le_trans ?_ (add_le_add ha hb)
 rw [wbScale_add,wbScale_add,wbScale_coe,wbScale_coe,add_add_add_comm, ← WithBot.coe_add]
 exact add_le_add (p.pull_interp_on hp hu _ _)
  (by simp [h,Finset.sum_add_distrib,Finset.mul_sum])
lemma pull_interp_price (a:I → K):
  (p.pull Ride.z).price ⟨F,z,hz⟩ a ≤
   ↑(1-u)*(p.pull Ride.x).price ⟨F,x,hx⟩ a +
   u*(p.pull Ride.y).price ⟨F,y,hy⟩ a:=by
 apply price_le
 intro s _ hs
 have hle:=p.pull_interp_eval hp hu (F.sub hs) (hx.comp _ (Format.morph_sub hs))
  (hy.comp _ (Format.morph_sub hs)) (hz.comp _ (Format.morph_sub hs))
  (fun _ => h _) (fun i => a i)
 refine (wbIncl.monotone hle).trans ?_
 rw [wbIncl_add]
 apply add_le_add
 · exact (ep_wbIncl_scale_le _).trans (mul_le_mul_of_nonneg_left
    (eval_sub_le_price _ ⟨F,x,hx⟩ a hs) (by exact_mod_cast sub_nonneg.mpr hu.2))
 · exact (ep_wbIncl_scale_le _).trans (mul_le_mul_of_nonneg_left
    (eval_sub_le_price _ ⟨F,y,hy⟩ a hs) (by exact_mod_cast hu.1))
end
variable [PseudoMetricSpace P] (hp:p.Realizes) {u:ℝ} (hu:u∈Set.Icc (0:ℝ) 1)
 {L M N:Layout P I}
include hp hu
lemma price_interp_impl (h:Layout.Interp u L M N) (a:I → K):
  p.price N a ≤ ↑(1-u)*p.price L a+u*p.price M a:=by
 cases L; cases M; cases N
 obtain ⟨⟨F,rfl,rfl,rfl,hx,hy,hz⟩,he⟩:=h
 have:=p.pull_interp_price hp hu F hx hy hz he a
 rw [price_pull_impl,price_pull_impl,price_pull_impl] at this
 exact this
end CurveBSD.BSD.Flat.TF
end
namespace CurveBSD.BSD.Flat.TF
open BSD.H
variable {P Q K I J:Type} [Field K]
section
variable [Finite I] [Finite J] (p:TF P K)
variable (L:Layout P I) (M:Layout P J) (a:I → K) (b:J → K)
@[simp] theorem eval_eq_bot:p.eval L a=⊥ ↔ a=0:=by
 apply eval_eq_bot_impl
@[simp] theorem eval_zero:p.eval L 0=⊥:=
 (eval_eq_bot ..).mpr rfl
@[simp] theorem eval_const (F:Format P I) (c:ℝ):
  p.eval (F.layout c) a=p.on F a+c:=by
 apply eval_const_impl
@[simp] theorem eval_shift (c:ℝ):
  p.eval (L.shift c) a=p.eval L a+c:=by
 apply eval_shift_impl
variable {L M a b}
lemma eval_kernel {δ:ℝ} (k:I → J → K)
  (hs:(L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(δ+L.score i-M.score j))
  (hb : ∀ j,b j = ∑ᶠ i,a i*k i j):
  p.eval M b≤p.eval L a+δ:=by
 apply eval_kernel_impl <;> assumption
section
variable {T:Type} [Fintype T]
lemma eval_sum (s:Finset P) (hn:s.Nonempty) (hs:L.fmt.On s)
  (a:T → I → K)
  (hd : ∀ x∈s, ∀ i j,L.fmt.agrees x i j →
   ∀ r t,a r i≠0 → a t j≠0 → r=t):
  p.eval L (fun i => ∑ t,a t i)=lse (p.width s) (fun t => p.eval L (a t)):=by
 apply eval_sum_impl <;> assumption
end
lemma eval_wire [DecidableEq I] (x y:P) (c d:I → ℝ):
  p.eval ((Layout.leg x c).prod (Layout.leg y d))
   (fun i => if i.1=i.2 then 1 else 0) =
  lse (p.dist x y) (fun i => ↑(c i+d i)):=by
 apply eval_wire_impl
end
variable (p:TF P K)
variable (L:Layout P I) (M:Layout P J) (a:I → K) (b:J → K)
lemma price_eq_eval [Finite I]:
  p.price L a=wbIncl (p.eval L a):=by
 apply price_eq_eval_impl
@[simp] theorem price_eq_bot:p.price L a=⊥ ↔ a=0:=by
 apply price_eq_bot_impl
@[simp] theorem price_zero:p.price L 0=⊥:=
 (price_eq_bot ..).mpr rfl
lemma entry_le_price (i):
  wbIncl (p.logVal (a i))+L.score i≤p.price L a:=by
 apply entry_le_price_impl
lemma price_tiny [Subsingleton I] (c:ℝ) (i:I):
  p.price (Layout.tiny P I c) a=wbIncl (p.logVal (a i))+c:=by
 apply price_tiny_impl
@[simp] theorem price_shift (c:ℝ):
  p.price (L.shift c) a=p.price L a+c:=by
 apply price_shift_impl
lemma price_prod:
  p.price (L.prod M) (fun x => a x.1*b x.2)=p.price L a+p.price M b:=by
 apply price_prod_impl
lemma price_pi {T:Type} [Fintype T] {ι:T → Type}
  (L : ∀ t,Layout P (ι t)) (a : ∀ t,ι t → K):
  p.price (Layout.pi L) (fun x => ∏ t,a t (x t)) = ∑ t,p.price (L t) (a t):=by
 apply price_pi_impl
lemma price_pull (f:Q → P) (L:Layout Q I):
  (p.pull f).price L a=p.price (L.map f) a:=by
 apply price_pull_impl
lemma price_pullCoeff {k:Type} [Field k] (f:k →+* K) (a:I → k):
  (p.pullCoeff f).price L a=p.price L (fun i => f (a i)):=by
 apply price_pullCoeff_impl
lemma price_scale (u:ℝ) (hu:0<u):
  (p.scale u hu).price (L.scale u) a=u*p.price L a:=by
 apply price_scale_impl
variable {L M a b}
lemma price_mono {L':Layout P I} (he:L.fmt=L'.fmt)
  (h : ∀ i,a i≠0 → L.score i≤L'.score i):
  p.price L a≤p.price L' a:=by
 apply price_mono_impl <;> assumption
lemma price_kernel {δ:ℝ} (k:I → J → K)
  (hs:(L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
  (hc : ∀ i j,p.logVal (k i j) ≤ ↑(δ+L.score i-M.score j))
  (hf : ∀ j,(Function.support (fun i => a i*k i j)).Finite)
  (hb : ∀ j,b j = ∑ᶠ i,a i*k i j):
  p.price M b≤p.price L a+δ:=by
 apply price_kernel_impl <;> assumption
lemma price_select (f:J → I) (hf:M.fmt.Morph L.fmt f)
  (hb : ∀ j,b j=a (f j))
  (hc : ∀ j,b j≠0 → M.score j≤L.score (f j)):
  p.price M b≤p.price L a:=by
 apply price_select_impl <;> assumption
lemma price_face {G:Type} [AddCommMonoid G] [LinearOrder G] [IsOrderedCancelAddMonoid G]
  (L:Layout P I) (a:I → K) (d:I → G) (c:G)
  (hd:L.fmt.ASep d) (hs : ∀ i,a i≠0 → d i≤c):
  p.price L ({i | d i=c}.indicator a)≤p.price L a:=by
 apply price_face_impl <;> assumption
lemma price_interp [PseudoMetricSpace P] (hp:p.Realizes)
  {L M N:Layout P I} {u:ℝ} (hu:u∈Set.Icc (0:ℝ) 1)
  (h:Layout.Interp u L M N) (a:I → K):
  p.price N a ≤ ↑(1-u)*p.price L a+u*p.price M a:=by
 apply price_interp_impl <;> assumption
variable (L a)
lemma exists_sector {z:ℝ} (hz:(z:EReal)<p.price L a):
  ∃ (N:Type) (_:Fintype N) (_:Nonempty N)
   (s:Set (N → I)) (_:Finite s)
   (hs:(Format.pi fun _ => L.fmt).Rect s) (i:s),
  (∀ v:I → ℝ,L.fmt.ASep v → ∀ j∈s, ∑ n,v (j n) = ∑ n,v (i.val n)) ∧
  (∏ n,a (i.val n))≠0 ∧
  (↑(Fintype.card N*z:ℝ):WithBot ℝ) <
   p.on ((Format.pi fun _ => L.fmt).sub hs) (fun j => ∏ n,a (j.val n)) +
   ↑(∑ n,L.score (i.val n)):=by
 apply exists_sector_impl; assumption
lemma sector_le {N:Type} [Fintype N]
  {s:Set (N → I)} [Finite s] (hs:(Format.pi fun _ => L.fmt).Rect s)
  {c:ℝ} (hc : ∀ j∈s,c ≤ ∑ n,L.score (j n)):
  wbIncl (p.on ((Format.pi fun _ => L.fmt).sub hs)
   (fun j => ∏ n,a (j.val n)))+c ≤
   Fintype.card N•p.price L a:=by
 apply sector_le_impl; assumption
end CurveBSD.BSD.Flat.TF
section
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
open Set Filter Filter Topology
structure ClassTF (K:Type) [Field K] where
 has:{P:Type} → TF P K → Prop
 pull {P Q:Type} {F:TF P K}:has F → ∀ f:Q → P,has (F.pull f)
 closed (P:Type):IsClosed {F:TF P K | has F}
variable [Field K]
instance:CoeFun (ClassTF K) (fun _ => {P:Type} → TF P K → Prop):=
 ⟨@ClassTF.has K _⟩
namespace ClassTF
variable (C:ClassTF K)
def all (K:Type) [Field K]:ClassTF K where
 has _:=True
 pull _ _:=trivial
 closed _:=isClosed_univ
@[simp] theorem all_has (F:TF P K):all K F:=trivial
def HasMid (F:TF P K) (x y:P):Prop:=
 ∃ G:TF (Option P) K,C G∧G.pull some=F ∧
  G.dist (some x) none≤F.dist x y/2 ∧
  G.dist none (some y)≤F.dist x y/2
def Midpoint:Prop:=
 ∀ {P:Type} [Finite P] {F:TF P K},C F → ∀ x y,C.HasMid F x y
lemma hasMid_iff (F:TF P K) (x y:P):
  C.HasMid F x y ↔ ∃ G:TF (Option P) K,C G∧G.pull some=F ∧
   G.Between (1/2) (some x) (some y) none:=by
 constructor <;> rintro ⟨G,hG,rfl,h⟩ <;>
  exact ⟨G,hG,rfl,by simpa only [TF.between_half,TF.pull_dist] using h⟩
lemma hasMid_of_zero {F:TF P K} (hF:C F) {x y} (h:F.dist x y=0):
  C.HasMid F x y:=by
 let f:Option P → P:=fun p => p.getD x
 refine ⟨_,C.pull hF f, ?_, ?_⟩
 · rw [TF.pull_pull]; exact F.pull_id
 · simp [f,h]
lemma midpoint_of_normalized
  (htriv : ∀ {P:Type} [Finite P] {F:TF P K},C F → F.Triv)
  (hscale : ∀ {P:Type} [Finite P] {F:TF P K},C F → ∀ r h,C (F.scale r h))
  (hmid : ∀ {P:Type} [Finite P] {F:TF P K},C F → F.Normalized →
   ∀ x y,C.HasMid F x y):
  C.Midpoint:=by
 intro P _ F hF x y
 rcases (F.dist_nonneg x y).eq_or_lt with h|h
 · exact C.hasMid_of_zero hF h.symm
 have hw:=h.trans_le (F.dist_le_full ..)
 obtain ⟨G,hG,he,hm⟩:=(C.hasMid_iff ..).mp (hmid (F:=F.normalize hw)
  (hscale hF _ _) (F.normalized_normalize (htriv hF) _) x y)
 exact (C.hasMid_iff ..).mpr ⟨_,hscale hG _ hw,
  by rw [TF.pull_scale,he,F.scale_normalize],(G.scale_between ..).mpr hm⟩
namespace Midpoint
inductive Tree (P:Type) where
 | base (x:P)
 | mid (x y:Tree P)
open CurveBSD.BSD.Flat.ClassTF.Midpoint.Tree
def Tree.depth:Tree P → ℕ
 | base _ => 0
 | mid x y => max x.depth y.depth+1
def Tree.leftmost:Tree P → P
 | base x => x
 | mid x _ => x.leftmost
variable {C}
private lemma finite_step (hmid:C.Midpoint)
  [Finite Q] {F:TF Q K} (hF:C F) (f:P → Q)
  (s:Finset (Tree P×Tree P)):
  ∃ (R:Type) (_:Finite R) (G:TF R K) (g:Tree P → R),C G ∧
   (G.pull g).pull base=F.pull f ∧
   ∀ x y,(x,y)∈s → G.Between (1/2) (g x) (g y) (g (mid x y)):=by
 classical
 induction s using Finset.strongInductionOn with
 | _ s ih =>
   rcases s.eq_empty_or_nonempty with rfl|hne
   · exact ⟨Q,inferInstance,F,fun x => f x.leftmost,hF,by rw [TF.pull_pull]; rfl,by simp⟩
   obtain ⟨⟨a,b⟩,hab,max⟩:=Finset.exists_max_image s
    (fun z => (mid z.1 z.2).depth) hne
   obtain ⟨R,_,G,g,hG,e,m⟩:=ih _ (Finset.erase_ssubset hab)
   obtain ⟨H,hH,he,hm⟩:=(C.hasMid_iff ..).mp (hmid hG (g a) (g b))
   let k:=fun t => if t=mid a b then none else some (g t)
   refine ⟨Option R,inferInstance,H,k,hH,?_,?_⟩
   · rw [← e,← he]
     simp [k]
   intro x y hxy
   have hd:=max _ hxy
   dsimp only at hd
   rw [Tree.depth] at hd
   have hx:x≠mid a b:=by rintro rfl; omega
   have hy:y≠mid a b:=by rintro rfl; omega
   simp only [k,ite_eq_right hx,ite_eq_right hy]
   split
   · rename_i h; cases h; exact hm
   · rename_i h
     rw [← H.pull_between,he]
     exact m _ _ (Finset.mem_erase.mpr ⟨by rintro e; cases e; contradiction,hxy⟩)
private lemma finite_approx (hmid:C.Midpoint) {F:TF P K} (hF:C F)
  (s:Finset P) (r:Finset (Tree P×Tree P)):
  ∃ (G:TF (Tree P) K) (f:P → P),C G ∧
   (∀ x∈s,f x=x)∧G.pull base=F.pull f ∧
   ∀ x y,(x,y)∈r → G.Between (1/2) x y (mid x y):=by
 classical
 obtain ⟨t,g,hg⟩ : ∃ (t:Finset P) (g:P → t), ∀ x∈s,(g x:P)=x:=by
  cases isEmpty_or_nonempty P
  · exact ⟨∅,isEmptyElim,isEmptyElim⟩
  let a:P:=Classical.ofNonempty
  exact ⟨insert a s,fun x => if h:x∈s then ⟨x,by simp [h]⟩ else ⟨a,by simp⟩,
   fun x hx => by simp [hx]⟩
 obtain ⟨_,_,G,k,hG,e,m⟩:=hmid.finite_step (C.pull hF (Subtype.val (p:=(· ∈ t)))) g r
 exact ⟨G.pull k,fun x => g x,C.pull hG k,hg,e.trans (F.pull_pull ..),
  fun x y h => (G.pull_between ..).mpr (m x y h)⟩
private lemma compact_tree {α:Type*} (u:Ultrafilter α) (g:α → TF (Tree P) K)
  (F:TF P K) (hC : ∀ i,C (g i))
  (hp:Tendsto (fun i => (g i).pull base) ↑u (𝓝 F))
  (hm : ∀ x y, ∀ᶠ i in (u:Filter α),(g i).Between (1/2) x y (mid x y)):
  ∃ G:TF (Tree P) K,C G∧G.pull base=F ∧
   ∀ x y,G.Between (1/2) x y (mid x y):=by
 have bounded (p:P) (x:Tree P):
   ∃ B, ∀ᶠ i in (u:Filter α),(g i).dist (base p) x≤B:=by
  induction x with
  | base q =>
    obtain ⟨B,hB⟩:=exists_gt (F.dist p q)
    refine ⟨B,?_⟩
    have h:=((TF.continuous_dist p q).tendsto F).comp hp
    simpa only [Function.comp_def,TF.pull_dist] using h.eventually (ge_mem_nhds hB)
  | mid x y hx hy =>
    obtain ⟨a,ha⟩:=hx
    obtain ⟨b,hb⟩:=hy
    refine ⟨(a+b)/2, ?_⟩
    filter_upwards [ha,hb,hm x y] with i hi hj e
    linarith only [hi,hj,(g i).dist_convex CAT.in_half ((g i).between_self _ (base p)) e]
 have hv (a:K) : ∃ B, ∀ᶠ i in (u:Filter α),(g i).logVal a≤B:=by
  obtain ⟨B,hB⟩:=exists_gt (F.logVal a)
  exact ⟨B,((LogVal.tendsto_iff.mp ((TF.continuous_logVal.tendsto F).comp hp)) a).eventually
   (ge_mem_nhds hB)⟩
 obtain ⟨G,hG⟩:=TF.ultralimit u g hv (fun x y => by
  let p:=x.leftmost
  obtain ⟨a,ha⟩:=bounded p x
  obtain ⟨b,hb⟩:=bounded p y
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with i hx hy
  rw [(g i).dist_comm] at hx
  exact ((g i).dist_triangle ..).trans (add_le_add hx hy))
 exact ⟨G,(C.closed _).mem_of_tendsto hG (Eventually.of_forall hC),
  tendsto_nhds_unique (((TF.continuous_pull base).tendsto G).comp hG) hp,
  fun x y => (TF.isClosed_between ..).mem_of_tendsto hG (hm x y)⟩
lemma tree (hmid:C.Midpoint) {F:TF P K} (hF:C F):
  ∃ G:TF (Tree P) K,C G∧G.pull base=F ∧
   ∀ x y,G.Between (1/2) x y (mid x y):=by
 classical
 let α:=Finset P×Finset (Tree P×Tree P)
 choose g f hg hf e hm using fun i:α => hmid.finite_approx hF i.1 i.2
 apply compact_tree (Ultrafilter.of atTop) g F hg
 · simp only [e]
   have hd (p):Tendsto (fun i => F.dist (f i p) (id p)) atTop (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (({p},∅):α)] with i hi
    rw [hf i p (hi.1 (by simp))]
    simp
   simpa using (TF.tendsto_pull tendsto_const_nhds hd).mono_left (Ultrafilter.of_le _)
 intro x y
 apply Eventually.filter_mono (Ultrafilter.of_le _)
 filter_upwards [eventually_ge_atTop ((∅,{(x,y)}):α)] with i hi
 exact hm i x y (hi.2 (by simp))
end Midpoint
end ClassTF
end CurveBSD.BSD.Flat
end
namespace CurveBSD.BSD.Flat
section
variable {P Q K J:Type} [Field K] {a b c d:Box P}
namespace LogVal
variable {l:LogVal K} {t u v w:Ten P K}
lemma finite_total_le {r:WithBot ℝ} (s:Finset J) (f:J → K)
  (h : ∀ i∈s,l (f i)≤r):
  l (∑ i∈s,f i)≤r:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi]
   exact (l.map_add_le_max ..).trans (max_le (h i (by simp))
    (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))
lemma finsum_total_le [Finite J] {r:WithBot ℝ} (f:J → K)
  (h : ∀ i,l (f i)≤r):l (∑ᶠ i,f i)≤r:=by
 let:=Fintype.ofFinite J
 rw [finsum_eq_sum_of_fintype]
 exact finite_total_le _ _ (fun i _ => h i)
def Allows (l:LogVal K) (k:Ker a b K):Prop:=
 ∀ i j,l (k.val i j)≤0
variable {k:Ker a b K}
lemma Allows.act_le (hk:l.Allows k) {x:a.I → K} {r:WithBot ℝ}
  (hx : ∀ i,l (x i)≤r) (j):l (k.act x j)≤r:=by
 rw [Ker.act_apply]
 apply finsum_total_le
 intro i
 rw [l.map_mul]
 simpa only [add_zero] using add_le_add (hx i) (hk i j)
lemma Allows.trans (hk:l.Allows k) {k':Ker b c K} (hk':l.Allows k'):
  l.Allows (k.trans k'):=fun i j => hk'.act_le (hk i) j
lemma Allows.prod (hk:l.Allows k) {k':Ker c d K} (hk':l.Allows k'):
  l.Allows (k.prod k'):=by
 intro i j
 rw [Ker.prod_val,l.map_mul]
 simpa only [add_zero] using add_le_add (hk i.1 j.1) (hk' i.2 j.2)
lemma Allows.transpose (hk:l.Allows k):
  l.Allows k.transpose:=fun i j => hk j i
lemma allows_delta (l:LogVal K) (f:a.I → b.I)
  (hf:a.fmt.Morph b.fmt f):l.Allows (Ker.delta K f hf):=by
 classical
 intro i j; simp only [Ker.delta_val]
 split <;> simp
lemma allows_id (l:LogVal K) (a:Box P):l.Allows (Ker.id a K):=
 l.allows_delta _ _
lemma allows_zero (l:LogVal K) (a b:Box P):l.Allows (0:Ker a b K):=
 fun _ _ => by simp
def Restr (l:LogVal K) (t u:Ten P K):Prop:=
 ∃ k:Ker u.toBox t.toBox K,l.Allows k∧k.act u.val=t.val
lemma Allows.restrict (hk:l.Allows k) (x:a.I → K):
  l.Restr (b.tensor (k.act x)) (a.tensor x):=⟨k,hk,rfl⟩
lemma Restr.refl (l:LogVal K) (t:Ten P K):l.Restr t t:=
 ⟨_,l.allows_id _,Ker.act_id _⟩
lemma Restr.trans (h:l.Restr t u) (g:l.Restr u v):
  l.Restr t v:=by
 obtain ⟨k,hk,he⟩:=h
 obtain ⟨k',hk',he'⟩:=g
 exact ⟨k'.trans k,hk'.trans hk,by rw [Ker.act_trans,he',he]⟩
lemma Restr.mul (h:l.Restr t u) (g:l.Restr v w):
  l.Restr (t*v) (u*w):=by
 obtain ⟨k,hk,he⟩:=h
 obtain ⟨k',hk',he'⟩:=g
 refine ⟨k.prod k',hk.prod hk',funext fun j => ?_⟩
 rw [Ker.prod_act_val,he,he']
 rfl
lemma restrict_iso (l:LogVal K) (e:t.Iso u):l.Restr t u:=
 ⟨_,(l.allows_delta _ _).transpose,e.act⟩
lemma Restr.pow (h:l.Restr t u) (n:ℕ):l.Restr (t^n) (u^n):=by
 induction n with
 | zero =>
   exact l.restrict_iso ((Ten.Iso.powZero t).trans (Ten.Iso.powZero u).symm)
 | succ n ih =>
   exact (l.restrict_iso (.powSucc ..)).trans ((ih.mul h).trans
    (l.restrict_iso (Ten.Iso.powSucc u n).symm))
lemma restrict_entry (l:LogVal K) (t:Ten P K) (i):
  l.Restr (Ten.scalar (t.val i)) t:=by
 let f:(Box.unit P).I → t.I:=fun _ => i
 have hf:(Box.unit P).fmt.Morph t.fmt f:=
  fun _ _ _ _ => t.fmt.refl _ _
 exact ⟨_,(l.allows_delta f hf).transpose,funext (Ker.transpose_delta_act f hf _)⟩
lemma restrict_of_not_nz (l:LogVal K) (ht : ¬ t.NZ) (u):
  l.Restr t u:=
 ⟨_,l.allows_zero _ _,by rw [Ker.zero_act]; exact (not_not.mp ht).symm⟩
end LogVal
lemma TF.restrict {t u:Ten P K} (F:TF P K) (h:F.logVal.Restr t u):
  F t≤F u:=by
 obtain ⟨k,hk,he⟩:=h
 simpa only [he] using F.act_le k hk u.val
namespace Envelope
open Ten.Iso in
def interchange (a b c d:Ten P K):
  (a*b*(c*d)).Iso (a*c*(b*d)):=
 let h:=((mulAssoc b c d).symm.trans ((mulComm b c).mul (.refl d))).trans (mulAssoc ..)
 ((mulAssoc ..).trans (mul (.refl a) h)).trans (mulAssoc ..).symm
structure Rate (l:LogVal K) (C:Finset P → ℝ) where
 cheap:Ten P K → ℝ → Prop
 finite (t) : ∃ r,cheap t r
 mono {t r s} : cheap t r → r ≤ s → cheap t s
 scalar (x r):cheap (Ten.scalar x) r ↔ l x≤(r:WithBot ℝ)
 restrict {t u r}:cheap u r → l.Restr t u → cheap t r
 mul {t u r s}:cheap t r → cheap u s → cheap (t*u) (r+s)
 add {t b} {x y:b.I → K} {r} (s:Finset P):Box.On b s →
  cheap (t*b.tensor x) r → cheap (t*b.tensor y) r →
  cheap (t*b.tensor (x+y)) (r+C s)
lemma Rate.ext {l:LogVal K} {C:Finset P → ℝ} {a₁ a₂:Rate l C}
  (h1:a₁.cheap=a₂.cheap):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Rate.mk.injEq]
 exact h1
namespace Rate
variable {l:LogVal K} {C:Finset P → ℝ} (R:Rate l C)
variable {t u v w:Ten P K} {r s:ℝ}
lemma iso (e:t.Iso u):R.cheap t r ↔ R.cheap u r:=
 ⟨fun h => R.restrict h (l.restrict_iso e.symm),
  fun h => R.restrict h (l.restrict_iso e)⟩
lemma assoc:R.cheap (t*u*v) r ↔ R.cheap (t*(u*v)) r:=
 R.iso (.mulAssoc ..)
lemma commute:R.cheap (t*u) r ↔ R.cheap (u*t) r:=
 R.iso (.mulComm ..)
lemma one_mul:R.cheap (1*t) r ↔ R.cheap t r:=R.iso (.oneMul ..)
lemma mul_one:R.cheap (t*1) r ↔ R.cheap t r:=R.iso (.mulOne ..)
lemma one_iff:R.cheap 1 r ↔ 0≤r:=by
 simpa using! R.scalar 1 r
lemma one:R.cheap 1 0:=R.one_iff.mpr le_rfl
lemma pow (h:R.cheap t r) (n:ℕ):R.cheap (t^n) (n*r):=by
 induction n with
 | zero => simpa using (R.iso (.powZero t)).mpr R.one
 | succ n ih =>
   rw [R.iso (.powSucc ..)]
   simpa [add_mul] using R.mul ih h
lemma forced_zero (ht : ¬ t.NZ) (r):R.cheap t r:=
 R.restrict ((R.scalar 0 r).mpr (by simp)) (l.restrict_of_not_nz ht _)
def Root:Prop:=
 ∀ ⦃t r⦄ (n:ℕ),0<n → R.cheap (t^n) (n*r) → R.cheap t r
def price (t:Ten P K):WithBot ℝ := ⨅ r:{r | R.cheap t r},(r.val:WithBot ℝ)
lemma price_le (h:R.cheap t r):R.price t≤(r:WithBot ℝ):=
 ciInf_le' _ (⟨r,h⟩:{r | R.cheap t r})
lemma le_price {x:WithBot ℝ} (h : ∀ r,R.cheap t r → x≤(r:WithBot ℝ)):
  x≤R.price t:=by
 have:Nonempty {r | R.cheap t r}:=by
  obtain ⟨r,h⟩:=R.finite t; exact ⟨r,h⟩
 exact le_ciInf fun r => h _ r.property
lemma cheap_of_price_lt (h:R.price t<(r:WithBot ℝ)):
  R.cheap t r:=by
 by_contra hn
 apply h.not_ge; apply R.le_price
 exact fun _ hx => WithBot.coe_le_coe.mpr
  (le_of_not_ge fun he => hn (R.mono hx he))
lemma le_wb {x y:WithBot ℝ}
  (h : ∀ r:ℝ,y<(r:WithBot ℝ) → x≤(r:WithBot ℝ)):x≤y:=by
 by_contra! he
 obtain ⟨b,h₁,h₂⟩:=exists_between he
 induction b
 · exact h₁.not_ge bot_le
 · exact h₂.not_ge (h _ h₁)
lemma price_le_iff:R.price t≤(r:WithBot ℝ) ↔ ∀ ε>0,R.cheap t (r+ε):=by
 refine ⟨fun h ε hε => R.cheap_of_price_lt
  (h.trans_lt (WithBot.coe_lt_coe.mpr (by linarith))),fun h =>
  le_wb fun x hx => ?_⟩
 simpa using R.price_le (h (x-r) (sub_pos.mpr (WithBot.coe_lt_coe.mp hx)))
lemma price_ne_bot:R.price t≠⊥ ↔ t.NZ:=by
 constructor
 · intro h
   by_contra ht
   apply h; apply bot_unique
   exact le_wb fun r _ => R.price_le (R.forced_zero ht r)
 · intro ht
   obtain ⟨i,hi⟩:=(Ten.nz_iff _).mp ht
   have he:l (t.val i)≤R.price t:=R.le_price fun _ h =>
    (R.scalar ..).mp (R.restrict h (l.restrict_entry t i))
   exact (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (by simpa)) he).ne'
lemma exists_price (ht:t.NZ) : ∃ r:ℝ,R.price t=(r:WithBot ℝ):=by
 have:=R.price_ne_bot.mpr ht
 generalize R.price t=x at *
 induction x
 · contradiction
 · exact ⟨_,rfl⟩
lemma price_scalar (x:K):R.price (Ten.scalar x)=l x:=
 le_antisymm (le_wb fun _ h => R.price_le ((R.scalar ..).mpr h.le))
  (R.le_price fun _ h => (R.scalar ..).mp h)
lemma price_restrict (h:l.Restr t u):R.price t≤R.price u:=
 R.le_price fun _ hu => R.price_le (R.restrict hu h)
lemma price_add (s:Finset P) (hb:b.On s) (x y:b.I → K):
  R.price (b.tensor (x+y)) ≤
   max (R.price (b.tensor x)) (R.price (b.tensor y))+C s:=by
 apply le_wb; intro r hr
 have h:max (R.price (b.tensor x)) (R.price (b.tensor y)) <
   ((r-C s:ℝ):WithBot ℝ):=by
  generalize max (R.price (b.tensor x)) (R.price (b.tensor y))=q at *
  induction q
  · simp
  · exact WithBot.coe_lt_coe.mpr (lt_sub_iff_add_lt.mpr (WithBot.coe_lt_coe.mp hr))
 obtain ⟨hx,hy⟩:=max_lt_iff.mp h
 simpa using R.price_le (R.one_mul.mp (R.add s hb
  (R.one_mul.mpr (R.cheap_of_price_lt hx)) (R.one_mul.mpr (R.cheap_of_price_lt hy))))
def Sharp (t:Ten P K) (r:ℝ):Prop:=
 R.cheap t r ∧ ∀ u y,R.cheap (t*u) y → R.cheap u (y-r)
lemma sharp_one:R.Sharp 1 0:=
 ⟨R.one,fun _ _ h => by simpa using R.one_mul.mp h⟩
namespace Sharp
variable {R}
lemma price (h:R.Sharp t r):R.price t=(r:WithBot ℝ):=by
 apply le_antisymm (R.price_le h.1)
 apply R.le_price; intro x hx
 exact WithBot.coe_le_coe.mpr (sub_nonneg.mp
  (R.one_iff.mp (h.2 _ _ (R.mul_one.mpr hx))))
lemma nz (h:R.Sharp t r):t.NZ:=
 R.price_ne_bot.mp (by rw [h.price]; simp)
lemma mul (h:R.Sharp t r) (g:R.Sharp u s):
  R.Sharp (t*u) (r+s):=by
 refine ⟨R.mul h.1 g.1,fun _ _ hz => ?_⟩
 simpa [sub_sub] using g.2 _ _ (h.2 _ _ (R.assoc.mp hz))
lemma iso (h:R.Sharp t r) (e:t.Iso u):R.Sharp u r:=
 ⟨(R.iso e).mp h.1,fun x _ hz => h.2 _ _ ((R.iso (e.mul (.refl x))).mpr hz)⟩
lemma pow (h:R.Sharp t r) (n:ℕ):R.Sharp (t^n) (n*r):=by
 induction n with
 | zero =>
   simpa using R.sharp_one.iso (Ten.Iso.powZero t).symm
 | succ n ih =>
   simpa [add_mul] using (ih.mul h).iso (Ten.Iso.powSucc t n).symm
end Sharp
def Complete:Prop := ∀ t:Ten P K,t.NZ → ∃ r,R.Sharp t r
lemma price_eq_bot_iff:R.price t=⊥ ↔ ¬ t.NZ:=by
 rw [← R.price_ne_bot,not_not]
def tf (h:R.Complete):TF P K where
 toFun:=R.price
 logVal:=l
 ne_bot_iff _:=R.price_ne_bot
 scalar:=R.price_scalar
 mul t u:=by
  by_cases ht:t.NZ
  · by_cases hu:u.NZ
    · obtain ⟨_,h₁⟩:=h t ht
      obtain ⟨_,h₂⟩:=h u hu
      rw [h₁.price,h₂.price,(h₁.mul h₂).price]
      rfl
    · rw [R.price_eq_bot_iff.mpr hu]; simp [price_eq_bot_iff,hu]
  · rw [R.price_eq_bot_iff.mpr ht]; simp [price_eq_bot_iff,ht]
 act_le _ hk _:=
  R.price_restrict ((LogVal.Allows.restrict hk) _)
 sumControl s:=⟨C s,fun _ => R.price_add s⟩
structure Exposed (F:TF P K):Prop where
 logVal:F.logVal=l
 le (t:Ten P K):F t≤R.price t
 catalyst (s:Finset (Ten P K)) {ε:ℝ}:0<ε →
  ∃ a:Ten P K,a.NZ ∧
   ∀ x∈s,R.price (a*x)≤F a+F x+(ε:WithBot ℝ)
end Rate
end Envelope
end
namespace Envelope.Rate
variable {P K:Type} [Field K] {l:LogVal K} {C:Finset P → ℝ}
 {t u v w:Ten P K} {r:ℝ}
 {R S U:Rate l C}
structure Step (R S:Rate l C):Prop where
 cheap : ∀ {t r},R.cheap t r → S.cheap t r
 sharp : ∀ {t r},R.Sharp t r → S.Sharp t r
 catalyst : ∀ f:Finset (Ten P K×ℝ),(∀ x∈f,S.cheap x.1 x.2) →
  ∀ ε>0, ∃ a r,S.Sharp a r ∧
   ∀ x∈f,R.cheap (a*x.1) (r+x.2+ε)
namespace Step
lemma refl (R:Rate l C):Step R R where
 cheap:=id
 sharp:=id
 catalyst f h ε hε:=by
  refine ⟨1,0,R.sharp_one,fun x hx =>
   R.one_mul.mpr (R.mono (h x hx) (by linarith))⟩
lemma catalyst_family (hs:Step R S) {ι:Type*} [Finite ι]
  (t:ι → Ten P K) (r:ι → ℝ) (h : ∀ i,S.cheap (t i) (r i))
  (ε:ℝ) (hε:0<ε):
  ∃ a b,S.Sharp a b ∧ ∀ i,R.cheap (a*t i) (b+r i+ε):=by
 let f:=(Set.finite_range (fun i => (t i,r i))).toFinset
 obtain ⟨a,b,ha,hb⟩:=hs.catalyst f (by
  intro x hx; simp only [f,Set.Finite.mem_toFinset] at hx
  obtain ⟨i,rfl⟩:=hx; exact h i) ε hε
 exact ⟨a,b,ha,fun i => hb (t i,r i)
  ((Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩)⟩
lemma trans (hs:Step R S) (hu:Step S U):Step R U where
 cheap h:=hu.cheap (hs.cheap h)
 sharp h:=hu.sharp (hs.sharp h)
 catalyst f h ε hε:=by
  obtain ⟨a,b,ha,hb⟩:=hu.catalyst f h _ (half_pos hε)
  obtain ⟨c,d,hc,hd⟩:=hs.catalyst_family
   (fun x:f => a*x.val.1)
   (fun x => b+x.val.2+ε/2) (fun x => hb _ x.property) _ (half_pos hε)
  refine ⟨_,_,(hu.sharp hc).mul ha, ?_⟩
  intro x hx
  exact R.mono (R.assoc.mpr (hd ⟨x,hx⟩)) (by linarith)
end Step
section Upper
variable {s:Set (Rate l C)} (hs:DirectedOn Step s) (hne:s.Nonempty)
def upper {s:Set (Rate l C)} (hs:DirectedOn Step s) (hne:s.Nonempty):
  Rate l C where
 cheap t r := ∃ R∈s,R.cheap t r
 finite t:=by
  obtain ⟨R,hR⟩:=hne; obtain ⟨r,h⟩:=R.finite t
  exact ⟨r,R,hR,h⟩
 mono:=by
  rintro _ _ _ ⟨R,hR,h⟩ hrs
  exact ⟨R,hR,R.mono h hrs⟩
 scalar x r:=by
  constructor
  · rintro ⟨R,-,h⟩; exact (R.scalar ..).mp h
  · intro h
    obtain ⟨R,hR⟩:=hne; exact ⟨R,hR,(R.scalar ..).mpr h⟩
 restrict:=by
  rintro _ _ _ ⟨R,hR,h⟩ e
  exact ⟨R,hR,R.restrict h e⟩
 mul:=by
  rintro _ _ _ _ ⟨R,hR,h⟩ ⟨S,hS,g⟩
  obtain ⟨U,hU,r,s⟩:=hs _ hR _ hS
  exact ⟨U,hU,U.mul (r.cheap h) (s.cheap g)⟩
 add:=by
  rintro _ _ _ _ _ f hb ⟨R,hR,h⟩ ⟨S,hS,g⟩
  obtain ⟨U,hU,r,s⟩:=hs _ hR _ hS
  exact ⟨U,hU,U.add f hb (r.cheap h) (s.cheap g)⟩
lemma upper_root (hr : ∀ R∈s,R.Root):(upper hs hne).Root:=by
 rintro _ _ n hn ⟨R,hR,h⟩; exact ⟨R,hR,hr R hR n hn h⟩
lemma upper_sharp (hR:R∈s) (h:R.Sharp t r):
  (upper hs hne).Sharp t r:=by
 refine ⟨⟨R,hR,h.1⟩, ?_⟩
 rintro u y ⟨S,hS,g⟩
 obtain ⟨U,hU,hr,hs⟩:=hs _ hR _ hS
 exact ⟨U,hU,(hr.sharp h).2 u y (hs.cheap g)⟩
lemma upper_fin (hR:R∈s) (f:Finset (Ten P K×ℝ))
  (h : ∀ x∈f,(upper hs hne).cheap x.1 x.2):
  ∃ S∈s,Step R S ∧ ∀ x∈f,S.cheap x.1 x.2:=by
 classical
 induction f using Finset.induction_on with
 | empty => exact ⟨R,hR,.refl _,by simp⟩
 | @insert x f _ ih =>
   obtain ⟨S,hS,rs,g⟩:=ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
   obtain ⟨T,hT,hx⟩:=h x (by simp)
   obtain ⟨U,hU,su,tu⟩:=hs _ hS _ hT
   refine ⟨U,hU,rs.trans su, ?_⟩
   intro y hy
   rcases Finset.mem_insert.mp hy with rfl|hy
   · exact tu.cheap hx
   · exact su.cheap (g y hy)
lemma step_upper (hR:R∈s):Step R (upper hs hne) where
 cheap h:=⟨R,hR,h⟩
 sharp h:=upper_sharp hs hne hR h
 catalyst f h ε hε:=by
  obtain ⟨S,hS,rs,g⟩:=upper_fin hs hne hR f h
  obtain ⟨a,b,ha,hb⟩:=rs.catalyst f g ε hε
  exact ⟨a,b,upper_sharp hs hne hS ha,hb⟩
end Upper
def closure (R:Rate l C):Rate l C where
 cheap t r:=R.price t≤(r:WithBot ℝ)
 finite t:=(R.finite t).imp fun _ => R.price_le
 mono h hrs:=h.trans (WithBot.coe_le_coe.mpr hrs)
 scalar _ _:=by rw [price_scalar]
 restrict h e:=(R.price_restrict e).trans h
 mul:=by
  intro t u r s ht hu
  rw [R.price_le_iff] at *
  intro ε hε
  exact R.mono (R.mul (ht _ (half_pos hε)) (hu _ (half_pos hε))) (by linarith)
 add:=by
  intro t b x y r f hb h g
  rw [R.price_le_iff] at h g ⊢
  intro ε hε
  exact R.mono (R.add f hb (h ε hε) (g ε hε)) (by linarith)
lemma closure_root (hR:R.Root):R.closure.Root:=by
 intro t r n hn h
 apply R.price_le_iff.mpr
 intro ε hε
 apply hR n hn
 rw [mul_add]
 exact R.price_le_iff.mp h _ (by positivity)
lemma step_closure (R:Rate l C):Step R R.closure where
 cheap:=R.price_le
 sharp:=by
  intro a r h
  refine ⟨R.price_le h.1,fun t y hy => R.price_le_iff.mpr (fun ε hε =>
   R.mono (h.2 t _ (R.price_le_iff.mp hy ε hε)) (by linarith))⟩
 catalyst f h ε hε:=by
  refine ⟨1,0,sharp_one _,fun x hx => R.one_mul.mpr ?_⟩
  rw [zero_add]
  exact R.price_le_iff.mp (h x hx) ε hε
section Stabilize
variable {z:Ten P K} {p:ℝ} (hR:R.Root)
 (h:R.cheap z p) (hp:R.price z=(p:WithBot ℝ))
include h in
lemma pad {m n:ℕ} (hm:R.cheap (z^m*t) (m*p+r)) (hle:m≤n):
  R.cheap (z^n*t) (n*p+r):=by
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hle
 rw [Nat.add_comm,R.iso ((Ten.Iso.powAdd ..).mul (.refl t)),R.assoc]
 simpa only [Nat.cast_add,add_mul,add_assoc] using R.mul (R.pow h k) hm
lemma cost0 (ht:R.cheap t r):
  R.cheap (z^(0:ℕ)*t) ((0:ℕ)*p+r):=by
 rw [R.iso ((Ten.Iso.powZero _).mul (.refl t)),R.one_mul]
 simpa
include hR hp in
lemma pow_cost (n:ℕ) (ht:R.cheap (z^n) r):n*p≤r:=by
 by_cases hn:0<n
 · have hpos:(0:ℝ)<n:=by exact_mod_cast hn
   suffices p≤r/n by rwa [mul_comm, ← le_div_iff₀ hpos]
   rw [← WithBot.coe_le_coe, ← hp]
   exact R.price_le (hR n hn (by rwa [mul_div_cancel₀ _ hpos.ne']))
 · obtain rfl:n=0:=by omega
   simpa using R.one_iff.mp ((R.iso (.powZero _)).mp ht)
lemma smul_scalar (x y:K):
  x•(Ten.scalar y:Ten P K)=Ten.scalar (x*y):=rfl
lemma sharp_scalar {x:K} (hx:l x=(r:WithBot ℝ)):
  R.Sharp (Ten.scalar x) r:=by
 have hx0:x≠0:=fun he => by simp [he] at hx
 have hinv:l x⁻¹=((-r:ℝ):WithBot ℝ):=by
  have eq:=l.map_mul x⁻¹ x
  rw [hx,inv_mul_cancel₀ hx0,l.map_one] at eq
  generalize l.toFun x⁻¹=a at *
  induction a
  · simp at eq
  · rename_i a
    have:0=a+r:=WithBot.coe_eq_coe.mp eq
    exact congrArg _ (by linarith)
 refine ⟨(R.scalar ..).mpr hx.le, ?_⟩
 intro t y ht
 have hu:=R.assoc.mpr (R.mul ((R.scalar ..).mpr hinv.le) ht)
 rw [R.iso ((Ten.Iso.scalarMul ..).mul (.refl t)),
  smul_scalar,inv_mul_cancel₀ hx0] at hu
 exact R.mono (R.one_mul.mp hu) (by linarith)
def stab {z:Ten P K} {p:ℝ} (hR:R.Root)
  (h:R.cheap z p) (hp:R.price z=(p:WithBot ℝ)):
  Rate l C where
 cheap t r := ∃ n:ℕ,R.cheap (z^n*t) (n*p+r)
 finite t:=by obtain ⟨r,ht⟩:=R.finite t; exact ⟨r,0,cost0 ht⟩
 mono:=by
  rintro t r s ⟨n,ht⟩ hrs; exact ⟨n,R.mono ht (by linarith)⟩
 scalar x r:=by
  refine ⟨?_,fun hx => ⟨0,cost0 ((R.scalar ..).mpr hx)⟩⟩
  rintro ⟨n,ht⟩
  generalize hx:l.toFun x=a
  induction a
  · exact bot_le
  · have:=pow_cost hR hp n ((sharp_scalar hx).2 _ _ (R.commute.mp ht))
    exact WithBot.coe_le_coe.mpr (by linarith)
 restrict:=by
  rintro t u r ⟨n,hu⟩ e
  exact ⟨n,R.restrict hu ((LogVal.Restr.refl _ _).mul e)⟩
 mul:=by
  rintro t u r s ⟨n,ht⟩ ⟨m,hu⟩
  refine ⟨n+m, ?_⟩
  rw [R.iso ((Ten.Iso.powAdd ..).mul (.refl _)),R.iso (interchange ..)]
  exact R.mono (R.mul ht hu) (by push_cast; linarith)
 add:=by
  rintro t b x y r f hb ⟨n,hx⟩ ⟨m,hy⟩
  refine ⟨max n m,R.assoc.mp ?_⟩
  rw [← add_assoc]
  exact R.add f hb
   (R.assoc.mpr (pad h hx (le_max_left ..)))
   (R.assoc.mpr (pad h hy (le_max_right ..)))
lemma stab_root:(stab hR h hp).Root:=by
 rintro t r n hn ⟨m,hx⟩
 refine ⟨m,hR n hn ?_⟩
 have hh := pad h hx (show m ≤ m*n by exact Nat.le_mul_of_pos_right _ hn)
 rw [R.iso ((Ten.Iso.powMul ..).mul (.refl _)), ← R.iso (.mulPow ..)] at hh
 exact R.mono hh (by push_cast; exact le_of_eq (by ring))
lemma stab_sharp:(stab hR h hp).Sharp z p:=by
 refine ⟨⟨0,cost0 h⟩, ?_⟩
 rintro t r ⟨n,ht⟩
 refine ⟨n+1, ?_⟩
 rw [R.iso ((Ten.Iso.powSucc ..).mul (.refl _)),R.assoc]
 exact R.mono ht (by push_cast; linarith)
lemma step_stab:Step R (stab hR h hp) where
 cheap hx:=⟨0,cost0 hx⟩
 sharp:=by
  intro a b ha
  refine ⟨⟨0,cost0 ha.1⟩, ?_⟩
  rintro t r ⟨n,ht⟩
  rw [← R.assoc,R.iso ((Ten.Iso.mulComm ..).mul (.refl _)),R.assoc] at ht
  exact ⟨n,R.mono (ha.2 _ _ ht) (by linarith)⟩
 catalyst f hx ε hε:=by
  choose n hn using show ∀ x:f, ∃ n:ℕ,R.cheap (z^n*x.val.1) (n*p+x.val.2)
   from fun x => hx _ x.property
  let m:=Finset.univ.sup n
  refine ⟨_,_,(stab_sharp hR h hp).pow m,?_⟩
  intro x hx
  exact R.mono (pad h (hn ⟨x,hx⟩) (show _ ≤ m from Finset.le_sup (Finset.mem_univ _)))
   (by linarith)
end Stabilize
lemma sharpen (hR:R.Root) (hp:R.price t=(r:WithBot ℝ)):
  ∃ S,Step R S∧S.Root∧S.Sharp t r:=by
 have hc:R.closure.cheap t r:=hp.le
 have he:R.closure.price t=(r:WithBot ℝ):=by
  apply le_antisymm (R.closure.price_le hc)
  exact R.closure.le_price fun _ hx => hp.ge.trans hx
 exact ⟨_,R.step_closure.trans (step_stab (closure_root hR) hc he),
  stab_root .., stab_sharp ..⟩
lemma exists_complete (hR:R.Root):
  ∃ S,Step R S∧S.Complete:=by
 let:Preorder (Rate l C):=
  { le:=Step,le_refl:=Step.refl,le_trans:=fun _ _ _ => Step.trans }
 obtain ⟨S,hS,hs,hmax⟩:=
  zorn_le_nonempty₀ {r:Rate l C | r.Root}
   (fun _ hroot hchain x hx =>
    ⟨_,upper_root hchain.directedOn ⟨x,hx⟩ (fun _ hr => hroot hr),
     fun _ hz => step_upper _ _ hz⟩)
   R hR
 refine ⟨S,hS, ?_⟩
 intro t ht
 obtain ⟨p,hp⟩:=S.exists_price ht
 obtain ⟨U,hu,hroot,hsharp⟩:=sharpen hs hp
 exact ⟨_,Step.sharp (hmax hroot hu) hsharp⟩
lemma exposed (h:Step R S) (hc:S.Complete):R.Exposed (S.tf hc) where
 logVal:=rfl
 le _:=R.le_price fun _ ht => S.price_le (h.cheap ht)
 catalyst s ε hε:=by
  classical
  let F:=S.tf hc
  have hb (x:Ten P K):S.cheap x (F.real x):=by
   by_cases hx:x.NZ
   · obtain ⟨r,hr⟩:=hc x hx
     have he:=WithBot.coe_eq_coe.mp ((F.coe_real hx).trans hr.price)
     rw [he]
     exact hr.1
   · exact S.forced_zero hx _
  obtain ⟨a,b,ha,hx⟩:=h.catalyst_family (fun x:s => x.val) _
   (fun x => hb _) ε hε
  refine ⟨a,ha.nz,?_⟩
  intro x hm
  by_cases ht:x.NZ
  · change _≤S.price a+F x+_
    rw [ha.price,← F.coe_real ht]
    exact R.price_le (hx ⟨x,hm⟩)
  · rw [R.price_eq_bot_iff.mpr (by simp [ht])]
    exact bot_le
lemma attaining (hR:R.Root) (t:Ten P K):
  ∃ F:TF P K,R.Exposed F∧F t=R.price t:=by
 by_cases ht:t.NZ
 · obtain ⟨p,hp⟩:=R.exists_price ht
   obtain ⟨S,h,hs,hsharp⟩:=sharpen hR hp
   obtain ⟨U,g,hc⟩:=exists_complete hs
   exact ⟨_,exposed (h.trans g) hc,(g.sharp hsharp).price.trans hp.symm⟩
 · obtain ⟨S,h,hc⟩:=exists_complete hR
   exact ⟨_,exposed h hc,(S.price_eq_bot_iff.mpr ht).trans
    (R.price_eq_bot_iff.mpr ht).symm⟩
end Rate
section
open BSD.H
open Equiv
section
variable {P B K:Type} (b:Box P)
lemma exists_splice (x:P → b.I) (x₀:b.I):
  ∃ i, ∀ p,b.fmt.agrees p i (x p):=by
 have:Nonempty b.I:=⟨x₀⟩
 obtain ⟨i,hi⟩:=b.fmt.surject b.support.finite_toSet
  (fun p => b.fmt.coord p (x p))
 refine ⟨i,fun p => ?_⟩
 by_cases hp:p∈b.support
 · exact b.fmt.coord_eq.mp (congrFun hi ⟨p,hp⟩)
 · exact b.on_support p hp _ _
def play (g:P → Perm B) (x:B → b.I) (j:B):b.I:=
 (exists_splice b (fun p => x (g p j)) (x j)).choose
lemma play_at (g:P → Perm B) (x:B → b.I) (j:B) (p:P):
  b.fmt.agrees p (play b g x j) (x (g p j)):=
 (exists_splice b (fun p => x (g p j)) (x j)).choose_spec p
lemma play_inv (g:P → Perm B) (x:B → b.I):
  play b (fun p => (g p).symm) (play b g x)=x:=by
 funext j
 refine b.fmt.sep fun p => b.fmt.trans (play_at ..) ?_
 simpa only [apply_symm_apply] using play_at b g x ((g p).symm j) p
def playPerm (g:P → Perm B):Perm (B → b.I) where
 toFun:=play b g
 invFun:=play b (fun p => (g p).symm)
 left_inv:=play_inv b g
 right_inv:=play_inv b (fun p => (g p).symm)
lemma play_prod (c:Box P) (g:P → Perm B) (x:B → (b.prod c).I) (j):
  play (b.prod c) g x j =
   (play b g (fun j => (x j).1) j,play c g (fun j => (x j).2) j):=
 (b.prod c).fmt.sep fun p => (b.prod c).fmt.trans (play_at ..)
  ((b.prod c).fmt.symm ⟨play_at b g (fun j => (x j).1) j p,
   play_at c g (fun j => (x j).2) j p⟩)
lemma play_single (g:P → Perm B) {s} (hb:b.On s) (π:Perm B)
  (hg : ∀ p∈s,g p=π) (x:B → b.I) (j):
  play b g x j=x (π j):=by
 apply b.fmt.sep; intro p
 by_cases hp:p∈s
 · rw [← hg p hp]; exact play_at ..
 · exact hb p hp _ _
variable [Field K] [Fintype B]
lemma play_invariant (g:P → Perm B) {u:b.I → K} (hu:b.fmt.Sep u)
  (x:B → b.I):
  ∏ j,u (play b g x j) = ∏ j,u (x j):=by
 by_cases h : ∃ i₀,u i₀≠0
 · obtain ⟨i₀,h₀⟩:=h
   let f (p:P) (i:b.I):=(u i₀)⁻¹*u (b.fmt.mix {p} i i₀)
   have e:u=fun i => u i₀ * ∏ p∈b.support,f p i:=
    funext fun _ => hu.factor i₀ h₀ _ _ (fun _ hp => b.on_support _ hp _ _)
   rw [e]
   dsimp only
   rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
   congr 1
   rw [Finset.prod_comm]
   conv_rhs => rw [Finset.prod_comm]
   refine Finset.prod_congr rfl fun p _ => Fintype.prod_equiv (g p) _ _ fun j => ?_
   exact congrArg (fun i => (u i₀)⁻¹*u i)
    (b.fmt.local_shot p i₀ (play_at b g x j p))
 push Not at h
 simp [h]
variable {b} {a c:Box P}
lemma act_many {a c:B → Box P} (k : ∀ j,Ker (a j) (c j) K)
  (u : ∀ j,(a j).I → K) (y):
  (Ker.pi k).act (fun i => ∏ j,u j (i j)) y =
   ∏ j,(k j).act (u j) (y j):=by
 simpa only [finprod_eq_prod_of_fintype] using Ker.pi_act k u y
lemma act_play (g:P → Perm B) (k:Ker a c K) (u:a.I → K) (y):
  (Ker.pi (fun _:B => k)).act
    (fun x => ∏ j,u (play a g x j)) y =
   ∏ j,k.act u (play c g y j):=by
 rw [← act_many (fun _ => k) (fun _ => u) (play c g y)]
 rw [Ker.act_apply,Ker.act_apply]
 refine finsum_eq_of_bijective (play a g) (playPerm a g).bijective fun x => ?_
 rw [Ker.pi_val,Ker.pi_val,finprod_eq_prod_of_fintype,finprod_eq_prod_of_fintype]
 congr 1
 simpa only [play_prod] using
  (play_invariant (a.prod c) g k.sep (fun j => (x j,y j))).symm
lemma act_row (k:Ker a c K) (u:(b.prod a).I → K) (w:b.I) (y):
  ((Ker.id b K).prod k).act u (w,y)=k.act (fun x => u (w,x)) y:=by
 classical
 let:=Fintype.ofFinite a.I
 let:=Fintype.ofFinite b.I
 rw [Ker.act_apply,Ker.act_apply]
 change (∑ᶠ i:b.I×a.I,u i*_)=_
 rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,finsum_eq_sum_of_fintype]
 simp only [Ker.prod_val,Ker.id,Ker.delta]
 rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
 · simp
 · intro v _ hv; simp [hv]
end
structure Scene (P:Type) where
 Q:Type
 o:Q
 U:Type
 [fintype:Fintype U]
 [nonempty:Nonempty U]
 fold:U → P → Q
noncomputable instance projection783L130p1:BsdAux.TypeOf (@Scene.fintype) := @Scene.fintype
noncomputable instance projection783L130p2:BsdAux.TypeOf (@Scene.nonempty) := @Scene.nonempty
variable {P R K:Type} {page:P → R} {s:Scene P}
structure Plan (page:P → R) (s:Scene P) where
 W:Type
 [fw:Fintype W]
 [nw:Nonempty W]
 J:Type
 [fj:Fintype J]
 label:J → s.U
 B:J → Type
 [fb : ∀ j,Fintype (B j)]
 perm:W → R → (j:J) → Perm (B j)
noncomputable instance projection783L148p1:BsdAux.TypeOf (@Plan.fw) := @Plan.fw
noncomputable instance projection783L148p2:BsdAux.TypeOf (@Plan.nw) := @Plan.nw
noncomputable instance projection783L148p3:BsdAux.TypeOf (@Plan.fj) := @Plan.fj
noncomputable instance projection783L148p4:BsdAux.TypeOf (@Plan.fb) := @Plan.fb
namespace Plan
variable (A:Plan page s)
abbrev g (w:A.W) (j:A.J) (p:P):Perm (A.B j):=
 A.perm w (page p) j
abbrev f (j:A.J):P → s.Q:=s.fold (A.label j)
abbrev box (sides:A.J → Box P):Box s.Q:=
 (Box.leg s.o A.W).prod (Box.pi fun j =>
  Box.pi fun _:A.B j => (sides j).push (A.f j))
variable [Field K]
abbrev film (t:A.J → Ten P K):Ten s.Q K:=
 (A.box fun j => (t j).toBox).tensor fun x =>
  ∏ j, ∏ b,(t j).val (play (t j).toBox (A.g x.1 j) (x.2 j) b)
lemma film_val (t:A.J → Ten P K) (x):
  (A.film t).val x =
   ∏ j, ∏ b,(t j).val (play (t j).toBox (A.g x.1 j) (x.2 j) b):=
 rfl
lemma film_restrict (l:LogVal K)
  {t u:A.J → Ten P K} (h : ∀ j,l.Restr (t j) (u j)):
  l.Restr (A.film t) (A.film u):=by
 choose k hk he using h
 let d (j):=Ker.pi fun _:A.B j => (k j).push (A.f j)
 refine ⟨(Ker.id _ K).prod (Ker.pi d), ?_,funext fun ⟨w,y⟩ => ?_⟩
 · exact (l.allows_id _).prod (Ker.In.pi (G:=l.gate) fun j =>
    Ker.In.pi fun _ => hk j)
 rw [act_row,film_val]
 let x (j) (i) := ∏ b,(u j).val (play (u j).toBox (A.g w j) i b)
 refine (act_many d x y).trans (Finset.prod_congr rfl fun j _ => ?_)
 rw [← he]
 exact act_play (A.g w j) (k j) _ (y j)
lemma film_le (F:TF s.Q K) {t u:A.J → Ten P K}
  (h : ∀ j,F.logVal.Restr (t j) (u j)):F (A.film t)≤F (A.film u):=
 F.restrict (A.film_restrict _ h)
lemma film_iso (F:TF s.Q K) {t u:A.J → Ten P K}
  (e : ∀ j,(t j).Iso (u j)):F (A.film t)=F (A.film u):=
 le_antisymm
  (A.film_le F fun j => F.logVal.restrict_iso (e j))
  (A.film_le F fun j => F.logVal.restrict_iso (e j).symm)
lemma film_mul_val (t u:A.J → Ten P K) (x):
  (A.film fun j => t j*u j).val x =
   (A.film t).val (x.1,fun j b => (x.2 j b).1) *
   (A.film u).val (x.1,fun j b => (x.2 j b).2):=by
 rw [film_val,film_val,film_val, ← Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl fun j _ => ?_
 rw [← Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl fun b _ => ?_
 exact congrArg (t j*u j).val (play_prod (t j).toBox (u j).toBox _ _ _)
lemma read_le {X:Type} (F:TF X K) {t u:Ten X K}
  (f:t.I → u.I) (hf:t.fmt.Morph u.fmt f)
  (hv : ∀ i,t.val i=u.val (f i)):F t≤F u:=by
 exact le_trans (F.apply_mk_congr (b:=t.toBox) (funext hv)).le (F.read_le _ f hf)
lemma film_mul_le (F:TF s.Q K) (t u:A.J → Ten P K):
  F (A.film fun j => t j*u j)≤F (A.film t)+F (A.film u):=by
 rw [← F.mul]
 exact read_le F (fun x => ((x.1,fun j b => (x.2 j b).1),
              (x.1,fun j b => (x.2 j b).2)))
  (fun _ _ _ h =>
   ⟨⟨h.1,fun j b p e => (h.2 j b p e).1⟩,
    ⟨h.1,fun j b p e => (h.2 j b p e).2⟩⟩) (A.film_mul_val t u)
abbrev plain (t:A.J → Ten P K):Ten s.Q K:=
 Ten.pi fun j => Ten.pi fun _:A.B j => (t j).push (A.f j)
lemma film_const {s₀:Finset P} (r:R) (hs : ∀ p∈s₀,page p=r)
  {t:A.J → Ten P K} (ht : ∀ j,(t j).On s₀) (x):
  (A.film t).val x=(A.plain t).val x.2:=by
 rw [film_val]
 unfold plain
 rw [Ten.pi_val,finprod_eq_prod_of_fintype]
 refine Finset.prod_congr rfl fun j _ => ?_
 rw [Ten.pi_val,finprod_eq_prod_of_fintype]
 refine Fintype.prod_equiv (A.perm x.1 r j) _ _ fun b =>
  congrArg (t j).val (play_single _ _ (ht j) _ ?_ _ _)
 exact fun p hp => by unfold g; rw [hs p hp]
lemma film_plain (F:TF s.Q K) {t:A.J → Ten P K}
  (ht : ∀ x,(A.film t).val x=(A.plain t).val x.2):
  F (A.film t)=F (A.plain t):=
 le_antisymm
  (read_le F Prod.snd (fun _ _ _ h => h.2) ht)
  (read_le F (fun y => ((Classical.ofNonempty:A.W),y))
   (fun _ _ _ h => ⟨fun _ => rfl,h⟩) (fun y => (ht (_,y)).symm))
lemma film_mul (F:TF s.Q K) {t:A.J → Ten P K}
  (ht : ∀ x,(A.film t).val x=(A.plain t).val x.2)
  (u:A.J → Ten P K):
  F (A.film fun j => t j*u j)=F (A.plain t)+F (A.film u):=by
 apply le_antisymm
 · rw [← A.film_plain F ht]
   exact A.film_mul_le F _ _
 rw [← F.mul]
 refine read_le F (fun x => (x.2.1,fun j b => (x.1 j b,x.2.2 j b)))
  (fun _ _ _ h => ⟨h.2.1,fun j b p e => ⟨h.1 j b p e,h.2.2 j b p e⟩⟩) ?_
 intro x
 rw [Ten.mul_val,film_mul_val,ht]
abbrev twist (L:A.J → ℕ) (t:Ten P K):Ten s.Q K:=
 A.film (fun j => t^L j)
def rotate (t:A.J → Ten P K) (w:A.W):Perm (A.plain t).I:=
 Equiv.piCongrRight (fun j => playPerm (t j).toBox (A.g w j))
lemma film_rotate (t:A.J → Ten P K) (w:A.W) (x:(A.plain t).I):
  (A.film t).val (w,x)=(A.plain t).val (A.rotate t w x):=by
 unfold plain
 simp only [film_val,Ten.pi_val,finprod_eq_prod_of_fintype]
 rfl
lemma film_nz {t:A.J → Ten P K} (ht : ∀ j,(t j).NZ):(A.film t).NZ:=by
 have hn:(A.plain t).NZ:=by simp [plain,ht]
 obtain ⟨x,hx⟩:=(Ten.nz_iff _).mp hn
 let w:A.W:=Classical.ofNonempty
 refine (Ten.nz_iff _).mpr ⟨(w,(A.rotate t w).symm x), ?_⟩
 rwa [film_rotate,apply_symm_apply]
lemma twist_nz (L:A.J → ℕ) {t:Ten P K} (ht:t.NZ):(A.twist L t).NZ:=
 A.film_nz fun _ => ht.pow _
lemma twist_mul (F:TF s.Q K) (L:A.J → ℕ) (t u:Ten P K):
  F (A.twist L (t*u)) =
   F (A.film fun j => t^(L j)*u^(L j)):=
 A.film_iso F (fun _ => .mulPow ..)
lemma twist_mul_le (F:TF s.Q K) (L:A.J → ℕ) (t u:Ten P K):
  F (A.twist L (t*u))≤F (A.twist L t)+F (A.twist L u):=by
 rw [twist_mul]
 exact A.film_mul_le F (fun j => t^(L j)) (fun j => u^(L j))
end Plan
end
end CurveBSD.BSD.Flat.Envelope
section
open Filter
namespace CurveBSD
namespace BSD.Flat.Envelope.Rate
variable {P K:Type} [Field K] {l:LogVal K} {C:Finset P → ℝ}
 (R:Rate l C)
 {t u v:Ten P K} {r:ℝ}
def Asym (t:Ten P K) (r:ℝ):Prop:=
 ∃ h:ℝ, ∀ n:ℕ,R.cheap (t^n) (n*r+h)
lemma asym_of (ht:R.cheap t r):R.Asym t r:=
 ⟨0,fun n => by simpa using R.pow ht n⟩
lemma asym_mono (ht:R.Asym t r) {r'} (hle:r≤r'):
  R.Asym t r':=by
 obtain ⟨h,ht⟩:=ht
 exact ⟨h,fun n => R.mono (ht n)
  (add_le_add_left (mul_le_mul_of_nonneg_left hle (by positivity)) _)⟩
lemma asym_root {m : ℕ} (hm : 0 < m) (ht : R.Asym (t^m) (m*r)) :
  R.Asym t r:=by
 obtain ⟨b,hb⟩:=ht
 obtain ⟨x,hx⟩:=R.finite t
 refine ⟨b+m*|x-r|, ?_⟩
 suffices h : ∀ a d : ℕ, d < m →
   R.cheap (t^(m*a+d)) ((m*a+d:ℕ)*r+(b+m*|x-r|)) by
  intro n
  rw [← Nat.div_add_mod n m]
  exact h _ _ (Nat.mod_lt _ hm)
 intro a d hd
 rw [R.iso (.powAdd ..),R.iso ((Ten.Iso.powMul ..).mul (.refl _))]
 apply R.mono (R.mul (hb a) (R.pow hx d))
 push_cast
 have : (d : ℝ)*(x-r) ≤ m*|x-r| :=
  (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
   (mul_le_mul_of_nonneg_right (by exact_mod_cast hd.le) (by positivity))
 linarith
lemma asym_scalar (x:K) (r:ℝ):
  R.Asym (Ten.scalar x) r ↔ l x≤(r:WithBot ℝ):=by
 refine ⟨?_,fun h => R.asym_of ((R.scalar ..).mpr h)⟩
 rintro ⟨b,hb⟩
 generalize hx:l.toFun x=y
 induction y
 · exact bot_le
 · rename_i y
   apply WithBot.coe_le_coe.mpr
   by_contra! he
   obtain ⟨n,hn⟩:=exists_nat_gt (b/(y-r))
   have:=R.price_le (hb n)
   rw [((sharp_scalar hx).pow _).price,WithBot.coe_le_coe] at this
   linarith [(div_lt_iff₀ (by linarith:0<y-r)).mp hn]
lemma add_with (s:Finset P) {b:Box P} (hb:b.On s) {x y:b.I → K}
  (hx:R.cheap (u*(t*b.tensor x)) r)
  (hy:R.cheap (u*(t*b.tensor y)) r):
  R.cheap (u*(t*b.tensor (x+y))) (r+C s):=
 R.assoc.mp (R.add s hb (R.assoc.mpr hx) (R.assoc.mpr hy))
lemma asym_add (s:Finset P) {b:Box P} (hb:b.On s) {x y:b.I → K}
  (hx:R.Asym (t*b.tensor x) r)
  (hy:R.Asym (t*b.tensor y) r):
  R.Asym (t*b.tensor (x+y)) (r+C s):=by
 obtain ⟨d,hd⟩:=hx
 obtain ⟨e,he⟩:=hy
 let X:=t*b.tensor x
 let Y:=t*b.tensor y
 let Z:=t*b.tensor (x+y)
 suffices h : ∀ n i j:ℕ,
   R.cheap (Z^n*(X^i*Y^j)) (n*(r+C s)+((i*r+d)+(j*r+e))) by
  refine ⟨d+e,fun n => ?_⟩
  specialize h n 0 0
  have eq:(X^0*Y^0).Iso 1:=
   ((Ten.Iso.powZero X).mul (.powZero _)).trans (.oneMul _)
  rw [R.iso ((Ten.Iso.refl _).mul eq),R.mul_one] at h
  simpa using h
 intro n
 induction n with
 | zero =>
   intro i j
   rw [R.iso ((Ten.Iso.powZero _).mul (.refl _)),R.one_mul]
   simpa [X,Y] using R.mul (hd i) (he j)
 | succ n ih =>
   intro i j
   let flip (a b c:Ten P K):(a*b*c).Iso (a*c*b):=
    (.trans (.mulAssoc ..)
     (.trans (.mul (.refl _) (.mulComm ..))
      (Ten.Iso.mulAssoc ..).symm))
   rw [R.iso ((Ten.Iso.powSucc ..).mul (.refl _)),R.iso (flip ..)]
   have eq:(↑(n+1:ℕ):ℝ)*(r+C s)+((i*r+d)+(j*r+e)) =
     (n*(r+C s)+((i*r+d)+(j*r+e))+r)+C s:=by
    push_cast; ring
   rw [eq]
   apply R.add_with s hb
   · change R.cheap (_*X) _
     have eqX:((X^i*Y^j)*X).Iso (X^(i+1)*Y^j):=
      (flip ..).trans ((Ten.Iso.powSucc ..).symm.mul (.refl _))
     rw [R.assoc,R.iso ((Ten.Iso.refl _).mul eqX)]
     exact R.mono (ih (i+1) j) (by push_cast; linarith)
   · change R.cheap (_*Y) _
     have eqY:((X^i*Y^j)*Y).Iso (X^i*Y^(j+1)):=
      (.trans (.mulAssoc ..) (.mul (.refl _) (Ten.Iso.powSucc ..).symm))
     rw [R.assoc,R.iso ((Ten.Iso.refl _).mul eqY)]
     exact R.mono (ih i (j+1)) (by push_cast; linarith)
def regularize:Rate l C where
 cheap:=R.Asym
 finite t:=(R.finite t).imp fun _ => R.asym_of
 mono h e:=R.asym_mono h e
 scalar:=R.asym_scalar
 restrict:=by
  rintro t u r ⟨b,hb⟩ h
  exact ⟨b,fun n => R.restrict (hb n) (h.pow n)⟩
 mul:=by
  rintro t u r s ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨a+b,fun n => ?_⟩
  rw [R.iso (.mulPow ..)]
  exact R.mono (R.mul (ha n) (hb n)) (by linarith)
 add s hb h g:=R.asym_add s hb h g
open Filter
lemma minorant (t:Ten P K):
  ∃ F:TF P K,F.logVal=l∧(∀ u,F u≤R.price u) ∧
   ∀ r:ℝ,F t < ↑r → ∀ᶠ n:ℕ in atTop,R.cheap (t^n) (n*r):=by
 obtain ⟨F,hf,ht⟩:=attaining (R:=R.regularize)
  (fun _ _ _ hn h => R.asym_root hn h) t
 refine ⟨F,hf.logVal,fun u =>
  (hf.le u).trans (R.le_price fun _ h => R.regularize.price_le (R.asym_of h)),?_⟩
 intro r h; rw [ht] at h
 obtain ⟨z,hz,hzr⟩:=exists_between h
 induction z
 · exact False.elim (hz.not_ge bot_le)
 · rename_i z
   rw [WithBot.coe_lt_coe] at hzr
   obtain ⟨b,hb⟩:=R.regularize.cheap_of_price_lt hz
   obtain ⟨m,hm⟩:=exists_nat_gt (b/(r-z))
   filter_upwards [eventually_ge_atTop m] with n hn
   apply R.mono (hb n)
   have:b<n*(r-z):=
    (div_lt_iff₀ (by linarith)).mp (hm.trans_le (by exact_mod_cast hn))
   linarith
end BSD.Flat.Envelope.Rate
namespace BSD.Flat.Envelope
variable {P K:Type} [Field K]
structure Base (P:Type) {K:Type} [Field K] (l:LogVal K) where
 leaf:Ten P K → ℝ → Prop
 scalar (x r):leaf (Ten.scalar x) r ↔ l x≤(r:WithBot ℝ)
 restrict {t u r}:leaf u r → l.Restr t u → leaf t r
 mul {t u r s}:leaf t r → leaf u s → leaf (t*u) (r+s)
namespace Base
variable {l:LogVal K} (B:Base P l)
inductive Tree (c:ℝ) (b:Box P):(b.I → K) → ℝ → Prop
| leaf {x r}:B.leaf (b.tensor x) r → Tree c b x r
| mono {x r s} : Tree c b x r → r ≤ s → Tree c b x s
| add {x y r}:Tree c b x r → Tree c b y r → Tree c b (x+y) (r+c)
abbrev Wrap (c:ℝ) (t:Ten P K) (r:ℝ):Prop:=
 B.Tree c t.toBox t.val r
variable {c r s:ℝ} {a b:Box P} {t u:Ten P K}
lemma act {x:a.I → K} {k:Ker a b K}
  (hk:l.Allows k) (hx:B.Tree c a x r):
  B.Tree c b (k.act x) r:=by
 induction hx with
 | leaf h => exact .leaf (B.restrict h (hk.restrict _))
 | mono _ hrs ih => exact .mono ih hrs
 | add _ _ ix iy => rw [Ker.act_add]; exact .add ix iy
lemma prod {x:a.I → K} {y:b.I → K}
  (hx:B.Tree c a x r) (hy:B.Tree c b y s):
  B.Tree c (a.prod b) (fun i => x i.1*y i.2) (r+s):=by
 induction hx with
 | @leaf x r h =>
   induction hy with
   | @leaf y s g =>
     exact .leaf (B.mul h g)
   | mono _ e ih => exact .mono ih (by linarith)
   | @add y y' r' _ _ ix iy =>
     have eq:
       (fun i:(a.prod b).I => x i.1*(y+y') i.2) =
        (fun i => x i.1*y i.2)+(fun i => x i.1*y' i.2):=
      funext fun _ => mul_add ..
     rw [eq, ← add_assoc]; exact .add ix iy
 | mono _ e ih => exact .mono ih (by linarith)
 | @add x x' r _ _ ix iy =>
   have eq:
     (fun i:(a.prod b).I => (x+x') i.1*y i.2) =
      (fun i => x i.1*y i.2)+(fun i => x' i.1*y i.2):=
    funext fun _ => add_mul ..
   rw [eq,add_right_comm]; exact .add ix iy
lemma entry_le (hc:0≤c) {x:a.I → K}
  (h:B.Tree c a x r) (i):
  l (x i)≤(r:WithBot ℝ):=by
 induction h with
 | @leaf x r h =>
   exact (B.scalar ..).mp (B.restrict h (l.restrict_entry (a.tensor x) i))
 | mono _ e ih => exact ih.trans (WithBot.coe_le_coe.mpr e)
 | add _ _ ix iy =>
   exact (l.map_add_le_max ..).trans
    ((max_le ix iy).trans (WithBot.coe_le_coe.mpr (by linarith)))
open Classical in
lemma single {a:Box P} (i:a.I) (x:K):
  ∃ r,B.Tree c a (fun j => if i=j then x else 0) r:=by
 have hx : ∃ r:ℝ,l x≤(r:WithBot ℝ):=by
  generalize l.toFun x=y
  induction y
  · exact ⟨0,bot_le⟩
  · exact ⟨_,le_rfl⟩
 obtain ⟨r,hx⟩:=hx
 let f:(Box.unit P).I → a.I:=fun _ => i
 have hf:(Box.unit P).fmt.Morph a.fmt f:=fun _ _ _ _ => a.fmt.refl _ _
 refine ⟨r,.leaf (B.restrict ((B.scalar ..).mpr hx)
  ⟨_,l.allows_delta f hf,funext fun j => ?_⟩)⟩
 change _=if i=j then x else 0
 simp [Ker.act_apply,Ker.delta_val,f]
 change (∑ᶠ _:Unit,if i=j then x else 0)=_
 simp [finsum_eq_sum_of_fintype]
lemma finite (a:Box P) (x:a.I → K):
  ∃ r,B.Tree c a x r:=by
 classical
 let:=Fintype.ofFinite a.I
 let f (i j:a.I):=if i=j then x i else 0
 have eq:x = ∑ i,f i:=by ext; simp [f,Finset.sum_apply]
 rw [eq]
 generalize (Finset.univ:Finset a.I)=s
 induction s using Finset.induction_on with
 | empty =>
   rw [Finset.sum_empty]
   exact ⟨0,.leaf (B.restrict ((B.scalar 0 _).mpr (by simp))
    (l.restrict_of_not_nz (by simp [Ten.NZ]) _))⟩
 | @insert i s hi ih =>
   obtain ⟨r,h⟩:=ih
   obtain ⟨q,g⟩ : ∃ r,B.Tree c a (f i) r:=B.single i _
   rw [Finset.sum_insert hi]
   exact ⟨_,.add (.mono g (le_max_left ..)) (.mono h (le_max_right ..))⟩
def rate (c:ℝ) (hc:0≤c):
  Rate l (fun _:Finset P => c) where
 cheap:=B.Wrap c
 finite t:=B.finite _ _
 mono h e := .mono h e
 scalar _ _:=
  ⟨fun h => B.entry_le hc h (),fun h => .leaf ((B.scalar ..).mpr h)⟩
 restrict:=by
  rintro t u r h ⟨k,hk,he⟩
  simpa only [he] using B.act hk h
 mul h g:=B.prod h g
 add:=by
  intro t b x y r s _ hx hy
  have eq:
    (fun i:(t.toBox.prod b).I => t.val i.1*(x+y) i.2) =
     (fun i => t.val i.1*x i.2)+(fun i => t.val i.1*y i.2):=
   funext fun _ => mul_add ..
  change B.Tree c (t.toBox.prod b) (fun i => t.val i.1*(x+y) i.2) _
  rw [eq]
  exact .add hx hy
end Base
end BSD.Flat.Envelope
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.Flat.Envelope
open BSD.H
open Equiv
open Real
variable {P R K:Type} {page:P → R} {s:Scene P}
namespace Plan
open Fintype
variable (A:Plan page s) (L:A.J → ℕ)
def mass := ∑ j, ∑ _:A.B j,(L j:ℝ)
def bits := ∑ j, ∑ _:A.B j,(1+log (L j+1))
def penalty:=log (card A.W)+card s.U*A.bits L
lemma mass_nonneg:0≤A.mass L:=
 Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
lemma bits_nonneg:0≤A.bits L:=
 Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg zero_le_one (log_nonneg (by simp))

lemma wins:0≤log (card A.W):=
 log_nonneg (by exact_mod_cast Fintype.card_pos (α:=A.W))
lemma unit:(1:ℝ)≤card s.U:=by exact_mod_cast Fintype.card_pos (α:=s.U)
lemma penalty_ge_log:log (card A.W)≤A.penalty L:=
 le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (A.bits_nonneg L))
lemma penalty_ge:card s.U*A.bits L≤A.penalty L:=
 le_add_of_nonneg_left A.wins
lemma penalty_ge_bits:A.bits L≤A.penalty L:=
 (le_mul_of_one_le_left (A.bits_nonneg L) unit).trans (A.penalty_ge L)
lemma penalty_mono {L L':A.J → ℕ} (h : ∀ j,L j≤L' j):
  A.penalty L≤A.penalty L':=by
 unfold penalty bits
 gcongr
 exact h _
lemma short_mass {M:A.J → ℕ} (n:ℕ) (h : ∀ j,M j≤n):
  A.mass M≤n*A.penalty L:=by
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.penalty_ge_bits L)
  (Nat.cast_nonneg n))
 unfold bits
 simp only [Finset.mul_sum]
 exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun _ _ =>
  (Nat.cast_le.mpr (h j)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
   (le_add_of_nonneg_right (log_nonneg (by simp))))
variable [Field K]
lemma dispatch (F:TF P K) (t:Ten P K) (o:P) {r:ℝ}
  (h : ∀ i,F.logVal (t.val i)≤(r:WithBot ℝ))
  {D:Type} [Fintype D] (alph:D → Type) [∀ d,Finite (alph d)] (p:D → P)
  (f:t.I → (d:D) → alph d) (hf:Function.Injective f)
  (hm:t.fmt.Morph (Format.legs p) f):
  F t≤((r + ∑ d,F.dist o (p d)*log (Nat.card (alph d)):ℝ):WithBot ℝ):=by
 rw [WithBot.coe_add, ← finsum_eq_sum_of_fintype]
 refine (F.teleport (f:=Format.leg o t.I) (x:=fun _ => o) f hf
  (fun _ _ _ he _ e => by rw [he e]) hm t.val).trans (add_le_add ?_ le_rfl)
 simpa only [F.width_singleton,zero_mul,WithBot.coe_zero,add_zero] using!
  F.entry_bound (s:={o}) ((Box.leg o t.I).tensor t.val)
   (Format.leg_on (Finset.mem_singleton_self o) _) h
lemma val_prod_le (l:LogVal K) {I:Type} (s':Finset I) (x:I → K) (r:I → ℝ)
  (h : ∀ i,l (x i)≤(r i:WithBot ℝ)):
  l (∏ i∈s',x i)≤((∑ i∈s',r i:ℝ):WithBot ℝ):=by
 classical
 induction s' using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   rw [Finset.prod_insert hi,l.map_mul,Finset.sum_insert hi,WithBot.coe_add]
   exact add_le_add (h i) ih
lemma twist_entry (l:LogVal K) (t:Ten P K) {r:ℝ}
  (h : ∀ i,l (t.val i)≤(r:WithBot ℝ)) (x):
  l ((A.twist L t).val x)≤((A.mass L*r:ℝ):WithBot ℝ):=by
 unfold twist
 rw [film_val]
 simp only [mass,Finset.sum_mul]
 refine val_prod_le _ _ _ _ (fun j => val_prod_le _ _ _ _ (fun _ => ?_))
 rw [Ten.pow_val,show (L j:ℝ)*r = ∑ _:Fin (L j),r by simp]
 exact val_prod_le _ _ _ _ (fun _ => h _)
lemma transmit (F:TF s.Q K) (t:Ten P K) {r:ℝ}
  (h : ∀ i,F.logVal (t.val i)≤(r:WithBot ℝ)) {s₀} (ht:t.On s₀)
  (o:s.Q) (rad:P → ℝ) (hb : ∀ j p,p∈s₀ → F.dist o (A.f j p)≤rad p):
  F (A.twist L t) ≤
  ((A.mass L*(r + ∑ p:s₀,rad p*t.rate p) +
   F.dist o s.o*log (card A.W):ℝ):WithBot ℝ):=by
 let D:=Σ j,A.B j×Fin (L j)×s₀
 let alph (d:Option D):=d.elim A.W (fun a => t.alphabet a.2.2.2)
 let point (d:Option D):=d.elim s.o (fun a => A.f a.1 a.2.2.2)
 have : ∀ d,Finite (alph d):=by
  rintro (_|d)
  · exact inferInstanceAs (Finite A.W)
  · exact inferInstanceAs (Finite (t.alphabet d.2.2.2))
 let code (x:(A.twist L t).I):(d:Option D) → alph d
  | none => x.1
  | some d => t.coord d.2.2.2 (x.2 d.1 d.2.1 d.2.2.1)
 refine (dispatch F _ o (A.twist_entry L F.logVal t h) alph point code
  ?inj ?morph).trans (WithBot.coe_le_coe.mpr ?_)
 case inj =>
  intro x y e
  exact Prod.ext (congrFun e none) (funext fun j => funext fun b => funext fun k =>
   Format.On.inject ht (funext fun p => congrFun e (some ⟨j,b,k,p⟩)))
 case morph =>
  rintro q x y h (_ | ⟨j,b,k,p⟩) e
  · exact h.1 e
  · exact Box.coord_eq.mpr (h.2 j b p e k)
 rw [sum_option,mul_add,add_assoc,add_comm (A.mass L * ∑ p:s₀,rad p*t.rate p)]
 refine add_le_add le_rfl (add_le_add ?_ ?_)
 · simp [alph,point,Nat.card_eq_fintype_card]
 · rw [sum_sigma]
   simp only [mass,Finset.sum_mul,sum_prod_type]
   refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => ?_
   let c := ∑ p:s₀,rad p*t.rate p
   rw [show (L j:ℝ)*c = ∑ _:Fin (L j),c by simp]
   exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (hb j p p.property) (t.rate_nonneg p)
lemma single_page (F:TF s.Q K) {t:Ten P K} {s₀} (ht:t.On s₀)
  (i:R) (hs : ∀ p∈s₀,page p=i) {r:ℝ}
  (h : ∀ j,F (t.push (A.f j))=(r:WithBot ℝ)):
  F (A.twist L t)=((A.mass L*r:ℝ):WithBot ℝ) ∧
  ∀ u,F (A.twist L (t*u)) =
   ((A.mass L*r:ℝ):WithBot ℝ)+F (A.twist L u):=by
 let t' j:=t^L j
 have cost:F (A.plain t')=((A.mass L*r:ℝ):WithBot ℝ):=by
  simp only [plain,t',Ten.push_pow,F.pi,F.pow,h,finsum_eq_sum_of_fintype,
   mass,Finset.sum_mul,WithBot.coe_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [← nsmul_eq_mul,WithBot.coe_nsmul]
 have same:=A.film_const i hs (t:=t') (fun j => Box.On.pow ht _)
 rw [← cost]
 refine ⟨A.film_plain F same,fun u => ?_⟩
 rw [twist_mul]
 exact A.film_mul F same _
def blank (page:P → R) (s:Scene P):Plan page s where
 W:=Unit
 J:=Unit
 label _:=Classical.ofNonempty
 B _:=Unit
 perm _ _ _:=Equiv.refl _
open Filter Topology
lemma large (c:ℝ) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n:ℕ in atTop,c*(1+log (n+1))≤ε*n:=by
 have ht:Tendsto (fun n:ℕ => (n:ℝ)+1) atTop atTop:=
  tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
 have h₁:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop ht
 have h₂:Tendsto (fun n:ℕ => log (n+1)/((n:ℝ)+1)) atTop (𝓝 0):=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
 have h:=((h₁.add h₂).const_mul c).eventually
  (gt_mem_nhds (show c*(0+0)<ε/2 by simpa))
 filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
 change c*(1/_+_/_)<_ at hn
 rw [← add_div, ← mul_div_assoc] at hn
 refine (div_lt_iff₀ (by positivity)).mp hn |>.le.trans ?_
 nlinarith [show (1:ℝ)≤n from by exact_mod_cast hn']
lemma remove_penalty {a b c:ℝ}
  (h : ∀ (z:Plan page s) (n),z.mass n*a≤z.mass n*b+c*z.penalty n):
  a≤b:=by
 refine le_of_forall_pos_le_add fun ε hε => ?_
 obtain ⟨n,hn,hn'⟩:=((large (c*card s.U) hε).and (eventually_gt_atTop (0:ℕ))).exists
 have hb:(n:ℝ)*a≤n*b+(c*card s.U)*(1+log (n+1)):=by
  have h0:=h (blank page s) (fun _ => n)
  change (∑ _:Unit, ∑ _:Unit,(n:ℝ))*a ≤
   (∑ _:Unit, ∑ _:Unit,(n:ℝ))*b +
    c*(log (card Unit)+card s.U*(∑ _:Unit, ∑ _:Unit,(1+log ((n:ℝ)+1)))) at h0
  simpa [mul_assoc] using h0
 exact le_of_mul_le_mul_left (a:=(n:ℝ)) (by linarith) (by positivity)
lemma film_width (F:TF s.Q K) {rad:P → ℝ}
  (hb : ∀ i p,F.dist s.o (s.fold i p)≤rad p)
  {b:A.J → Box P} {s₀} (ht : ∀ j,(b j).On s₀):
  ∃ S,(A.box b).On S∧F.width S≤card s.U * ∑ p:s₀,rad p:=by
 classical
 let d (a:Option (s.U×s₀)):=a.elim s.o (fun z => s.fold z.1 z.2)
 refine ⟨Finset.univ.image d, ?_, ?_⟩
 · exact Box.On.prod
    (Format.leg_on (Finset.mem_image.mpr ⟨none,Finset.mem_univ _,rfl⟩) _)
    (Box.pi_on fun j => Box.pi_on fun _ =>
     Format.On.map (ht j) (fun p hp => Finset.mem_image.mpr
      ⟨some (A.label j,⟨p,hp⟩),Finset.mem_univ _,rfl⟩))
 · refine (F.width_image_le _ (fun _ => s.o) d).trans ?_
   have he:Finset.univ.image (fun _:Option (s.U×s₀) => s.o)={s.o}:=by
    ext; simp; exact eq_comm
   rw [he,F.width_singleton,zero_add,sum_option,show d none=s.o from rfl,
    F.dist_self,zero_add,sum_prod_type]
   trans ∑ _:s.U, ∑ p:s₀,rad p
   · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => hb i p
   · simp
end Plan
variable {D:Type 1} {scene:D → Scene P}
variable [Field K] {l:LogVal K}
structure Market (page:P → R) (scene:D → Scene P) (l:LogVal K) where
 test:(d:D) → TF (scene d).Q K → Prop
 rad:P → ℝ
 witness : ∃ d F,test d F
 val {d F}:test d F → F.logVal=l
 bound {d F}:test d F →
  ∀ i p,F.dist (scene d).o ((scene d).fold i p)≤rad p
namespace Market
variable (M:Market page scene l) {t u:Ten P K} {r r':ℝ}
lemma rad_nonneg (p:P):0≤M.rad p:=by
 obtain ⟨d,F,hF⟩:=M.witness
 exact (F.dist_nonneg ..).trans (M.bound hF Classical.ofNonempty p)
def Cheap (t:Ten P K) (r:ℝ):Prop:=
 ∃ c:ℝ,0≤c ∧ ∀ d F,M.test d F →
  ∀ (A:Plan page (scene d)) (L:A.J → ℕ),
   F (A.twist L t)≤((A.mass L*r+c*A.penalty L:ℝ):WithBot ℝ)
lemma mono (h:M.Cheap t r) (he:r≤r'):M.Cheap t r':=by
 obtain ⟨c,hc,h⟩:=h
 exact ⟨c,hc,fun d F hF A L => (h d F hF A L).trans (WithBot.coe_le_coe.mpr
  (add_le_add (mul_le_mul_of_nonneg_left he (A.mass_nonneg L)) le_rfl))⟩
lemma restrict (hu:M.Cheap u r) (h:l.Restr t u):M.Cheap t r:=by
 obtain ⟨c,hc,hu⟩:=hu
 refine ⟨c,hc,fun d F hF A L => le_trans ?_ (hu d F hF A L)⟩
 apply A.film_le F; intro
 rw [M.val hF]
 exact h.pow _
lemma mul (ht:M.Cheap t r) (hu:M.Cheap u r'):
  M.Cheap (t*u) (r+r'):=by
 obtain ⟨c,hc,ht⟩:=ht
 obtain ⟨b,hb,hu⟩:=hu
 refine ⟨c+b,add_nonneg hc hb,fun d F hF A L =>
  (A.twist_mul_le ..).trans ((add_le_add (ht d F hF A L) (hu d F hF A L)).trans ?_)⟩
 rw [← WithBot.coe_add,mul_add,add_mul,add_add_add_comm]
lemma fare {s₀:Finset P} (ht:t.On s₀)
  (h : ∀ i,l (t.val i)≤(r:WithBot ℝ)):
  M.Cheap t (r + ∑ p:s₀,M.rad p*t.rate p):=by
 refine ⟨0,le_rfl,fun d F hF A L => ?_⟩
 simpa only [F.dist_self,zero_mul] using
  A.transmit L F t (by rwa [M.val hF]) ht _ M.rad (fun _ _ _ => M.bound hF ..)
lemma finite (t:Ten P K) : ∃ r,M.Cheap t r:=by
 let g:=fun i => l (t.val i)
 obtain ⟨b,hb⟩:=(Set.finite_range g).bddAbove
 obtain ⟨r,hr⟩ : ∃ r:ℝ,b≤(r:WithBot ℝ):=by
  cases b
  · exact ⟨0,bot_le⟩
  · exact ⟨_,le_rfl⟩
 exact ⟨_,M.fare t.on_support (fun i => (hb (Set.mem_range_self i)).trans hr)⟩
lemma scalar [Nonempty P] (x:K) (r:ℝ):
  M.Cheap (Ten.scalar x) r ↔ l x≤(r:WithBot ℝ):=by
 let t:=Ten.scalar (P:=P) x
 have ht:t.On ∅ := Box.unit_on _
 constructor
 · rintro ⟨c,hc,h⟩
   obtain ⟨d,F,hF⟩:=M.witness
   cases he:l x
   · exact bot_le
   · apply WithBot.coe_le_coe.mpr
     refine Plan.remove_penalty (page:=page) (s:=scene d) (c:=c) fun A L => ?_
     have:=h d F hF A L
     rw [(A.single_page L F ht (page Classical.ofNonempty) (by simp) ?_).1] at this
     · exact WithBot.coe_le_coe.mp this
     · intro; simp [t,M.val hF,he]
 · intro h
   simpa using! M.fare ht (fun _ => h)
lemma root (n:ℕ) (hn:0<n) (h:M.Cheap (t^n) (n*r)):
  M.Cheap t r:=by
 obtain ⟨b,hb,h⟩:=h
 obtain ⟨r',c,hc,h'⟩:=M.finite t
 let D₀ := |r'-r|
 have hD:0≤D₀:=abs_nonneg _
 refine ⟨b+c+n*D₀,by positivity,fun d F hF A L => ?_⟩
 let B j:=L j/n
 let C j:=L j % n
 have hL (j):C j+n*B j=L j:=Nat.mod_add_div ..
 have hm:A.mass L=A.mass C+n*A.mass B:=by
  unfold Plan.mass
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun _ _ => by
   exact_mod_cast (hL j).symm
 have hcost:
   F (A.twist L t)≤F (A.twist C t)+F (A.twist B (t^n)):=by
  refine le_trans ?_ (A.film_mul_le F ..)
  apply le_of_eq
  refine A.film_iso F fun j =>
   (Ten.Iso.ofEq (congrArg (fun k => t^k) (hL j).symm)).trans
    ((Ten.Iso.powAdd ..).trans (.mul (.refl _) (.powMul ..)))
 refine hcost.trans ((add_le_add (h' d F hF A C) (h d F hF A B)).trans ?_)
 rw [← WithBot.coe_add,WithBot.coe_le_coe,hm]
 have h₁:A.penalty C≤A.penalty L:=
  A.penalty_mono fun _ => Nat.mod_le ..
 have h₂:A.penalty B≤A.penalty L:=
  A.penalty_mono fun _ => Nat.div_le_self ..
 have h₃:A.mass C*(r'-r)≤n*A.penalty L*D₀:=
  (mul_le_mul_of_nonneg_left (le_abs_self _) (A.mass_nonneg C)).trans
   (mul_le_mul_of_nonneg_right (A.short_mass L n (fun _ => (Nat.mod_lt _ hn).le)) hD)
 linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ hb]
end Market
end CurveBSD.BSD.Flat.Envelope
end
namespace CurveBSD.BSD.Flat.Envelope
section
open BSD.H
open Equiv
open Real
variable {P R K:Type} {page:P → R} {s:Scene P}
namespace Plan
variable (A:Plan page s) (L:A.J → ℕ)
abbrev Paint:=(j:A.J) → A.B j → Fin (L j+1)
abbrev Tile:=(j:A.J)×Fin (L j+1)
abbrev Group:=A.Paint L×(R → A.Paint L)
structure Retile where
 y:A.Paint L
 w:A.W
variable {A L}
def output (y:A.Paint L) (w:A.W) (r:R):A.Paint L:=
 fun j b => y j ((A.perm w r j).symm b)
namespace Retile
variable (m:A.Retile L)
abbrev fiber (t:A.Tile L):={b:A.B t.1 // m.y t.1 b=t.2}
open Classical in
def move (w:A.W) (r:R) (t:A.Tile L):Perm (m.fiber t):=
 if h:output m.y w=output m.y m.w then
  ((A.perm w r t.1).trans (A.perm m.w r t.1).symm).subtypeEquiv (by
   intro b
   have:=congrFun (congrFun (congrFun h r) t.1) (A.perm w r t.1 b)
   simp only [output,symm_apply_apply] at this
   exact ⟨fun a => this.symm.trans a,fun a => this.trans a⟩)
 else Equiv.refl _
lemma moved {w:A.W} (h:output m.y w=output m.y m.w)
  (r:R) (t:A.Tile L) (b:m.fiber t):
  A.perm m.w r t.1 (m.move w r t b)=A.perm w r t.1 b:=by
 rw [move,dite_eq_left h]
 exact apply_symm_apply _ _
abbrev plan:Plan page s where
 W:=A.W
 J:=A.Tile L
 label t:=A.label t.1
 B:=m.fiber
 perm:=m.move
lemma product [CommMonoid K] (f : ∀ j,A.B j → K):
  ∏ t:A.Tile L, ∏ b:m.fiber t,f t.1 b = ∏ j, ∏ b,f j b:=by
 rw [Fintype.prod_sigma]
 exact Finset.prod_congr rfl fun j _ => Fintype.prod_fiberwise (m.y j) (f j)
lemma total (f:A.J → ℝ):
  ∑ t:A.Tile L, ∑ _:m.fiber t,f t.1 = ∑ j, ∑ _:A.B j,f j:=by
 rw [Fintype.sum_sigma]
 exact Finset.sum_congr rfl fun j _ => Fintype.sum_fiberwise (m.y j) (fun _ => f j)
def len (t:m.plan.J):=L t.1
lemma mass_eq:m.plan.mass m.len=A.mass L:=
 m.total (fun j => L j)
lemma penalty_eq:m.plan.penalty m.len=A.penalty L:=
 congrArg (fun x => log (Fintype.card A.W)+Fintype.card s.U*x)
  (m.total (fun j => 1+log (L j+1)))
variable {d:A.J → Box P}
def tile (x:(A.box d).I):(m.plan.box fun t => d t.1).I:=
 (x.1,fun t b => play (d t.1) (A.g m.w t.1) (x.2 t.1) b.1)
lemma tile_morph:(A.box d).fmt.Morph (m.plan.box fun t => d t.1).fmt m.tile:=by
 intro q x y h
 refine ⟨h.1,fun t b p e => ?_⟩
 exact (d t.1).fmt.trans (play_at (d t.1) (A.g m.w t.1) (x.2 t.1) b.1 p)
  ((d t.1).fmt.trans (h.2 t.1 _ p e) ((d t.1).fmt.symm (play_at (d t.1) (A.g m.w t.1) (y.2 t.1) b.1 p)))
lemma tile_play (x:(A.box d).I) (h:output m.y x.1=output m.y m.w)
  (t:A.Tile L) (b:m.fiber t):
  play (d t.1) (m.plan.g x.1 t) ((m.tile x).2 t) b =
   play (d t.1) (A.g x.1 t.1) (x.2 t.1) b:=by
 apply (d t.1).fmt.sep; intro p
 refine (d t.1).fmt.trans (play_at ..) ?_
 refine (d t.1).fmt.trans
  (play_at (d t.1) (A.g m.w t.1) (x.2 t.1) ((m.move x.1 (page p) t) b) p) ?_
 rw [g,m.moved h]
 exact (d t.1).fmt.symm (play_at ..)
end Retile
variable [Field K]
lemma filter_read (F:TF P K) {t u:Ten P K}
  (f:t.I → u.I) (hf:t.fmt.Morph u.fmt f)
  (z:t.I → Prop) [DecidablePred z] {p:P} (hz:t.fmt.Local p z)
  (hv : ∀ i,t.val i=if z i then u.val (f i) else 0):
  F t≤F u:=by
 classical
 let c (i):=if z i then (1:K) else 0
 have hc:t.fmt.Local p c:=fun _ _ h => by simp only [c,hz h]
 let k:Ker u.toBox t.toBox K:=
  ⟨fun j i => (if j=f i then 1 else 0)*c i,
   (Format.Sep.delta _ _ Format.morph_fst (fun _ _ _ h => hf h.2)).mul hc.sep.snd⟩
 refine F.restrict ⟨k,fun j i => ?_,funext fun i => ?_⟩
 · dsimp [k,c]; split_ifs <;> simp
 · let:=Fintype.ofFinite u.I
   simp [hv,Ker.act_apply,k,c,finsum_eq_sum_of_fintype]
section
variable (A L)
variable (d:A.J → Box P)
variable (u : ∀ j,Fin (L j+1) → (d j).I → K)
open Classical in
def piece (g:A.Group L) (x:(A.box d).I):K:=
 if output g.1 x.1=g.2 then
  ∏ j, ∏ b,u j (g.1 j b) (play (d j) (A.g x.1 j) (x.2 j) b)
 else 0
lemma piece_retiled (F:TF s.Q K) (m:A.Retile L):
  F ((A.box d).tensor (A.piece L d u (m.y,output m.y m.w))) ≤
   F (m.plan.film fun t => (d t.1).tensor (u t.1 t.2)):=by
 classical
 refine filter_read F m.tile m.tile_morph (fun x => output m.y x.1=output m.y m.w)
  (p:=s.o) (fun _ _ h => by dsimp only; rw [h.1 rfl]) (fun x => ?_)
 rw [film_val]
 unfold Box.tensor
 simp only [piece]
 split
 case isFalse => rfl
 case isTrue h =>
  rw [← m.product]
  refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun b _ => ?_
  rw [b.property, ← m.tile_play x h]
  rfl
lemma piece_le (F:TF s.Q K) {C:WithBot ℝ}
  (hm : ∀ m:A.Retile L,F (m.plan.film fun t => (d t.1).tensor (u t.1 t.2))≤C)
  (g:A.Group L):
  F ((A.box d).tensor (A.piece L d u g))≤C:=by
 obtain ⟨y,v⟩:=g
 by_cases h : ∃ w,output y w=v
 · obtain ⟨w,rfl⟩:=h
   exact (A.piece_retiled L d u F ⟨y,w⟩).trans (hm _)
 · push Not at h
   rw [(F.eq_bot_iff _).mpr ?_]
   · exact bot_le
   · simp [Ten.nz_iff,Box.tensor,piece,h]
lemma film_sum [Finite R]:
  A.film (fun j => (d j).tensor (∑ i,u j i)) =
   (A.box d).tensor (∑ᶠ g,A.piece L d u g):=by
 classical
 let:=Fintype.ofFinite R
 refine congrArg (A.box d).tensor (funext fun x => ?_)
 rw [finsum_eq_sum_of_fintype,Finset.sum_apply]
 rw [Fintype.sum_prod_type]
 simp only [Box.tensor,Finset.sum_apply,Fintype.prod_sum,piece]
 simp
end
lemma cardlog_prod (X Y:Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]:
  log (Nat.card (X×Y))=log (Nat.card X)+log (Nat.card Y):=by
 rw [Nat.card_prod,Nat.cast_mul,log_mul (by exact_mod_cast Nat.card_pos.ne')
  (by exact_mod_cast Nat.card_pos.ne')]
lemma cardlog_pi {X:Type} [Fintype X] (Y:X → Type)
  [∀ i,Finite (Y i)] [∀ i,Nonempty (Y i)]:
  log (Nat.card (∀ i,Y i)) = ∑ i,log (Nat.card (Y i)):=by
 rw [Nat.card_pi,Nat.cast_prod,log_prod (fun _ _ => by exact_mod_cast Nat.card_pos.ne')]
lemma cardlog_arr (X Y:Type) [Finite X] [Finite Y] [Nonempty Y]:
  log (Nat.card (X → Y))=Nat.card X*log (Nat.card Y):=by
 let:=Fintype.ofFinite X
 rw [cardlog_pi]
 simp [Nat.card_eq_fintype_card]
variable (A L)
lemma cardlog_paint:
  log (Nat.card (A.Paint L))≤A.bits L:=by
 rw [Paint,cardlog_pi]
 refine Finset.sum_le_sum fun j _ => ?_
 rw [cardlog_pi]
 refine Finset.sum_le_sum fun b _ => ?_
 rw [Nat.card_fin,Nat.cast_add,Nat.cast_one]
 exact le_add_of_nonneg_left zero_le_one
variable [Finite R]
lemma cardlog_group:
  log (Nat.card (A.Group L))≤(1+Nat.card R)*A.bits L:=by
 rw [Group,cardlog_prod,cardlog_arr,← one_add_mul]
 exact mul_le_mul_of_nonneg_left (A.cardlog_paint L) (by positivity)
lemma retiling (F:TF s.Q K) {rad:P → ℝ} (h₀ : ∀ p,0≤rad p)
  (hb : ∀ i p,F.dist s.o (s.fold i p)≤rad p)
  {t:A.J → Ten P K} {s₀} (ht : ∀ j,(t j).On s₀)
  (u : ∀ j,Fin (L j+1) → (t j).I → K)
  (hu : ∀ j,(t j).val = ∑ i,u j i)
  {C:ℝ} (hm : ∀ m:A.Retile L,
   F (m.plan.film fun a => (t a.1).tensor (u a.1 a.2))≤(C:WithBot ℝ)):
  F (A.film t) ≤
   ((C+((1+Nat.card R) * ∑ p:s₀,rad p)*A.penalty L:ℝ):WithBot ℝ):=by
 obtain ⟨S,hS,hW⟩:=A.film_width F hb ht
 rw [show t=fun j => (t j).tensor (∑ i,u j i) from
  funext fun j => congrArg (t j).tensor (hu j),film_sum,WithBot.coe_add]
 refine (F.finsum_le hS _ (A.piece_le L _ u F hm)).trans
  (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
 refine (mul_le_mul hW (A.cardlog_group L) (log_card_nonneg _)
  ((F.width_nonneg S).trans hW)).trans ?_
 have hr:0 ≤ ∑ p:s₀,rad p:=Finset.sum_nonneg fun _ _ => h₀ _
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.penalty_ge L) (by positivity))
 exact le_of_eq (by ring)
end Plan
end
section
open BSD.H
open Equiv
open Real
variable {P R K:Type} {page:P → R} {s:Scene P}
namespace Interleave
variable [Field K] {b:Box P} {S:Finset P}
lemma sum_gate (l:LogVal K) {I:Type} [Fintype I] {t:I → Ten P K}
  {v:Ten P K} (hs:Ten.IsStack S t v)
  (hb:b.On S) (u:I → b.I → K)
  (h : ∀ i,l.Restr (b.tensor (u i)) (t i)):
  l.Restr (b.tensor (∑ i,u i)) v:=by
 obtain ⟨B,hB⟩:=hs
 choose k hk he using h
 obtain ⟨f,hf,h⟩:=B.exists_ker_stack hb l.gate k hk
 refine ⟨f,hf,?_⟩
 rw [hB,h,finsum_eq_sum_of_fintype]
 exact Finset.sum_congr rfl fun i _ => he i
variable (x:Bool → b.I → K) {n:ℕ}
def word (k:Fin (n+1)) (w:Fin n → Bool):(b^n).I → K:=
 if hist w true=k then (Ten.pi fun i => b.tensor (x (w i))).val else 0
def row (k:Fin (n+1)):(b^n).I → K := ∑ w,word x k w
lemma row_sum:
  (b.tensor (x true+x false)^n).val =
   ∑ k:Fin (n+1),row x k:=by
 unfold row
 rw [Finset.sum_comm]
 simp only [word,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
 funext i
 erw [Ten.pow_val,Finset.sum_apply]
 simpa [Ten.pi_val,finprod_eq_prod_of_fintype,Box.tensor,Fintype.sum_bool] using!
  Fintype.prod_sum (fun a:Fin n => fun g:Bool => x g (i a))
lemma restrict_row (l:LogVal K) (hS:S.Nonempty) (hb:b.On S)
  (k:Fin (n+1)):
  l.Restr ((b^n).tensor (row x k))
   (b.tensor (x true)^(k:ℕ)*b.tensor (x false)^(n-k) *
    Ten.diag K S Bool^n):=by
 let t:=b.tensor (x true)^(k:ℕ)*b.tensor (x false)^(n-k)
 have ht:t.On S:=Box.On.prod (Box.On.pow hb _) (Box.On.pow hb _)
 have hs:Ten.IsStack S (fun _:Fin n → Bool => (1:Ten P K))
   (Ten.diag K S Bool^n):=
  ((Ten.isStack_diag K hS Bool).pow n).ofIso fun _ => .piOne ..
 have h':=(hs.mul_left ht).ofIso (fun _ => .mulOne t)
 refine sum_gate l h' (Box.On.pow hb n) (word x k) (fun w => ?_)
 rw [word]
 split
 · exact l.restrict_iso (Ten.Iso.histBin (fun g => b.tensor (x g)) w k ‹_›)
 · exact l.restrict_of_not_nz (fun h => h rfl) _
variable (a:Ten P K)
open Ten.Iso in
def pair (t u:Ten P K) (k:Fin (n+1)):
  (a^n*(t^(k:ℕ)*u^(n-k))).Iso ((a*t)^(k:ℕ)*(a*u)^(n-k)):=by
 let h:=ofEq (congrArg (fun i => a^i) (show n=k+(n-k) by omega))
 exact (((h.trans (powAdd ..)).mul (.refl _)).trans (interchange ..)).trans
  ((mulPow ..).symm.mul (mulPow ..).symm)
abbrev segment (k:Fin (n+1)):Ten P K:=
 a^n*(b^n).tensor (row x k)
open Ten.Iso in
lemma restrict_segment (l:LogVal K) (hS:S.Nonempty) (hb:b.On S)
  (k:Fin (n+1)):
  l.Restr (segment x a k)
   ((a*b.tensor (x true))^(k:ℕ)*(a*b.tensor (x false))^(n-k) *
    Ten.diag K S Bool^n):=
 ((LogVal.Restr.refl l _).mul (restrict_row x l hS hb k)).trans
  (l.restrict_iso ((mulAssoc ..).symm.trans ((pair a _ _ k).mul (.refl _))))
abbrev job (n:ℕ):Ten P K:=
 a^n*b.tensor (x true+x false)^n
lemma job_sum (n:ℕ):
  (job x a n).val =
   ∑ k:Fin (n+1),((segment x a k).val:(job x a n).I → K):=by
 funext i
 erw [Finset.sum_apply,Ten.mul_val,row_sum,Finset.sum_apply,Finset.mul_sum]
 rfl
lemma film_segment (A:Plan page s) (L:A.J → ℕ)
  (k : ∀ j,Fin (L j+1)) (F:TF s.Q K) (hS:S.Nonempty) (hb:b.On S)
  {r g p q d:ℝ} (hp:0≤p) (hq:0≤q)
  (ht : ∀ n,F (A.twist n (a*b.tensor (x true))) ≤
   ((A.mass n*r+p*A.penalty n:ℝ):WithBot ℝ))
  (hf : ∀ n,F (A.twist n (a*b.tensor (x false))) ≤
   ((A.mass n*r+q*A.penalty n:ℝ):WithBot ℝ))
  (hd:F (A.twist L (Ten.diag K S Bool)) ≤
   ((A.mass L*g+d*A.penalty L:ℝ):WithBot ℝ)):
  F (A.film fun j => segment x a (k j)) ≤
   ((A.mass L*(r+g)+(p+q+d)*A.penalty L:ℝ):WithBot ℝ):=by
 refine (A.film_le F (fun j => restrict_segment x a F.logVal hS hb (k j))).trans ?_
 let m j:ℕ:=k j
 let n j:=L j-m j
 refine (A.film_mul_le ..).trans ((add_le_add
  ((A.film_mul_le ..).trans (add_le_add (ht m) (hf n))) hd).trans ?_)
 rw [← WithBot.coe_add, ← WithBot.coe_add,WithBot.coe_le_coe]
 have hm (j):m j≤L j:=Nat.lt_succ_iff.mp (k j).isLt
 have hn (j):n j≤L j:=Nat.sub_le _ _
 have he:A.mass m+A.mass n=A.mass L:=by
  unfold Plan.mass
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [← Nat.cast_add,Nat.add_sub_of_le (hm j)]
 rw [← he]
 linarith only [mul_le_mul_of_nonneg_left (A.penalty_mono hm) hp,
  mul_le_mul_of_nonneg_left (A.penalty_mono hn) hq]
end Interleave
namespace Market
open Interleave
variable {D:Type 1} {scene:D → Scene P}
variable [Field K] {l:LogVal K}
variable [Finite R]
variable (M:Market page scene l)
lemma interleave (a:Ten P K) {b:Box P} (x:Bool → b.I → K)
  {S:Finset P} (hS:S.Nonempty) (hb:b.On S)
  {r g:ℝ} (ht:M.Cheap (a*b.tensor (x true)) r)
  (hf:M.Cheap (a*b.tensor (x false)) r)
  (hd:M.Cheap (Ten.diag K S Bool) g):
  M.Cheap (a*b.tensor (x true+x false)) (r+g):=by
 classical
 let s₀:=a.support∪S
 have ha:a.On s₀:=a.on_iff.mpr Finset.subset_union_left
 have hb':b.On s₀:=Box.On.mono hb Finset.subset_union_right
 have hs (n):(job x a n).On s₀:=
  Box.On.prod (Box.On.pow ha _) (Box.On.pow hb' _)
 obtain ⟨p,hp,ht⟩:=ht
 obtain ⟨q,hq,hf⟩:=hf
 obtain ⟨c,hc,hd⟩:=hd
 have hr:0 ≤ ∑ p:s₀,M.rad p:=Finset.sum_nonneg (fun _ _ => M.rad_nonneg _)
 refine ⟨(p+q+c)+(1+Nat.card R) * ∑ p:s₀,M.rad p,by positivity,
  fun d F hF A L => ?_⟩
 rw [A.twist_mul,add_mul (p+q+c), ← add_assoc (A.mass L*(r+g))]
 refine A.retiling L F M.rad_nonneg (M.bound hF) (fun j => hs (L j))
  (fun _ k => (segment x a k).val) (fun j => job_sum x a (L j)) ?_
 intro m
 rw [← m.mass_eq, ← m.penalty_eq]
 exact film_segment x a m.plan m.len (fun t => t.2) F hS hb hp hq
  (ht d F hF m.plan) (hf d F hF m.plan) (hd d F hF m.plan m.len)
variable [Nonempty P]
lemma sum_charge (S:Finset P):
  ∃ g, ∀ (a:Ten P K) (b:Box P) (_:b.On S) (u v:b.I → K) r,
   M.Cheap (a*b.tensor u) r → M.Cheap (a*b.tensor v) r →
   M.Cheap (a*b.tensor (u+v)) (r+g):=by
 classical
 let Z:=insert Classical.ofNonempty S
 obtain ⟨g,hg⟩:=M.finite (Ten.diag K Z Bool)
 exact ⟨g,fun a _ hb u v _ h₁ h₂ => M.interleave a (fun i => cond i u v)
  (Finset.insert_nonempty ..) (Box.On.mono hb (Finset.subset_insert ..)) h₁ h₂ hg⟩
def charge (S:Finset P):ℝ:=(M.sum_charge S).choose
def rate:Rate l M.charge where
 cheap:=M.Cheap
 finite:=M.finite
 mono:=M.mono
 scalar:=M.scalar
 restrict:=M.restrict
 mul:=M.mul
 add S hb:=(M.sum_charge S).choose_spec _ _ hb _ _ _
lemma rate_root:M.rate.Root:=
 fun _ _ n hn => M.root n hn
lemma sharp_single {t:Ten P K} {S} (ht:t.On S)
  (i:R) (hs : ∀ p∈S,page p=i) {r:ℝ}
  (h : ∀ d F,M.test d F → ∀ j,
   F (t.push ((scene d).fold j))=(r:WithBot ℝ)):
  M.rate.Sharp t r:=by
 constructor
 · refine ⟨0,le_rfl,fun d F hF A L => ?_⟩
   rw [zero_mul,add_zero]
   exact (A.single_page L F ht i hs fun _ => h d F hF _).1.le
 · rintro u y ⟨c,hc,hy⟩
   refine ⟨c,hc,fun d F hF A L => ?_⟩
   have:=hy d F hF A L
   rw [(A.single_page L F ht i hs fun _ => h d F hF _).2] at this
   cases he:F (A.twist L u)
   · exact bot_le
   · rw [he, ← WithBot.coe_add,WithBot.coe_le_coe] at this
     exact WithBot.coe_le_coe.mpr (by linarith)
end Market
lemma Rate.Exposed.of_sharp [Field K] {l:LogVal K} {C:Finset P → ℝ}
  {T:Rate l C} {G:TF P K} (h:T.Exposed G) {r} {t:Ten P K} (ht:T.Sharp t r):
  G t=(r:WithBot ℝ):=by
 apply le_antisymm ((h.le t).trans ht.price.le)
 rw [← G.coe_real ht.nz,WithBot.coe_le_coe]
 refine le_of_forall_pos_le_add fun ε hε => ?_
 obtain ⟨a,ha,hc⟩:=h.catalyst {t} (half_pos hε)
 have:=hc t (Finset.mem_singleton_self t)
 rw [← G.coe_real ht.nz, ← G.coe_real ha, ← WithBot.coe_add,
  ← WithBot.coe_add,T.price_le_iff] at this
 have:=(h.le a).trans (T.price_le (ht.2 a _ (T.commute.mp (this _ (half_pos hε)))))
 rw [← G.coe_real ha,WithBot.coe_le_coe] at this
 linarith
namespace Market
variable {D:Type 1} {scene:D → Scene P}
variable [Field K] {l:LogVal K}
variable [Finite R] [Nonempty P]
variable (M:Market page scene l)
omit [Nonempty P] in
lemma binary_on {p q:P} {S:Finset P} (hp:p∈S) (hq:q∈S):
  (Ten.wire K p q Bool).On S:=
 Box.On.prod (Format.leg_on hp Bool) (Format.leg_on hq Bool)
lemma dist_single {G:TF P K} (hG:M.rate.Exposed G)
  (p q:P) (hp:page p=page q) {r:ℝ}
  (h : ∀ d F,M.test d F → ∀ i,
   F.dist ((scene d).fold i p) ((scene d).fold i q)=r):
  G.dist p q=r:=by
 classical
 rw [TF.dist,div_eq_iff log_two_pos.ne', ← WithBot.coe_eq_coe,
  G.coe_real (Ten.wire_nz p q Bool)]
 refine hG.of_sharp (M.sharp_single (S:={p,q})
  (binary_on (by simp) (by simp)) (page q) (by simp [hp]) fun d F hF i => ?_)
 simp [F.wire,h d F hF,Nat.card_eq_fintype_card]
lemma dist_zero {G:TF P K} (hG:M.rate.Exposed G)
  (p q:P)
  (h : ∀ d, ∃ z, ∀ i,(scene d).fold i p=z∧(scene d).fold i q=z):
  G.dist p q=0:=by
 classical
 apply le_antisymm _ (G.dist_nonneg ..)
 rw [TF.dist,div_le_iff₀ log_two_pos,zero_mul, ← WithBot.coe_le_coe,
  G.coe_real (Ten.wire_nz p q Bool)]
 refine (hG.le _).trans (M.rate.price_le
  ⟨M.rad p,M.rad_nonneg _,fun d F hF A L => ?_⟩)
 obtain ⟨z,hz⟩:=h d
 have ho:F.dist z (scene d).o≤M.rad p:=by
  rw [F.dist_comm, ← (hz Classical.ofNonempty).1]
  exact M.bound hF _ p
 refine (A.transmit L F _ (r:=0) (fun i => ?_)
  (s₀:={p,q}) (binary_on (by simp) (by simp))
  z (fun _ => 0) ?_).trans (WithBot.coe_le_coe.mpr ?_)
 · rw [Ten.wire_val]; split <;> simp
 · intro j
   simp [Plan.f,(hz (A.label j)).1,(hz (A.label j)).2]
 · simpa using mul_le_mul ho (A.penalty_ge_log L) A.wins (M.rad_nonneg p)
end Market
end
section
open BSD.H
open Equiv
open Real
namespace Rotor
abbrev R:=Fin 3
variable {P K H J B:Type} [Field K]
abbrev ring (K:Type) [Field K] (x:R → P)
  (H:Type) [Finite H]:Ten P K:=
 Ten.pi fun p => Ten.wire K (x p) (x (p+1)) H
lemma reduce [Finite H] (x:R → P) (l:LogVal K) {L:ℕ}
  (h:Nat.card H≤2^L):
  l.Restr (ring K x H) (ring K x Bool^L):=by
 classical
 obtain ⟨e⟩:Nonempty (H ↪ (Fin L → Bool)):=
  embedding_of_card_le (by simpa [Nat.card_eq_fintype_card,Fintype.card_fun])
 let f (i:(ring K x H).I):(ring K x Bool^L).I:=
  fun k p => (e (i p).1 k,e (i p).2 k)
 have hf:(ring K x H).fmt.Morph (ring K x Bool^L).fmt f:=
  fun _ _ _ hh _ p =>
   ⟨fun h => congrFun (congrArg e ((hh p).1 h)) _,
    fun h => congrFun (congrArg e ((hh p).2 h)) _⟩
 refine ⟨_,(l.allows_delta f hf).transpose,funext fun i => ?_⟩
 rw [Ker.transpose_delta_act,Ten.pow_val]
 simp only [ring,Ten.pi_val,Ten.wire_val,f,finprod_eq_prod_of_fintype]
 rw [Finset.prod_comm]
 refine Finset.prod_congr rfl fun y _ => ?_
 by_cases hy:(i y).1=(i y).2
 · simp [hy]
 · rw [ite_eq_right hy]
   have hne' : ¬ ∀ t,e (i y).1 t=e (i y).2 t:=
    fun h => hy (e.injective (funext h))
   obtain ⟨t,ht⟩:=not_forall.mp hne'
   exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)
variable [Fintype B]
omit [Field K] in
lemma per_page [CommMonoid K] (g:R → Perm B) (f:B → R → K):
  ∏ b, ∏ p,f b p = ∏ b, ∏ p,f (g p b) p:=by
 rw [Finset.prod_comm]
 conv_rhs => rw [Finset.prod_comm]
 exact Finset.prod_congr rfl fun p _ => (Equiv.prod_comp (g p) (fun b => f b p)).symm
abbrev Tape (B H:Type):=B → R → H×H
variable [Fintype H]
open Classical in
lemma independent (x:R → P) (tail head:B → R → H → K):
  (∑ᶠ i:Tape B H,(∏ b,(ring K x H).val (i b)) *
   ∏ b, ∏ p,tail b p (i b p).1*head b p (i b p).2) =
   ∏ b, ∏ p, ∑ h,tail b p h*head b p h:=by
 have e (b p):(∑ h,tail b p h*head b p h) =
   ∑ z:H×H,(if z.1=z.2 then (1:K) else 0) *
    (tail b p z.1*head b p z.2):=by
  simp [Fintype.sum_prod_type,ite_mul]
 simp only [e,Fintype.prod_sum,finsum_eq_sum_of_fintype,ring,Ten.pi_val,
  finprod_eq_prod_of_fintype,Ten.wire_val,← Finset.prod_mul_distrib]
lemma contract (x:R → P) (g:P → Perm B) (tail head:B → R → H → K):
  (∑ᶠ i:Tape B H,
   (∏ b,(ring K x H).val (play (ring K x H).toBox g i b)) *
   ∏ b, ∏ p,tail b p (i b p).1*head b p (i b p).2) =
   ∏ b, ∏ p, ∑ h,tail (g (x p) b) p h*head (g (x (p+1)) b) p h:=by
 refine Eq.trans ?_ (independent x (fun b p => tail (g (x p) b) p)
  (fun b p => head (g (x (p+1)) b) p))
 refine finsum_eq_of_bijective (play (ring K x H).toBox g)
  (playPerm _ _).bijective fun i => ?_
 congr 1
 simp only [Finset.prod_mul_distrib]
 congr 1
 · rw [per_page (fun p => g (x p))]
   exact Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun p _ =>
    congrArg _ (((play_at (ring K x H).toBox g i b (x p) p).1 rfl).symm)
 · rw [per_page (fun p => g (x (p+1)))]
   exact Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun p _ =>
    congrArg _ (((play_at (ring K x H).toBox g i b (x (p+1)) p).2 rfl).symm)
abbrev Mask (C:Type):=C×C → R
abbrev Slot (C:Type) (n:ℕ):=Mask C×Fin n
abbrev Word (C:Type) (n:ℕ):=Fin n → C×C
abbrev Letter (C:Type) (n:ℕ):=R → Mask C → Word C n
variable {C:Type} {n:ℕ}
def symbol (w:Letter C n) (p:R) (b:Slot C n):C×C:=
 w p b.1 b.2
def Good (ref:Word C n) (w:Letter C n):Prop:=
 ∀ p m,hist (w p m)=hist ref
open Classical in
def slide (ref d:Word C n):Perm (Fin n):=
 if h:hist d=hist ref then
  (histSort ref _ rfl).symm.trans (histSort d _ h)
 else .refl _
lemma slide_eq {ref d:Word C n} (h:hist d=hist ref) (i):
  d (slide ref d i)=ref i:=by
 obtain ⟨⟨l,j⟩,rfl⟩:=(histSort ref _ rfl).surjective i
 rw [slide,dite_eq_left h,trans_apply,symm_apply_apply,histSort_ok d,histSort_ok ref]
variable [DecidableEq C]
def delta (c:C×C) (p:R):Mask C:=
 fun i => if i=c then p else 0
def shift (ref:Word C n) (p:R):Perm (Slot C n) where
 toFun b:=(b.1+delta (ref b.2) p,b.2)
 invFun b:=(b.1-delta (ref b.2) p,b.2)
 left_inv _:=by simp
 right_inv _:=by simp
def turn (ref:Word C n) (w:Letter C n) (p:R):Perm (Slot C n):=
 (shift ref p).trans
  { toFun:=fun b => (b.1,slide ref (w p b.1) b.2)
    invFun:=fun b => (b.1,(slide ref (w p b.1)).symm b.2)
    left_inv:=fun _ => by simp
    right_inv:=fun _ => by simp }
lemma symbol_turn {ref:Word C n} {w:Letter C n} (hw:Good ref w)
  (p:R) (b:Slot C n):symbol w p (turn ref w p b)=ref b.2:=
 slide_eq (hw _ _) _
variable (code:R ↪ K) (ref:Word C n)
def rate (b:Slot C n) (p:R):K:=
 code (b.1 (ref b.2)+p)-code (b.1 (ref b.2)+(p+1))
omit [DecidableEq C] in
lemma rate_ne_zero (b p):rate code ref b p≠0:=by
 rw [rate,Ne,sub_eq_zero,EmbeddingLike.apply_eq_iff_eq]
 simp
variable [Fintype C] (v:C → J → K)
def block (m:Mask C) (a d:J):K:=
 ∑ c:C×C,code (m c)*(v c.1 a*v c.2 d)
lemma block_turn (w:Letter C n) (b:Slot C n) (p:R) (a d:J):
  block code v (turn ref w p b).1 a d -
   block code v (turn ref w (p+1) b).1 a d =
    rate code ref b p*(v (ref b.2).1 a*v (ref b.2).2 d):=by
 unfold block
 have hm (p) (c):(turn ref w p b).1 c =
   b.1 c+if c=ref b.2 then p else 0:=rfl
 rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem (ref b.2) (Finset.mem_univ _)]
 · rw [hm,hm,ite_eq_left rfl,ite_eq_left rfl,← sub_mul,rate]
 · intro i _ hi
   rw [hm,hm,ite_eq_right hi,ite_eq_right hi,sub_self]
open Classical in
def tail (b:Slot C n) (a:J):J⊕J → K
 | .inl j => block code v b.1 a j
 | .inr j => if j=a then 1 else 0
open Classical in
def head (b:Slot C n) (d:J):J⊕J → K
 | .inl j => if j=d then 1 else 0
 | .inr j => -block code v b.1 j d
lemma connect [Fintype J] (w:Letter C n) (b:Slot C n) (p:R) (a d:J):
  ∑ h,tail code v (turn ref w p b) a h*head code v (turn ref w (p+1) b) d h =
   rate code ref b p*(v (ref b.2).1 a*v (ref b.2).2 d):=by
 classical
 rw [← block_turn code ref v w]
 simp [Fintype.sum_sum_type,tail,head,sub_eq_add_neg]
def factor := ∏ b, ∏ p,rate code ref b p
lemma factor_ne_zero:factor code ref≠0:=
 Finset.prod_ne_zero_iff.mpr fun _ _ =>
  Finset.prod_ne_zero_iff.mpr fun _ _ => rate_ne_zero _ _ _ _
def decoder (i:Tape (Slot C n) (J⊕J)) (y:Tape (Slot C n) J):K:=
 (∏ b, ∏ p,
  tail code v b (y b p).1 (i b p).1 *
  head code v b (y b (p+1)).2 (i b p).2) *
 (factor code ref)⁻¹
def value (w:Letter C n) (y:Tape (Slot C n) J):K:=
 ∏ b, ∏ p,v (symbol w p b).1 (y b p).1*v (symbol w p b).2 (y b p).2
lemma value_turn {w:Letter C n} (hw:Good ref w) (y:Tape (Slot C n) J):
  value v w y =
   ∏ b, ∏ p,
    v (ref b.2).1 (y (turn ref w p b) p).1 *
    v (ref b.2).2 (y (turn ref w (p+1) b) (p+1)).2:=by
 rw [value,per_page (turn ref w)]
 refine Finset.prod_congr rfl fun b _ => ?_
 simp only [symbol_turn hw,Finset.prod_mul_distrib]
 congr 1
 exact (Equiv.prod_comp (Equiv.addRight (1:R))
  (fun p => v (ref b.2).2 (y (turn ref w p b) p).2)).symm
lemma decode [Finite J] (x:R → P) (g:P → Perm (Slot C n))
  (w:Letter C n) (hw:Good ref w) (hg : ∀ p,g (x p)=turn ref w p)
  (y:Tape (Slot C n) J):
  (∑ᶠ i:Tape (Slot C n) (J⊕J),
   (∏ b,(ring K x (J⊕J)).val (play (ring K x (J⊕J)).toBox g i b)) *
    decoder code ref v i y) =
   value v w y:=by
 let:=Fintype.ofFinite J
 simp only [decoder, ← mul_assoc]
 rw [← finsum_mul,
  contract x g (fun b p => tail code v b (y b p).1)
   (fun b p => head code v b (y b (p+1)).2),
  mul_inv_eq_iff_eq_mul₀ (factor_ne_zero code ref),mul_comm _ (factor code ref),
  value_turn ref v hw,factor]
 simp only [← Finset.prod_mul_distrib,hg,connect]
abbrev plan (ref:Word C n) (page:P → R) (s:Scene P):
  Plan page s where
 W:=Letter C n
 nw:=⟨fun _ _ => ref⟩
 J:=s.U
 label:=id
 B _:=Slot C n
 perm w p _:=turn ref w p
variable {page:P → R} {s:Scene P} [Finite J]
lemma display (F:TF s.Q K) (hF:F.Triv) (x:R → P)
  (hx : ∀ p,page (x p)=p)
  (u:s.U → s.Q) (hu : ∀ i p,s.fold i (x p)=u i)
  (a:s.U → C → J → K) (L:ℕ) (hJ:2*Nat.card J≤2^L)
  (code:R ↪ K):
  let b:=(Box.leg s.o (Letter C n)).prod
   (Box.legs u (fun _ => Tape (Slot C n) J))
  ∃ t:b.I → K,
   F (b.tensor t)≤F ((plan ref page s).twist (fun _ => L) (ring K x Bool)) ∧
   ∀ w,Good ref w → ∀ y,t (w,y) = ∏ i,value (a i) w (y i):=by
 intro b
 let A:=plan ref page s
 let z:=ring K x (J⊕J)
 let src (i:s.U):=Box.pi fun _:Slot C n => z.toBox.push (s.fold i)
 let dst (i:s.U):=Box.leg (u i) (Tape (Slot C n) J)
 let k (i:s.U):Ker (src i) (dst i) K:=
  ⟨decoder code ref (a i),Format.Local.sep (p:=u i) fun _ _ h => by
   congr 1
   · exact funext fun b => funext fun p => Prod.ext
      ((h.1 b (x p) (hu ..) p).1 rfl)
      ((h.1 b (x (p+1)) (hu ..) p).2 rfl)
   · exact h.2 rfl⟩
 let r:=A.film fun _ => z
 let f:Ker r.toBox b K:=(Ker.id _ K).prod (Ker.pi k)
 refine ⟨f.act r.val,le_trans (b:=F r) ?_ ?_, ?_⟩
 · exact hF.monotone ⟨f,rfl⟩
 · exact A.film_le F fun _ => reduce x _ (by rw [Nat.card_sum,← two_mul]; exact hJ)
 intro w hw y
 unfold f
 erw [act_row]
 let row (i:s.U) (j) := ∏ b,z.val (play z.toBox (A.g w i) j b)
 refine (act_many k row y).trans (Finset.prod_congr rfl fun i _ => ?_)
 exact decode code ref (a i) x (A.g w i) w hw
  (fun p => by rw [Plan.g,hx]) (y i)
end Rotor
end
end CurveBSD.BSD.Flat.Envelope
section
open Filter
namespace CurveBSD.BSD.Flat.Envelope
open BSD.H
open Equiv
open Real
namespace Rotor
variable {P K U C J:Type} [Field K] [Fintype C] [Finite J]
variable {n:ℕ}
section Layers
variable [Fintype U] (o:P) (u:U → P)
variable (a:U → C → J → K)
abbrev grid (J C:Type) [Finite J] [Finite C] (n:ℕ):Box P:=
 (Box.leg o (Word C n)).prod (Box.legs u (fun _ => Fin n → J×J))
def cell (y:(grid o u J C n).I):K:=
 ∏ i, ∏ k,a i (y.1 k).1 (y.2 i k).1*a i (y.1 k).2 (y.2 i k).2
lemma grid_le (F:TF P K) (n:ℕ):
  let V:=Capacity.tensor o u a
  F ((V*V)^n)≤F ((grid o u J C n).tensor (cell o u a)):=by
 intro V
 refine Plan.read_le F
  (fun x => (fun k => ((x k).1.1,(x k).2.1),
   fun i k => ((x k).1.2 i,(x k).2.2 i)))
  (fun _ _ _ h =>
   ⟨fun e => funext fun k => Prod.ext ((h k).1.1 e) ((h k).2.1 e),
    fun i e => funext fun k => Prod.ext ((h k).1.2 i e) ((h k).2.2 i e)⟩)
  (fun x => ?_)
 rw [Ten.pow_val]
 simp only [Ten.mul_val,V,Capacity.tensor,Box.tensor,cell,
  finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
 rw [Finset.prod_comm]
abbrev Hist (C:Type) (n:ℕ):=C×C → Fin (n+1)
open Classical in
def slice (j:Hist C n) (y:(grid o u J C n).I):K:=
 if hist y.1=j then cell o u a y else 0
abbrev layer (ref:Word C n):Ten P K:=
 (grid o u J C n).tensor (slice o u a (hist ref))
lemma cell_sum (n:ℕ):
  cell (n:=n) o u a = ∑ᶠ j,slice o u a j:=by
 classical
 funext y
 rw [finsum_eq_sum_of_fintype,Finset.sum_apply]
 simp [slice]
open Filter
lemma high_layer (F:TF P K) {v:ℝ}
  (hv:(v:WithBot ℝ)≤F (Capacity.tensor o u a)) {δ:ℝ} (hδ:0<δ):
  ∃ (n:ℕ),0<n ∧ ∃ ref:Word C n,
   ((n*(2*v-δ):ℝ):WithBot ℝ)≤F (layer o u a ref):=by
 classical
 let S:=insert o (Finset.univ.image u)
 obtain ⟨n,hn,h⟩:=((eventually_gt_atTop 0).and
  (Plan.large (F.width S*Nat.card (C×C)) hδ)).exists
 have he:F.width S*log (Nat.card (Hist C n))≤δ*n:=by
  rw [Hist,Plan.cardlog_arr,Nat.card_fin,Nat.cast_add,Nat.cast_one, ← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left
   (le_add_of_nonneg_left zero_le_one)
   (mul_nonneg (F.width_nonneg S) (Nat.cast_nonneg _))) h
 let b:=grid o u J C n
 have hb:b.On S:=Box.On.prod
  (Format.leg_on (Finset.mem_insert_self ..) _)
  (Format.legs_on (fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem u
   (Finset.mem_univ i))))
 obtain ⟨j,hj⟩:=F.exists_finsum_le hb (slice o u a)
 have hbase:=grid_le o u a F n
 dsimp only at hbase
 rw [cell_sum,F.pow,F.mul] at hbase
 let z:=b.tensor (slice o u a j)
 have hz:((n*(2*v-δ):ℝ):WithBot ℝ)+((δ*n:ℝ):WithBot ℝ) ≤
   F z+((δ*n:ℝ):WithBot ℝ):=by
  refine le_trans ?_ (hbase.trans (hj.trans (add_le_add le_rfl
   (WithBot.coe_le_coe.mpr he))))
  rw [← WithBot.coe_add,show (n:ℝ)*(2*v-δ)+δ*n=n*(v+v) by ring,
   ← nsmul_eq_mul,WithBot.coe_nsmul,WithBot.coe_add]
  exact nsmul_le_nsmul_right (add_le_add hv hv) _
 have hz':=(WithBot.add_le_add_iff_right (WithBot.coe_ne_bot)).mp hz
 have nz:=(F.ne_bot_iff _).mp ((WithBot.bot_lt_coe _).trans_le hz').ne'
 obtain ⟨y,hy⟩:=(Ten.nz_iff _).mp nz
 have e:hist y.1=j:=by
  change slice o u a j y≠0 at hy
  unfold slice at hy
  split at hy
  · assumption
  · contradiction
 exact ⟨n,hn,y.1,by unfold layer; rw [e]; exact hz'⟩
variable [DecidableEq C]
open Classical in
lemma duplicate (F:TF P K) (ref:Word C n)
  (t:Letter C n×(U → Tape (Slot C n) J) → K)
  (ht : ∀ w,Good ref w → ∀ y,t (w,y) = ∏ i,value (a i) w (y i)):
  F (Ten.pi (fun _:R×Mask C => layer o u a ref)) ≤
   F (((Box.leg o (Letter C n)).prod (Box.legs u (fun _ => Tape (Slot C n) J))).tensor t):=by
 let p:=Ten.pi (fun _:R×Mask C => layer o u a ref)
 let w (x:p.I):Letter C n:=fun r m => (x (r,m)).1
 let y (x:p.I) (i:U):Tape (Slot C n) J:=
  fun b r => (x (r,b.1)).2 i b.2
 have hw:p.fmt.Local o w:=
  fun _ _ h => funext fun r => funext fun m => (h (r,m)).1 rfl
 refine Plan.filter_read F (fun x => (w x,y x))
  (fun _ _ _ h => ⟨by rintro rfl; exact hw h,fun i e =>
   funext fun b => funext fun r => congrFun ((h (r,b.1)).2 i e) b.2⟩)
  (fun x => Good ref (w x)) (p:=o)
  (fun _ _ h => congrArg _ (hw h)) (fun x => ?_)
 rw [Ten.pi_val,finprod_eq_prod_of_fintype]
 simp only [layer,Box.tensor,slice,Fintype.prod_ite_zero]
 have e:(∀ r,hist (x r).1=hist ref) ↔ Good ref (w x):=
  ⟨fun h _ _ => h _,fun h r => h r.1 r.2⟩
 simp only [e]
 split
 · rename_i h
   rw [ht _ h]
   unfold cell value
   rw [Finset.prod_comm]
   refine Finset.prod_congr rfl fun i _ => ?_
   conv_rhs => rw [Finset.prod_comm]
   rw [Fintype.prod_prod_type]
   refine Finset.prod_congr rfl fun r _ => ?_
   conv_rhs => rw [Fintype.prod_prod_type]
   rfl
 · rfl
end Layers
variable {s:Scene P} {page:P → R}
variable [Nonempty C]
section
variable [DecidableEq C]
variable (s page) (ref:Word C n) (L:ℕ)
omit [Nonempty C] in
lemma mass_plan:
  (plan ref page s).mass (fun _ => L)=Nat.card s.U*(Nat.card (Mask C)*(n:ℝ))*L:=by
 simp [plan,Plan.mass,Slot,Nat.card_eq_fintype_card,mul_assoc]
lemma penalty_plan {ε:ℝ} (hL:0<L)
  (hcost:Nat.card s.U*log (1+L)≤ε*L)
  (hC:log (Nat.card C)≤ε*Nat.card s.U*L):
  (plan ref page s).penalty (fun _ => L) ≤
   9*ε*(plan ref page s).mass (fun _ => L):=by
 let A:=plan ref page s
 have hW:log (Fintype.card A.W)≤6*ε*A.mass (fun _ => L):=by
  rw [← Nat.card_eq_fintype_card]
  change log (Nat.card (Letter C n))≤_
  rw [Letter,Word,Plan.cardlog_arr,Plan.cardlog_arr,Plan.cardlog_arr,
   Plan.cardlog_prod,Nat.card_fin,Nat.card_fin]
  refine le_trans ?_ (le_of_eq (show
    (3:ℝ)*(Nat.card (Mask C)*(n*(ε*Nat.card s.U*L+ε*Nat.card s.U*L)))=_ by
   unfold A; rw [mass_plan]; ring))
  norm_num only [Nat.cast_ofNat]; gcongr
 have hlog:1+log (L+1)≤3*log (1+L):=by
  have:=(one_sub_inv_le_log_of_pos (x:=2) (by norm_num)).trans
   (log_le_log (by norm_num)
    (show (2:ℝ)≤1+L by exact_mod_cast (show 2≤1+L by omega)))
  rw [add_comm (L:ℝ)]; linarith
 have hb:Fintype.card s.U*A.bits (fun _ => L)≤3*ε*A.mass (fun _ => L):=by
  unfold Plan.mass Plan.bits
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
  rw [← Nat.card_eq_fintype_card]
  linarith only [mul_le_mul_of_nonneg_left hlog
   (Nat.cast_nonneg (α:=ℝ) (Nat.card s.U)),hcost]
 exact le_trans (add_le_add hW hb) (le_of_eq (by unfold A; ring))
end
lemma lower [Infinite K] (F:TF s.Q K) (hF:F.Triv)
  (x:R → P) (hx : ∀ p,page (x p)=p)
  (u:s.U → s.Q) (hu : ∀ i p,s.fold i (x p)=u i)
  (a:s.U → C → J → K) {L:ℕ} {ε:ℝ} (hε:0<ε)
  (hL:0<L)
  (hcost:Nat.card s.U*log (1+L)≤ε*L)
  (hC:log (Nat.card C)≤ε*Nat.card s.U*L)
  (hJ:2*Nat.card J≤2^L)
  (hv:(((1-ε)*Nat.card s.U*L*log 2:ℝ):WithBot ℝ) ≤
   F (Capacity.tensor s.o u a))
  {r c:ℝ} (hc:0≤c)
  (h : ∀ (A:Plan page s) (N),F (A.twist N (ring K x Bool)) ≤
   ((A.mass N*r+c*A.penalty N:ℝ):WithBot ℝ)):
  6*log 2≤r+(12*log 2+c*9)*ε:=by
 classical
 have hU:0<Nat.card s.U:=Nat.card_pos
 let v:=(1-ε)*Nat.card s.U*L*log 2
 let δ:=2*ε*Nat.card s.U*L*log 2
 have hδ:0<δ:=by have:=log_two_pos; unfold δ; positivity
 obtain ⟨n,hn,ref,hl⟩:=high_layer _ _ _ F hv hδ
 let A:=plan ref page s
 let N (_:A.J):=L
 let m:=A.mass N
 let e:R ↪ K:=Function.Embedding.trans ⟨Fin.val,Fin.val_injective⟩
  (Infinite.natEmbedding K)
 obtain ⟨t,ht,ht'⟩:=display ref F hF x hx u hu a L hJ e
 have hb:=(duplicate _ _ _ F ref t ht').trans (ht.trans (h A N))
 rw [F.pi,finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,
  ← Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_fin] at hb
 have h₁:=(nsmul_le_nsmul_right hl _).trans hb
 rw [← WithBot.coe_nsmul,WithBot.coe_le_coe,nsmul_eq_mul,Nat.cast_mul,
  Nat.cast_ofNat] at h₁
 have he:
   3*Nat.card (Mask C)*(n*(2*v-δ)) =
    m*(6*log 2-12*log 2*ε):=by
  unfold m v δ N A; rw [mass_plan]; ring
 rw [he] at h₁
 have h₂:A.penalty N≤9*ε*m:=
  penalty_plan s page ref L hL hcost hC
 have hm : 0 < m := by
  have:0<Nat.card (Mask C):=Nat.card_pos
  unfold m N A; rw [mass_plan]; positivity
 exact le_of_mul_le_mul_left (a:=m) (by
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc]) hm
end Rotor
end CurveBSD.BSD.Flat.Envelope
end
section
open Filter
namespace CurveBSD.BSD.P1
open Set Complex Filter MeasureTheory
open scoped Real Topology
def rectIntegral (a b c d:ℝ) (f:ℂ → ℂ):ℂ:=
 (∫ x:ℝ in a..b,f (x+I*c))-(∫ x:ℝ in a..b,f (x+I*d)) +
  I*(∫ y:ℝ in c..d,f (b+I*y))-I*(∫ y:ℝ in c..d,f (a+I*y))
variable {a b c d:ℝ} {f g:ℂ → ℂ} {w:ℂ}
lemma rectIntegral_zero
  (hf:DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc c d)):
  rectIntegral a b c d f=0:=by
 simpa only [rectIntegral,mul_comm I,smul_eq_mul] using
  integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,c⟩ ⟨b,d⟩ hf
private lemma path_log {p:ℂ → ℂ} {k:ℂ} (hp : ∀ z,HasDerivAt p k z)
  (h : ∀ x:ℝ,p x∈slitPlane):
  k*(∫ x:ℝ in a..b,(p x)⁻¹)=log (p b)-log (p a):=by
 rw [← intervalIntegral.integral_const_mul]
 apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ ↦ log (p x))
 · intro x _
   rw [← div_eq_mul_inv]
   exact ((hp _).clog (h x)).comp_ofReal
 · refine Continuous.intervalIntegrable ?_ _ _
   exact continuous_const.mul ((continuous_iff_continuousAt.2 (fun z ↦ (hp z).continuousAt)
    |>.comp continuous_ofReal).inv₀ fun x ↦ slitPlane_ne_zero (h x))
private lemma log_neg_top {z:ℂ} (hz:0<z.im):log (-z)=log z-π*I:=by
 unfold log
 rw [norm_neg,arg_neg_eq_arg_sub_pi_of_im_pos hz,ofReal_sub]
 ring
private lemma log_neg_bot {z:ℂ} (hz:z.im<0):log (-z)=log z+π*I:=by
 unfold log
 rw [norm_neg,arg_neg_eq_arg_add_pi_of_im_neg hz,ofReal_add]
 ring
lemma rectIntegral_inv (hre:w.re∈Ioo a b) (him:w.im∈Ioo c d):
  rectIntegral a b c d (fun z ↦ (z-w)⁻¹)=2*π*I:=by
 have hor (y:ℝ) (hy:y≠w.im):
   (∫ x:ℝ in a..b,(x+I*y-w)⁻¹)=log (b+I*y-w)-log (a+I*y-w):=by
  simpa only [one_mul] using path_log (a:=a) (b:=b)
   (p:=fun z ↦ z+I*y-w) (fun z ↦ ((hasDerivAt_id' z).add_const _).sub_const _)
   (fun x ↦ Or.inr (by simpa [sub_eq_zero]))
 have right:=path_log (a:=c) (b:=d) (p:=fun z ↦ b+I*z-w) (k:=I)
  (fun z ↦ by simpa using (((hasDerivAt_id' z).const_mul I).const_add (b:ℂ)).sub_const w)
  (fun y ↦ Or.inl (by simpa using sub_pos.2 hre.2))
 have left:=path_log (a:=c) (b:=d) (p:=fun z ↦ -(a+I*z-w)) (k := -I)
  (fun z ↦ by
   simpa only [mul_one] using!
    ((((hasDerivAt_id' z).const_mul I).const_add (a:ℂ)).sub_const w).neg)
  (fun y ↦ Or.inl (by simpa using hre.1))
 simp only [inv_neg,intervalIntegral.integral_neg,neg_mul_neg] at left
 rw [rectIntegral,hor _ him.1.ne,hor _ him.2.ne',right,left,
  log_neg_top (by simpa using him.2),log_neg_bot (by simpa using him.1)]
 ring
def rectBoundary (a b c d:ℝ):Set ℂ:=
 (uIcc a b ×ℂ ({c,d}:Set ℝ))∪(({a,b}:Set ℝ) ×ℂ uIcc c d)
lemma rectBoundary_subset (hab:a≤b) (hcd:c≤d):
  rectBoundary a b c d⊆Icc a b ×ℂ Icc c d:=by
 rw [rectBoundary,uIcc_of_le hab,uIcc_of_le hcd]
 rintro z (⟨h,h'⟩ | ⟨h',h⟩)
 · refine ⟨h, ?_⟩
   rcases (show z.im=c∨z.im=d from h') with h1 | h1 <;> simp [h1,hcd]
 · refine ⟨?_,h⟩
   rcases (show z.re=a∨z.re=b from h') with h1 | h1 <;> simp [h1,hab]
lemma notMem_rectBoundary (hre:w.re∈Ioo a b) (him:w.im∈Ioo c d):
  w∉rectBoundary a b c d:=by
 rintro (⟨_,h⟩ | ⟨h,_⟩)
 · exact (show w.im=c∨w.im=d from h).elim him.1.ne' him.2.ne
 · exact (show w.re=a∨w.re=b from h).elim hre.1.ne' hre.2.ne
lemma mem_rectBoundary_horiz {x y:ℝ} (hx:x∈uIcc a b) (hy:y=c∨y=d):
  x+I*y∈rectBoundary a b c d:=by
 exact Or.inl ⟨by simpa,by simpa⟩
lemma mem_rectBoundary_vert {x y:ℝ} (hx:x=a∨x=b) (hy:y∈uIcc c d):
  x+I*y∈rectBoundary a b c d:=by
 exact Or.inr ⟨by simpa,by simpa⟩
lemma rectIntegral_congr (h:EqOn f g (rectBoundary a b c d)):
  rectIntegral a b c d f=rectIntegral a b c d g:=by
 have hh y (hy:y=c∨y=d):
   (∫ x:ℝ in a..b,f (x+I*y)) = ∫ x:ℝ in a..b,g (x+I*y):=
  intervalIntegral.integral_congr (fun _ hx ↦ h (mem_rectBoundary_horiz hx hy))
 have hv x (hx:x=a∨x=b):
   (∫ y:ℝ in c..d,f (x+I*y)) = ∫ y:ℝ in c..d,g (x+I*y):=
  intervalIntegral.integral_congr (fun _ hy ↦ h (mem_rectBoundary_vert hx hy))
 rw [rectIntegral,rectIntegral,hh _ (.inl rfl),hh _ (.inr rfl),
  hv _ (.inl rfl),hv _ (.inr rfl)]
lemma rectIntegral_const_mul (C:ℂ):
  rectIntegral a b c d (fun z ↦ C*f z)=C*rectIntegral a b c d f:=by
 simp only [rectIntegral,intervalIntegral.integral_const_mul]
 ring
lemma rectIntegral_add (hf:ContinuousOn f (rectBoundary a b c d))
  (hg:ContinuousOn g (rectBoundary a b c d)):
  rectIntegral a b c d (fun z ↦ f z+g z)=rectIntegral a b c d f+rectIntegral a b c d g:=by
 have hh {f:ℂ → ℂ} (hf:ContinuousOn f (rectBoundary a b c d)) (y:ℝ) (hy:y=c∨y=d):
   IntervalIntegrable (fun x:ℝ ↦ f (x+I*y)) volume a b:=
  (hf.comp' (by fun_prop) (fun _ hx ↦ mem_rectBoundary_horiz hx hy)).intervalIntegrable
 have hv {f:ℂ → ℂ} (hf:ContinuousOn f (rectBoundary a b c d)) (x:ℝ) (hx:x=a∨x=b):
   IntervalIntegrable (fun y:ℝ ↦ f (x+I*y)) volume c d:=
  (hf.comp' (by fun_prop) (fun _ hy ↦ mem_rectBoundary_vert hx hy)).intervalIntegrable
 unfold rectIntegral
 rw [intervalIntegral.integral_add (hh hf _ (.inl rfl)) (hh hg _ (.inl rfl)),
  intervalIntegral.integral_add (hh hf _ (.inr rfl)) (hh hg _ (.inr rfl)),
  intervalIntegral.integral_add (hv hf _ (.inl rfl)) (hv hg _ (.inl rfl)),
  intervalIntegral.integral_add (hv hf _ (.inr rfl)) (hv hg _ (.inr rfl))]
 ring
lemma rectIntegral_cauchy (hre:w.re∈Ioo a b) (him:w.im∈Ioo c d)
  (hf:DifferentiableOn ℂ f (Icc a b ×ℂ Icc c d)):
  rectIntegral a b c d (fun z ↦ f z/(z-w))=2*π*I*f w:=by
 have hab:=(hre.1.trans hre.2).le
 have hcd:=(him.1.trans him.2).le
 have hmem:(Icc a b ×ℂ Icc c d)∈𝓝 w:=
  inter_mem (continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds hre.1 hre.2))
   (continuous_im.continuousAt.preimage_mem_nhds (Icc_mem_nhds him.1 him.2))
 have hd:=(differentiableOn_dslope hmem).mpr hf
 have hne : ∀ z∈rectBoundary a b c d,z≠w:=
  fun _ hz ↦ ne_of_mem_of_not_mem hz (notMem_rectBoundary hre him)
 have hsplit:EqOn (fun z ↦ f z/(z-w)) (fun z ↦ dslope f w z+f w*(z-w)⁻¹)
   (rectBoundary a b c d):=by
  intro z hz
  dsimp
  rw [dslope_of_ne _ (hne _ hz),slope_def_field]
  ring
 rw [rectIntegral_congr hsplit,rectIntegral_add,
  rectIntegral_zero (by rw [uIcc_of_le hab,uIcc_of_le hcd]; exact hd),
  rectIntegral_const_mul,rectIntegral_inv hre him]
 · ring
 · exact hd.continuousOn.mono (rectBoundary_subset hab hcd)
 · exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
    (fun _ hz ↦ sub_ne_zero.mpr (hne _ hz)))
lemma norm_rectIntegral_le {M:ℝ} (hf : ∀ z∈rectBoundary a b c d, ‖f z‖ ≤ M):
  ‖rectIntegral a b c d f‖ ≤ M*(2*(|b-a| + |d-c|)):=by
 have hh y (hy:y=c∨y=d):
   ‖∫ x:ℝ in a..b,f (x+I*y)‖ ≤ M * |b-a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const fun _ hx ↦
   hf _ (mem_rectBoundary_horiz (uIoc_subset_uIcc hx) hy)
 have hv x (hx:x=a∨x=b):
   ‖I * ∫ y:ℝ in c..d,f (x+I*y)‖ ≤ M * |d-c| := by
  rw [norm_mul,norm_I,one_mul]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ hy ↦
   hf _ (mem_rectBoundary_vert hx (uIoc_subset_uIcc hy))
 unfold rectIntegral
 calc
  _≤M * |b-a| + M * |b-a| + M * |d-c| + M * |d-c| :=
   (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_sub_le ..).trans (add_le_add (hh _ (.inl rfl)) (hh _ (.inr rfl))))
     (hv _ (.inr rfl)))) (hv _ (.inl rfl)))
  _=_:=by ring
lemma tendsto_rectIntegral (ha:Integrable (fun y:ℝ ↦ f (a+I*y)))
  (hb:Integrable (fun y:ℝ ↦ f (b+I*y)))
  (h : ∀ ε>(0:ℝ), ∃ Y:ℝ, ∀ x∈uIcc a b, ∀ y:ℝ,Y ≤ |y| → ‖f (x+I*y)‖ ≤ ε):
  Tendsto (fun t:ℝ ↦ rectIntegral a b (-t) t f) atTop
   (𝓝 (I*((∫ y:ℝ,f (b+I*y)) - ∫ y:ℝ,f (a+I*y)))):=by
 have hh (u:ℝ → ℝ) (hu : ∀ t:ℝ, |u t| = |t|):
   Tendsto (fun t:ℝ ↦ ∫ x:ℝ in a..b,f (x+I*u t)) atTop (𝓝 0):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y,hY⟩:=h (ε/(|b-a| + 1)) (by positivity)
  filter_upwards [eventually_ge_atTop Y] with t ht
  rw [dist_zero_right]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
   (fun _ hx ↦ hY _ (uIoc_subset_uIcc hx) _ (by rw [hu]; exact ht.trans (le_abs_self t)))) ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε
 have va:=intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
 have vb:=intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
 simpa only [sub_zero,zero_add,mul_sub] using!
  (((hh _ abs_neg).sub (hh id fun _ ↦ rfl)).add (vb.const_mul I)).sub (va.const_mul I)
lemma vertical_shift (hf:DifferentiableOn ℂ f {z | z.re∈uIcc a b})
  (ha:Integrable (fun y:ℝ ↦ f (a+I*y)))
  (hb:Integrable (fun y:ℝ ↦ f (b+I*y)))
  (h : ∀ ε>(0:ℝ), ∃ Y:ℝ, ∀ x∈uIcc a b, ∀ y:ℝ,Y ≤ |y| → ‖f (x+I*y)‖ ≤ ε):
  (∫ y:ℝ,f (a+I*y)) = ∫ y:ℝ,f (b+I*y):=by
 have h0:Tendsto (fun t:ℝ ↦ rectIntegral a b (-t) t f) atTop (𝓝 0):=
  tendsto_const_nhds.congr fun _ ↦ (rectIntegral_zero (hf.mono fun _ hz ↦ hz.1)).symm
 have he:=tendsto_nhds_unique (tendsto_rectIntegral ha hb h) h0
 exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left I_ne_zero)).symm
end CurveBSD.BSD.P1
end
namespace CurveBSD
instance BSD.Common.padicContinuousSMul (p:ℕ) [Fact p.Prime]:ContinuousSMul ℤ_[p] ℚ_[p]:=
 have h:Isometry (fun x:ℤ_[p] => (x:ℚ_[p])):=fun _ _ => rfl
 ⟨(h.continuous.comp continuous_fst).mul continuous_snd⟩
end CurveBSD
end
