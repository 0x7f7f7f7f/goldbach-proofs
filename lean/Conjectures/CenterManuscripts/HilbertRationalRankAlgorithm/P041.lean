import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P036
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P038
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P040
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Reader
open Gems OAI.NumberTheory.EllipticRank.Inv Palette
variable {P:Palette} {b:Book P.K} {E:P.Extra}
structure State (P:Palette) where
  table:P.Table
  fee:P.C.Tok→ℝ
  blanket:Blanket table
  cap:Cap fee
def wins (E:P.Extra) (x:State P):=Holds E x.table x.fee
abbrev Data (s:Spines b):Type :=
  (s.Code P.C.tokens.Sym→ℝ)×(P.C.Tok→ℝ)×Set P.Menu
def digest (E:P.Extra) (s:Spines b) (x:State P):Data s :=
  (x.table ∘ s.render _,x.fee, { m | wins E x (.menu m) })
lemma space [Countable P.C.Key] (s:Spines b) (a:Space 6 P.C.Aux):Space 8 (Data s):=by
  have w:Space 6 P.C.tokens.Slot:=by
    apply Space.surj (Sum.elim Catalog.Slot.key Catalog.Slot.aux)
    · exact .sum .countable a
    · rintro (t|u)
      · exact ⟨.inl t,rfl⟩
      · exact ⟨.inr u,rfl⟩
  have:Countable P.Menu:=by
    apply Function.Injective.countable (f:=Menu.keys)
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl;rfl
  exact .prod (.arrow (s.space _ w) .real) (.prod (.arrow .countable .real) (.set .countable))
variable {s:Spines b} {x y:State P}
def Same (E:P.Extra) (s:Spines b) (x y:State P):=digest E s x=digest E s y
namespace Same
variable (h:Same E s x y)
include h
lemma query (q:Query P.C.tokens.Sym P.K) (u:Qualified (admits b q.v) q.t) :
    x.table q=y.table q:=by
  obtain ⟨c,hc⟩:=s.covers q u
  rw [hc _ x.blanket.toInvariant,hc _ y.blanket.toInvariant]
  exact congrFun (congrArg Prod.fst h) c
lemma ent (c) {A:Type} (f:_→A) :
    x.table.ent c f=y.table.ent c f:=h.query _ Qualified.exact
lemma cost (v) (b':Block P.C.tokens.Sym (P.K.ports v))
    (u:Qualified (admits b v) b'.t) :
    x.table.cost v b'=y.table.cost v b':=h.query _ u
lemma rkey:x.table.rkey=y.table.rkey :=
  funext fun _=>h.ent _ _
lemma proj {K I} (X:Bundle P.C.tokens (.prod K I)) (v) (a d:ℝ) :
    x.table.cost v (X.proj a d)=y.table.cost v (X.proj a d) :=
  h.cost _ _ Qualified.exact
lemma payoff (t:P.Trade):t.payoff x.table=t.payoff y.table:=by
  cases t with
  | reset=>simp only [Trade.payoff,Db.diff,h.rkey,h.ent]
  | split f _ earn =>
    cases earn
    · rfl
    · simp only [Trade.payoff,Db.rebate,h.proj]
  | cash=>simp only [Trade.payoff,Coupon.ask,h.rkey,h.ent]
lemma cut (f:P.C.Fork):Cut x.table f→Cut y.table f:=by
  rintro ⟨a,b',c,d⟩
  simp only [Db.proj,h.proj,h.rkey,Db.minusK,Db.minusI,h.ent] at a b' c d
  exact ⟨a,b',c,d⟩
lemma joint (j:P.Joint) (u:Requested b (.add j)) :
    j.Adds x.table→j.Adds y.table:=by
  have h1 (i):=h.cost _ _ (u i)
  have h2:=h.cost j.v (.pi j.list.slot) (Qualified.sum fun i _=>(u i).pull)
  simp only [Joint.Adds,SlotList.total,h1,h2,imp_self]
lemma winning (t:P.Ticket) (u:Requested b t):wins E x t→wins E y t:=by
  cases t with
  | menu m =>
    change m∈(digest E s x).2.2→m∈(digest E s y).2.2
    rw [h]
    exact id
  | cut=>exact h.cut _
  | add=>exact h.joint _ u
  | trade =>
    have g:x.fee=y.fee:=congrArg (fun d=>d.2.1) h
    simp only [wins,Holds,Trade.Honest,g,h.payoff,imp_self]
end Same
end Reader
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Leaf Tally Zeta DirSeries
open scoped BigOperators
def blend (c x y:ℝ):=c*y+(1-c)*x
variable (K:Type) [Field K] [NumberField K]
lemma one_d:1≤d K:=by
  (unfold d;exact_mod_cast (finrank_pos (R:=ℚ) (M:=K)))
def Hue (a:ℝ) := -(d K)⁻¹≤a∧a≤1
lemma hue_one:Hue K 1:=⟨by linarith [inv_pos.mpr (d_pos K)],le_rfl⟩
variable {K}
lemma Hue.abs {a} (h:Hue K a) : |a| ≤ 1:=by (rw [abs_le];exact ⟨le_trans (neg_le_neg (inv_le_one_of_one_le₀ (one_d K))) h.1,h.2⟩)
variable [IsGalois ℚ K]
lemma gcard:(Fintype.card (Gal(K/ℚ)):ℝ)=d K:=by
  rw [d, ← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
variable {a b:ℝ}
def law (ha:Hue K a):Prob (Gal(K/ℚ)) where
  avg f:=a*f 1+(1-a)*𝔼 σ,f σ
  avg_const c:=by refine Sums.pointwise _ _ false (Sums.add _ (Sums.probability _ _ rfl) (Sums.mul_left _ _ (Sums.self _ _ True.intro))) (Sums.probability _ _ rfl) True.intro ?_;intro;ring
  avg_add f g:=by refine Sums.pointwise _ _ false (Sums.add _ (Sums.probability _ _ rfl) (Sums.mul_left _ _ (Sums.self _ _ True.intro))) (Sums.add _ (Sums.add _ (Sums.probability _ _ rfl) (Sums.mul_left _ _ (Sums.self _ _ True.intro))) (Sums.add _ (Sums.probability _ _ rfl) (Sums.mul_left _ _ (Sums.self _ _ True.intro)))) True.intro ?_;intro;ring
  mul_avg c f:=by refine Sums.pointwise _ _ false (Sums.mul_left _ _ (Sums.add _ (Sums.probability _ _ rfl) (Sums.mul_left _ _ (Sums.self _ _ True.intro)))) (Sums.add _ (Sums.probability _ _ rfl) (Sums.mul_left _ _ (Sums.self _ _ True.intro))) True.intro ?_;intro;ring
  avg_mono {f g} h:=by
    simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,gcard]
    have le:=Finset.single_le_sum (f:=fun i=>g i - f i)
      (fun i _=>sub_nonneg.mpr (h i)) (Finset.mem_univ 1)
    rw [Finset.sum_sub_distrib] at le
    have:0≤a+(1-a)/(d K):=by (have h:=mul_le_mul_of_nonneg_right ha.1 (sub_nonneg.mpr (one_d K));have p:=d_pos K;rw [neg_mul,mul_sub,inv_mul_cancel₀ p.ne'] at h;field_simp;linarith [inv_pos.mpr p])
    (have v:=mul_nonneg this (sub_nonneg.mpr (h 1));have u:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right le (d_pos K).le) (sub_nonneg.mpr ha.2);simp only [div_eq_mul_inv] at *;linarith)
omit [IsGalois ℚ K] in
lemma matchFee_next (g σ:Gal(K/ℚ)) :
    ∑ τ,matchFee g σ τ=1:=by
  classical
  simp [matchFee]
omit [IsGalois ℚ K] in
lemma matchFee_prev (g τ:Gal(K/ℚ)) :
    ∑ σ,matchFee g σ τ=1:=by
  classical
  simp [matchFee, ← eq_inv_mul_iff_mul_eq]
lemma law_eq (ha:Hue K a) (f) :
    (law ha).avg f=a*f 1+(1-a)*((∑ σ,f σ)/d K):=by
  change a*f 1+(1-a)*(𝔼 σ,f σ)=_
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,gcard]
lemma match_avg (ha:Hue K a) (hb:Hue K b) (g:Gal(K/ℚ)) :
    d K*(law ha).avg (fun σ=>(law hb).avg (matchFee g σ)) =
      blend (a*b) 1 (d K*matchFee g 1 1):=by
  simp_rw [law_eq hb,matchFee_next]
  rw [Prob.avg_add,Prob.avg_const, ← Prob.mul_avg,law_eq,matchFee_prev]
  (have e:=d_pos K;unfold blend;field_simp;ring)
variable {F:Type} [Field F] [NumberField F] (ι:K →+* F)
omit [NumberField F] in
lemma match_step {p} (v:FinEmb F p) (hp:Unram K p) (j:ℕ+) :
    d K*matchFee (step ι v j) 1 1=coeff K (p,j):=by
  classical
  have iff:step ι v j=1↔ffac K p ∣ j.val:=by
    rw [step, ← orderOf_dvd_iff_pow_eq_one,hp.orderOf_frobeniusAt]
    rfl
  have he:efac K p=1:=unram_iff_padE.mp hp
  simp only [matchFee,mul_one,iff,coeff,PP.p,PP.k]
  split <;> (have h:=factor_count K p;rw [he,one_mul] at h;unfold d;first | (rw [mul_one];exact_mod_cast h.symm) | norm_num)
def stubs (L:Type) [Field L] (ps:Finset Nat.Primes) (js:Finset ℕ+) (A B:Band) :=
  ∑ p∈ps, ∑ j∈js,von L (p,j)*A.overlapMu B ((p.val:ℝ)^j.val)
omit [NumberField F] in
lemma slice_avg (ha:Hue K a) (hb:Hue K b)
    (c:Cut) (A B:Band) {p:Nat.Primes} (hp:Unram K p) (v:FinEmb F p) :
    d K*(law ha).avg (fun σ=>(law hb).avg (slice ι c A B v σ)) =
      ∑ j∈c.js,blend (a*b) (von ℚ (p,j)) (von K (p,j)) *
        A.overlapMu B ((p.val:ℝ)^j.val):=by
  unfold slice
  simp only [← Prob.mul_avg,Prob.avg_sum, ← Prob.avg_mul]
  refine Sums.pointwise _ _ false (Sums.mul_left _ _ (Sums.mul_left _ _ (Sums.self _ _ True.intro))) (Sums.self _ _ True.intro) True.intro ?_
  intro j
  have h:=match_avg ha hb (step ι v j)
  rw [match_step ι v hp] at h
  rw [von,von,coeff_rat]
  simp only [PNT.logp,PP.p]
  (unfold blend at h ⊢;linear_combination log p.val*A.overlapMu B ((p.val:ℝ)^j.val)*h)
lemma prob_expect {U V:Type} [Fintype V] (q:Prob U) (f:U→V→ℝ) :
    q.avg (fun x=>𝔼 v,f x v)=𝔼 v,q.avg (fun x=>f x v):=by
  simp_rw [Finset.expect_eq_sum_div_card,div_eq_inv_mul, ← Prob.mul_avg,Prob.avg_sum]
lemma saving_avg (ha:Hue K a) (hb:Hue K b)
    (c:Cut) (A B:Band) :
    d K*(law ha).avg (fun σ=>(law hb).avg (saving ι c A B σ)) =
      blend (a*b)
        (stubs ℚ (c.unram K) c.js A B)
        (stubs K (c.unram K) c.js A B):=by
  unfold saving blend stubs
  simp_rw [Prob.avg_sum,prob_expect]
  refine Sums.along _ _ false (Sums.mul_left _ _ (Sums.self _ _ True.intro)) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ True.intro)) (Sums.mul_left _ _ (Sums.self _ _ True.intro))) True.intro ?_
  intro p hp
  refine Sums.pointwise (Finset.expect (Finset.univ (α:=FinEmb F p))) _ false (Sums.mul_left _ _ (Sums.self _ _ True.intro)) (Sums.probability _ _ rfl) True.intro ?_
  intro v
  rw [slice_avg ι ha hb c A B ((Finset.mem_filter.mp hp).2) v]
  refine Sums.pointwise _ _ false (Sums.self _ _ True.intro) (Sums.add _ (Sums.mul_left _ _ (Sums.self _ _ True.intro)) (Sums.mul_left _ _ (Sums.self _ _ True.intro))) True.intro ?_;intro;(simp only [blend] at *; ring)
def pole (A B:Band):=A.ell*B.mu+B.ell*A.mu
def pre (K:Type) [Field K] [NumberField K] (c:Cut) (a:ℝ) (A B:Band) :=
  pole A B - blend a
    (stubs ℚ (c.unram K) c.js A B)
    (stubs K (c.unram K) c.js A B)
variable {S:Scene} {P:Setup F S} [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]
variable {b:ℝ→Band} {m:ℝ→ℕ} {x:ℝ→Batch P K}
    {c:ℝ→Cut} {t:Finset ℝ} {w:ℝ} {ι}
lemma Offered.profile (h:Offered ι b m x c t (rate K b m t) w)
    (a:ℝ→ℝ) (ha:∀ i∈insert 0 t,Hue K (a i)) :
    0 ≤
      (d K*tray (rate K b m t) w x t -
        ∑ i∈insert 0 t,m i*(b i).ell*(spanU b m t - south (m i) (b i))) +
      ∑ p∈pairs (insert 0 t),m p.1*(m p.2:ℝ) *
        pre K (c p.2) (a p.1*a p.2) (b p.1) (b p.2):=by
  let q (i:ℝ):=if hi:i∈insert 0 t then law (ha i hi) else Prob.point 1
  unfold spanU
  rw [← pairs_cross (insert 0 t) (fun i=>m i*(b i).ell) (fun i=>south (m i) (b i))]
  rw [sub_add_eq_add_sub,sub_nonneg, ← sub_le_iff_le_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.price_avg q) (d_pos K).le)
  refine Sums.along _ _ false (Sums.sub _ (Sums.self _ _ True.intro) (Sums.self _ _ True.intro)) (Sums.mul_left _ _ (Sums.self _ _ True.intro)) True.intro ?_
  intro p hp
  obtain ⟨hi,hj,_⟩:=mem_pairs.mp hp
  rw [mul_left_comm]
  simp only [q,dite_eq_left hi,dite_eq_left hj]
  rw [saving_avg]
  (simp only [pre,pole,south] at *; linarith )
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally
structure Shelf (D:ℝ) (A:Band):Prop where
  large:10≤D
  lo:D⁻¹≤A.a
  hi:A.b≤D
  gap:D⁻¹≤A.b - A.a
  ratio:A.b≤2*A.a
def refBand:Band:=⟨1,1.5,by positivity,by norm_num⟩
def shift (A:Band) (i:ℝ):=A.scale (exp i)
lemma shift_a (A:Band) (i:ℝ):(shift A i).a=exp i*A.a:=A.a_scale (exp_pos i)
lemma shift_b (A:Band) (i:ℝ):(shift A i).b=exp i*A.b:=A.b_scale (exp_pos i)
lemma shift_comp (A:Band) (i j:ℝ) :
    shift (shift A i) j=shift A (j+i):=by
  unfold shift
  rw [exp_add,A.scale_mul (exp_pos _) (exp_pos _)]
lemma shift_zero (A:Band):shift A 0=A:=by simp [shift]
lemma shift_mu (A:Band) (i:ℝ):(shift A i).mu=A.mu/exp i:=A.mu_scale (exp_pos i)
variable {A B:Band} {D M:ℝ}
lemma shelf_ref (h:10≤D):Shelf D refBand:=by
  refine ⟨h,?_,?_,?_,?_⟩ <;> simp only [refBand] <;> (first | ((field_simp;linarith );done) | (linarith;done) | (norm_num;done))
lemma Shelf.mu_lo (h:Shelf D A):D⁻¹^3≤A.mu:=by
  obtain ⟨_,_,_,_,_⟩:=h
  (have l:10≤D:=(by assumption);have p:=A.pos;have q:=A.pos';have a:A.b≤D:=(by assumption);have x:=inv_anti₀ p (A.lt.le.trans a);have y:=inv_anti₀ q a;have z:D⁻¹≤A.b-A.a:=(by assumption);have b:0≤D⁻¹:=(by positivity);rw [pow_succ,sq];refine (mul_le_mul (mul_le_mul x y b (by positivity)) z b (by positivity)).trans ?_;unfold Band.mu;field_simp;exact le_rfl)
lemma Shelf.mu_hi (h:Shelf D A):A.mu≤D:=by
  (unfold Band.mu;have p:=A.pos';have l:=h.large;have q:=inv_anti₀ (show 0<D⁻¹ by positivity) h.lo;rw [inv_inv] at q;exact (sub_le_self _ (by positivity)).trans q)
lemma Shelf.shift_ratio (h:Shelf D A) (i:ℝ) :
    (shift A i).b≤2*(shift A i).a:=by
  rw [shift_a,shift_b]
  nlinarith [h.ratio,exp_pos i]
lemma Shelf.far (h:Shelf D A) (g:Shelf D B) {i j:ℝ} (gap:2*D^2≤j-i) :
    (shift A i).b<(shift B j).a ∧
    exp (-2*(j-i))≤(shift A i).a/(shift B j).b:=by
  have large:=h.large
  have dec:D^2<exp (j-i):=by nlinarith [add_one_le_exp (j-i)]
  rw [shift_b,shift_b,shift_a,shift_a,
    show exp j=exp (j-i)*exp i from by rw [← exp_add,sub_add_cancel]]
  constructor
  · (have p:=B.pos;have a:=h.hi;have u:=g.lo;have x:D<exp (j-i)*D⁻¹:=(by rw [← div_eq_mul_inv,lt_div_iff₀ (by linarith:0<D)];linarith);rw [mul_comm (exp (j-i)),mul_assoc];exact mul_lt_mul_of_pos_left ((a.trans_lt x).trans_le (mul_le_mul_of_nonneg_left u (Real.exp_pos _).le)) (Real.exp_pos _))
  rw [le_div_iff₀ (mul_pos (mul_pos (exp_pos _) (exp_pos _)) B.pos'),
    neg_mul,exp_neg,two_mul,exp_add,mul_inv]
  (have p:=B.pos';have q:=A.pos;have e:=Real.exp_pos (j-i);have z:=Real.exp_pos i;have k:=g.hi;have a:=h.lo;have r:=mul_le_mul_of_nonneg_right a e.le;have b:D≤exp (j-i)*D⁻¹:=(by rw [← div_eq_mul_inv,le_div_iff₀ (by linarith:0<D)];linarith);field_simp;linarith)
def Close (A:Band) (i:ℝ) :=
  |A.a - 1| ≤ exp (-3*i) ∧ |A.b - 1.5| ≤ exp (-3*i)
lemma close_shift {i:ℝ}
    (ha : |A.a - exp i| ≤ exp (-2*i))
    (hb : |A.b - 1.5*exp i| ≤ exp (-2*i)) :
    Close (shift A (-i)) i:=by
  rw [Close,shift_a,shift_b,
    show -3*i = -i + -2*i by ring,exp_add,exp_neg]
  constructor <;> (have u:=mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (Real.exp_pos i).le);have v:=mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Real.exp_pos i).le);rw [← abs_of_nonneg (inv_nonneg.mpr (Real.exp_pos i).le),← abs_mul,mul_sub,inv_mul_cancel₀ (Real.exp_pos i).ne',abs_of_nonneg (inv_nonneg.mpr (Real.exp_pos i).le)] at u;rw [← abs_of_nonneg (inv_nonneg.mpr (Real.exp_pos i).le),← abs_mul,mul_sub,mul_left_comm,inv_mul_cancel₀ (Real.exp_pos i).ne',mul_one,abs_of_nonneg (inv_nonneg.mpr (Real.exp_pos i).le)] at v;assumption)
lemma short_exp {i:ℝ} (h:2 ≤ i):exp (-3*i)≤1/7:=by
  rw [neg_mul,exp_neg]
  (field_simp;linarith [add_one_le_exp (3*i)])
lemma Close.shelf {i:ℝ} (h:Close A i) (hi:2 ≤ i) (hd:10≤D) :
    Shelf D A:=by
  constructor <;> linarith [abs_le.mp h.1,abs_le.mp h.2,short_exp hi,inv_anti₀ (by norm_num:(0:ℝ)<10) hd]
open DirSeries
def cut (j:ℝ):Cut :=
  ⟨(through (2*j)).image Prod.fst,(through (2*j)).image Prod.snd⟩
def Cut.rect (c:Cut):Finset PP:=c.ps ×ˢ c.js
lemma cut_yes {q:PP} {j:ℝ} (h:q.y≤2*j):q∈(cut j).rect :=
  Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (mem_through.mpr h),
    Finset.mem_image_of_mem _ (mem_through.mpr h)⟩
lemma cut_log {j:ℝ} {p} (h:p∈(cut j).ps):log p.val≤2*j:=by
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
  change PP at q
  change PNT.logp q.p≤_
  (have a:=mem_through.mp hq;rw [PP.y] at a;have b:(1:ℝ)≤q.k:=(by exact_mod_cast q.k_pos);linarith [mul_le_mul_of_nonneg_right b (PNT.logp_pos q.p).le])
structure Gaps (L:ℝ) (t:Finset ℝ):Prop where
  pos:∀ i∈t,0 < i
  gap:∀ i∈insert 0 t, ∀ j∈t,i<j→L≤j - i
variable {L:ℝ} {t:Finset ℝ} {m:ℝ→ℕ} {i j:ℝ}
lemma Gaps.no (h:Gaps L t):0∉t:=fun h0=>(h.pos 0 h0).false
lemma Gaps.nn (h:Gaps L t) (hi:i∈insert 0 t):0 ≤ i :=
  (Finset.mem_insert.mp hi).elim Eq.ge (fun k=>(h.pos i k).le)
lemma Gaps.le (h:Gaps L t) (hi:i∈t):L ≤ i:=by
  simpa using h.gap 0 (by simp) i hi (h.pos i hi)
lemma Gaps.next (h:Gaps L t) (hi:i∈insert 0 t)
    (hj:j∈insert 0 t) (lt:i<j):j∈t :=
  (Finset.mem_insert.mp hj).resolve_left ((h.nn hi).trans_lt lt).ne'
lemma Gaps.mono (h:Gaps L t) {l} (le:l≤L):Gaps l t :=
  ⟨h.pos,fun i hi j hj lt=>le.trans (h.gap i hi j hj lt)⟩
def amp (m:ℝ→ℕ) (i:ℝ):=m i/exp (i/2)
def energyFee (t:Finset ℝ) (f:ℝ→ℝ) := ∑ i∈t,f i^2*i
def Dyad (i:ℝ) (n:ℕ) :=
  (∃ k:ℕ,n=2^k) ∧
  exp (0.4*i)≤n∧(n:ℝ)≤2*exp (i/2)
structure Stock (M:ℝ) (t:Finset ℝ) (m:ℝ→ℕ):Prop where
  low:0 < m 0
  high:∀ i∈t,Dyad i (m i)
  limit:(∑ i∈insert 0 t,amp m i)≤M
lemma amp_nn (m:ℝ→ℕ) (i):0≤amp m i :=
  div_nonneg (Nat.cast_nonneg _) (exp_pos _).le
lemma amp_low (m:ℝ→ℕ):amp m 0=m 0:=by simp [amp]
lemma amp_sq (m:ℝ→ℕ) (i):amp m i^2=(m i:ℝ)^2*exp (-i):=by
  rw [amp,div_pow,sq (exp _), ← exp_add,add_halves,exp_neg,div_eq_mul_inv]
lemma Dyad.pos {n} (h:Dyad i n):0<n:=by exact_mod_cast ((Real.exp_pos (0.4*i)).trans_le h.2.1)
lemma south_nn (n:ℕ) (A:Band):0 ≤ south n A :=
  mul_nonneg (Nat.cast_nonneg _) A.mu_pos.le
lemma Shelf.south_amp (h:Shelf D A) (m:ℝ→ℕ) (hi:0 ≤ i) :
    south (m i) (shift A i)≤D*amp m i:=by
  rw [south,shift_mu,amp]
  have hle:=exp_le_exp.mpr (show i/2 ≤ i by linarith)
  (have y:=div_le_div₀ (show 0≤D by linarith [h.large]) h.mu_hi (Real.exp_pos _) hle;have z:=mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) (m i));rw [← mul_div_assoc _ D,mul_comm _ D,mul_div_assoc D] at z;exact z)
lemma Shelf.south_sq (h:Shelf D A) (m:ℝ→ℕ) (i:ℝ) :
    south (m i) (shift A i)≤D*amp m i^2:=by
  rw [south,shift_mu,amp_sq,exp_neg]
  rcases Nat.eq_zero_or_pos (m i) with e|e
  · rw [e]
    norm_num
  (have a:(1:ℝ) ≤ m i:=(by exact_mod_cast e);have hle:=mul_le_mul_of_nonneg_left h.mu_hi (Nat.cast_nonneg (α:=ℝ) (m i));have b:=mul_le_mul_of_nonneg_left a (show 0≤D*(m i:ℝ) by have L:=h.large;positivity);field_simp;linarith [h.mu_hi,mul_le_mul_of_nonneg_right a (show 0≤D by linarith [h.large])])
lemma prior_sub:prior t j ⊆ insert 0 t:=Finset.insert_subset_insert _ (Finset.filter_subset ..)
lemma Gaps.prior_lt (h:Gaps L t) (hj:j∈t) (hi:i∈prior t j):i<j:=by
  rcases Finset.mem_insert.mp hi with e | hi
  · exact e.trans_lt (h.pos j hj)
  exact (Finset.mem_filter.mp hi).2
lemma order_le (stock:Stock M t m) (g:Gaps L t) (hj:j∈t) :
    orderTotal m (prior t j) j≤M*exp (j/2):=by
  have sub:insert j (prior t j) ⊆ insert 0 t :=
    Finset.insert_subset (Finset.mem_insert_of_mem hj) prior_sub
  have le:=(Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>amp_nn m i)).trans stock.limit
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le (exp_pos (j/2)).le)
  rw [orderTotal, ← Finset.sum_insert (show j∉prior t j from fun h=>(g.prior_lt hj h).false),
    Nat.cast_sum]
  refine Sums.along _ _ false (Sums.self _ _ True.intro) (Sums.mul_right _ _ (Sums.self _ _ True.intro)) True.intro ?_
  intro i hi
  have:i≤j:=(Finset.mem_insert.mp hi).elim Eq.le (fun h=>(g.prior_lt hj h).le)
  have:=exp_le_exp.mpr (show i/2≤j/2 by linarith)
  (simp only [amp] at *; field_simp;nlinarith [exp_pos (i/2)])
def shifted (b:ℝ→Band) (i:ℝ):=shift (b i) i
structure Shapes (D:ℝ) (t:Finset ℝ) (b:ℝ→Band):Prop where
  shelf:∀ i∈insert 0 t,Shelf D (b i)
  close:∀ i∈t,Close (b i) i
namespace Shapes
variable {b:ℝ→Band}
lemma ordered (h:Shapes D t b) (g:Gaps (2*D^2) t) :
    Ordered (shifted b) (insert 0 t) where
  ratio i hi:=(h.shelf _ hi).shift_ratio i
  sep i hi j hj lt:=((h.shelf _ hi).far (h.shelf _ hj)
    (g.gap i hi j (g.next hi hj lt) lt)).1
lemma large (h:Shapes D t b):10≤D:=(h.shelf 0 (by simp)).large
lemma span_le (h:Shapes D t b) (g:Gaps L t) (stock:Stock M t m) :
    spanU (shifted b) m t≤D*M:=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left stock.limit (by linarith [h.large]))
  unfold spanU
  refine Sums.along _ _ false (Sums.self _ _ True.intro) (Sums.mul_left _ _ (Sums.self _ _ True.intro)) True.intro ?_
  exact fun i hi=>(h.shelf i hi).south_amp m (g.nn hi)
lemma span_lo (h:Shapes D t b) (stock:Stock M t m) :
    D⁻¹^3 ≤ spanU (shifted b) m t:=by
  refine le_trans ?_ (Finset.single_le_sum (fun i _=>south_nn (m i) (shifted b i))
    (Finset.mem_insert_self 0 t))
  rw [shifted,shift_zero]
  (unfold south;have a:(1:ℝ) ≤ m 0:=(by exact_mod_cast stock.low);exact (h.shelf 0 (by simp)).mu_lo.trans (le_mul_of_one_le_left (b 0).mu_pos.le a))
end Shapes
section
variable (K:Type) [Field K] [NumberField K]
private lemma outrun (D M:ℝ) (hd:10≤D) :
    ∀ᶠ j in atTop,M*exp (j/2)*(2*j) <
      D⁻¹^3/d K*(exp j*D⁻¹):=by
  have hd':0<D:=by positivity
  let c:=D⁻¹^3/d K*D⁻¹
  have hc:0<c:=by bound [d_pos K]
  have tend:Tendsto (fun j=>c*(exp (j/2)/(j/2))) atTop atTop:=by
    have t:=(tendsto_exp_div_pow_atTop 1).comp
      (tendsto_id.atTop_div_const (by norm_num:(0:ℝ)<2))
    simpa only [Function.comp_def,pow_one,id_eq] using t.const_mul_atTop hc
  filter_upwards [tend.eventually (eventually_gt_atTop (4*M)),eventually_gt_atTop 0]
    with j jh pos
  have:M*(2*j)<c*exp (j/2):=by
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)] at jh
    linarith
  nlinarith [exp_pos (j/2),show exp j=exp (j/2)*exp (j/2) by rw [← exp_add,add_halves],c]
lemma gearing (D M:ℝ) (hd:10≤D) :
    ∃ l:ℝ, ∀ {t m},Gaps l t→Stock M t m →
      ∀ᶠ w in atTop,
        ∀ b:ℝ→Band,Shapes D t b →
        Ordered (shifted b) (insert 0 t) ∧
        ∀ j∈t,Ready K (shifted b) m (prior t j) j (cut j) (rate K (shifted b) m t) w:=by
  obtain ⟨l,hl⟩:=eventually_atTop.1 ((outrun K D M hd).and (eventually_ge_atTop (2*D^2)))
  refine ⟨l, ?_⟩
  intro t m g stock
  have wide:∀ᶠ w in atTop, ∀ j∈t, ∃ T≤exp w,
      Safe K (radix ((cut j).unram K) (orderTotal m (prior t j) j)) T:=by
    rw [eventually_all_finset]
    intro j hj
    obtain ⟨T,hT⟩:=safe_exists (K:=K) (radix_pos ((cut j).unram K) (orderTotal m (prior t j) j))
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop T)] with w hw
    exact ⟨T,hw,hT⟩
  filter_upwards [wide] with w hw b shape
  have ord:=shape.ordered (g.mono (hl l le_rfl).2)
  refine ⟨ord, ?_⟩
  intro j hj
  have hj':j∈insert 0 t:=Finset.mem_insert_of_mem hj
  have dpos:=d_pos K
  have rlo:D⁻¹^3/d K≤rate K (shifted b) m t :=
    div_le_div_of_nonneg_right (shape.span_lo stock) dpos.le
  refine ⟨ord.subset (Finset.insert_subset hj' prior_sub),fun i=>g.prior_lt hj,
    by exact lt_of_lt_of_le (by positivity) rlo, ?_,hw _ hj⟩
  intro p hp
  rw [shifted,shift_a]
  refine lt_of_le_of_lt ?_ ((hl _ (g.le hj)).1.trans_le ?_)
  · (gcongr <;> linarith [order_le stock g hj,cut_log (Finset.mem_filter.mp hp).1,g.pos _ hj])
  · gcongr
    · exact le_trans (by positivity) rlo
    · exact (shape.shelf _ hj').lo
end
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Tally Zeta
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S:Scene} {P:Setup F S}
def baseW (K:Type) [Field K] [NumberField K] (w:ℝ) :=
  d K*(w - rdLog K/2)
structure CoarseItem (ι:K →+* F) (C w i:ℝ) (n:ℕ)
    (A:Band) (x:Batch P K):Prop where
  close:Close A i
  cube:x.Cube (w+i)
  tag:x.Tagged ι (shift A i) n
  entropy:baseW K (w+i) - n*(shift A i).ell - exp (-i)≤x.e
  excess:x.excess (shift A i) n≤C*n^2*exp (-i)*i
variable {ι:K →+* F}
lemma items (h:Coarse P ι) :
    ∃ C L:ℝ,0≤C∧2≤L ∧ ∀ i≥L, ∀ n,Dyad i n →
      ∀ᶠ w in atTop, ∃ A, ∃ x:Batch P K,CoarseItem ι C w i n A x:=by
  obtain ⟨C,h⟩:=h
  obtain ⟨L,h⟩:=eventually_atTop.1 ((eventually_ge_atTop 2).and h)
  refine ⟨|C|,L,abs_nonneg _,(h L le_rfl).1,?_⟩
  intro i hi n hn
  filter_upwards [(tendsto_atTop_add_const_right _ i tendsto_id).eventually
    ((h i hi).2 n hn.1 hn.2.1 hn.2.2)] with w hw
  obtain ⟨B,x,ha,hb,c,t,e,f⟩:=hw
  refine ⟨shift B (-i),x,close_shift ha hb,c, ?_, ?_, ?_⟩ <;>
    rw [shift_comp,add_neg_cancel,shift_zero]
  · exact t
  · exact e
  · have:0 ≤ i:=by linarith [(h i hi).1]
    exact f.trans (by gcongr;exact le_abs_self _)
def dev (w:ℝ) (x:Batch P K):=1 + |x.e - d K*w|
lemma dev_ge (w:ℝ) (x:Batch P K):1≤dev w x:=by (unfold dev;linarith [abs_nonneg (x.e - d K*w)])
def guardFee (K:Type) [Field K] [NumberField K] (C D M:ℝ) :=
  d K*C+D*(1+d K+d K * |rdLog K|)+D*M*(1+2*d K)
def debited (A:Band) (n:ℕ) (U:ℝ) :=
  n*A.ell*(U - south n A)
lemma low_price (x:Batch P K) (A:Band) (n:ℕ) (U:ℝ) (h:south n A≤U) :
    d K*point (U/d K) x - debited A n U ≤
      d K*x.excess A n - (U - south n A)*x.e:=by
  (have u (v:ℝ):d K*(v/d K*x.e)=v*x.e:=(by rw [← mul_assoc,mul_div_cancel₀ _ (d_pos K).ne']);change d K*(x.h-(U/d K)*x.e) - debited A n U≤d K*(x.h-(south n A/d K)*x.e) - _;rw [mul_sub,mul_sub (d K),u,u];linarith [show 0≤debited A n U from mul_nonneg (mul_nonneg (Nat.cast_nonneg _) A.ell_pos.le) (sub_nonneg.mpr h)])
variable {C D M w:ℝ} {m:ℝ→ℕ} {t:Finset ℝ} {a:ℝ→ℝ}
lemma high_price (hc:0≤C)
    {i:ℝ} {A:Band} {x:Batch P K} (z:Batch P K)
    (hi:1 ≤ i) (hm:0 < m i)
    (item:CoarseItem ι C w i (m i) A x) (hs:Shelf D A)
    (U:ℝ) (lo:south (m i) (shift A i)≤U) (hi':U≤D*M) :
    d K*(point (U/d K) x+U/d K*paid K w i) - debited (shift A i) (m i) U ≤
      south (m i) (shift A i)*z.e+guardFee K C D M*dev w z*(amp m i^2*i):=by
  let s:=south (m i) (shift A i)
  let T:=dev w z*(amp m i^2*i)
  have dpos:=d_pos K
  have sn:0 ≤ s:=south_nn ..
  have dge:=dev_ge w z
  have tp:amp m i^2*i≤T:=by exact le_mul_of_one_le_left (by positivity) dge
  have hdist:baseW K (w+i) - z.e ≤
      (1+d K+d K * |rdLog K|)*(dev w z*i):=by
    (have a:=le_mul_of_one_le_right (zero_le_one.trans dge) hi;have b:=le_mul_of_one_le_left (zero_le_one.trans hi) dge;have c:=mul_le_mul_of_nonneg_left b dpos.le;have r:=mul_le_mul_of_nonneg_left (neg_le_abs (rdLog K)) dpos.le;have v:=mul_le_mul_of_nonneg_left (show 1≤dev w z*i from hi.trans b) (mul_nonneg dpos.le (abs_nonneg (rdLog K)));unfold baseW dev at *;linarith [neg_le_abs (z.e-d K*w),mul_nonneg dpos.le (abs_nonneg (rdLog K))])
  have h₁:s*baseW K (w+i) ≤
      s*z.e+D*(1+d K+d K * |rdLog K|)*T:=by
    rw [← sub_le_iff_le_add', ← mul_sub]
    refine (mul_le_mul_of_nonneg_left hdist sn).trans ?_
    (have h:=mul_le_mul_of_nonneg_right (hs.south_sq m i) (show 0≤(1+d K+d K*|rdLog K|)*(dev w z*i) by positivity);unfold T s;linarith)
  have h₂:(U-s)*exp (-i)+U*(2*d K)*exp (-i)≤D*M*(1+2*d K)*T:=by
    have e:exp (-i)≤T:=by
      refine le_trans ?_ tp
      rw [amp_sq]
      (have a:(1:ℝ) ≤ m i:=(by exact_mod_cast hm);exact (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ a)).trans (le_mul_of_one_le_right (by positivity) hi))
    (have q:0≤U:=sn.trans lo;have h:=mul_le_mul (mul_le_mul_of_nonneg_right hi' (show 0≤1+2*d K by positivity)) e (Real.exp_pos _).le (mul_nonneg (q.trans hi') (by positivity));linarith [mul_nonneg sn (Real.exp_pos (-i)).le])
  have e:x.excess (shift A i) (m i)≤C*T:=by
    refine item.excess.trans ?_
    rw [mul_assoc C, ← amp_sq]
    nlinarith
  have bound:=mul_le_mul_of_nonneg_left item.entropy (sub_nonneg.mpr lo)
  have cost:paid K w i=baseW K (w+i)+2*d K*exp (-i):=by
    (simp only [paid,baseW,d] at *; ring)
  rw [cost]
  (have u (v:ℝ):d K*(v/d K*x.e)=v*x.e:=(by rw [← mul_assoc,mul_div_cancel₀ _ dpos.ne']);have f:d K*point (U/d K) x=d K*x.excess (shift A i) (m i) - (U-s)*x.e:=(by change d K*(x.h-U/d K*x.e)=d K*(x.h-s/d K*x.e) - _;rw [mul_sub,mul_sub (d K),u,u];ring);have v:=mul_le_mul_of_nonneg_left e dpos.le;rw [mul_add (d K),← mul_assoc (d K) (U/d K),mul_div_cancel₀ _ dpos.ne'];unfold guardFee;unfold T at h₁ h₂ v;unfold s at f h₁ h₂;unfold debited;linarith only [f,bound,h₁,h₂,v])
lemma span_one (b:ℝ→Band) (m:ℝ→ℕ) {i:ℝ} (hi:i∈insert 0 t) :
    south (m i) (b i) ≤ spanU b m t :=
  Finset.single_le_sum (fun _ _=>south_nn ..) hi
lemma tray_price {b:ℝ→Band} {x:ℝ→Batch P K}
    (hc:0≤C) (g:Gaps 1 t) (stock:Stock M t m)
    (sh:Shapes D t b)
    (item:∀ i∈t,CoarseItem ι C w i (m i) (b i) (x i)) :
    d K*tray (rate K (shifted b) m t) w x t -
        ∑ i∈insert 0 t,debited (shifted b i) (m i) (spanU (shifted b) m t) ≤
      d K*(x 0).excess (b 0) (m 0) +
        guardFee K C D M*dev w (x 0)*energyFee t (amp m):=by
  rw [tray,Finset.sum_insert g.no,mul_add,add_sub_add_comm]
  have lo:=low_price (x 0) _ _ _ (span_one (shifted b) m (Finset.mem_insert_self 0 t))
  refine (add_le_add_left lo _).trans ?_
  have eq:spanU (shifted b) m t - south (m 0) (shifted b 0) =
      ∑ i∈t,south (m i) (shifted b i):=by
    rw [spanU,Finset.sum_insert g.no,add_sub_cancel_left]
  rw [eq,show shifted b 0=b 0 from shift_zero _,sub_add_eq_add_sub,add_sub_assoc,add_le_add_iff_left,sub_le_iff_le_add',energyFee]
  refine Sums.along _ _ false (Sums.sub _ (Sums.mul_left _ _ (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro)) (Sums.add _ (Sums.mul_right _ _ (Sums.self _ _ True.intro)) (Sums.mul_left _ _ (Sums.self _ _ True.intro))) True.intro ?_
  intro i hi
  have hi':=Finset.mem_insert_of_mem (b:=(0:ℝ)) hi
  exact high_price hc (x 0) (g.le hi) (stock.high _ hi).pos (item i hi) (sh.shelf _ hi') _
    (span_one (shifted b) m hi') (sh.span_le g stock)
def payPairs (t:Finset ℝ) (f:ℝ→ℝ) (r:ℝ→ℝ→ℝ) :=
  ∑ p∈pairs (insert 0 t),f p.1*f p.2*r p.1 p.2
def preScaled (K:Type) [Field K] [NumberField K]
    (b:ℝ→Band) (a:ℝ→ℝ) (i j:ℝ) :=
  exp (i/2)*exp (j/2) *
    pre K (cut j) (a i*a j) (shifted b i) (shifted b j)
variable [IsGalois ℚ K] [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]
lemma master (coarse:Coarse P ι) (D M:ℝ) (hd:10≤D) (hm:0≤M) :
    ∃ C L:ℝ,0≤C∧1≤L ∧
    ∀ {t m},Gaps L t→Stock M t m →
    ∀ᶠ w in atTop,
      ∀ A,Shelf D A →
      ∀ z:Batch P K,z.Cube w→z.Tagged ι A (m 0) →
      ∃ b,b 0=A∧Shapes D t b ∧
      ∀ a,(∀ i∈insert 0 t,Hue K (a i)) →
      0 ≤
        d K*z.excess A (m 0)+C*dev w z*energyFee t (amp m) +
        payPairs t (amp m) (preScaled K b a):=by
  obtain ⟨C,T,hc,ht,item⟩:=items coarse
  obtain ⟨R,gear⟩:=gearing K D M hd
  refine ⟨guardFee K C D M,max T R,by (have h:=d_pos K;unfold guardFee;positivity),by grind,?_⟩
  intro t m g stock
  have all:∀ᶠ w in atTop, ∀ i∈t, ∃ A, ∃ x:Batch P K,CoarseItem ι C w i (m i) A x :=
    (eventually_all_finset t).mpr fun i hi =>
      item i ((le_max_left ..).trans (g.le hi)) _ (stock.high i hi)
  filter_upwards [all,gear (g.mono (le_max_right ..)) stock] with w all gear A shelf z cube tag
  have sel (i):∃ B, ∃ x:Batch P K,
      (i=0→B=A∧x=z)∧(i∈t → CoarseItem ι C w i (m i) B x):=by
    by_cases hi:i∈t
    · obtain ⟨B,x,h⟩:=all i hi
      exact ⟨B,x,fun e=>((g.pos i hi).ne' e).elim,fun _=>h⟩
    · exact ⟨A,z,fun _=>⟨rfl,rfl⟩,fun h=>(hi h).elim⟩
  choose b x low high using sel
  obtain ⟨rfl,rfl⟩:=low 0 rfl
  have sh:Shapes D t b :=
    ⟨fun i hi=>(Finset.mem_insert.mp hi).elim (fun e=>e ▸ shelf)
      (fun hi=>(high i hi).close.shelf (by exact ht.trans ((le_max_left ..).trans (g.le hi))) hd),
      fun i hi=>(high i hi).close⟩
  have ofr:Offered ι (shifted b) m x cut t (rate K (shifted b) m t) w:=by
    refine ⟨g.pos,(gear b sh).1,(gear b sh).2,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using cube
      exact (high i hi).cube
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rwa [shifted,shift_zero]
      exact (high i hi).tag
  refine ⟨b,rfl,sh,fun a ha=>(ofr.profile a ha).trans (add_le_add
    (tray_price hc (g.mono (by grind)) stock sh high) ?_)⟩
  unfold payPairs
  refine Sums.pointwise _ _ false (Sums.self _ _ True.intro) (Sums.self _ _ True.intro) True.intro ?_
  rintro ⟨i,j⟩
  unfold preScaled amp
  apply le_of_eq
  field_simp
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta
open Complex (ofReal)
variable (K:Type) [Field K] [NumberField K]
def reflect:Spectrum K ≃ Spectrum K :=
  Equiv.sigmaCongr (Equiv.subLeft 1) fun z=>finCongr (by
    have h:=analyticOrderAt_comp_of_deriv_ne_zero (f:=normxi K) (g:=fun x=>1-x)
      (z₀:=z) (by fun_prop) (by simp)
    rw [show normxi K ∘ (fun x=>1-x)=normxi K by ext1;simp [normxi,xi_symm]] at h
    exact congrArg ENat.toNat h)
lemma reflect_z (w):(reflect K w).z=1-w.z:=rfl
def coin (z:ℂ):=(z*(1-z))⁻¹
lemma norm_coin {K:Type} [Field K] [NumberField K] (w:Spectrum K) :
    ‖coin w.z‖ = w.mass:=by rw [coin,norm_inv,norm_mul,Spectrum.mass,one_div]
def ph (x:ℝ) (z:ℂ):=Complex.exp (log x*z)
lemma norm_ph (x:ℝ) (z:ℂ) : ‖ph x z‖ = exp (log x*z.re):=by
  rw [ph,Complex.norm_exp,Complex.re_ofReal_mul]
lemma norm_ph_bound {x:ℝ} (hx:0<x) {z:ℂ} (hp:0<z.re) (hq:z.re<1) :
    ‖ph x z‖ ≤ max 1 x:=by
  rw [norm_ph]
  rcases le_total (log x) 0 with l | l
  · exact (exp_le_one_iff.mpr (by nlinarith)).trans (le_max_left ..)
  · have h:=exp_le_exp.mpr (show log x*z.re≤log x by nlinarith)
    rw [exp_log hx] at h
    exact h.trans (le_max_right ..)
def ray (x y:ℝ) (z:ℂ) :=
  coin z*(ph x z*ph y (1-z) - (x+y)/2)
def lens (x y:ℝ) := ∑' w:Spectrum K,ray x y w.z
lemma ray_symm (x y:ℝ) (z:ℂ) :
    ray y x (1-z)=ray x y z:=by
  rw [ray,coin,sub_sub_cancel,mul_comm (1-z),add_comm (y:ℂ),mul_comm (ph y _)]
  rfl
lemma lens_symm (x y:ℝ):lens K x y=lens K y x:=by
  symm
  unfold lens
  rw [← (reflect K).tsum_eq]
  simp_rw [reflect_z,ray_symm]
lemma ph_pow {x:ℝ} (hx:0<x) (z:ℂ):(x:ℂ)^z=ph x z :=
  (congrArg (fun r:ℝ=>(r:ℂ)^z) (exp_log hx).symm).trans (phase_eq ..)
lemma ratio_prod {x y:ℝ} (hx:0<x) (hy:0<y) (z:ℂ) :
    x*ph (y/x) (1-z)=ph x z*ph y (1-z):=by
  unfold ph
  rw [log_div hy.ne' hx.ne',Complex.ofReal_sub]
  nth_rw 1 [show (x:ℂ)=Complex.exp (log x) by rw [← Complex.ofReal_exp,exp_log hx]]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring
variable [IsGalois ℚ K] {x y:ℝ}
lemma lens_sum (hx:0<x) (hy:0<y) :
    HasSum (fun w:Spectrum K=>ray x y w.z) (lens K x y):=by
  apply Summable.hasSum
  set c := ‖((x:ℂ)+y)/2‖
  refine ((summable_mass K).mul_right (max 1 x*max 1 y+c)).of_norm_bounded ?_
  intro w
  rw [ray,norm_mul,norm_coin]
  apply mul_le_mul_of_nonneg_left _ w.mass_pos.le
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  have hy':=(reflect K w).strip
  rw [reflect_z] at hy'
  gcongr
  · exact norm_ph_bound hx w.strip.1 w.strip.2
  · exact norm_ph_bound hy hy'.1 hy'.2
lemma lens_wave (hy:0<y) (le:y≤x) :
    lens K x y=x*waves K (y/x):=by
  have hx:=hy.trans_le le
  have p:=div_pos hy hx
  have h:=((lens_sum K hx hy).add (lens_sum K hy hx)).div_const (2:ℂ)
  rw [← lens_symm K x y,add_self_div_two] at h
  refine h.unique (((waves_sum K ⟨p.le,(div_le_one hx).mpr le⟩).mul_left (x:ℂ)).congr_fun ?_)
  intro w
  have h':=ratio_prod hx hy (1-w.z)
  rw [sub_sub_cancel] at h'
  rw [ray,ray,coin,mul_comm (ph y w.z), ← h', ← ratio_prod hx hy,
    Spectrum.signal,ph_pow p,ph_pow p]
  rw [← mul_div_assoc (x:ℂ),mul_sub (x:ℂ),show (x:ℂ)*ofReal (y/x)=y by
    exact_mod_cast mul_div_cancel₀ _ hx.ne']
  rw [mul_assoc (2:ℂ), ← div_div]
  ring
def glass (x y:ℝ):=(lens K x y).re
omit [IsGalois ℚ K] in
lemma glass_symm (x y:ℝ):glass K x y=glass K y x:=congrArg Complex.re (lens_symm K x y)
lemma lens_explicit (hy:0<y) (le:y≤x) :
    lens K x y=ofReal (
      (x-y)*(log y-log x+offsetTerm K) +
        d K/2*x*arch (k K) (y/x)+x*ramps K (y/x)):=by
  have hx:=hy.trans_le le
  rw [lens_wave K hy le,explicit K ⟨div_pos hy hx,(div_le_one hx).mpr le⟩,
    log_div hy.ne' hx.ne', ← Complex.ofReal_mul]
  congr 1
  grind
lemma glass_explicit (hy:0<y) (le:y≤x) :
    glass K x y =
      (x-y)*(log y-log x+offsetTerm K) +
        d K/2*x*arch (k K) (y/x)+x*ramps K (y/x):=by
  rw [glass,lens_explicit K hy le,Complex.ofReal_re]
lemma glass_sum (hx:0<x) (hy:0<y) :
    HasSum (fun w:Spectrum K=>ray x y w.z) (ofReal (glass K x y)):=by
  have eg:ofReal (glass K x y)=lens K x y:=by
    rcases le_total y x with xy | xy
    · rw [glass_explicit K hy xy,lens_explicit K hy xy]
    · rw [glass_symm,lens_symm,glass_explicit K hx xy,lens_explicit K hx xy]
  rw [eg]
  exact lens_sum K hx hy
lemma glass_self (hx:0<x):glass K x x=0:=by
  have h:waves K 1=0:=by
    simp [waves,Spectrum.signal]
  rw [glass,lens_wave K hx le_rfl,div_self hx.ne',h,mul_zero,Complex.zero_re]
def u (A:Band):=A.a⁻¹
def v (A:Band):=A.b⁻¹
lemma vp (A:Band):0<v A:=inv_pos.mpr A.pos'
lemma vu (A:Band):v A<u A:=inv_lt_inv₀ A.pos' A.pos |>.mpr A.lt
lemma up (A:Band):0<u A:=(vp A).trans (vu A)
def flash (A:Band) (z:ℂ):=ph (u A) z - ph (v A) z
def corners (A B:Band) (g:ℝ→ℝ→ℝ) :=
  g (u A) (u B) - g (v A) (u B) - g (u A) (v B)+g (v A) (v B)
def toll (A B:Band) (z:ℂ):=coin z*flash A z*flash B (1-z)
lemma corners_sum (A B:Band) :
    HasSum (fun w:Spectrum K=>toll A B w.z) (ofReal (corners A B (glass K))):=by
  rw [corners,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_sub]
  refine ((((glass_sum K (up A) (up B)).sub (glass_sum K (vp A) (up B))).sub
    (glass_sum K (up A) (vp B))).add (glass_sum K (vp A) (vp B))).congr_fun (fun w => ?_)
  unfold ray toll flash
  ring
lemma u_shift (A:Band) (i:ℝ):u (shift A i)=exp (-i)*u A:=by
  rw [u,u,exp_neg,shift_a,mul_inv]
lemma v_shift (A:Band) (i:ℝ):v (shift A i)=exp (-i)*v A:=by
  rw [v,v,exp_neg,shift_b,mul_inv]
lemma flash_shift (A:Band) (i:ℝ) (z:ℂ) :
    flash (shift A i) z=Complex.exp (-i*z)*flash A z:=by
  rw [flash,flash,u_shift,v_shift]
  unfold ph
  rw [log_mul (exp_pos _).ne' (up A).ne',log_mul (exp_pos _).ne' (vp A).ne',log_exp]
  simp only [Complex.ofReal_add,Complex.ofReal_neg,add_mul,Complex.exp_add,mul_sub]
def kernel (A B:Band) (i j:ℝ) :=
  exp (i/2)*exp (j/2)*corners (shift A i) (shift B j) (glass K)
def carrier (z:ℂ) (t:ℝ):=Complex.exp (t*(z-1/2))
lemma kernel_sum (A B:Band) (i j:ℝ) :
    HasSum (fun w:Spectrum K=>toll A B w.z*carrier w.z (j-i)) (ofReal (kernel K A B i j)):=by
  rw [kernel,Complex.ofReal_mul]
  refine ((corners_sum K _ _).mul_left _).congr_fun (fun w => ?_)
  rw [toll,toll,flash_shift,flash_shift,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_exp]
  rw [carrier,show ofReal (j-i)*(w.z-1/2) =
    ofReal (i/2)+ofReal (j/2)+(-i*w.z)+(-j*(1-w.z)) by push_cast;ring]
  simp only [Complex.exp_add]
  ac_rfl
omit [IsGalois ℚ K] in
lemma kernel_symm (A B:Band) (i j:ℝ) :
    kernel K A B i j=kernel K B A j i:=by
  rw [kernel,kernel,mul_comm (exp (i/2))]
  apply congrArg (fun z=>exp (j/2)*exp (i/2)*z)
  generalize shift A i=X;generalize shift B j=Y
  rw [corners,corners,glass_symm K (u X) (u Y),glass_symm K (u X) (v Y),
    glass_symm K (v X) (u Y),glass_symm K (v X) (v Y)]
  ring
lemma norm_carrier (z:ℂ) (t:ℝ) :
    ‖carrier z t‖ = exp (t*(z.re-1/2)):=by
  rw [carrier,Complex.norm_exp,Complex.re_ofReal_mul]
  simp
lemma flash_ne (A:Band) {z:ℂ} (hz:0<z.re):flash A z≠0:=by
  rw [flash,Ne,sub_eq_zero]
  intro e
  have e':=congrArg (‖·‖) e
  rw [norm_ph,norm_ph,exp_eq_exp] at e'
  nlinarith [log_lt_log (vp A) (vu A)]
lemma toll_ne (A B:Band) (w:Spectrum K):toll A B w.z≠0 :=
  mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero w.ne w.one_sub_ne)) (flash_ne A w.strip.1))
    (flash_ne B w.strip')
variable {D:ℝ} {A B:Band}
lemma Shelf.u_le (s:Shelf D A):u A≤D:=by (have l:=s.large;have e:=inv_anti₀ (show 0<D⁻¹ by positivity) s.lo;rw [inv_inv] at e;exact e)
lemma Shelf.norm_flash (s:Shelf D A) {z:ℂ} (hp:0<z.re) (hq:z.re<1) :
    ‖flash A z‖ ≤ 2*D:=by
  refine (norm_sub_le ..).trans ((add_le_add
    (norm_ph_bound (up A) hp hq) (norm_ph_bound (vp A) hp hq)).trans ?_)
  (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> linarith [s.u_le,s.large,vu A])
lemma norm_toll (s:Shelf D A) (r:Shelf D B) (w:Spectrum K) :
    ‖toll A B w.z‖ ≤ w.mass*(2*D)^2:=by
  have h:=(reflect K w).strip
  rw [reflect_z] at h
  rw [toll,norm_mul,norm_mul,norm_coin,sq,← mul_assoc]
  have:=w.mass_pos
  gcongr
  · nlinarith [s.large]
  · exact s.norm_flash w.strip.1 w.strip.2
  · exact r.norm_flash h.1 h.2
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta DirSeries Tally
lemma exp_y (q:PP):exp q.y=(q.p.val:ℝ)^q.k:=by
  rw [PP.y,PNT.logp,exp_nat_mul,exp_log (by exact_mod_cast q.p.property.pos)]
variable (K:Type) [Field K] [NumberField K]
lemma ell_logs (A:Band):A.ell=log (u A) - log (v A):=by
  rw [Band.ell,u,v,log_inv,log_inv,log_div A.pos'.ne' A.pos.ne']
  ring
omit [NumberField K] in
lemma ramps_zero {x:ℝ} (hx:1/2≤x):ramps K x=0:=by
  rw [ramps]
  refine (tsum_congr (g:=fun _=>(0:ℝ)) ?_).trans tsum_zero
  · intro q
    have h:(2:ℝ)≤q.p.val:=by exact_mod_cast q.p.property.two_le
    have h':=pow_le_pow_right₀ ((by linarith):1≤(q.p.val:ℝ)) (show 1≤q.k from q.k_pos)
    rw [exp_neg,exp_y,max_eq_right (by (field_simp;nlinarith )),mul_zero]
lemma mu_eq (A:Band):A.mu=u A - v A:=rfl
lemma arch_edge (A:Band) :
    u A*arch 1 (v A/u A) = -2*A.edge:=by
  have hp:=up A
  rw [arch_one ⟨div_nonneg (vp A).le hp.le,(div_lt_one hp).mpr (vu A)⟩,
    show 1 - v A/u A=A.mu/u A by (field_simp;linarith [mu_eq A]),
    log_div (vp A).ne' hp.ne',log_div A.mu_pos.ne' hp.ne']
  change _ = -2*((u A*log (u A) - v A*log (v A) - A.mu*log A.mu)/2)
  rw [mul_add, ← mul_assoc,mul_div_cancel₀ _ hp.ne',
    ← mul_assoc (u A),mul_div_cancel₀ _ hp.ne',mu_eq]
  ring
lemma diagonal [IsGalois ℚ K] [IsTotallyComplex K] (A:Band) (hr:A.b≤2*A.a) :
    kernel K A A 0 0=2*d K*A.target K:=by
  have half:1/2≤v A/u A:=by
    rw [v,u,inv_div_inv]
    (rw [le_div_iff₀ A.pos'];linarith)
  rw [kernel,zero_div,exp_zero,one_mul,one_mul,shift_zero,
    corners,glass_self K (up A),glass_self K (vp A),glass_symm K (v A) (u A),
    glass_explicit K (vp A) (vu A).le,ramps_zero K half,
    offsetTerm,C,k_complex,Nat.cast_one,div_one,mul_assoc (_/2) (u A),arch_edge,
    ← mu_eq,Band.target,ell_logs,show wt K=(d K)⁻¹ from rfl]
  (have x:=d_pos K;field_simp;ring)
def wedge (q:PP) (x y:ℝ):=max (exp (-q.y)*x-y) 0
private lemma imax {a b:ℝ} (ha:0<a) (hb:0<b) :
    (max a b)⁻¹=min a⁻¹ b⁻¹:=by (rcases le_total a b with h|h <;> first | rw [max_eq_right h,min_eq_right (inv_anti₀ ha h)] | rw [max_eq_left h,min_eq_left (inv_anti₀ hb h)])
private lemma imin {a b:ℝ} (ha:0<a) (hb:0<b) :
    (min a b)⁻¹=max a⁻¹ b⁻¹:=by (rcases le_total a b with h|h <;> first | rw [min_eq_left h,max_eq_left (inv_anti₀ ha h)] | rw [min_eq_right h,max_eq_right (inv_anti₀ hb h)])
lemma corners_wedge (q:PP) (A B:Band) :
    corners A B (wedge q) = -A.overlapMu B (exp q.y):=by
  rw [Band.overlapMu,imax (mul_pos (exp_pos _) A.pos) B.pos,
    imin (mul_pos (exp_pos _) A.pos') B.pos',mul_inv,mul_inv,← exp_neg]
  change _ = - max 0 (min (exp (-q.y)*u A) (u B) - max (exp (-q.y)*v A) (v B))
  have le:=mul_lt_mul_of_pos_left (vu A) (exp_pos (-q.y))
  (have h:=vu B;simp only [corners,wedge,max_def,min_def];split_ifs <;> linarith)
def wakes (S:Finset PP) (x y:ℝ) :=
  ∑ q∈S,von K q*wedge q x y
omit [NumberField K] in
lemma corners_wakes (c:Cut) (A B:Band) :
    corners A B (wakes K c.rect) = -stubs K c.ps c.js A B:=by
  simp only [corners,wakes,stubs,Cut.rect,Finset.sum_product]
  refine Sums.pointwise _ _ false (Sums.add _ (Sums.sub _ (Sums.sub _ (Sums.self _ _ True.intro) (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro)) (Sums.neg _ (Sums.self _ _ True.intro)) True.intro ?_;intro p
  refine Sums.pointwise _ _ false (Sums.add _ (Sums.sub _ (Sums.sub _ (Sums.self _ _ True.intro) (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro)) (Sums.self _ _ True.intro)) (Sums.neg _ (Sums.self _ _ True.intro)) True.intro ?_;intro j
  have e:=corners_wedge (p,j) A B
  rw [exp_y] at e
  (unfold corners at e;linear_combination von K (p,j)*e)
variable {x y t:ℝ}
omit [NumberField K] in
lemma wakes_through (hx:0<x) (lo:exp (-t)≤y/x) :
    wakes K (through t) x y=x*ramps K (y/x):=by
  rw [wakes,ramps_cut K _ _ lo]
  refine Sums.pointwise _ _ false (Sums.self _ _ True.intro) (Sums.mul_left _ _ (Sums.self _ _ True.intro)) True.intro ?_
  intro q
  rw [mul_left_comm x,mul_max_of_nonneg _ _ hx.le,mul_zero,mul_sub,
    mul_div_cancel₀ _ hx.ne',wedge,mul_comm x]
omit [NumberField K] in
lemma wakes_rect (R:Finset PP) (hx:0<x) (lo:exp (-t)≤y/x) :
    x*ramps K (y/x)=wakes K R x y+wakes K (through t \ R) x y:=by
  rw [← wakes_through K hx lo,wakes,wakes,wakes,
    ← Finset.sum_union disjoint_sdiff_self_right,Finset.union_sdiff_self_eq_union]
  apply Finset.sum_subset Finset.subset_union_right
  intro q _ hq
  rw [mem_through,not_le] at hq
  have le:=(le_div_iff₀ hx).mp ((exp_le_exp.mpr (neg_le_neg hq.le)).trans lo)
  rw [wedge,max_eq_right (sub_nonpos.mpr le),mul_zero]
def bill (S:Finset PP) := ∑ q∈S,von K q
omit [NumberField K] in
lemma wakes_sub (S:Finset PP) (x:ℝ) (hy:0<y) :
    |wakes K S x y - wakes K S x 0| ≤ bill K S*y:=by
  unfold wakes bill
  apply abs_le.mpr
  constructor <;> (first | refine Sums.pointwise _ _ false (Sums.neg _ (Sums.mul_right _ _ (Sums.self _ _ True.intro))) (Sums.sub _ (Sums.self _ _ True.intro) (Sums.self _ _ True.intro)) True.intro ?_ | refine Sums.pointwise _ _ false (Sums.sub _ (Sums.self _ _ True.intro) (Sums.self _ _ True.intro)) (Sums.mul_right _ _ (Sums.self _ _ True.intro)) True.intro ?_) <;> intro q <;> (have e:=von_nonneg K q;have ha:max (exp (-q.y)*x-0) 0 - y ≤ max (exp (-q.y)*x-y) 0:=(by simp only [max_def];split_ifs <;> linarith);have hb:max (exp (-q.y)*x-y) 0 ≤ max (exp (-q.y)*x-0) 0:=(max_le_max (by linarith) le_rfl);unfold wedge;linarith [mul_le_mul_of_nonneg_left ha e,mul_le_mul_of_nonneg_left hb e,mul_nonneg e hy.le])
variable (L:Type) [Field L] [NumberField L]
def clean (j:ℝ):Cut:=⟨(cut j).unram L,(cut j).js⟩
variable [IsGalois ℚ K]
lemma bill_clean :
    ∃ C:ℝ,0≤C ∧ ∀ {j t:ℝ},0≤t→t≤2*j →
      bill K (through t \ (clean L j).rect)≤C*t:=by
  obtain ⟨s,hs⟩:=out_finset (cofinite_unram L)
  refine ⟨s.card*d K,by nlinarith [d_pos K],?_⟩
  intro j t ht le
  have map:∀ q∈through t \ (clean L j).rect,q.p∈s:=by
    intro q hq
    obtain ⟨q1,q2⟩:=Finset.mem_sdiff.mp hq
    obtain ⟨q3,q4⟩:=Finset.mem_product.mp (cut_yes ((mem_through.mp q1).trans le))
    exact of_not_not fun bad=>q2 (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨q3,hs q.p bad⟩,q4⟩)
  rw [bill, ← Finset.sum_fiberwise_of_maps_to map,mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p _=>von_sum_one K ht p _ (fun q h => ?_)
  obtain ⟨hq,e⟩:=Finset.mem_filter.mp h
  exact ⟨e,mem_through.mp (Finset.mem_sdiff.mp hq).1⟩
def blemish (j t:ℝ) (x y:ℝ) :=
  glass K x y -
    (x-y)*(log y-log x+offsetTerm K) -
    d K/2*x*arch (k K) 0 -
    wakes K (clean L j).rect x y -
    wakes K (through t \ (clean L j).rect) x 0
omit [IsGalois ℚ K] in
lemma corners_blemish (A B:Band) (j t:ℝ) :
    corners A B (blemish K L j t) =
      corners A B (glass K) - (pole A B - stubs K ((cut j).unram L) (cut j).js A B):=by
  have h:corners A B (wakes K (clean L j).rect) = -stubs K ((cut j).unram L) (cut j).js A B :=
    corners_wakes K (clean L j) A B
  rw [pole,mu_eq,mu_eq,ell_logs,ell_logs]
  (simp only [corners,blemish] at *; linarith )
omit [IsGalois ℚ K] in
lemma arch_cost :
    ∃ C:ℝ,0<C ∧ ∀ {t x y:ℝ},0<y→y≤x→exp (-t)≤y/x →
      |x*(arch (k K) (y/x)-arch (k K) 0)| ≤ C*y*(1+t):=by
  obtain ⟨C,hc,h⟩:=arch_small (k:=k K) (by (rcases k_cases K with e|e <;> rw [e] <;> norm_num))
  refine ⟨C,hc,?_⟩
  intro t x y hy le lo
  have hx:=hy.trans_le le
  have hp:=div_pos hy hx
  have h1:=(div_le_one hx).mpr le
  have lg : |log (y/x)| ≤ t:=by (simp only [abs_le,abs_lt] at *; constructor <;> linarith [log_nonpos hp.le h1,(le_log_iff_exp_le hp).mpr lo])
  rw [abs_mul,abs_of_pos hx]
  apply (mul_le_mul_of_nonneg_left (h _ ⟨hp.le,h1⟩) hx.le).trans
  rw [← mul_assoc,mul_left_comm x,mul_div_cancel₀ _ hx.ne']
  (field_simp;linarith )
lemma blemish_cost :
    ∃ C:ℝ,0<C ∧ ∀ {j t x y:ℝ},0≤t→t≤2*j →
      0<y→y≤x→exp (-t)≤y/x →
      |blemish K L j t x y| ≤ C*y*(1+t):=by
  obtain ⟨A,ha,a⟩:=arch_cost K
  obtain ⟨B,hb,b⟩:=bill_clean K L
  have dpos:=d_pos K
  refine ⟨d K/2*A+B,by positivity, ?_⟩
  intro j t x y ht tj hy le lo
  set S:=through t \ (clean L j).rect
  have hbill:bill K S≤B*t:=b ht tj
  rw [blemish,glass_explicit K hy le,wakes_rect K (clean L j).rect (hy.trans_le le) lo]
  (obtain ⟨a₁,a₂⟩:=abs_le.mp (a hy le lo);obtain ⟨w₁,w₂⟩:=abs_le.mp (wakes_sub K S x hy);rw [abs_le];constructor <;> linarith [mul_le_mul_of_nonneg_left a₁ dpos.le,mul_le_mul_of_nonneg_left a₂ dpos.le,mul_le_mul_of_nonneg_right hbill hy.le,mul_nonneg hb hy.le])
def traceDue (A B:Band) (i j:ℝ) :=
  exp (i/2)*exp (j/2) *
    (pole (shift A i) (shift B j) -
      stubs K ((cut j).unram L) (cut j).js (shift A i) (shift B j))
lemma trace_cost (D:ℝ) (hd:10≤D) :
    ∃ C:ℝ,0<C ∧ ∀ {A B:Band} {i j:ℝ},Shelf D A→Shelf D B →
      0 ≤ i→2*D^2≤j-i →
      |kernel K A B i j - traceDue K L A B i j| ≤
        C*(exp (-(j-i)/2)*(1+2*(j-i))):=by
  obtain ⟨C,hc,h⟩:=blemish_cost K L
  refine ⟨4*C*D,by positivity,?_⟩
  intro A B i j a b hi gap
  let X:=shift A i
  let Y:=shift B j
  let t:=2*(j-i)
  obtain ⟨xy,lo⟩:=a.far b gap
  have lx:u Y<v X:=(inv_lt_inv₀ Y.pos X.pos').mpr xy
  have elo:exp (-t)≤v Y/u X:=by
    rw [v,u,inv_div_inv]
    simpa [t] using lo
  have hY:u Y≤exp (-j)*D:=by rw [u_shift];(gcongr <;> linarith [b.u_le,exp_pos (-j)])
  let r:=C*(exp (-j)*D)*(1+t)
  let f:=blemish K L j t
  have cost (x y) (xh:x∈Set.Icc (v X) (u X)) (yh:y∈Set.Icc (v Y) (u Y)) :
      |f x y| ≤ r:=by
    have hx:=(vp X).trans_le xh.1
    have hy:=(vp Y).trans_le yh.1
    refine (h (by nlinarith:0≤t) (by linarith) hy ((yh.2.trans lx.le).trans xh.1) (elo.trans ?_)).trans ?_
    · gcongr
      · exact yh.1
      · exact xh.2
    · (have a:0≤t:=(by unfold t;nlinarith);exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (yh.2.trans hY) hc.le) (by positivity))
  have all : |corners X Y f| ≤ 4*r:=by
    have x1:=Set.left_mem_Icc.mpr (vu X).le
    have x2:=Set.right_mem_Icc.mpr (vu X).le
    have y1:=Set.left_mem_Icc.mpr (vu Y).le
    have y2:=Set.right_mem_Icc.mpr (vu Y).le
    (unfold corners;rw [abs_le];constructor <;> linarith only [abs_le.mp (cost _ _ x1 y1),abs_le.mp (cost _ _ x1 y2),abs_le.mp (cost _ _ x2 y1),abs_le.mp (cost _ _ x2 y2)])
  rw [kernel,traceDue, ← mul_sub, ← corners_blemish K L X Y j t]
  have pp:=mul_pos (exp_pos (i/2)) (exp_pos (j/2))
  rw [abs_mul,abs_of_pos pp]
  apply (mul_le_mul_of_nonneg_left all pp.le).trans
  rw [show -(j-i)/2=i/2+j/2 + -j by ring,exp_add,exp_add]
  linarith
lemma decays (C:ℝ) :
    Tendsto (fun r=>C*(exp (-r/2)*(1+2*r))) atTop (nhds 0):=by
  have h:=((tendsto_exp_neg_atTop_nhds_zero.add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 4)).const_mul C).comp
      (tendsto_id.atTop_div_const (by positivity:(0:ℝ)<2))
  simp only [Function.comp_def,id_eq,pow_one,mul_zero,add_zero] at h
  apply h.congr
  intro r
  rw [neg_div]
  ring
lemma trace_small (D ε:ℝ) (hd:10≤D) (he:0<ε) :
    ∃ R:ℝ, ∀ {A B:Band} {i j:ℝ},Shelf D A→Shelf D B →
      0 ≤ i→R≤j-i →
      |kernel K A B i j - traceDue K L A B i j| ≤ ε:=by
  obtain ⟨C,_,h⟩:=trace_cost K L D hd
  obtain ⟨R,hR⟩:=eventually_atTop.mp
    ((eventually_ge_atTop (2*D^2)).and ((decays C).eventually (ge_mem_nhds he)))
  exact ⟨R,fun a b hi g=>(h a b hi (hR _ g).1).trans (hR _ g).2⟩
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally
private lemma log_error {a b:ℝ} (ha:1/2≤a) (hb:1/2≤b) :
    log a - log b≤2 * |a-b| := by
  rw [← log_div (by positivity) (by positivity)]
  apply (log_le_sub_one_of_pos (by positivity)).trans
  (rw [sub_le_iff_le_add,div_le_iff₀ (by linarith:0<b)];linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (a-b)),le_abs_self (a-b)])
lemma ph_error {a b j:ℝ} {z:ℂ} (hp:0<z.re) (hq:z.re<1)
    (hb:1≤b) (hj:2≤j) (h : |a-b| ≤ exp (-3*j)) :
    ‖ph a⁻¹ z - ph b⁻¹ z‖ ≤ 8*exp (-3*j/2) * √‖z‖ := by
  have sm:=short_exp hj
  have ha:1/2≤a:=by grind
  let t:=log b⁻¹
  let u:=log b - log a
  have ht:t≤0:=log_nonpos (by positivity) (by (field_simp;linarith ))
  have hu : |u| ≤ 2*exp (-3*j):=by (have c:1/2≤b:=(by linarith);have e:=log_error c ha;rw [abs_sub_comm] at e;unfold u;rw [abs_le];constructor <;> linarith [log_error ha c])
  have cl:min 1 (|u| * ‖z‖)≤2*exp (-3*j/2) * √‖z‖ := by
    have e:exp (-3*j)=exp (-3*j/2)^2:=by rw [sq,← exp_add,add_halves]
    (by_cases p:1≤2*exp (-3*j/2)*√‖z‖; exact (min_le_left _ _).trans p;apply (min_le_right _ _).trans;have v:=mul_le_mul_of_nonneg_right hu (norm_nonneg z);rw [e] at v;apply v.trans;nth_rw 1 [← Real.sq_sqrt (norm_nonneg z)];linarith [mul_le_mul_of_nonneg_left (not_le.mp p).le (show 0≤exp (-3*j/2)*√‖z‖ by positivity),show 0≤exp (-3*j/2)*√‖z‖ by positivity])
  rw [ph,ph,show log a⁻¹=t+u by dsimp [t,u];rw [log_inv,log_inv];ring,
    ← phase_eq,← phase_eq]
  apply (phase_sub z hp.le hq.le t u (by linarith)).trans
  have:=exp_le_one_iff.mpr (show t*z.re≤0 by nlinarith)
  (apply (mul_le_of_le_one_left (by positivity:0≤4*min 1 (|u| *‖z‖)) this).trans;linarith)
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {D i j:ℝ} {A B:Band}
lemma flash_error (hj:2≤j) (h:Close B j) (w:Spectrum K) :
    ‖flash B (1-w.z) - flash refBand (1-w.z)‖ ≤ 16*exp (-3*j/2) * √w.h:=by
  have hh : ‖1-w.z‖ ≤ w.h:=(norm_sub_le ..).trans (by rw [norm_one];exact le_rfl)
  have hs:=(reflect K w).strip
  rw [reflect_z] at hs
  rw [flash,flash,sub_sub_sub_comm]
  apply (norm_sub_le ..).trans
  apply (add_le_add (ph_error hs.1 hs.2 le_rfl hj h.1)
    (ph_error hs.1 hs.2 (by norm_num) hj h.2)).trans
  (field_simp;linarith [sqrt_le_sqrt hh,exp_pos (-3*j/2)])
lemma toll_error (s:Shelf D A) (hi:0 ≤ i) (hj:2≤j) (hr:i≤j∨RH K)
    (h:Close B j) (w:Spectrum K) :
    ‖toll A B w.z*carrier w.z (j-i) - toll A refBand w.z*carrier w.z (j-i)‖ ≤
      (w.mass * √w.h)*(32*D*exp (-j)):=by
  rw [← sub_mul,toll,toll,← mul_sub,norm_mul,norm_mul,norm_mul,norm_coin,norm_carrier]
  have car:(j-i)*(w.z.re-1/2)≤j/2:=by
    rcases hr with r|r
    · nlinarith [w.strip.2]
    · rw [r w];linarith
  rw [show -j = -3*j/2+j/2 by ring,exp_add]
  have:=w.mass_pos
  have hD:0<D:=by linarith [s.large]
  calc
    _≤w.mass*(2*D)*(16*exp (-3*j/2) * √w.h)*exp (j/2):=by
      gcongr
      · exact s.norm_flash w.strip.1 w.strip.2
      · exact flash_error K hj h w
    _=_:=by ring
lemma kernel_small (D ε:ℝ) (he:0<ε) :
    ∃ R:ℝ, ∀ {A B:Band} {i j:ℝ},Shelf D A→0 ≤ i→R≤j →
      (i≤j∨RH K)→Close B j →
      |kernel K A B i j - kernel K A refBand i j| ≤ ε:=by
  let c := ∑' w:Spectrum K,w.mass * √w.h
  have t:=(tendsto_exp_neg_atTop_nhds_zero.const_mul (32*D)).const_mul c
  rw [mul_zero,mul_zero] at t
  obtain ⟨R,hR⟩:=eventually_atTop.mp ((eventually_ge_atTop 2).and (t.eventually (ge_mem_nhds he)))
  refine ⟨R, ?_⟩
  intro A B i j s hi hj r h
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
  refine le_trans ?_ (hR _ hj).2
  exact ((kernel_sum K A B i j).sub (kernel_sum K A refBand i j)).norm_le_of_bounded
    ((summable_sqrt K).hasSum.mul_right _) (toll_error K s hi (hR _ hj).1 r h)
def exactBand (A:Band) (i:ℝ):=if i=0 then A else refBand
lemma Shelf.exactBand (s:Shelf D A) (i:ℝ):Shelf D (exactBand A i):=by
  unfold DES.exactBand
  split
  · exact s
  · exact shelf_ref s.large
def ping (A:Band) (i j:ℝ) :=
  kernel K (exactBand A i) (exactBand A j) i j
lemma swap_to_ping (L:Type) [Field L] [NumberField L] (D ε:ℝ)
    (hd:10≤D) (he:0<ε) :
    ∃ R:ℝ, ∀ {t b},Gaps R t→(t.card≤1∨RH K)→Shapes D t b →
      ∀ {i j},(i,j)∈pairs (insert 0 t) →
      |traceDue K L (b i) (b j) i j - ping K (b 0) i j| ≤ ε:=by
  obtain ⟨R,hR⟩:=trace_small K L D (ε/3) hd (by positivity)
  obtain ⟨S,hS⟩:=kernel_small K D (ε/3) (by positivity)
  refine ⟨max R S,?_⟩
  intro t b g r s i j pair
  obtain ⟨hi,hj,lt⟩:=mem_pairs.mp pair
  simp only at hi hj lt
  have jh:=g.next hi hj lt
  have h1:=hR (s.shelf i hi) (s.shelf j hj) (g.nn hi)
    ((le_max_left ..).trans (g.gap _ hi _ jh lt))
  have h2:=hS (s.shelf i hi) (g.nn hi) ((le_max_right ..).trans (g.le jh))
    (.inl lt.le) (s.close _ jh)
  unfold ping exactBand
  rw [ite_eq_right (g.pos _ jh).ne']
  split
  · subst i;(simp only [abs_le,abs_lt] at *; constructor <;> linarith )
  rename_i ne
  have ih:=(Finset.mem_insert.mp hi).resolve_left ne
  have rh:=r.resolve_left fun c=>lt.ne (Finset.card_le_one.mp c i ih j jh)
  have h3:=hS (shelf_ref hd) (g.nn hj) ((le_max_right ..).trans (g.le ih))
    (.inr rh) (s.close _ ih)
  rw [kernel_symm K _ (b i),kernel_symm K refBand refBand] at h3
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith )
local instance rinst3434dd2b:rankInstanceType (@ratGal) := @ratGal
def ideal (A:Band) (a:ℝ→ℝ) (i j:ℝ) :=
  blend (a i*a j) (ping ℚ A i j) (ping K A i j)
omit [IsGalois ℚ K] in
lemma blend_trace (b:ℝ→Band) (a:ℝ→ℝ) (i j:ℝ) :
    preScaled K b a i j =
      blend (a i*a j)
        (traceDue ℚ K (b i) (b j) i j) (traceDue K K (b i) (b j) i j):=by
  unfold preScaled shifted pre blend traceDue
  ring
variable {K}
variable {t:Finset ℝ}
private lemma charge_eta {m:ℝ→ℕ} {M η:ℝ} (hm:Stock M t m) (he:0<η)
    {r s:ℝ→ℝ→ℝ}
    (h:∀ {i j},(i,j)∈pairs (insert 0 t) → r i j - s i j≤η/(1+M^2)) :
    payPairs t (amp m) r≤payPairs t (amp m) s+η:=by
  have pc:=pairs_cost (insert 0 t) (amp m) (fun i _=>amp_nn m i)
  have hn:=Finset.sum_nonneg (s:=insert 0 t) (fun i _=>amp_nn m i)
  rw [← sub_le_iff_le_add']
  apply le_trans (b:=(∑ p∈pairs (insert 0 t),amp m p.1*amp m p.2)*(η/(1+M^2)))
  · unfold payPairs
    refine Sums.along _ _ false (Sums.sub _ (Sums.self _ _ True.intro) (Sums.self _ _ True.intro)) (Sums.mul_right _ _ (Sums.self _ _ True.intro)) True.intro ?_
    rintro ⟨i,j⟩ hp
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h hp) (mul_nonneg (amp_nn m i) (amp_nn m j))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [mul_comm η]
  apply mul_le_mul_of_nonneg_right (pc.trans _) he.le
  nlinarith [hm.limit]
def ReadyRH (K:Type) [Field K] [NumberField K] (t:Finset ℝ) :=
  t.card≤1∨(RH ℚ∧RH K)
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
def Tested (P:Setup F S) (ι:K →+* F) (D C η:ℝ) (t:Finset ℝ)
    (m:ℕ) (f:ℝ→ℝ) (w:ℝ) :=
  ∀ A,Shelf D A →
    ∀ z:Batch P K,z.Cube w→z.Tagged ι A m →
    ∀ a,(∀ i∈insert 0 t,Hue K (a i)) →
      0≤d K*z.excess A m+C*dev w z*energyFee t f +
        payPairs t f (ideal K A a)+η
variable [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]
lemma ideal_master {ι:K →+* F} (coarse:Coarse P ι)
    (D M η:ℝ) (hd:10≤D) (hm:0≤M) (he:0<η) :
    ∃ C L:ℝ,0≤C∧1≤L ∧
    ∀ {t m},Gaps L t→ReadyRH K t→Stock M t m →
      ∀ᶠ w in atTop,Tested P ι D C η t (m 0) (amp m) w:=by
  obtain ⟨C,L,hc,hl,H⟩:=master coarse D M hd hm
  let ε:=η/(1+M^2)/3
  have ep:0<ε:=by positivity
  obtain ⟨R,hR⟩:=swap_to_ping ℚ K D ε hd ep
  obtain ⟨T,hT⟩:=swap_to_ping K K D ε hd ep
  refine ⟨C,max L (max R T),hc,by grind,?_⟩
  intro t m g r s
  filter_upwards [H (g.mono (le_max_left ..)) s] with w h A shelf z cube tag a hue
  obtain ⟨b,rfl,sh,k⟩:=h A shelf z cube tag
  rw [add_assoc]
  refine (k a hue).trans (add_le_add le_rfl (charge_eta s he ?_))
  intro i j hp
  have h1:=hR (g.mono (by norm_num)) (Or.imp_right And.left r) sh hp
  have h2:=hT (g.mono (by norm_num)) (Or.imp_right And.right r) sh hp
  obtain ⟨hi,hj,_⟩:=mem_pairs.mp hp
  have ab : |a i*a j| ≤ 1:=by (rw [abs_mul];exact (mul_le_mul (hue i hi).abs (hue j hj).abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [blend_trace,ideal]
  (have x:=mul_le_mul ab h2 (abs_nonneg _) zero_le_one;have y:=mul_le_mul (show |1-a i*a j| ≤ 2 by rw [abs_le];constructor <;> linarith [abs_le.mp ab]) h1 (abs_nonneg _) (by norm_num:(0:ℝ)≤2);rw [← abs_mul] at x y;unfold ε at x y;unfold blend;linarith [abs_le.mp x,abs_le.mp y])
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Complex (ofReal)
open scoped Topology
namespace PoleTest
variable {I:Type} {c z:I→ℂ}
def pulse (z:ℂ) (t:ℝ):=Complex.exp (-t*z)
def sample (c z:I→ℂ) (r:ℝ) (n:ℕ) (i:I) (t:ℝ) :=
  c i*pulse (z i) t*(r/z i)^n
def echo (c z:I→ℂ) (r:ℝ) (n:ℕ) (t:ℝ) :=
  ∑' i,sample c z r n i t
lemma pulse_norm (s:ℂ) (t:ℝ) : ‖pulse s t‖ = exp (-(t*s.re)):=by
  rw [pulse,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul]
lemma pulse_decay (s:ℂ) (hs:0<s.re):Tendsto (pulse s) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [pulse_norm]
  exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hs)
lemma sample_deriv (i:I) (hz:z i≠0) (r:ℝ) (n:ℕ) (t:ℝ) :
    HasDerivAt (sample c z r (n+1) i) (-r*sample c z r n i t) t:=by
  have d:=(((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_id' t)).neg.mul_const (z i)).cexp.const_mul (c i)).mul_const
      ((r/z i)^(n+1))
  convert! d using 1
  simp [sample,pulse,pow_succ]
  field_simp
structure Basis (c z:I→ℂ) (r:ℝ):Prop where
  summable:Summable (fun i => ‖c i‖)
  pos:0<r
  stable:∀ i,0<(z i).re
  gap:∀ i,r ≤ ‖z i‖
namespace Basis
variable {r:ℝ} (h:Basis c z r)
include h
lemma ne (i):z i≠0:=norm_pos_iff.mp (h.pos.trans_le (h.gap i))
lemma disk (i) : ‖r/z i‖ ≤ 1:=by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h.pos.le,
    div_le_one (norm_pos_iff.mpr (h.ne i))]
  exact h.gap i
lemma cost (n:ℕ) {t} (ht:0<t) (i) :
    ‖sample c z r n i t‖ ≤ ‖c i‖ := by
  rw [sample,norm_mul,norm_mul,norm_pow,pulse_norm]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (h.disk i))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (by nlinarith [h.stable i])))
lemma series (n:ℕ) {t} (ht:0<t) :
    HasSum (fun i=>sample c z r n i t) (echo c z r n t) :=
  (h.summable.of_norm_bounded (h.cost n ht)).hasSum
lemma decay (n:ℕ):Tendsto (echo c z r n) atTop (𝓝 0):=by
  have lim (i):Tendsto (sample c z r n i) atTop (𝓝 0):=by
    unfold sample
    simpa only [mul_zero,zero_mul] using
      ((pulse_decay (z i) (h.stable i)).const_mul (c i)).mul_const ((r/z i)^n)
  rw [← show ∑' _:I,(0:ℂ)=0 from tsum_zero]
  exact tendsto_tsum_of_dominated_convergence h.summable lim
    ((eventually_gt_atTop 0).mono (fun _ ht=>h.cost n ht))
lemma derivative (n:ℕ) {t} (ht:0<t) :
    HasDerivAt (echo c z r (n+1)) (-r*echo c z r n t) t:=by
  rw [(h.series n ht).tsum_eq.symm, ← tsum_mul_left]
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=sample c z r (n+1)) (g':=fun i x => -r*sample c z r n i x)
    (h.summable.mul_left ‖-(r:ℂ)‖) (isOpen_Ioi (a:=(0:ℝ))) isPreconnected_Ioi
    (fun i x _=>sample_deriv i (h.ne i) r n x) ?_
    (show t∈Set.Ioi (0:ℝ) from ht) (h.series (n+1) ht).summable (show t∈Set.Ioi (0:ℝ) from ht)
  intro i x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.cost n hx i) (norm_nonneg _)
lemma iterate {T b M:ℝ} (hT:0<T) (hb:0<b) (α:ℂ)
    (base:∀ t≥T,(α*echo c z r 0 t).re≤M*exp (-(t*b))) (n:ℕ) :
    ∀ t≥T,(α*echo c z r n t).re≤M*exp (-(t*b))*(r/b)^n:=by
  let f (k:ℕ) (t:ℝ):=(α*echo c z r k t).re - M*exp (-(t*b))*(r/b)^k
  induction n with
  | zero=>simpa only [pow_zero,mul_one]
  | succ n ih =>
    have der (t) (ht:t∈Set.Ici T) :
        HasDerivAt (f (n+1)) (-r*f n t) t:=by
      have d1:=(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((h.derivative n (hT.trans_le ht)).const_mul α))
      have d2:=((((hasDerivAt_id' t).mul_const b).neg).exp.const_mul M).mul_const ((r/b)^(n+1))
      convert! d1.sub d2 using 1
      rw [neg_mul (r:ℂ),mul_neg,mul_left_comm α,Complex.reCLM_apply,
        Complex.neg_re,Complex.re_ofReal_mul,pow_succ]
      dsimp [f]
      (field_simp;ring)
    have diff:DifferentiableOn ℝ (f (n+1)) (Set.Ici T) :=
      fun t ht=>(der t ht).differentiableAt.differentiableWithinAt
    have mono:MonotoneOn (f (n+1)) (Set.Ici T):=by
      apply monotoneOn_of_deriv_nonneg (convex_Ici T) diff.continuousOn (diff.mono interior_subset)
      intro x hx
      have hx':=interior_subset hx
      rw [(der x hx').deriv]
      nlinarith [h.pos,ih x hx']
    have lim:Tendsto (f (n+1)) atTop (𝓝 0):=by
      unfold f
      have e:=(tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const hb)).const_mul M
      simpa [Function.comp_def] using ((Complex.continuous_re.tendsto _).comp
        ((h.decay (n+1)).const_mul α)).sub (e.mul_const ((r/b)^(n+1)))
    intro t ht
    apply sub_nonpos.mp
    exact ge_of_tendsto lim ((eventually_ge_atTop t).mono (fun x tx=>mono ht (ht.trans tx) tx))
end Basis
open scoped BigOperators
lemma cesaro_zero {F:Type} [RCLike F] {s:F} (hs : ‖s‖ ≤ 1) (ne:s≠1) :
    Tendsto (fun k=>𝔼 n∈Finset.range k,s^n) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _=>norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a:=2 / ‖s-1‖))
  intro k
  rw [Finset.expect_eq_sum_div_card,Finset.card_range,geom_sum_eq ne,
    norm_div,norm_div,RCLike.norm_natCast]
  gcongr
  apply (norm_sub_le ..).trans
  rw [norm_pow,norm_one]
  linarith [pow_le_one₀ (norm_nonneg _) hs (n:=k)]
open Classical in
lemma cesaro {s:ℂ} (hs : ‖s‖ ≤ 1) :
    Tendsto (fun k=>𝔼 n∈Finset.range k,s^n) atTop (𝓝 (if s=1 then 1 else 0)):=by
  split
  · subst s
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp [Finset.expect_eq_sum_div_card,hk.ne']
  · exact cesaro_zero hs ‹_›
lemma norm_mean_le {s:Finset I} {f:I→ℂ} {b:ℝ} (ne:s.Nonempty)
    (h:∀ i∈s, ‖f i‖ ≤ b) : ‖𝔼 i∈s,f i‖ ≤ b:=by
  rw [Finset.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr ne),mul_comm,← nsmul_eq_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ h)
open Classical in
def extracted (c z:I→ℂ) (t:ℝ) (s:ℂ) :=
  ∑' i,if z i=s then c i*pulse (z i) t else 0
variable {r:ℝ}
lemma Basis.extract (h:Basis c z r) {q:ℂ} (hq : ‖q‖ = 1) {t:ℝ} (ht:0<t) :
    Tendsto (fun k=>𝔼 n∈Finset.range k,q^n*echo c z r n t)
      atTop (𝓝 (extracted c z t (q*r))):=by
  classical
  let twist (k:ℕ) (i:I):=𝔼 n∈Finset.range k,q^n*sample c z r n i t
  have sum (k):HasSum (twist k) (𝔼 n∈Finset.range k,q^n*echo c z r n t):=by
    unfold twist
    simp_rw [Finset.expect_eq_sum_div_card]
    exact (hasSum_sum (fun n _=>(h.series n ht).mul_left (q^n))).div_const _
  refine Tendsto.congr (fun k=>(sum k).tsum_eq) ?_
  apply tendsto_tsum_of_dominated_convergence h.summable
  · intro i
    have hs : ‖q*(r/z i)‖ ≤ 1:=by rw [norm_mul,hq,one_mul];exact h.disk i
    have l:=(cesaro hs).const_mul (c i*pulse (z i) t)
    have iff:q*(r/z i)=1↔z i=q*r:=by
      rw [← mul_div_assoc,div_eq_one_iff_eq (h.ne i),eq_comm]
    simp only [iff,mul_ite,mul_one,mul_zero] at l
    apply l.congr
    intro k
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl (fun n _ => ?_)
    rw [mul_pow,sample,mul_left_comm]
  · filter_upwards [eventually_gt_atTop 0] with k hk i
    refine norm_mean_le ⟨0,Finset.mem_range.mpr hk⟩ fun n _ => ?_
    rw [norm_mul,norm_pow,hq,one_pow,one_mul]
    exact h.cost n ht i
lemma Basis.law (h:Basis c z r) {T b M σ:ℝ} (hT:0<T) (hb:r<b)
    (base:∀ t≥T, ‖echo c z r 0 t‖ ≤ σ*(echo c z r 0 t).re+M*exp (-(t*b)))
    {q v:ℂ} (hq : ‖q‖ = 1) (hv : ‖v‖ = 1) :
    (v*extracted c z T (q*r)).re≤σ*(extracted c z T r).re:=by
  have tw:=(Complex.continuous_re.tendsto _).comp ((h.extract hq hT).const_mul v)
  have ord:=((Complex.continuous_re.tendsto _).comp (h.extract (q:=1) (norm_one) hT)).const_mul σ
  simp only [Function.comp_def,one_pow,one_mul] at tw ord
  have hp:=h.pos.trans hb
  have slack:=(cesaro_zero (s:=r/b) (by (rw [Real.norm_eq_abs,abs_of_pos (div_pos h.pos hp)];exact (div_le_one hp).mpr hb.le)) (by grind)).const_mul (M*exp (-(T*b)))
  have limit:=ord.add slack
  rw [mul_zero,add_zero] at limit
  apply le_of_tendsto_of_tendsto' tw limit
  intro k
  rw [Finset.mul_expect,Complex.re_expect,Complex.re_expect,
    Finset.mul_expect,Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro n _
  rw [← sub_le_iff_le_add', ← Complex.re_ofReal_mul, ← Complex.sub_re,
    ← mul_assoc, ← sub_mul]
  refine h.iterate hT hp _ ?_ n T le_rfl
  intro t ht
  rw [sub_mul,Complex.sub_re,Complex.re_ofReal_mul,sub_le_iff_le_add']
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_pow,hv,hq,one_pow,one_mul,one_mul]
  exact base t ht
lemma extracted_ne (t:ℝ) (i:I) (hc:c i≠0)
    (fin:Set.Finite {j | z j=z i}) (eq:∀ j,z j=z i→c j=c i) :
    extracted c z t (z i)≠0:=by
  classical
  rw [extracted,tsum_eq_sum (s:=fin.toFinset)]
  · rw [Finset.sum_congr rfl (g:=fun _=>c i*pulse (z i) t) (by
      intro j hj
      have e:z j=z i:=fin.mem_toFinset.mp hj
      rw [ite_eq_left e,eq j e,e]),Finset.sum_const,nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Finset.card_pos.mpr
      ⟨i,fin.mem_toFinset.mpr rfl⟩).ne') (mul_ne_zero hc (Complex.exp_ne_zero _))
  · intro j hj
    exact ite_eq_right (fun e=>hj (fin.mem_toFinset.mpr e))
lemma Basis.impossible (h:Basis c z r) {T b M σ:ℝ} (hT:0<T) (hb:r<b)
    (base:∀ t≥T, ‖echo c z r 0 t‖ ≤ σ*(echo c z r 0 t).re+M*exp (-(t*b)))
    (absent:σ=0 ∨ ∀ i,z i≠r)
    {i:I} (nearest : ‖z i‖ = r) (hc:c i≠0)
    (fin:Set.Finite {j | z j=z i}) (eq:∀ j,z j=z i→c j=c i) :
    False:=by
  have zero:σ*(extracted c z T r).re=0:=by
    rcases absent with hz|no
    · rw [hz,zero_mul]
    · simp [extracted,no]
  have ne:=extracted_ne T i hc fin eq
  let a:=extracted c z T (z i)
  have pos:0 < ‖a‖ := norm_pos_iff.mpr ne
  have q : ‖z i/r‖ = 1:=by
    rw [norm_div,nearest,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos,div_self h.pos.ne']
  have v : ‖‖a‖ / a‖ = 1:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_self pos.ne']
  have l:=h.law hT hb base q v
  rw [zero,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.pos.ne'),
    div_mul_cancel₀ _ ne,Complex.ofReal_re] at l
  exact pos.not_ge l
end PoleTest
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
open scoped Classical
variable {G:Scale} {κ:Sig G} {C:HX G κ} {V U:C.Obj}
variable {I:NSA.Obj.{0}} [G.Small I]
namespace Obj.Sub
def meetOn (Y:I→V.Sub) (s:IPred I):V.Sub :=
  (HX.Obj.Sub.meet (fun i=>(if i∈s then Y i else ⊤)))
lemma legal_meetOn:Legal (@meetOn G κ C):=by unfold meetOn;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ _=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Plot.app (legal_meet w17) (((w8.reindex w10).reindex w14).reindex w18)) (plot_proof _)) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (plot_fun (fun w21 w22 _ w24=>(plot_ite (Plot.app (legal_truth w21) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w21) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (legal_auto _ w21)) (w20.reindex w22)) w24)) (Plot.app ((w16.reindex w18).reindex w22) w24) (Plot.app (legal_top w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)))))))))))))))))
lemma meetOn_le (Y:I→V.Sub) {s:IPred I} {i} (hi:i∈s) :
    meetOn Y s≤Y i:=by
  unfold meetOn
  exact (meet_le _ i).trans (by simp [hi])
lemma le_meetOn {Y:I→V.Sub} {s:IPred I} {X:V.Sub}
    (h:∀ i∈s,X≤Y i) (ly:Legal Y:=by (first | (exact (fun w0=>(ly w0))) | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Sub.legal_sup w1) (legal_auto U w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w1) (legal_auto V w1)) (legal_auto U w1)) (Plot.app (lp w1) w4)) (legal_auto S w1))) (legal_auto X w1)))))))):X ≤ meetOn Y s :=
  le_meet (fun i=>by split;exact h i ‹_›; exact le_top) (fun _=>(plot_fun (fun w1 _ _ w4=>(plot_ite (Plot.app (legal_truth w1) (Plot.app (legal_ieval_const s w1) w4)) (Plot.app (ly w1) w4) (legal_auto _ w1)))))
lemma meetOn_plus (Y:I→V.Sub) (i:I) (s:IPred I) (ly:Legal Y:=by exact (fun w0=>(ly w0))) :
    meetOn Y (IPred.plus i s)=Y i⊓meetOn Y s:=by
  apply le_antisymm
  · exact le_inf (meetOn_le Y (by simp))
      (le_meetOn fun j hj=>meetOn_le Y (by simp [hj]))
  · refine le_meetOn fun j hj => ?_
    rcases IPred.mem_plus.mp hj with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (meetOn_le Y h)
lemma meetOn_mem {Y:I→V.Sub} {s:IPred I} {x:V.El ⊤}
    (h:∀ i∈s,((Y i).contains x)) (ly:Legal Y:=by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Sub.legal_sup w1) (legal_auto U w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w1) (legal_auto V w1)) (legal_auto U w1)) (Plot.app (lp w1) w4)) (legal_auto S w1))) (legal_auto X w1)))))) :
    ((meetOn Y s).contains x):=by
  rw [meetOn,mem_meet (fun _=>(plot_fun (fun w1 _ _ w4=>(plot_ite (Plot.app (legal_truth w1) (Plot.app (legal_ieval_const s w1) w4)) (Plot.app (ly w1) w4) (legal_auto _ w1)))))]
  intro i
  split
  · exact h i ‹_›
  · simp
@[simp] lemma meetOn_full (Y:I→V.Sub):meetOn Y IPred.fullP=meet Y:=by
  simp [meetOn]
@[simp] lemma meetOn_empty (Y:I→V.Sub):meetOn Y IPred.emptyP = ⊤ := by
  simp [meetOn]
end Obj.Sub
namespace Pencil
variable [Nonempty I]
lemma insert (X:U.Sub) (Y:I→U.Sub) (r:G.R)
    (h:∀ (s:IPred I) (i:I),i∉s→(∃ j,j∈s) →
      r+(Y i⊓Sub.meetOn Y s).leak X≤(Y i).leak X+(Sub.meetOn Y s).leak X)
    (ly:Legal Y:=by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Sub.legal_sup w1) (legal_auto U w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w1) (legal_auto V w1)) (legal_auto U w1)) (Plot.app (lp w1) w4)) (legal_auto S w1))) (legal_auto X w1)))))) :
    (G.res (hcard I)-1)*r+(Sub.meet Y).leak X≤Scale.sum (fun i=>(Y i).leak X):=by
  let pot (s:IPred I):=if ∃ j,j∈s then (Sub.meetOn Y s).leak X else r
  have z (s:IPred I) (i:I) (hi:i∉s) :
      pot (IPred.plus i s)≤pot s+((Y i).leak X - r):=by
    unfold pot;rw [ite_eq_left ⟨i,by simp⟩,Sub.meetOn_plus Y]
    split
    · linarith only [h s i hi ‹_›]
    · rw [add_sub_cancel]
      exact Sub.leak_mono_left inf_le_left X
  let:Testable I:=Scale.Small.testable G I
  have t:=ipred_le_sum pot (fun i=>(Y i).leak X - r) z (fun _=>(plot_fun (fun w1 _ _ w4=>(plot_ite (plot_internal_exists (legal_auto I w1) (plot_fun (fun w5 w6 _ w8=>(Plot.app (legal_truth w5) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w5) (legal_auto I w5)) (legal_auto _ w5)) (w4.reindex w6)) w8))))) (Plot.app (Plot.app (Plot.app (Sub.legal_leak w1) (legal_auto U w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_meetOn w1) (legal_auto U w1)) (legal_auto I w1)) (plot_proof _)) (ly w1)) w4)) (legal_auto X w1)) (legal_auto r w1))))) (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Scale.legal_sub w1) (Plot.app (Plot.app (Plot.app (Sub.legal_leak w1) (legal_auto U w1)) (Plot.app (ly w1) w4)) (legal_auto X w1))) (legal_auto r w1)))))
  rw [Scale.sum_sub,Scale.sum_const] at t
  · simp only [pot,IPred.mem_fullP,IPred.mem_emptyP,Sub.meetOn_full,
      exists_const,ite_true,ite_false] at t
    linarith only [t]
  all_goals (first | (exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Sub.legal_leak w1) (legal_auto U w1)) (Plot.app (ly w1) w4)) (legal_auto X w1)))))) | (exact (fun _=>(plot_fun (fun w1 _ _ _=>(legal_auto r w1))))))
variable (S:V.Sub) (X:U.Sub)
omit [Nonempty I] in
private lemma sup_leak (Y:U.Sub):(Y⊔X).leak X=Y.leak X:=by
  rw [Sub.sup_leak,sup_idem,Sub.leak_self,add_zero]
lemma prefixBound (T:(HX.Hom V U)) (P:I→((HX.Hom V U))) (n:G.R)
    (h:∀ (s:IPred I) (i:I),i∉s→(∃ j,j∈s) →
      let W:=Sub.meetOn (fun j=>(P j).image S⊔X) s
      ∃ Z:U.Sub,Z.leak W≤n ∧
        ∀ x:V.El ⊤, ((S).contains x)→((W).contains (P i x))→((Z).contains (T x)))
    (lp:Legal P:=by exact (fun w0=>(lp w0))) :
    (G.res (hcard I)-1)*((T.image S).leak X - n) +
      ((HX.Obj.Sub.meet (fun i=>((P i).image S⊔X)))).leak X ≤
    Scale.sum (fun i=>((P i).image S).leak X):=by
  let Y (i:I):=(P i).image S⊔X
  suffices (G.res (hcard I)-1)*((T.image S).leak X - n) +
      (Sub.meet Y).leak X≤Scale.sum (fun i=>(Y i).leak X) by
    simpa only [Y,sup_leak] using this
  refine insert X Y _ ?_
  intro s i hi hs
  let W:=Sub.meetOn Y s
  obtain ⟨Z,nz,win⟩:=h s i hi hs
  change Z.leak W≤n at nz
  have b:(T.image S).leak Z≤(Y i).leak W :=
    Sub.leak_le S T (P i) le_rfl le_sup_left win
  have a:=(Y i).leak_inf W X
  have xw:X≤W:=Sub.le_meetOn fun _ _=>le_sup_right
  rw [inf_eq_right.mpr xw] at a
  linarith only [nz,b,a,(T.image S).leak_triangle Z X,Z.leak_triangle W X]
omit [Nonempty I] in
lemma direction (B:(HX.Hom V U)) (P:I→((HX.Hom V U)))
    (diff:∀ i j,i≠j → ∃ z:(HX.Hom U U),
      P i - P j=z.comp B ∧
      z.preimage ((P j).image S⊔X)≤(P j).image S⊔X)
    (s:IPred I) (i:I) (hi:i∉s)
    (x:V.El ⊤) (hx:((S).contains x))
    (hp:((Sub.meetOn (fun j=>(P j).image S⊔X) s).contains (P i x)))
    (lp:Legal P:=by exact (fun w0=>(lp w0))) :
    ((Sub.meetOn (fun j=>(P j).image S⊔X) s).contains (B x)):=by
  refine Sub.meetOn_mem fun j hj => ?_
  obtain ⟨z,e,c⟩:=diff i j (by rintro rfl;contradiction)
  apply c
  rw [Hom.mem_preimage, ← Hom.comp_apply, ← e,Hom.sub_apply]
  exact Sub.sub_mem _ (Sub.meetOn_le _ hj hp)
    ((show (P j).image S≤(P j).image S⊔X from le_sup_left) (Hom.mem_image.mpr ⟨x,hx,rfl⟩))
lemma leading (B:(HX.Hom V U)) (P:I→((HX.Hom V U)))
    (diff:∀ i j,i≠j → ∃ z:(HX.Hom U U),
      P i - P j=z.comp B ∧
      z.preimage ((P j).image S⊔X)≤(P j).image S⊔X)
    (lp:Legal P:=by assumption) :
    (G.res (hcard I)-1)*(B.image S).leak X ≤
    Scale.sum (fun i=>((P i).image S).leak X):=by
  have h:=prefixBound S X B P 0
    (fun s i hi _=>⟨_,(Sub.leak_self _).le,fun x hx hp =>
      direction S X B P diff s i hi x hx hp⟩)
  rw [sub_zero] at h
  exact le_trans (le_add_of_nonneg_right (Sub.leak_nonneg _ _)) h
omit [G.Small I] [Nonempty I] in
lemma diff_affine (A B:(HX.Hom V U)) (t:I→((HX.Hom U U)))
    (P:I→((HX.Hom V U))) (eq:∀ i,P i=A+(t i).comp B)
    (stable:∀ i W,(t i).image W≤W)
    (inj:∀ i j,i≠j→(t i - t j).Injective) :
    ∀ i j,i≠j → ∃ z:(HX.Hom U U),
      P i - P j=z.comp B ∧
      z.preimage ((P j).image S⊔X)≤(P j).image S⊔X:=by
  intro i j d
  refine ⟨t i - t j, ?_, ?_⟩
  · rw [eq,eq,add_sub_add_left_eq_sub]
    apply Hom.ext;intro x;simp
  · generalize ((P j).image S⊔X)=W
    have m (k):=Hom.image_le.mp (stable k W)
    have e:(t i - t j).image W=W:=by
      apply Sub.eq_of_le_of_dim_ge _ ((inj i j d).dim_image W).ge
      rw [Hom.image_le]
      intro s x hx
      rw [Hom.mem_preimage,Hom.sub_apply]
      exact W.sub_mem (Hom.mem_preimage.mp (m i hx)) (Hom.mem_preimage.mp (m j hx))
    exact le_of_eq (calc
      _=(t i - t j).preimage ((t i - t j).image W):=by rw [e]
      _=_:=(inj i j d).preimage_image W)
lemma eval (A B:(HX.Hom V U)) (t:I→((HX.Hom U U)))
    (stable:∀ i W,(t i).image W≤W)
    (inj:∀ i j,i≠j→(t i - t j).Injective)
    (P:I→((HX.Hom V U))) (eq:∀ i,P i=A+(t i).comp B)
    (z:(HX.Hom U U)) (n:G.R)
    (noise:∀ s:IPred I,(∃ j,j∈s) →
      let W:=Sub.meetOn (fun j=>(P j).image S⊔X) s
      (z.image W).leak W≤n)
    (lp:Legal P:=by assumption) :
    (G.res (hcard I)-1)*(((A+z.comp B).image S).leak X - n) ≤
    Scale.sum (fun i=>((P i).image S).leak X):=by
  refine le_trans (le_add_of_nonneg_right (Sub.leak_nonneg _ _))
    (prefixBound S X _ P n ?_)
  intro s i hi hs W
  refine ⟨z.image W⊔W,(sup_leak W _).le.trans (noise s hs), ?_⟩
  intro x hx hp
  have b:((W).contains (B x)):=direction S X B P
    (diff_affine S X A B t P eq stable inj) s i hi x hx hp
  have tb:=stable i W (Hom.mem_image.mpr ⟨_,b,rfl⟩)
  rw [eq,Hom.add_apply,Hom.comp_apply] at hp
  rw [Hom.add_apply,Hom.comp_apply,add_comm,Sub.mem_sup]
  exact ⟨_,Hom.mem_image.mpr ⟨_,b,rfl⟩,_,by simpa using W.sub_mem hp tb,rfl⟩
omit [Nonempty I] in
lemma roughNoise (P:I→((HX.Hom V U))) (z:(HX.Hom U U)) (w:(HX.Hom V V))
    (comm:∀ i,z.comp (P i)=(P i).comp w)
    (s:IPred I) (lp:Legal P:=by assumption) :
    let W:=Sub.meetOn (fun j=>(P j).image S⊔X) s
    (z.image W).leak W≤G.res (hcard I)*((w.image S).leak S+(z.image X).leak X):=by
  intro W
  rw [← Scale.sum_const]
  unfold W Sub.meetOn
  have ly:Legal (fun j=>(P j).image S⊔X) :=
    legal_fun fun J _ h=>(((Sub.legal_sup J).app (legal_auto U J)).app
      (((((Hom.legal_image J).app (legal_auto V J)).app (legal_auto U J)).app (lp.map h)).app (legal_auto S J))).app (legal_auto X J)
  refine (Sub.leak_meet _ _ (fun _=>(plot_fun (fun w1 _ _ w4=>(plot_ite (Plot.app (legal_truth w1) (Plot.app (legal_ieval_const s w1) w4)) (Plot.app (ly w1) w4) (legal_auto _ w1)))))).trans ?_
  refine Scale.sum_mono (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Sub.legal_leak w1) (legal_auto U w1)) (legal_auto _ w1)) (plot_ite (Plot.app (legal_truth w1) (Plot.app (legal_ieval_const s w1) w4)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup w1) (legal_auto U w1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w1) (legal_auto V w1)) (legal_auto U w1)) (Plot.app (lp w1) w4)) (legal_auto S w1))) (legal_auto X w1)) (legal_auto _ w1))))))) (by exact (fun _=>(plot_fun (fun w1 _ _ _=>(legal_auto _ w1))))) fun i => ?_
  split
  · rename_i hi
    refine (Sub.leak_mono_left (z.image_mono
      (show W≤(P i).image S⊔X from Sub.meetOn_le _ hi)) _).trans ?_
    rw [Hom.image_sup, ← Hom.image_comp,comm,Hom.image_comp]
    exact (Sub.leak_sup_le ..).trans (add_le_add_left ((P i).leak_image_le ..) _)
  · rw [Sub.leak_top]
    exact add_nonneg (Sub.leak_nonneg _ _) (Sub.leak_nonneg _ _)
end Pencil
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
variable {s:AlphabetH} {a b:Target s}
def regions (s:AlphabetH):NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Alphabet) (fun ρ=>Set ρ.2.Store) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)))
abbrev Region (s:AlphabetH):Type 1:=regions s
instance:Membership (Store s) (Region s):=⟨fun U j=>(readProp ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×Set ρ.2.Store)×ρ.1.2.Store) (fun ρ=>ρ.2∈ρ.1.2) (push _ (fun ρ=>ρ.1.2.Store) _ (push _ (fun ρ=>Set ρ.2.Store) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (U)) (j)))⟩
instance:HasSubset (Region s):=⟨fun U V=>∀ ⦃i⦄, i∈U→i∈V⟩
instance:Compl (Region s):=⟨fun U=>(Prog.read ((ρ:(_:PUnit.{1})×Alphabet)×Set ρ.2.Store) (fun ρ=>Set ρ.1.2.Store) (fun ρ=>ρ.2ᶜ) (push _ (fun ρ=>Set ρ.2.Store) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (U)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (U) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm zk (w2.reidx w3))))))))))))⟩
@[simp] theorem mem_compl {U:Region s} {i}:i∈Uᶜ↔i∉U:=by (suffices q7:∀ {s:Alphabet} {U:Set s.Store} {i:s.Store},i∈Uᶜ↔i∉U by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (U) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (i) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zi (zq (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)))) w8)) (zn (zq (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s U i;rfl
@[simp] theorem compl_compl_region (U:Region s):Uᶜᶜ=U:=by (suffices q7:∀ {s:Alphabet} (U:Set s.Store),Uᶜᶜ=U by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (U) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (zm (zm zk (w2.reidx w3)) (by exact zr (zm (zm zk (w2.reidx w3)) w5)))) w5) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro s U;simp
lemma flip_compl {U V:Region s} (h:U ⊆ Vᶜ):V ⊆ Uᶜ :=
  fun _ v=>mem_compl.mpr (fun u=>mem_compl.mp (h u) v)
def Socket.fn (f:Socket s) (j:Store s):Store s:=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Socket)×ρ.1.2.Store) (fun ρ=>ρ.1.1.2.Store) (fun ρ=>ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.2.Store) _ (push _ (fun ρ=>ρ.2.Socket) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (f)) (j)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (f) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (j) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm zk ((w2.reidx w3).reidx w6))))))))))))))
instance:CoeFun (Socket s) (fun _=>Store s→Store s):=⟨Socket.fn⟩
namespace Socket
variable (f g:Socket s)
def range:Region s:=(Prog.read ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Socket) (fun ρ=>Set ρ.1.2.Store) (fun ρ=>Set.range ⇑ρ.2) (push _ (fun ρ=>ρ.2.Socket) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (f)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (f) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm zk (w2.reidx w3))))))))))))
lemma mem_range {j}:j∈f.range ↔ ∃ i,f i=j:=by (suffices q7:∀ {s:Alphabet} (f:s.Socket) {j:s.Store},j∈Set.range ⇑f ↔ ∃ (i:s.Store),f i=j by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (f) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (j) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zi (zq (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)))) w8)) (zw (zt (zm zk ((w2.reidx w3).reidx w6))) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) w12)) (w8.reidx w10))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro s f j;rfl
@[simp] theorem mem (i):f i∈f.range:=f.mem_range.mpr ⟨_,rfl⟩
def comp:Socket s:=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Socket)×ρ.1.2.Socket) (fun ρ=>ρ.1.1.2.Store ↪ ρ.1.1.2.Store) (fun ρ=>Function.Embedding.trans ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.2.Socket) _ (push _ (fun ρ=>ρ.2.Socket) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (g)) (f)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (g) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (f) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm zk ((w2.reidx w3).reidx w6))))))))))))))
@[simp] theorem comp_apply (i):f.comp g i=f (g i):=by (suffices q7:∀ {s:Alphabet} (g f:s.Socket) (i:s.Store),(Function.Embedding.trans g f) i=f (g i) by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (g) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (f) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (i) (zt (zm zk ((w2.reidx w3).reidx w6))) (fun w9 w10 w11=>(zb (zf (ze (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)))) w11)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) (w8.reidx w9)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) w11))))) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w12)) ((fun i=>w4 (w6.run i)) (w9.run w12)) (w7 (w9.run w12)) (w10 w12))))))))))))))));intro s g f i;rfl
def id (s:AlphabetH):Socket s:=(Prog.read ((_:PUnit.{1})×Alphabet) (fun ρ=>ρ.2.Store ↪ ρ.2.Store) (fun ρ=>Function.Embedding.refl ρ.2.Store) (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zb (zg (zm zk w2) (zt (zm zk w2)))))))))
@[simp] theorem id_apply (i):id s i=i:=by (suffices q7:∀ {s:Alphabet} (i:s.Store),(Function.Embedding.refl s.Store) i=i by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (i) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (zm (zm (zm zk (w2.reidx w3)) (by exact zr (zm zk (w2.reidx w3)))) w5)) w5) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro s i;rfl
lemma ext (h:∀ i,f i=g i):f=g:=by
  (suffices q7:∀ {s:Alphabet} (f g:s.Socket),(∀ (i:s.Store),f i=g i)→f=g by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (f) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (g) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zp (h) (zl (q:=fun k (i:(w1 (w3.run (w6.run k))).Store)=>w4 (w6.run k) i=w7 k i) (zt (zm zk ((w2.reidx w3).reidx w6))) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) w12)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) (w8.reidx w10)) w12))))) (fun w9 w10=>(zb (zf (ze ((w5.reidx w6).reidx w9) (w8.reidx w9)) (fun w11=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w6.run i)) (w9.run w11)) ((fun i=>w4 (w6.run i)) (w9.run w11)) (w7 (w9.run w11)) (w10 w11))))))))))))))));intro s f g h;exact Function.Embedding.ext h
def Apart:Prop:=f.range ⊆ g.rangeᶜ
lemma Apart.symm {f g:Socket s} (h:f.Apart g):g.Apart f:=flip_compl h
end Socket
namespace Key
def tag (k:Key s):Tag s:=(Prog.read ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Key) (fun ρ=>ρ.1.2.Tag) (fun ρ=>ρ.2.tag) (push _ (fun ρ=>ρ.2.Key) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (k)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm zk (w2.reidx w3))))))))))))
def time (k:Key s):(fixed ℝ):=(Prog.read ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Key) (fun ρ=>ℝ) (fun ρ=>ρ.2.time) (push _ (fun ρ=>ρ.2.Key) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (k)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zs (ℝ)))))))))))
def store (k:Key s):Store s:=(Prog.read ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Key) (fun ρ=>ρ.1.2.Store) (fun ρ=>ρ.2.store) (push _ (fun ρ=>ρ.2.Key) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (k)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zt (zm zk (w2.reidx w3))))))))))))
def rename (f:Socket s) (d:(fixed ℝ)) (k:Key s):Key s:=(Prog.read ((ρ:(_:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Socket)×ℝ)×ρ.1.1.2.Key) (fun ρ=>ρ.1.1.1.2.Key) (fun ρ=>Alphabet.Key.rename ρ.1.1.2 ρ.1.2 ρ.2) (push _ (fun ρ=>ρ.1.1.2.Key) _ (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ρ.2.Socket) _ (push _ (fun ρ=>Alphabet) _ Prog.empty (s)) (f)) (d)) (k)) _ (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (k) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (f) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zx (d) (zs (ℝ)) (fun w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w3).reidx w6)) w8) w10) (w5.reidx w6)) (zt (zm zk ((w2.reidx w3).reidx w6))))))))))))))))
variable (f g:Socket s) (d e:(fixed ℝ)) (k:Key s)
@[simp] theorem tag_rename:(k.rename f d).tag=k.tag:=by (suffices q7:∀ {s:Alphabet} (f:s.Socket) (d:ℝ) (k:s.Key),(Alphabet.Key.rename f d k).tag=k.tag by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (f) (zt (zm zk w2)) (fun w3 w4 w5=>(zx (d) (zs (ℝ)) (fun w6 w7=>(zd (k) (zt (zm zk (w2.reidx w3))) (fun w8 w9 w10=>(zb (zf (ze (by exact zr (zm (zm zk ((w2.reidx w3).reidx w8)) (by exact zr (zm (zm (zm (zm zk ((w2.reidx w3).reidx w8)) (w5.reidx w8)) (w7.reidx w8)) w10)))) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w8)) w10))) (fun w11=>(@q7 ((fun i=>w1 (w3.run i)) (w8.run w11)) (w4 (w8.run w11)) (w6 (w8.run w11)) (w9 w11))))))))))))))));intro s f d k;rfl
@[simp] theorem time_rename:(k.rename f d).time=k.time+d:=by (suffices q7:∀ {s:Alphabet} (f:s.Socket) (d:ℝ) (k:s.Key),(Alphabet.Key.rename f d k).time=k.time+d by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (f) (zt (zm zk w2)) (fun w3 w4 w5=>(zx (d) (zs (ℝ)) (fun w6 w7=>(zd (k) (zt (zm zk (w2.reidx w3))) (fun w8 w9 w10=>(zb (zf (ze (by exact zr (zm (zm zk ((w2.reidx w3).reidx w8)) (by exact zr (zm (zm (zm (zm zk ((w2.reidx w3).reidx w8)) (w5.reidx w8)) (w7.reidx w8)) w10)))) (pa (by exact zr (zm (zm zk ((w2.reidx w3).reidx w8)) w10)) (w7.reidx w8))) (fun w11=>(@q7 ((fun i=>w1 (w3.run i)) (w8.run w11)) (w4 (w8.run w11)) (w6 (w8.run w11)) (w9 w11))))))))))))))));intro s f d k;rfl
@[simp] theorem store_rename:(k.rename f d).store=f k.store:=by (suffices q7:∀ {s:Alphabet} (f:s.Socket) (d:ℝ) (k:s.Key),(Alphabet.Key.rename f d k).store=f k.store by exact (zc (fun w0=>(zx (s) (zs (Alphabet)) (fun w1 w2=>(zd (f) (zt (zm zk w2)) (fun w3 w4 w5=>(zx (d) (zs (ℝ)) (fun w6 w7=>(zd (k) (zt (zm zk (w2.reidx w3))) (fun w8 w9 w10=>(zb (zf (ze (by exact zr (zm (zm zk ((w2.reidx w3).reidx w8)) (by exact zr (zm (zm (zm (zm zk ((w2.reidx w3).reidx w8)) (w5.reidx w8)) (w7.reidx w8)) w10)))) (by exact zr (zm (zm (zm zk ((w2.reidx w3).reidx w8)) (w5.reidx w8)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w8)) w10))))) (fun w11=>(@q7 ((fun i=>w1 (w3.run i)) (w8.run w11)) (w4 (w8.run w11)) (w6 (w8.run w11)) (w9 w11))))))))))))))));intro s f d k;rfl
end Key
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC Classical Finset
lemma grid_cover (d:ℕ) [NeZero d] (P:Pt) :
    ∃ t:Grid d,dist P t.val≤(1/2:ℝ)/d:=by
  let a:=Z.frac d (d•P).up
  have ha:d•a=(d•P).up:=Z.nsmul_frac ..
  have ht:d•(P - pr a)=0:=by rw [smul_sub, ← map_nsmul,ha,pr_up,sub_self]
  refine ⟨⟨_,ht⟩, ?_⟩
  change dist P (P-pr a)≤_
  rw [dist_eq_norm,sub_sub_cancel]
  apply (norm_pr_le a).trans
  rw [le_div_iff₀ (by exact_mod_cast NeZero.pos d),mul_comm, ← Real.norm_natCast,
    ← norm_smul,Nat.cast_smul_eq_nsmul,ha,Pt.norm_up]
  exact Pt.norm_le _
variable {ι:Type*} [Fintype ι] {ε R:ℝ}
lemma grid_net (hR:0<R) (hR':R≤1) :
    ∃ (d:ℕ) (_:NeZero d) (f:Pt→Grid d),
      (∀ P,dist P (f P).val≤R)∧(Fintype.card (Grid d):ℝ)≤4/R^2:=by
  let d := ⌈1/R⌉₊
  let:NeZero d:=⟨by positivity⟩
  choose f hf using grid_cover d
  exact ⟨d,inferInstance,f,fun P=>(hf P).trans (by (have l:1/R≤(d:ℝ):=Nat.le_ceil _;rw [div_le_iff₀ hR] at l;rw [div_le_iff₀ (by positivity:(0:ℝ)<d)];linarith only [l])),by rw [Grid.card];(have h:(d:ℝ)<1/R+1:=Nat.ceil_lt_add_one (by positivity);have a:(d:ℝ)≤2/R:=(by rw [div_add_one hR.ne'] at h;exact h.le.trans (by gcongr;linarith));rw [Nat.cast_pow];refine (pow_le_pow_left₀ (Nat.cast_nonneg d) a 2).trans_eq ?_;rw [div_pow];norm_num)⟩
private lemma by_rows {m:ℕ} [NeZero m] (p:ι→Fin m→Prop)
    (h:∀ i, #{j | p i j}≤64) :
    ∃ j, #{i | p i j}*m≤Fintype.card ι*64:=by
  by_contra! h'
  have:(∑ _j:Fin m,Fintype.card ι*64) <
      (∑ j, #{i | p i j}*m):=sum_lt_sum_of_nonempty univ_nonempty (fun _ _=>h' _)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul, ← sum_mul] at this
  rw [mul_comm,mul_lt_mul_iff_left₀ (NeZero.pos m)] at this
  simp only [card_filter] at this
  rw [sum_comm] at this
  exact not_le.mpr this (by
    simpa only [card_filter,sum_const,card_univ,smul_eq_mul]
      using sum_le_sum (s:=univ) (fun i _=>h i))
private def flagged (n:ℕ) (P:Pt) (r b:ℝ) :=
  ∃ t:Grid (8*n), |dist P t.val - r| ≤ b
private lemma few {n m:ℕ} [NeZero n]
    (P:Pt) (r:Fin m→ℝ) (b:ℝ)
    (hr:∀ j,r j+b≤1/(4*n))
    (hg:∀ i j, |r i - r j| ≤ 2*b→i=j) :
    #{j | flagged n P (r j) b}≤64:=by
  let s:Finset (Fin m):={j | flagged n P (r j) b}
  have (j:s):=(mem_filter.mp j.property).2
  unfold flagged at this
  choose t ht using this
  let f (j:s):Grid 8:=⟨n•(t j).val,
    mem_grid.mpr (by rw [← mul_smul];exact (t j).val_killed)⟩
  have hf:Function.Injective f:=by
    intro i j h
    have hd:(t i).val - (t j).val∈grid n :=
      mem_grid.mpr (by rw [smul_sub,sub_eq_zero];exact congrArg Subtype.val h)
    rcases eq_or_ne (t i).val (t j).val with he|hne
    · have hi:=ht i
      rw [he] at hi
      exact Subtype.ext (hg _ _ (by (rw [abs_le];constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp (ht j)).1,(abs_le.mp (ht j)).2])))
    exfalso
    have hn:=norm_grid hd (sub_ne_zero.mpr hne)
    rw [← dist_eq_norm] at hn
    have hu (k:s):dist P (t k).val≤1/(4*n):=by (linarith only [(abs_le.mp (ht k)).2,hr k])
    (have hp:(0:ℝ)<n:=(by exact_mod_cast NeZero.pos n);have a:=mul_le_mul_of_nonneg_left (dist_triangle_left (t i).val (t j).val P) hp.le;have u (k:s):=(le_div_iff₀ (show (0:ℝ)<4*n by positivity)).mp (hu k);linarith only [a,u i,u j,hn])
  change #s≤8^2
  simpa only [Fintype.card_coe,Grid.card] using Fintype.card_le_of_injective _ hf
def buffer (ε R:ℝ):=ε*R/10^6
lemma padding {d:ℕ} (p:ι→Grid d) (he:0<ε) (he':ε<1)
    (hR:0<R) (hR':R≤1) :
    ∃ (label:Grid d→Grid d) (bad:Finset ι),
      (∀ t:Grid d,dist t.val (label t).val≤R) ∧
      (bad.card:ℝ)≤ε/2*Fintype.card ι ∧
      ∀ i∉bad, ∀ t:Grid d,dist (p i).val t.val≤buffer ε R→label (p i)=label t:=by
  let n := ⌈1/R⌉₊
  let m := ⌈128/ε⌉₊
  let:NeZero n:=⟨by positivity⟩
  let:NeZero m:=⟨by positivity⟩
  let b:=buffer ε R
  let r (j:Fin m):=1/(16*n:ℝ)+j.val*(4*b)
  have hr (j):r j+b≤1/(4*n):=by (have pos:(0:ℝ)<n:=(by positivity);have nn:(n:ℝ)<1/R+1:=Nat.ceil_lt_add_one (by positivity);have mm:(j.val:ℝ)<128/ε+1:=lt_trans (by exact_mod_cast j.isLt:(j.val:ℝ) < m) (Nat.ceil_lt_add_one (by positivity));have nj:(j.val:ℝ)*ε≤129:=(by have a:=(lt_div_iff₀ he).mp (show (j.val:ℝ)-1<128/ε by linarith only [mm]);linarith only [a,he']);have nr:(n:ℝ)*R≤2:=(by have a:=(lt_div_iff₀ hR).mp (show (n:ℝ)-1<1/R by linarith only [nn]);linarith only [a,hR']);have z:j.val*(4*b)+b≤R/1000:=(by unfold b buffer;linarith only [mul_le_mul_of_nonneg_right nj hR.le,mul_le_mul_of_nonneg_right he'.le hR.le,hR]);unfold r;rw [add_assoc];refine (add_le_add le_rfl z).trans ?_;field_simp;linarith only [nr])
  have hg (i j) (h : |r i - r j| ≤ 2*b):i=j:=by
    have:r i - r j=((i.val:ℝ) - j.val)*(4*b):=by unfold r;ring
    rw [this] at h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with l|l|l
    · (have pb:0<b:=(by unfold b buffer;positivity);have t:(i.val:ℝ)+1≤j.val:=(by exact_mod_cast l);exfalso;linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_right t pb.le,pb])
    · exact l
    · (have pb:0<b:=(by unfold b buffer;positivity);have t:(j.val:ℝ)+1 ≤ i.val:=(by exact_mod_cast l);exfalso;linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right t pb.le,pb])
  let o i j:=flagged n (p i).val (r j) b
  obtain ⟨j,hj⟩:=by_rows o (fun i=>few (p i).val _ _ (n:=n) hr hg)
  let code (t:Grid d) (a:Grid (8*n)):=dist t.val a.val≤r j
  let label t:=Function.invFun code (code t)
  refine ⟨label,({i | o i j}:Finset ι), ?_,by (have a:(128:ℝ)/ε ≤ m:=Nat.le_ceil _;have z:=(div_le_iff₀ he).mp a;have e:=mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) #{i | o i j});have f:(#{i | o i j}:ℝ)*m≤Fintype.card ι*64:=(by exact_mod_cast hj);linarith only [e,mul_le_mul_of_nonneg_right f he.le]), ?_⟩
  · intro t
    obtain ⟨a,ha⟩:=grid_cover (8*n) t.val
    have ht:dist t.val a.val≤r j:=ha.trans (by (unfold r;push_cast;have hb:0≤b:=(by unfold b buffer;positivity);refine le_trans ?_ (le_add_of_nonneg_right (by positivity:0≤(j.val:ℝ)*(4*b)));ring_nf;exact le_rfl))
    have heq:code (label t)=code t:=Function.invFun_eq (by exact ⟨_,rfl⟩)
    have ht':dist (label t).val a.val≤r j :=
      show code (label t) a by rw [heq];exact ht
    (have hn:(1:ℝ)/R≤n:=Nat.le_ceil _;have nn:(0:ℝ)<n:=(by positivity);have hb:0≤b:=(by unfold b buffer;positivity);have aa:1/(4*n:ℝ)≤R/4:=(by rw [div_le_iff₀ (by positivity:(0:ℝ)<4*n)];linarith only [(div_le_iff₀ hR).mp hn]);linarith only [ht,ht',hr j,aa,hb,hR,dist_triangle_right t.val (label t).val a.val])
  · intro i hi t hd
    apply congrArg (Function.invFun code)
    funext a
    have:b < |dist (p i).val a.val - r j| :=
      lt_of_not_ge (fun h=>hi (mem_filter.mpr ⟨mem_univ _,a,h⟩))
    apply propext
    unfold code
    constructor <;> intro h <;>
      (have a1:=abs_le.mp ((abs_dist_sub_le (p i).val t.val a.val).trans (show dist (p i).val t.val≤b from hd));rcases lt_abs.mp this with h1|h1 <;> linarith only [h1,h,a1.1,a1.2])
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
variable [Laws P] {t s:Wing} {D ε v:ℝ} {ι:K →+* F} [Fintype N]
variable {z f:Batch.On P K (N×Fin t.L)} {x:Batch.On P K N}
namespace Seeder
variable (a:Seeder ι t s D ε v z f)
def rig:Rig P (N→𝓞 K) Unit (N×Fin t.L→𝓞 K) :=
  equip a.up a.Y (Refundable.zero (f.signal ∘ Prod.snd)) (fun _=>z.signal ∘ Prod.fst) (by
    intro _ _ e
    exact Prod.ext (z.inj (congrFun (Prod.mk.inj e).2 ())) (f.inj (Prod.mk.inj e).1))
lemma low:Holds z.desk a.y (Prod.fst ∘ a.p) :=
  (Holds.fst ..).comp (upgrade_holds a.up)
lemma filler:Holds f.desk a.y (Prod.snd ∘ a.p) :=
  (Holds.snd ..).comp (upgrade_holds a.up)
lemma liquid:a.rig.y.liquid a.rig.ticket≤z.desk.ht+f.desk.ht :=
  (a.up.liquid 0).trans (z.desk.ht_pair f.desk)
variable [Nonempty N] (g:Gap t s ε)
include g
lemma entropy :
    s.low.e f.batch+s.low.e z.batch≤t.eu K N*a.y.e+ε:=by
  have h:=mul_le_mul_of_nonneg_left a.up.loss (t.eu_pos (K:=K) N).le
  rw [Desk.e_pair,mul_sub,mul_add,g.energy,g.energy] at h
  linarith [h,g.loss (K:=K) (N:=N)]
lemma mail :
    t.eu K N*a.rig.y.H a.rig.mail ≤ s.low.e f.batch:=by
  rw [←g.energy,←f.desk.H_inj f.inj]
  exact mul_le_mul_of_nonneg_left (a.filler.bound f.signal) (by exact (t.eu_pos (K:=K) N).le)
lemma sensors (i) :
    t.eu K N*a.rig.y.H (a.rig.sensor i) ≤ s.low.e z.batch:=by
  rw [←g.energy,←z.desk.H_inj z.inj]
  exact mul_le_mul_of_nonneg_left (a.low.bound z.signal) (by exact (t.eu_pos (K:=K) N).le)
def bid (hf:f.desk.ht=0) :
    Bid a.rig (t.eu K N) (t.hu N) (s.q+ε) 10 0 ε (s.low.cost z.batch) where
  M:=s.low.e f.batch
  v _:=s.low.e z.batch
  θ:=0
  p _:=s.p
  r _:=0
  units:=⟨by exact (t.eu_pos (K:=K) N),by exact (t.hu_pos N),by norm_num,le_rfl⟩
  postage:=by change _*0=_;simp
  spread:=le_rfl
  prices _:=by linarith [(Protocols.price s).2.1]
  mail:=a.mail g
  sensors i _ _ _ hs :=
    (mul_le_mul_of_nonneg_left (hs.holds.bound (a.rig.sensor i)) (by exact (t.eu_pos (K:=K) N).le)).trans (a.sensors g i)
  entropy:=by rw [Fintype.sum_unique];exact a.entropy g
  liquid:=by
    rw [Fintype.sum_unique,Wing.cost,Wing.low_q]
    apply (mul_le_mul_of_nonneg_left a.liquid (by exact (t.hu_pos N).le)).trans
    rw [hf,add_zero,g.height]
    norm_num
  free:=Or.inr ⟨by linarith [g.small,(Protocols.rate s).2,(Protocols.price s).2.1],by rw [Rig.test,Fintype.sum_unique];exact a.free,
    cold_cap (by norm_num) (by intro;linarith [(Protocols.price s).2.1]) (by exact (t.eu_pos (K:=K) N).le)
      (a.mail g) (a.sensors g) le_rfl⟩
lemma income (cz:Cubic v z.signal) (cf:Cubic v f.signal)
    (big:4*HR.rad K≤exp v)
    (full:f.desk.e=(Fintype.card ((N×Fin t.L)):ℝ)*log (chest K v).card) :
    s.low.e z.batch≤t.eu K N*a.y.H a.Y+4:=by
  let X:=(z.signal ∘ Prod.fst - f.signal ∘ Prod.snd) ∘ a.p
  let r:=a.y.reveal X
  have decode:r.k.H a.Y=r.k.e :=
    full_signal fun k c =>
      a.decode k (r.kernel.carry.trans c)
        (r.kernel.vanish.carry (c.comp X))
  have lo:a.y.e - a.y.H X≤a.y.H a.Y:=by
    rw [←r.kernel.e,←decode]
    exact r.holds.bound a.Y
  have nn:=(t.eu_pos (K:=K) N).le
  have cx:Cubic (v+1) X:=by
    unfold X;rw [sub_eq_add_neg]
    exact ((cz.comp _).add (cf.comp _).neg (by (rw [Real.exp_add];linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos v).le]))).comp _
  have b:4*HR.rad K≤exp (v+1):=by exact big.trans (Real.exp_le_exp.mpr (by linarith))
  have loss:t.eu K N*a.y.H X≤v - rdLog K/2+2:=by
    apply (mul_le_mul_of_nonneg_left (cx.cap a.y b) nn).trans
    rw [g.mass]
    (field_simp;linarith [b])
  have orig:v - rdLog K/2 - 1 ≤ s.low.e f.batch:=by
    have i:((Module.finrank ℚ K:ℕ):ℝ)*(v - rdLog K/2 - 1)≤log (chest K v).card:=by
      have d:4*HR.rad K/exp v≤1:=by (field_simp;linarith [big])
      linarith [abs_le.mp (chest_exp big).2,mul_le_mul_of_nonneg_left d (zero_le_one.trans (deg_one K))]
    have h:=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left i (lane_pos (N×Fin t.L)).le) nn
    rwa [g.mass,←full,g.energy] at h
  linarith [mul_le_mul_of_nonneg_left lo nn,loss,orig,a.entropy g,g.small]
lemma recover [Spectrum.WAPI] [IsGalois ℚ K] (fz:s.low.Fly ι v z.batch)
    (hf:f.desk.ht=0) (j:Swap x.desk x.signal a.rig) (i:Unit) :
    ∃ l∈s.low.lot P ι v,
      l.x≤(a.bid g hf).credit i (j.shot i)+ε ∧
      l.d ≤ s.low.deficit v z.batch+t.gain x a.rig+ε:=by
  let Y:=a.rig.sensor i ∘ Prod.snd (α:=x.α)
  have m:Mark ι s.low.high s.low.m (j.shot i).pre Y :=
    fz.marked.holds (a.low.comp (j.standby i).holds)
  have c:Cubic v Y:=fz.cubic.comp (Prod.fst ∘ a.p ∘ Prod.snd)
  obtain ⟨u,fu,e,h⟩:=Wing.cash_out m c (j.shot i).reveal g.pos
  rw [←g.eu] at e
  rw [←g.hu] at h
  change s.low.e u=t.eu K N*(j.shot i).e at e
  change s.low.h u≤t.hu N*(j.shot i).r+ε at h
  refine ⟨_,⟨u,fu,rfl⟩,?_,?_⟩
  · change s.low.cost u≤_
    rw [Wing.cost,e,s.low_q,Bid.credit,zero_mul,add_zero]
    change _≤_ - s.p*_ - 0+ε
    linarith
  · have loss:=(a.bid g hf).cap j (t.gain_eq x a.rig) i
    unfold Bid.loss at loss
    change s.low.e z.batch - _≤_ at loss
    change s.low.deficit v u≤_
    unfold Wing.deficit
    linarith
end Seeder
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC Finset Matrix Classical
variable {ι:Type*} [Fintype ι] {d:ℕ} (src dst:ι→Grid d)
  (A:Matrix ι ι ℂ) {ε R τ r:ℝ}
def Clustered (ε R τ:ℝ):Prop :=
  ∃ label:Grid d→Grid d,(∀ t:Grid d,dist t.val (label t).val≤R) ∧
    ∃ F:Matrix ι ι ℂ,
      (F.rank:ℝ)≤ε*Fintype.card ι ∧
      ∀ i j, ‖(if label (dst i)=label (src j) then 0 else A i j) - F i j‖ ≤ Real.exp (-τ)
lemma clustered_large (he:0≤ε) (hR:1≤R):Clustered src dst A ε R τ:=by
  refine ⟨fun _=>0,fun t => ?_,0, ?_, ?_⟩
  · simpa using (Pt.norm_le t.val).trans (by linarith:(1:ℝ)/2≤R)
  · simpa using mul_nonneg he (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))
  · simp [(Real.exp_pos _).le]
lemma clustered_of_local (he:0<ε) (he':ε<1) (hR:0<R) (hR':R≤1)
    (hr:0<r) (hr':2*r≤buffer ε R)
    (hl:∀ P:Pt, ∃ M:Matrix ι ι ℂ,
      (M.rank:ℝ)≤ε*r^2/8*Fintype.card ι ∧
      ∀ i j,dist (dst i).val P≤r→buffer ε R/2≤dist (src j).val P →
        ‖A i j - M i j‖ ≤ Real.exp (-τ)) :
    Clustered src dst A ε R τ:=by
  obtain ⟨l,s,hd,hs,hp⟩:=padding dst he he' hR hR'
  obtain ⟨n,_,f,hf,hn⟩:=grid_net hr (by (unfold buffer at hr';have h:=mul_le_mul he'.le hR' hR.le zero_le_one;linarith only [hr',h]))
  let row i:=f (dst i).val
  let O i j:=if l (dst i)=l (src j) then 0 else A i j
  have part (a:Grid n):∃ B:Matrix ι ι ℂ,
      (B.rank:ℝ)≤ε*r^2/8*Fintype.card ι ∧
      ∀ i∉s,row i=a → ∀ j, ‖O i j - B i j‖ ≤ Real.exp (-τ):=by
    obtain ⟨M,hM,hm⟩:=hl a.val
    let p j:=∃ t:Grid d,dist t.val a.val≤r∧l t=l (src j)
    let D:=diagonal (fun j=>if p j then (0:ℂ) else 1)
    refine ⟨M*D,(Nat.cast_le.mpr (rank_mul_le_left ..)).trans hM, ?_⟩
    intro i hi ha j
    have hi':dist (dst i).val a.val≤r:=by rw [← ha];exact hf _
    have iff:p j↔l (dst i)=l (src j):=by
      refine ⟨?_,fun h=>⟨_,hi',h⟩⟩
      rintro ⟨t,ht,ht'⟩
      exact (hp i hi t ((dist_triangle_right _ _ a.val).trans (by linarith))).trans ht'
    by_cases heq:l (dst i)=l (src j)
    · simp [O,heq,D,iff,(Real.exp_pos _).le]
    have far:buffer ε R<dist (dst i).val (src j).val :=
      lt_of_not_ge (mt (hp i hi _) heq)
    simpa [O,heq,D,iff] using hm i j hi'
      (by linarith [dist_triangle_right (dst i).val (src j).val a.val])
  choose B hB h using part
  let T:=Matrix.of fun i j=>B (row i) i j
  let F:=Matrix.of fun i j=>if i∈s then O i j else T i j
  refine ⟨l,hd,F,?_,?_⟩
  · have hb:=sum_le_sum (s:=univ) fun a _=>hB a
    rw [sum_const,card_univ,nsmul_eq_mul, ← Nat.cast_sum] at hb
    have hT:=(Nat.cast_le.mpr (rank_rows row B)).trans hb
    have hT':(T.rank:ℝ)≤ε/2*Fintype.card ι :=
      hT.trans (by (refine (mul_le_mul_of_nonneg_right hn (by positivity:0≤ε*r^2/8*(Fintype.card ι:ℝ))).trans_eq ?_;field_simp <;> ring))
    have hF:=rank_same_rows F T s (fun i hi j=>ite_eq_right hi)
    apply (Nat.cast_le.mpr hF).trans
    rw [Nat.cast_add]
    linarith
  · intro i j
    change ‖O i j - if i∈s then O i j else T i j‖ ≤ _
    split
    · simp [(Real.exp_pos _).le]
    · exact h _ i (by assumption) rfl j
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
structure Margin (P:Setup F S) (ι:K →+* F) (extra:ℝ) where
  r:p.I→ℝ
  cost : ∑ i,(p.refCost i - r i)≤p.eps+extra
  earn (i) (x:Batch P K) :
    Sealed ι (p.band i) 1 (p.wall i) x→p.u*x.e≤p.limit i →
      r i≤p.h*x.excess (p.band i) 1+p.eps*(p.limit i - p.u*x.e)
def premium (K:Type) [Field K] [NumberField K] (C D:ℝ) :=
  D*C*(rdLog K/2+10)
lemma ref_bound (i) :
    p.refCost i≤p.C*(rdLog K/2+10)/p.t.L:=by
  rw [refCost,h,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_total ((p.band i).target K) 0 with n|n
  · exact (mul_nonpos_of_nonneg_of_nonpos (by exact p.t.scale.freq.le) n).trans (by (have h:=p.abs;have e:=rdLog_nonneg K;positivity))
  · have b:p.t.a≤p.C*(p.band i).a:=by exact (div_le_iff₀' (zero_lt_one.trans_le p.abs)).mp (p.good.lower i)
    apply (mul_le_mul_of_nonneg_right b n).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (coarse_target _ (p.good.ratio i)) (by exact zero_le_one.trans p.abs)
variable {p} {ι:K →+* F} {extra:ℝ} [IsGalois ℚ K]
lemma coarse [Laws P] [Harvest P] (hard:p.soft=false)
    (fee:premium K p.C p.D*(p.g+log p.t.L)≤extra) :
    Nonempty (p.Margin P ι extra):=by
  refine ⟨fun _=>0, ?_, ?_⟩
  · apply le_trans _ (fee.trans (le_add_of_nonneg_left p.eps_pos.1.le))
    simp_rw [sub_zero]
    apply (Finset.sum_le_sum fun i _=>p.ref_bound i).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,premium]
    apply (mul_le_mul_of_nonneg_right (p.good.hard hard) (by (have h:=p.abs;have e:=rdLog_nonneg K;positivity))).trans
    have L:0<(p.t.L:ℝ):=by exact (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t)))
    apply le_of_eq
    field_simp
  · intro i x s e
    exact add_nonneg (mul_nonneg (by exact p.h_pos.le) s.harvest)
      (mul_nonneg (by exact p.eps_pos.1.le) (sub_nonneg.mpr e))
def spread (p:Plan K):=p.θ+p.eps
lemma Margin.withdraw [Spectrum.WAPI] [Fintype N] [Nonempty N]
    (m:p.Margin P ι extra) (i)
    {x:Desk P α} {X:α→N→𝓞 K}
    (tag:Mark ι (p.band i) 1 x X) (noise:p.Noise i X)
    (e:p.t.eu K N*x.H X≤p.limit i)
    (s:Reveal x X) :
    0≤p.t.hu N*s.r - p.price i*(p.t.eu K N*x.H X) - m.r i +
      p.spread*(p.limit i - p.t.eu K N*x.H X):=by
  apply le_of_forall_pos_le_add
  intro δ pos
  obtain ⟨y,f,b,h⟩:=tag.batch noise.2 s (div_pos pos (p.t.hu_pos N))
  have earn:=m.earn i y f
  rw [p.price_batch,←p.emul (N:=N),b] at earn
  have z:=mul_le_mul_of_nonneg_left h (p.t.hu_pos N).le
  rw [p.hmul,mul_add,mul_div_cancel₀ _ (p.t.hu_pos N).ne'] at z
  rw [spread]
  linarith [earn e,mul_nonneg p.θ_pos.le (sub_nonneg.mpr e)]
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
def targetCenter (i) (l) (m:N→p.M):=p.center i (m l)
def aim (i) (m:N→p.M) (l):=p.goal i (m l)
variable [Fintype N]
structure Raw (P:Setup F S) (ι:K →+* F) (N:Type) [Fintype N] where
  s:p.I→Finset (N→𝓞 K)
  letters (i):HR.Alphabet (p.w i) (p.prec i) (s i)
  x:Desk P (Coupon.Symbols s (N→p.M))
  ok:Coupon.DeskOK ι p.band p.w p.prec p.targetCenter x
def period := ∏ i, ∏ σ,HR.spanN (p.prec i σ)
instance:NeZero p.period:=⟨(Finset.prod_pos fun _ _ =>
  Finset.prod_pos fun _ _=>HR.spanN_pos _).ne'⟩
def Available (P:Setup F S) (ι:K →+* F) :=
  ∀ (N:Type) [Fintype N],p.period ∣ Fintype.card N→Nonempty (p.Raw P ι N)
lemma available (P:Setup F S) [Gaussian P] (ι:K →+* F) :
    ∃ T:ℝ, ∀ p:Plan K,(∀ i,T+p.B≤p.w i)→p.Available P ι:=by
  obtain ⟨T,_,g⟩:=Gaussian.coupon (P:=P) ι
  refine ⟨T,fun p b N _ div => ?_⟩
  have d (i σ):HR.spanN (p.prec i σ) ∣ Fintype.card N:=by
    apply dvd_trans _ div
    unfold period
    exact dvd_trans (Finset.dvd_prod_of_mem (fun σ=>HR.spanN (p.prec i σ)) (Finset.mem_univ σ))
      (Finset.dvd_prod_of_mem (fun i => ∏ σ,HR.spanN (p.prec i σ)) (Finset.mem_univ i))
  obtain ⟨s,l,x⟩:=g p.band p.w p.prec p.good.ratio p.good.lo p.good.symm d
    (fun i σ=>(add_le_add le_rfl (p.good.hi i σ)).trans (b i))
  obtain ⟨x,o⟩:=x p.targetCenter
  exact ⟨s,l,x,o⟩
namespace Raw
variable {p} {ι:K →+* F} (a:p.Raw P ι N)
abbrev alphabet:=Coupon.Symbols a.s (N→p.M)
def msg (z:a.alphabet):=z.1
def reading (i) (z:a.alphabet) (l):=Coupon.reading p.targetCenter i l z
def hum (i) (z:a.alphabet):=(z.2 i).val
lemma read (i z l) :
    a.reading i z l=p.center i (a.msg z l)+a.hum i z l:=rfl
lemma marked (i):Mark ι (p.band i) 1 a.x (a.reading i) :=
  fun l=>PowerTag.one_iff.mpr (a.ok.tag i l)
lemma inj:Function.Injective (fun z=>(a.msg z,fun i=>a.hum i z)):=by
  intro z y e
  obtain ⟨h,k⟩:=Prod.mk.inj e
  exact Prod.ext h (funext fun i=>Subtype.ext (congrFun k i))
lemma inj_reading:Function.Injective (fun z=>(a.msg z,fun i=>a.reading i z)):=by
  intro z y e
  obtain ⟨h,k⟩:=Prod.mk.inj e
  refine a.inj (Prod.ext h (funext fun i=>funext fun l => ?_))
  have f:a.reading i z l=a.reading i y l:=congrFun (congrFun k i) l
  rw [a.read,a.read,h] at f
  exact add_left_cancel f
lemma bound (i z l) (σ:Arch K) :
    ‖σ (↑(a.reading i z l - p.center i (a.msg z l)):K)‖ ≤ exp (p.w i+p.prec i σ):=by
  rw [a.read,add_sub_cancel_left]
  exact (a.letters i).bound_norm (z.2 i).property σ (p.good.symm i σ) l
lemma noise (i):p.Noise i (a.hum i):=by
  refine ⟨fun z=>(a.letters i).rms (z.2 i).property,?_⟩
  intro z l σ
  apply ((a.letters i).bound (z.2 i).property σ l).trans
  unfold wall
  (rw [Real.exp_add (_+p.B) 1,le_div_iff₀ (by norm_num:(0:ℝ)<2)];exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [p.good.hi i σ])) (by linarith [Real.add_one_le_exp 1]) (by norm_num) (Real.exp_pos _).le)
end Raw
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
variable [Laws P] {t s:Wing} {D ε v:ℝ} {ι:K →+* F} [Fintype N]
variable {z f:Batch.On P K (N×Fin t.L)} {x:Batch.On P K N}
variable [Spectrum.WAPI] [IsGalois ℚ K] [Harvest P]
lemma Wing.discount {x:Batch P K} {w w' d:ℝ} (f:t.Fly ι w' x)
    (p:w≤w') (tax:w' - w≤t.L*d)
    (big:4*HR.rad K≤exp w) :
    ∃ h∈t.lot P ι w,h.x≤t.cost x∧h.d≤t.deficit w x+d+4:=by
  obtain ⟨y,r,c,e⟩:=f.descend p big
  refine ⟨_,⟨y,r,rfl⟩,c,e.trans ?_⟩
  have b:(4*HR.rad K/exp w+3*exp (w-w'))/t.L≤4:=by
    have i:4*HR.rad K/exp w≤1:=by (field_simp;linarith [big])
    (rw [div_le_iff₀ (zero_lt_one.trans_le ((mL t).1.trans (Lm t)))];linarith [((mL t).1.trans (Lm t)),Real.exp_le_one_iff.mpr (show w-w'≤0 by linarith)])
  have h:t.fuel K w' - t.fuel K w≤d:=by rw [fuel_sub];exact (div_le_iff₀' (zero_lt_one.trans_le ((mL t).1.trans (Lm t)))).mpr tax
  unfold deficit
  linarith
namespace Gap
omit [Spectrum.WAPI] [IsGalois ℚ K] in
lemma fuel:t.fuel K (t.L*v) ≤ s.low.fuel K v+rdLog K+1:=by
  have h:=(t.fuel_bounds (K:=K) (t.L*v)).2
  rw [mul_div_cancel_left₀ _ (by exact (zero_lt_one.trans_le ((mL t).1.trans (Lm t))).ne')] at h
  have l:=(s.low.fuel_bounds (K:=K) v).1
  rw [show s.low.L=1 from rfl,Nat.cast_one,div_one] at l
  linarith [rdLog_nonneg K]
variable {lag fee:ℝ}
variable (g:Gap t s ε) (gate:Encoder.SeedGate P ι D) (d:1≤D)
    (budget:delay t D ε+rdLog K+20≤lag) (cap:12*ε≤fee)
    (big:4*HR.rad K≤exp v)
include g gate d budget cap big
lemma match_lanes [Nonempty N]
    (fx:t.Fly ι (t.L*v) x.batch) (fz:s.low.Fly ι v z.batch) :
    ∃ h∈t.lot P ι (t.L*v), ∃ l∈s.low.lot P ι v, ∃ Δ,
      LP.Exchange lag fee (t.pair (t.L*v) x.batch) (s.low.pair v z.batch) h l Δ:=by
  have pos:0≤v:=by (have h:=Real.one_le_exp_iff.mp (show 1≤exp v by linarith [HR.one_le_rad K]);linarith)
  obtain ⟨f,cf,full,hf⟩:=full_cube P (N×Fin t.L) big
  obtain ⟨a⟩:=g.seed gate pos fz cf
  have inc:=a.income g fz.cubic cf big full
  change _≤t.eu K N*a.rig.y.H a.rig.Y+_ at inc
  obtain ⟨j⟩:=Swap.make x.desk x.inj a.rig
  obtain ⟨l,lo,lx,ld⟩:=a.recover g fz hf j default
  have nn:=g.delay_nonneg d
  let u:=t.L*v+t.L*delay t D ε
  have m:t.L*v≤u:=by nlinarith
  have fits:exp (t.L*v)+exp u≤exp (u+1):=by
    refine (add_le_add (exp_le_exp.mpr m) le_rfl).trans ?_
    (rw [Real.exp_add u 1];linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le])
  obtain ⟨y,fy,ey,c⟩:=Wing.step fx j (a.bid g hf) a.tag a.cube fits g.pos
  rw [Fintype.sum_unique,zero_mul] at c
  have le:t.L*v≤u+1:=by linarith
  have tax:u+1 - t.L*v≤t.L*(delay t D ε+1):=by (unfold u;linarith [((mL t).1.trans (Lm t))])
  obtain ⟨h,hi,hx,hd⟩:=Wing.discount fy le tax
    (big.trans (exp_le_exp.mpr (by nlinarith)))
  have p:=t.gain_nonneg x a.rig
  unfold Wing.deficit at hd
  refine ⟨h,hi,l,lo,_,p,?_,?_,?_,?_⟩ <;> dsimp only [Wing.pair]
  · linarith [mul_le_mul_of_nonneg_right g.rate p,mul_le_mul_of_nonneg_right cap p,mul_nonneg g.pos.le p]
  · unfold Wing.deficit
    have b:t.fuel K (t.L*v) ≤ s.low.fuel K v+rdLog K+1:=fuel
    linarith [b,hd,ey,budget,inc,t.gain_lower x a.rig]
  · unfold Wing.deficit
    linarith [rdLog_nonneg K]
  · linarith [rdLog_nonneg K,g.small]
lemma exchange (w:ℝ) (hw:w=t.L*v)
    (h) (hy:h∈t.lot P ι w)
    (l) (ly:l∈s.low.lot P ι v) :
    ∃ h'∈t.lot P ι w, ∃ l'∈s.low.lot P ι v, ∃ Δ,
      LP.Exchange lag fee h l h' l' Δ:=by
  subst w
  obtain ⟨x,fx,rfl⟩:=hy
  obtain ⟨z,fz,rfl⟩:=ly
  have cx:=x.copy_spread (Equiv.prodComm z.I x.I)
  have cz:=z.copy_spread (Equiv.prodAssoc z.I x.I (Fin t.L))
  obtain ⟨h,hi,l,lo,Δ,p,c,cp,sh,sl⟩ :=
    g.match_lanes gate d budget cap big (fx.copy cx) (fz.copy cz)
  refine ⟨h,hi,l,lo,Δ,p,?_,?_,?_,?_⟩
  · exact c.trans (add_le_add (add_le_add (t.copy cx).2.2 (s.low.copy cz).2.2) le_rfl)
  · simpa only [Wing.pair,Wing.deficit,(s.low.copy cz).1] using cp
  · simpa only [Wing.pair,Wing.deficit,(t.copy cx).1] using sh
  · simpa only [Wing.pair,Wing.deficit,(s.low.copy cz).1] using sl
end Gap
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
open Analytic Filter
namespace Plan
variable (p:Plan K)
lemma distance (i) {y:ℝ} (e:y≤p.shelf i) :
    1 + |y - ((Module.finrank ℚ K:ℕ):ℝ)*p.wall i| ≤
    (p.shelf i - y)+((Module.finrank ℚ K:ℕ):ℝ)*(rdLog K+p.B+20):=by
  have b:1 + |p.shelf i - ((Module.finrank ℚ K:ℕ):ℝ)*p.wall i| ≤
      ((Module.finrank ℚ K:ℕ):ℝ)*(rdLog K+p.B+20):=by
    unfold shelf ideal HR.vol wall
    (have b:=deg_one K;have p₁:=zero_le_one.trans b;have u:=mul_nonneg p₁ (rdLog_nonneg K);have v:=mul_nonneg p₁ (zero_le_one.trans p.bound);rw [← le_sub_iff_add_le',abs_le];constructor <;> linarith [mul_le_mul_of_nonneg_left gaussian.2 p₁,mul_nonneg p₁ gaussian.1,p.error_bound i,ell_one _ (p.good.ratio i),(p.band i).ell_pos])
  grind
lemma rent (i) {y δ:ℝ} (pos:0<δ)
    (small:δ*(p.t.a*((Module.finrank ℚ K:ℕ):ℝ)*(rdLog K+p.B+20))≤p.eps/p.B)
    (e:p.u*y≤p.limit i) :
    p.h*(δ*(1 + |y - ((Module.finrank ℚ K:ℕ):ℝ)*p.wall i|)) ≤
    p.eps*(p.limit i - p.u*y)+p.eps/p.B:=by
  have b:=le_of_mul_le_mul_left e p.u_pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (p.distance i b) pos.le) p.h_pos.le).trans
  rw [mul_add,mul_add,limit,←mul_sub]
  apply add_le_add
  · rw [←mul_assoc,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr b)
    unfold h u
    (have a:=p.t.scale.freq;have b:=deg_one K;have k:=(mL p.t).1.trans (Lm p.t);have y:=p.bound;have r:=rdLog_nonneg K;have z:=mul_le_mul_of_nonneg_left (show 1≤rdLog K+p.B+20 by linarith) (show 0≤δ*p.t.a*((Module.finrank ℚ K:ℕ):ℝ) by positivity);have j:=small.trans (div_le_self p.eps_pos.1.le y);field_simp;linarith)
  · unfold h
    (have a:=p.t.scale.freq;have b:=deg_one K;have k:=(mL p.t).1.trans (Lm p.t);have y:=p.bound;have r:=rdLog_nonneg K;have z:=mul_le_mul_of_nonneg_right k (show 0≤p.eps/p.B by have q:=p.eps_pos.1;positivity);rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity:(0:ℝ)<p.t.L)];linarith)
lemma sharp {ι:K →+* F} (c:Calibrated P ι)
    (C g B a:ℝ) (pc:1≤C) (pb:1≤B) (pa:0<a) :
    ∃ W:ℝ, ∀ p:Plan K,p.C=C→p.g=g→p.B=B→p.t.a=a →
      (∀ i,W≤p.w i)→Nonempty (p.Margin P ι 0):=by
  obtain ⟨δ,pos,small⟩:∃ δ:ℝ,0<δ ∧
      δ*(a*((Module.finrank ℚ K:ℕ):ℝ)*(rdLog K+B+20))≤exp (-g)/B :=
    ⟨_/_,div_pos (by positivity) (by (have b:= deg_one K;have r:=rdLog_nonneg K;positivity)),
      (div_mul_cancel₀ _ (by (have b:= deg_one K;have r:=rdLog_nonneg K;positivity))).le⟩
  obtain ⟨W,cal⟩:=eventually_atTop.mp
    (c 1 (min (a/C) (1/B)) (C*a) δ (by decide) (by positivity) pos)
  refine ⟨W,?_⟩
  rintro p rfl rfl rfl rfl wide
  refine ⟨fun i=>p.refCost i - p.eps/p.B,?_,?_⟩
  · simp only [sub_sub_cancel,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_zero]
    (rw [← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans_le p.bound)];linarith [mul_le_mul_of_nonneg_right p.good.count p.eps_pos.1.le])
  intro i x f e
  have wide':W≤p.wall i:=by unfold wall;linarith [wide i]
  have d:=cal _ wide' _ ((min_le_left ..).trans (p.good.lower i))
    (p.good.upper i) (p.good.ratio i) ((min_le_right ..).trans (p.good.gap i)) x f.cube f.tagged
  norm_num only [Nat.cast_one,one_pow,one_mul] at d
  unfold refCost
  linarith [p.rent i pos small e,mul_le_mul_of_nonneg_left d p.h_pos.le]
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
namespace Plan
variable (p:Plan K)
lemma sensor_fee (i) :
    p.h*((p.band i).feeG (p.w i)+100/(p.band i).a*(wt K*p.error i)) ≤
    p.refCost i+p.price i*p.limit i+(100*p.C)*(p.u*p.error i):=by
  rw [mul_add,Band.feeG_eq _ K,mul_add]
  apply add_le_add
  · apply add_le_add (le_refl _)
    rw [show wt K*(p.band i).mu=(p.band i).mu/((Module.finrank ℚ K:ℕ):ℝ) by unfold wt;ring,
      ←mul_assoc,p.price_eq,mul_assoc]
    change p.price i*(p.u*p.ideal i)≤_
    rw [limit,shelf]
    gcongr
    · exact (p.price_bound i).1.le
    · exact p.u_pos.le
    · linarith [(p.error_bound i).1]
  · unfold h u wt
    (have h:=zero_lt_one.trans_le p.abs;have k:=(p.band i).pos;have l:=(mL p.t).1.trans (Lm p.t);have r:=deg_one K;have v:=(div_le_iff₀ h).mp (p.good.lower i);field_simp;linarith [mul_le_mul_of_nonneg_right v (p.error_bound i).1])
def cap:=p.u*p.size
variable {p} [Fintype N]
namespace Raw
variable {ι:K →+* F} (a:p.Raw P ι N)
lemma base (i) :
    (Fintype.card N:ℝ)*(p.shelf i - 9*p.error i) ≤
    log (a.s i).card - (Fintype.card N:ℝ)*(p.band i).ell:=by
  unfold shelf ideal error
  linarith [(a.letters i).size]
variable [Nonempty N]
lemma entropy :
    p.cap + ∑ i,p.limit i≤p.t.eu K N*a.x.e+9*p.eps:=by
  have b:(Fintype.card N:ℝ)*(p.size + ∑ i,(p.shelf i - 9*p.error i))≤a.x.e:=by
    rw [a.ok.e,p.log_card,mul_add,Finset.mul_sum]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _=>a.base i)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left b (by exact (p.t.eu_pos (K:=K) N).le))
    (mul_le_mul_of_nonneg_left p.errors (by norm_num)))
  simp_rw [limit]
  rw [p.emul,cap,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  exact le_of_eq (by ring)
lemma liquid :
    p.t.hu N*a.x.liquid (p.ticket ι a.msg) ≤
    p.θ*p.cap + ∑ i,(p.refCost i+p.price i*p.limit i)+100*p.C*p.eps:=by
  have b:=a.ok.liquid p.depth p.depth_pos p.cue (by
    intro i l σ
    obtain ⟨c,e⟩:=p.good.forecast i σ
    exact ⟨fun z=>c (z l),fun m=>e (m l)⟩)
  apply (mul_le_mul_of_nonneg_left b (by exact (p.t.hu_pos N).le)).trans
  rw [p.cue_cost,mul_add,p.hmul,Finset.mul_sum,add_assoc]
  apply add_le_add
  · rw [cap,mul_left_comm p.θ,←mul_assoc p.u,←p.postage_eq,
      mul_assoc p.h,←p.hmul (N:=N),rate]
    exact le_of_eq (by ring)
  · apply (Finset.sum_le_sum fun i _=>p.sensor_fee i).trans
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left p.errors (by exact mul_nonneg (by norm_num) (zero_le_one.trans p.abs)))
end Raw
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
