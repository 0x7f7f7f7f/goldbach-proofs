import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P032
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P036
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P038
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
variable {x:Desk P α} {y:Desk P β} {v:FinPlace F}
lemma Station.vanish (s:Station K T x v) {A:Type} {f:α→A}
    (h:x.Vanish f) (c:s.u.R.Hue) :
    s.u.Frozen c (f ∘ s.sym):=by
  have g:=(s.u.frozen_vanish _).mpr ((h.world v).carry (s.carry.comp f))
  intro a b blind
  refine g (fun signal quiet=>blind signal ?_)
  exact fun p=>(bot_le (a:=c.ink)) (quiet p)
lemma vanish_of [Probing P] {A:Type} {f:α→A}
    (h:∀ v (s:Station K T x v),s.u.Frozen s.u.zero (f ∘ s.sym)) :
    x.Vanish f :=
  fun v=>((Station.home K T x v).u.frozen_vanish _).mp (h v _)
def Localized (S:Scene) (ϖ:𝓞 K) :=
  ∀ {α:Type} [Finite α] (u:Radio K S two α), ∃ r,Nonempty (u.Decoder ϖ r)
lemma Step.e_zero [Probing P] {ϖ:𝓞 K}
    {cost:ℝ} {prev:β→α} (k:Step K T x y prev cost)
    (loc:Localized S ϖ) {z:Desk P β} (hz:y.Carries id z id)
    (h:∀ v:FinEmb F two, ∀ s:Station K T z ⟨two,v⟩,
      ∀ r (d:s.u.Decoder ϖ r),s.u.Frozen d.hue (prev ∘ s.sym)) :
    z.e=0:=by
  let v:FinEmb F two:=Classical.ofNonempty
  let s:=Station.home K T z ⟨two,v⟩
  obtain ⟨r,⟨d⟩⟩:=loc s.u
  exact Probing.quiet z ⟨two,v⟩ ((d.frozen_quiet s.sym).mp
    (k.clear _ (s.post hz) d.hue (h v s r d)))
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spindle
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
open IntermediateField
structure Marker (v:FinEmb K p) where
  t:𝓞 K
  c:Ainf p
  primitive:ℚ⟮(t:K)⟯ = ⊤
  periodic:W.phi (padF K p) c=c
  radius : ‖W.ghost 0 c - v t‖ = padRadius K p
  mass : ‖∏ σ:Gal(K/ℚ),(W.ghost 0 c - v (σ t))‖ = ‖(p.val:Cp p)‖
private lemma contract (y:Cp p) (hy : ‖y‖ ≤ 1) (r:ℝ)
    (hp : ‖(p.val:Cp p)‖ ≤ r) (hr:r≤1)
    (x:Cp p) (hx:dist x y≤r)
    (f:ℕ) (hf:0<f) :
    dist (x^p.val^f) (y^p.val^f)≤r*dist x y:=by
  rw [dist_eq_norm] at hx
  rw [dist_eq_norm,dist_eq_norm]
  obtain ⟨z,e⟩:=exists_add_pow_prime_pow_eq p.prop (⟨x-y,hx.trans hr⟩:cpInt p) ⟨y,hy⟩ f
  have h:=congrArg (cpInt p).subtype e
  simp only [map_pow,map_add,map_mul,map_natCast] at h
  change (x-y+y)^_=(x-y)^_+y^_+(p.val: Cp p)*(x-y)*y*z at h
  rw [sub_add_cancel] at h
  rw [h,add_right_comm,add_sub_cancel_right]
  apply (IsUltrametricDist.norm_add_le_max ..).trans (max_le _ _)
  · rw [norm_pow]
    apply (pow_le_pow_of_le_one (norm_nonneg _) (hx.trans hr)
      (show 2≤p.val^f from one_lt_pow₀ p.prop.one_lt hf.ne')).trans
    rw [sq];gcongr
  · rw [norm_mul,norm_mul,norm_mul]
    apply (mul_le_of_le_one_right (by positivity) z.prop).trans
    apply (mul_le_of_le_one_right (by positivity) hy).trans
    gcongr
private lemma fixed (f:ℕ) (hf:0<f) (a:Cp p) (ha : ‖a‖ ≤ 1) (r:ℝ)
    (hp : ‖(p.val:Cp p)‖ ≤ r) (hr:r<1)
    (h:dist (a^p.val^f) a≤r) :
    ∃ z:Cp p,dist z a≤r∧z^p.val^f=z:=by
  have h0:=(norm_nonneg _).trans hp
  let S:=Metric.closedBall a r
  let g:Cp p→Cp p:=(· ^ p.val^f)
  have hm:Set.MapsTo g S S:=by
    intro x hx
    apply (IsUltrametricDist.dist_triangle_max _ (g a) _).trans (max_le _ h)
    exact (contract a ha r hp hr.le x hx f hf).trans ((mul_le_of_le_one_left dist_nonneg hr.le).trans hx)
  have hc:ContractingWith ⟨r,h0⟩ (hm.restrict g S S):=by
    refine ⟨hr,LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    change dist y a≤r at hy
    refine contract y ?_ r hp hr.le x ?_ f hf
    · simpa using (IsUltrametricDist.dist_triangle_max y a 0).trans
        (max_le (hy.trans hr.le) (by simpa))
    · exact (IsUltrametricDist.dist_triangle_max _ a _).trans (max_le hx (dist_comm y a ▸ hy))
  obtain ⟨z,hz,he,-⟩:=hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm
    (show a∈S from Metric.mem_closedBall_self h0) (edist_ne_top _ _)
  exact ⟨z,hz,he⟩
lemma periodic_lift (f:ℕ) (hf:0<f) (z:Cp p) (hz : ‖z‖ ≤ 1)
    (h:z^p.val^f=z) :
    ∃ c:Ainf p,W.phi f c=c∧W.ghost 0 c=z:=by
  let a:ℤ→Cp p:=fun i=>z^p.val^(i % (f:ℤ)).toNat
  have h0:a 0=z:=by simp [a]
  have hd (i):a (i+1)=a i^p.val:=by
    dsimp [a]
    rw [← pow_mul, ← pow_succ, ← Int.emod_add_emod]
    have hf':0<(f:ℤ):=by omega
    generalize hm:i % (f:ℤ)=m
    have hlo:0 ≤ m:=hm ▸ Int.emod_nonneg _ hf'.ne'
    have hhi:m<f:=hm ▸ Int.emod_lt_of_pos _ hf'
    by_cases he:m+1=f
    · simp [he,show m.toNat+1=f by omega,h]
    rw [Int.emod_eq_of_lt (by omega) (by omega),show (m+1).toNat=m.toNat+1 by omega]
  obtain ⟨c,-,hc⟩:=W.Teich_exists_of_seq a hd (h0 ▸ hz)
  refine ⟨c,W.ext fun i => ?_,by rwa [W.ghost_eq,hc]⟩
  rw [W.ghost_phi];simp [W.ghost_eq,hc,a]
variable [IsGalois ℚ K]
open Filter Topology
lemma primitive_approx (a:𝓞 K) (p:Nat.Primes) (ε:ℝ) (hε:0<ε) :
    ∃ t:𝓞 K,ℚ⟮(t:K)⟯ = ⊤ ∧ ∀ v:FinEmb K p,dist (v t) (v a)<ε:=by
  obtain ⟨b,-,hb⟩:=exists_integral_primitive K
  have crit:=Field.primitive_element_iff_algHom_eq_of_eval ℚ K
    (E:=K) (Normal.splits inferInstance)
  have hd:∀ᶠ n:ℕ in cofinite,ℚ⟮(a:K)+n*(b:K)⟯ = ⊤ := by
    simp only [fun x:K=>crit x 1,eventually_all]
    intro ψ
    by_cases h:(b:K)=ψ b
    · exact .of_forall fun _ _=>(crit _ 1).mp hb ψ h
    filter_upwards [Nat.cast_injective (R:=K) |>.tendsto_cofinite.eventually
      (eventually_cofinite_ne ((ψ a - a)/(b - ψ b)))] with n hn e
    exfalso
    apply hn
    rw [eq_div_iff (sub_ne_zero.mpr h),mul_sub,sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using e
  rw [Nat.cofinite_eq_atTop] at hd
  obtain ⟨n,hn,he⟩:=(((tendsto_pow_atTop_atTop_of_one_lt p.prop.one_lt).eventually hd).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (cp_p_lt p)).eventually (gt_mem_nhds hε))).exists
  refine ⟨a+(p.val:𝓞 K)^n*b,by simpa using hn,fun v => ?_⟩
  simp [dist_eq_norm]
  exact (mul_le_of_le_one_right (by positivity) (finEmb_norm_le_one v b)).trans_lt he
omit [IsGalois ℚ K] in
private lemma separator (v:FinEmb K p) :
    ∃ a:𝓞 K, ∀ σ:(Gal(K/ℚ)),
      dist (v (σ a)) (v a)<1↔σ∈padInertia v:=by
  let k:=𝓞 K ⧸ padCenter v
  let:Field k:=Ideal.Quotient.field _
  let π:𝓞 K →+* k:=Ideal.Quotient.mk _
  obtain ⟨g,hg⟩:=IsCyclic.exists_monoid_generator (α:=kˣ)
  obtain ⟨a₀,he⟩:=Ideal.Quotient.mk_surjective (g:k)
  obtain ⟨a,ha,hb⟩:=weak_single v a₀ (finEmb_norm_le_one v a₀) (fun _=>1) fun _=>one_pos
  have hqa:π a=g:=by
    rw [← he,Ideal.Quotient.eq,mem_padCenter]
    simpa using ha v rfl
  refine ⟨a,fun σ=>⟨fun d => ?_,fun h => ?_⟩⟩
  · have eq:π (σ•a)=π a:=Ideal.Quotient.eq.mpr ((mem_padCenter ..).mpr (by
      rw [dist_eq_norm] at d;change ‖v (σ a - a)‖ < 1;rwa [map_sub]))
    have hw:padAV (padTwist v σ)=padAV v:=by
      by_contra h
      apply g.ne_zero
      rw [← hqa, ← eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_padCenter ..).mpr (hb _ h))
    have key {x} (hx:π x=0):π (σ•x)=0:=by
      rw [Ideal.Quotient.eq_zero_iff_mem,mem_padCenter] at *
      change (padAV (padTwist v σ)) x<1
      rwa [hw]
    intro x
    apply Ideal.Quotient.eq.mp
    change π _=π _
    by_cases hz:π x=0
    · rw [key hz,hz]
    obtain ⟨n,hn⟩:=hg (Units.mk0 (π x) hz)
    have h:π x=π (a^n):=by
      beta_reduce at hn;rw [map_pow,hqa,← Units.val_pow_eq_pow_val,hn];rfl
    have e:=key (x:=x-a^n) (by rw [map_sub,h,sub_self])
    rwa [smul_sub,map_sub,sub_eq_zero,smul_pow',map_pow,eq,← map_pow,← h] at e
  · rw [dist_eq_norm]
    exact (mem_padInertia ..).mp h _ (finEmb_norm_le_one _ _)
private lemma dist_pow (v:FinEmb K p) (a:𝓞 K):dist (v a^p.val^(padF K p)) (v a)≤(padRadius K p):=by
  let k:=𝓞 K ⧸ padCenter v
  let:Field k:=Ideal.Quotient.field _
  let:Fintype k:=Fintype.ofFinite _
  rw [dist_eq_norm,← map_pow,← map_sub]
  apply le_padRadius_int v (a^p.val^(padF K p) - a)
  rw [← Ideal.Quotient.eq,map_pow,← padCenter_card v]
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.pow_card (K:=k) _
private lemma snap {x y z:Cp p} {δ:ℝ} (h:dist x y<δ) (e:dist y z=δ):dist x z=δ:=by
  subst δ;rw [dist_eq_norm,dist_eq_norm] at *; exact cp_norm_eq_of_sub_lt (by simpa)
lemma marker_exists (v:FinEmb K p):Nonempty (Marker v):=by
  classical
  have h0:0<(padRadius K p):=padRadius_pos
  have hr:(padRadius K p)<1:=padRadius_lt
  have hp : ‖(p.val:Cp p)‖ ≤ (padRadius K p) :=
    padRadius_pow (K:=K) (p:=p) ▸ pow_le_of_le_one h0.le hr.le padE_pos.ne'
  obtain ⟨a,ha⟩:=separator v
  obtain ⟨z,hz,hf⟩:=fixed (padF K p) padF_pos _ (finEmb_norm_le_one _ _) (padRadius K p) hp hr (dist_pow v a)
  have hz1 : ‖z‖ ≤ 1:=by
    rw [← dist_zero_right]
    exact (dist_triangle_max z (v a) _).trans (max_le (hz.trans hr.le)
      (by rw [dist_zero_right];exact finEmb_norm_le_one _ _))
  obtain ⟨c,hc,hcz⟩:=periodic_lift (padF K p) padF_pos z hz1 hf
  obtain ⟨ϖ,hϖ⟩:=exists_uniform_all K p
  obtain ⟨t,ht,hb⟩:=primitive_approx (a^p.val^(padF K p)+ϖ) p (padRadius K p) h0
  have ht' (w:FinEmb K p):dist (w t) (w a^p.val^(padF K p))=(padRadius K p):=by
    apply snap (hb w)
    simpa [dist_eq_norm] using hϖ w
  have fact (σ:(Gal(K/ℚ))) :
      dist z (v (σ t))=if σ∈padInertia v then (padRadius K p) else 1:=by
    let w:=padTwist v σ
    change dist z (w t)=_
    split
    next h =>
      have d:dist (w a) (v a)≤(padRadius K p):=by
        have d:=(ha σ).mpr h
        unfold w padTwist
        simp only [RingHom.comp_apply,dist_eq_norm, ← map_sub] at *
        exact le_padRadius v d
      have d':=(dist_triangle_max (w a) (v a) z).trans (max_le d (dist_comm z _ ▸ hz))
      have e:=contract z hz1 (padRadius K p) hp hr.le _ d' (padF K p) padF_pos
      rw [hf,dist_comm] at e
      apply snap (e.trans_lt ?_) (dist_comm (w t) _ ▸ ht' w)
      exact mul_lt_of_lt_one_right h0 (d'.trans_lt hr)
    next h =>
      apply snap (hz.trans_lt hr)
      rw [dist_comm]
      have d:=(dist_triangle_max _ _ _).trans (max_le (ht' w).le (dist_pow w a))
      apply snap (d.trans_lt hr)
      refine le_antisymm ((dist_triangle_max _ 0 _).trans ?_) (not_lt.mp (mt (ha σ).mp h))
      simp only [dist_zero_left,dist_zero_right]
      exact max_le (finEmb_norm_le_one _ _) (finEmb_norm_le_one _ _)
  refine ⟨t,c,ht,hc,?_,?_⟩
  · rw [hcz,← dist_eq_norm]
    simpa using fact 1
  · rw [hcz,norm_prod]
    simp only [← dist_eq_norm,fact]
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,card_padInertia]
    exact padRadius_pow
end OAI.NumberTheory.RankCircuits.Spindle
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems OAI.NumberTheory.RankCircuits Flow NSA
namespace Gems.Qualified
variable {P:Ports} {Ω Ω':Type} {q:P.Label→Prop} {t u:Test P Ω}
@[simp] theorem zero:Qualified q (0:Test P Ω):=by simp [Qualified]
@[simp] theorem exact {d} {f:Ω→Ω'} :
    Qualified q (Test.exact d f):=by
  intro r hr
  cases Test.mem_exact.mp hr
  trivial
@[simp] theorem add_iff :
    Qualified q (t+u)↔Qualified q t∧Qualified q u:=by
  simp [Qualified,or_imp,forall_and]
lemma add (h:Qualified q t) (k:Qualified q u):Qualified q (t+u):=add_iff.mpr ⟨h,k⟩
lemma pull (h:Qualified q t) {f:Ω'→Ω}:Qualified q (t.pull f):=by
  intro r hr
  obtain ⟨s,hs,rfl⟩:=Test.mem_pull.mp hr
  exact h s hs
lemma retime (h:Qualified q t) {f}:Qualified q (t.retime f):=by
  intro r hr
  obtain ⟨s,hs,rfl⟩:=Test.mem_retime.mp hr
  exact h s hs
lemma shift (h:Qualified q t) {d}:Qualified q (t.shift d):=h.retime
lemma sum {ι:Type*} {s:Finset ι} {t:ι→Test P Ω}
    (h:∀ i∈s,Qualified q (t i)) :
    Qualified q (∑ i∈s,t i) :=
  Finset.sum_induction _ _ (fun _ _=>add) zero h
end Gems.Qualified
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits Flow
structure Spine {P:Ports} (book:P.Label→Prop) where
  Key:Type
  lab:Key→P.Label
  covers (x):book x→x∈Set.range lab
  space:Space 6 Key
  val (i):Space 6 (P.Val (lab i))
variable {P:Ports} {book:P.Label→Prop}
namespace Spine
variable (s:Spine book)
def dry (b:Clock.dry.Label→Prop):Spine b where
  Key:=Empty
  lab:=Empty.elim
  covers x:=x.elim
  space:=Space.countable
  val i:=i.elim
abbrev Line (Ω:Type):Type :=
  ℝ×((Ω→Set Ω) ⊕ Σ i,Ω→P.Val (s.lab i))
variable {Ω:Type}
lemma space_line [Finite Ω]:Space 7 (s.Line Ω) :=
  .prod .real (.sum .countable (.sigma (s.space.mono (by decide))
    (fun i => .arrow .countable (s.val i))))
def test:s.Line Ω→Test P Ω
  | ⟨d,.inl f⟩ => .exact d f
  | ⟨d,.inr ⟨i,f⟩⟩ => .probe d (s.lab i) f
def render (l:List (s.Line Ω)):Test P Ω :=
  (l.map s.test).sum
lemma covers_read (r:Read P Ω) (q:Admits book r.band) :
    ∃ a,s.test a ≤ {r} ∧ {r} ≤ s.test a:=by
  rcases r with ⟨d,A|p,f⟩
  · let g (x):={ y | f x=f y }
    change Ω→A at f
    refine ⟨⟨d,.inl g⟩, ?_, ?_⟩
    · change Test.exact d g≤(Test.exact d f:Test P _)
      refine Test.exact_le.mpr fun x y h => ?_
      unfold g
      rw [h.eq le_rfl]
    · change Test.exact d f≤(Test.exact d g:Test P _)
      refine Test.exact_le.mpr fun x y h => ?_
      exact show y∈g x from h.eq le_rfl ▸ (show y∈g y from rfl)
  · obtain ⟨i,rfl⟩:=s.covers p q
    exact ⟨⟨d,.inr ⟨i,f⟩⟩,le_rfl,le_rfl⟩
lemma covers_test (t:Test P Ω) (q:Qualified book t) :
    ∃ l,s.render l≤t∧t ≤ s.render l:=by
  induction t using Test.induction with
  | zero=>exact ⟨[],le_rfl,le_rfl⟩
  | step r t ih =>
    obtain ⟨qr,qt⟩:=Qualified.add_iff.mp q
    obtain ⟨a,L,M⟩:=s.covers_read r (qr r (by simp))
    obtain ⟨l,h,k⟩:=ih qt
    refine ⟨a::l, ?_⟩
    simpa [render] using And.intro (add_le_add L h) (add_le_add M k)
end Spine
variable {W:Type} {K:Clock} {b:Book K}
abbrev Spines (b:Book K):=(v:K.V)→Spine (b v)
namespace Spines
variable (α:W→Type) (s:Spines b)
def spine:(v:Option K.V)→Spine (admits b v)
  | none=>Spine.dry _
  | some v=>s v
abbrev Code:Type :=
  Σ (n:ℕ) (f:Fin n→W) (v:Option K.V),
    (Fin n→ℝ)×List ((s.spine v).Line (Ctx.ofFamily α f).Ω)
lemma space [∀ w,Finite (α w)] (hw:Space 6 W):Space 7 (s.Code α) :=
  .sigma .countable fun _ =>
  .sigma (.arrow .countable hw) fun _ =>
  .sigma .countable fun v =>
  .prod (.arrow .countable .real) (s.spine v).space_line.list
def render:s.Code α→Query α K
  | ⟨_,f,v,d,l⟩=>⟨.ofFamily α f,v,d,(s.spine v).render l⟩
variable {α}
section
variable (c:Ctx α) {n:ℕ} (a:Fin n ≃ c.I)
def index:Ctx.Reindex (.ofFamily α (c.slot ∘ a)) c :=
  let e:=c.symbols.trans (Equiv.piCongrLeft' _ a.symm)
  ⟨a,e.symm,fun _=>rfl,fun i x=>congrFun (e.apply_symm_apply x).symm i⟩
end
lemma covers (q:Query α K) (h:Qualified (admits b q.v) q.t) :
    ∃ c, ∀ (p:Db α K),p.Invariant→p q=p (s.render α c):=by
  let a:=(Fintype.equivFin q.c.I).symm
  let r:=index q.c a
  obtain ⟨l,x,y⟩:=(s.spine q.v).covers_test (q.t.pull r.b) h.pull
  refine ⟨⟨_,q.c.slot ∘ a,q.v,q.s ∘ a,l⟩,fun p i=>(i.reindex r q.v q.s q.t).symm.trans ?_⟩
  exact le_antisymm (i.mono _ _ (add_le_add le_rfl y)) (i.mono _ _ (add_le_add le_rfl x))
end Spines
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Filter Set DirSeries Real
open scoped Topology
variable (K:Type*) [Field K]
def psi (t:ℝ) := ∑ q∈through t,von K q
def err (t:ℝ):=ramps K (exp (-t)) - t
lemma psi_nonneg (t):0≤psi K t :=
  Finset.sum_nonneg fun _ _↦von_nonneg ..
lemma psi_mono:Monotone (psi K):=by
  intro t u h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _↦von_nonneg ..)
  exact fun _ hq↦mem_through.mpr ((mem_through.mp hq).trans h)
lemma support (t u:ℝ) :
    exp (-t)*psi K t*(1 - exp (-u))≤u+(err K (t+u) - err K t):=by
  let S:=through (max t (t+u))
  have hs:through t ⊆ S:=fun _ hq↦mem_through.mpr ((mem_through.mp hq).trans
    (le_max_left ..))
  have h :
      psi K t*(exp (-t) - exp (-(t+u)))+ramps K (exp (-t)) ≤
        ramps K (exp (-(t+u))):=by
    rw [psi,Finset.sum_mul,ramps_cut K _ t le_rfl,
      ramps_cut K _ (max t (t+u)) (by gcongr;exact le_max_right ..),
      ← Finset.sum_add_distrib]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦
      mul_nonneg (von_nonneg K q) (le_max_right ..)))
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (von_nonneg K q)
    (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> linarith [exp_le_exp.mpr (neg_le_neg (mem_through.mp hq))])
  have he:exp (-(t+u))=exp (-t)*exp (-u):=by rw [neg_add_rev,exp_add,mul_comm]
  (rw [he] at h;unfold err;rw [he];linarith)
lemma quotient {t h δ:ℝ} (hp:0<h) (hs:h≤1/2)
    (hu : |err K (t+h) - err K t| ≤ δ)
    (hl : |err K (t+ -h) - err K t| ≤ δ) :
    |exp (-t)*psi K t - 1| * h≤2*(h^2+δ):=by
  have u:=support K t h
  have l:=support K t (-h)
  rw [neg_neg] at l
  have hu':=Real.norm_exp_sub_one_sub_id_le (by (rw [norm_neg,Real.norm_eq_abs,abs_of_pos hp];linarith) : ‖-h‖ ≤ 1)
  have hl':=Real.norm_exp_sub_one_sub_id_le (by (rw [Real.norm_eq_abs,abs_of_pos hp];linarith) : ‖h‖ ≤ 1)
  simp only [norm_neg,Real.norm_eq_abs,sq_abs] at hu' hl'
  generalize exp (-t)*psi K t=y at *
  rcases le_total 1 y with hy | hy
  · rw [abs_of_nonneg (by positivity)]
    have hx:(y-1)*(1-exp (-h))≤h^2+δ:=by grind
    have he:h≤2*(1-exp (-h)):=by (simp only [abs_le,abs_lt] at *; nlinarith [hu',hp,hs])
    nlinarith
  · rw [abs_of_nonpos (by linarith)]
    have hx:(1-y)*(exp h-1)≤h^2+δ:=by grind
    have he:h≤2*(exp h-1):=by (simp only [abs_le,abs_lt] at *; nlinarith [hl',hp,hs])
    nlinarith
variable [NumberField K] [IsGalois ℚ K]
lemma err_wave :
    ∃ C M:ℝ,0<C ∧ ∀ t:ℝ,0≤t →
    |err K t - ((waves K (exp (-t))).re+M)| ≤ C*exp (-t)*(1+t):=by
  have hd:0<d K/2:=by linarith [d_pos K]
  obtain ⟨A,hA,h⟩:=arch_small (k:=k K) (by (rcases k_cases K with e|e <;> rw [e] <;> norm_num))
  refine ⟨1 + |offsetTerm K| + d K/2*A,
    -(offsetTerm K+d K/2*arch (k K) 0),by positivity,fun t ht ↦ ?_⟩
  have hx:exp (-t)∈Ioc 0 1:=⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  rw [explicit K hx,Complex.ofReal_re,log_exp]
  have he:=h _ (Ioc_subset_Icc_self hx)
  rw [log_exp,abs_neg,abs_of_nonneg ht] at he
  have hm:=(abs_le.mp he)
  rw [abs_le]
  constructor <;> (unfold err;linarith [mul_le_mul_of_nonneg_left hm.1 hd.le,mul_le_mul_of_nonneg_left hm.2 hd.le,mul_le_mul_of_nonneg_right (le_abs_self (offsetTerm K)) hx.1.le,mul_le_mul_of_nonneg_right (neg_le_abs (offsetTerm K)) hx.1.le,mul_nonneg (mul_nonneg (abs_nonneg (offsetTerm K)) hx.1.le) ht,mul_nonneg hx.1.le ht,hx.1])
lemma err_limit:∃ L,Tendsto (err K) atTop (𝓝 L):=by
  obtain ⟨C,M,_,h⟩:=err_wave K
  have hv:=Real.tendsto_exp_neg_atTop_nhds_zero
  have ht:Tendsto (fun t↦exp (-t)) atTop (𝓝[Moments.I] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩⟩
  have hw:=(waves_cont (K:=K) 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp ht
  refine ⟨_,((Complex.continuous_re.tendsto _).comp hw |>.add_const M).congr_dist ?_⟩
  have ha:=(hv.add (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_mul C
  simp only [add_zero,mul_zero,pow_one] at ha
  refine squeeze_zero' (Eventually.of_forall (fun _↦dist_nonneg)) ?_ ha
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [dist_comm,Real.dist_eq]
  exact (h t ht).trans (by linarith)
lemma psi_limit:Tendsto (fun t↦exp (-t)*psi K t) atTop (𝓝 1):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let h:=min (ε/5) (1/2)
  have hp:0<h:=by positivity
  obtain ⟨L,hL⟩:=err_limit K
  have hs (u:ℝ):∀ᶠ t in atTop, |err K (t+u)-err K t| ≤ h^2:=by
    have ht:=(hL.comp (tendsto_atTop_add_const_right _ u tendsto_id)).sub hL
    rw [sub_self] at ht
    filter_upwards [Metric.tendsto_nhds.mp ht (h^2) (by positivity)] with t ht
    exact le_of_lt (by simpa [Real.dist_eq] using ht)
  filter_upwards [hs h,hs (-h)] with t hr hl
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_right _ hp.le
  exact (quotient K hp (min_le_right ..) hr hl).trans_lt (by linarith [mul_le_mul_of_nonneg_right (show h≤ε/5 from min_le_left ..) hp.le,mul_pos hε hp])
lemma err_diff (rh:RH K) :
    ∃ C:ℝ,0<C ∧ ∀ (t u:ℝ),1≤t → |u| ≤ exp (-t/2) →
      |err K (t+u) - err K t| ≤ C*exp (-t)*(1+t)^2:=by
  obtain ⟨A,M,hA,h⟩:=err_wave K
  obtain ⟨B,hB,hw⟩:=waves_sub rh
  refine ⟨4*A+B,by positivity,fun t u ht hu ↦ ?_⟩
  have hu' : |u| ≤ 1:=hu.trans (exp_le_one_iff.mpr (by linarith))
  have he:exp (-(t+u))≤3*exp (-t):=by
    rw [neg_add_rev,exp_add]
    gcongr
    exact (Real.exp_le_exp.mpr (show -u≤1 by linarith [abs_le.mp hu'])).trans Real.exp_one_lt_three.le
  have h₁:=(h t (by positivity)).trans (show _≤A*exp (-t)*(1+t)^2 by
    gcongr;nlinarith)
  have ht0:0≤t+u:=by grind
  have h₂:=(h (t+u) ht0).trans (show _≤A*(3*exp (-t))*(1+t)^2 by
    gcongr;(simp only [abs_le,abs_lt] at *; nlinarith ))
  have h₃:=(Complex.abs_re_le_norm _).trans (hw t (-u) ht (by (simp only [abs_le,abs_lt] at *; constructor <;> linarith )))
  rw [show -t + -u = -(t+u) by ring,Complex.sub_re] at h₃
  (simp only [abs_le,abs_lt] at *; constructor <;> linarith [h₁,h₂,h₃])
lemma psi_effective (rh:RH K) :
    ∃ C:ℝ,0<C ∧ ∀ t:ℝ,0≤t →
      |psi K t - exp t| ≤ C*exp (t/2)*(1+t)^2:=by
  obtain ⟨D,hD,h⟩:=err_diff K rh
  have hp:=psi_nonneg K 1
  let C:=4*(D+1)+psi K 1+exp 1
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,fun t ht ↦ ?_⟩
  rcases le_total t 1 with hl | hl
  · calc
      _≤C:=by (simp only [abs_le,abs_lt] at *; constructor <;> linarith [psi_nonneg K t,psi_mono K hl,exp_pos t,exp_le_exp.mpr hl])
      _≤_ :=
          le_trans (le_mul_of_one_le_right hC.le (one_le_exp_iff.mpr (by positivity)))
            (le_mul_of_one_le_right (by positivity) (by nlinarith))
  let u:=exp (-t/2)/2
  have hx:=exp_pos (-t/2)
  have hy:0<u:=by positivity
  have hu : |u| ≤ exp (-t/2):=by grind
  have hu':u≤1/2:=by (unfold u;linarith [Real.exp_le_one_iff.mpr (show -t/2≤0 by linarith)])
  have hq:=quotient K hy hu' (h t u hl hu) (h t (-u) hl (by rwa [abs_neg]))
  have hu2:u^2=exp (-t)/4:=by
    rw [div_pow,pow_two (exp _), ← exp_add,add_halves]
    norm_num
  have he:exp (-t)*psi K t - 1=exp (-t)*(psi K t - exp t):=by
    rw [mul_sub, ← exp_add];simp
  rw [hu2,he,abs_mul,abs_of_pos (exp_pos _)] at hq
  have hq' : |psi K t - exp t| * u≤2*(1/4+D*(1+t)^2):=by
    apply le_of_mul_le_mul_left _ (exp_pos (-t))
    linarith
  apply le_of_mul_le_mul_right _ hy
  refine hq'.trans ?_
  have hcc:4*(D+1)≤C:=by linarith [exp_pos 1]
  rw [mul_right_comm _ ((1+t)^2),mul_assoc C _ u,
    show exp (t/2)*u=1/2 by unfold u;rw [← mul_div_assoc, ← exp_add,neg_div,add_neg_cancel,
      exp_zero]]
  nlinarith
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open PNT Filter Real DirSeries
open scoped Topology
lemma primes_card (t:ℝ):((primesLE t).card:ℝ)≤exp t:=by
  have h:(primesLE t).card≤(Finset.Ioc 0 ⌊exp t⌋₊).card:=by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro p hp
    apply Finset.mem_Ioc.mpr
    exact ⟨p.property.pos,Nat.le_floor ((log_le_iff_le_exp
      (by exact_mod_cast p.property.pos)).mp (mem_primesLE.mp hp))⟩
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos t).le)
variable (K:Type*) [Field K]
def single (t:ℝ) := ∑ p∈primesLE t,von K (p,1)
lemma single_rat (t:ℝ):single ℚ t=PNT.W t:=by
  simp [single,von,coeff_rat,PP.p,W_eq_sum]
lemma single_sum (t:ℝ) :
    single K t = ∑ q∈through t with q.k=1,von K q:=by
  refine Finset.sum_bij (fun p _↦(p,1)) ?_ ?_ ?_ (fun _ _↦rfl)
  · simp [PP.y,PP.k,PP.p]
  · simp
  · rintro ⟨p,n⟩ h
    simp [PP.y,PP.k,PP.p] at h
    obtain rfl:n=1:=h.2
    exact ⟨p,by simpa using h.1,rfl⟩
variable [NumberField K] [IsGalois ℚ K]
lemma von_sum_one {t:ℝ} (ht:0≤t) (p:Nat.Primes) (S:Finset PP)
    (h:∀ q∈S,q.p=p∧q.y≤t) :
    ∑ q∈S,von K q≤d K*t:=by
  have hp:=logp_pos p
  have hc:S.card≤(Finset.Ioc 0 ⌊t/logp p⌋₊).card:=by
    refine Finset.card_le_card_of_injOn PP.k ?_ ?_
    · intro q hq
      obtain ⟨rfl,hq'⟩:=h q hq
      exact Finset.mem_Ioc.mpr ⟨q.k_pos,Nat.le_floor ((le_div_iff₀ hp).mpr hq')⟩
    · exact fun q hq r hr e↦Prod.ext ((h q hq).1.trans (h r hr).1.symm) (Subtype.ext e)
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  have hn:=(le_div_iff₀ hp).mp ((Nat.cast_le.mpr hc).trans
    (Nat.floor_le (div_nonneg ht hp.le)))
  refine (Finset.sum_le_card_nsmul _ _ (d K*logp p) (fun q hq ↦ ?_)).trans ?_
  · rw [von,(h q hq).1]
    exact mul_le_mul_of_nonneg_right (coeff_le K q) hp.le
  · rw [nsmul_eq_mul]
    (rify at *; nlinarith [d_pos K])
lemma higher {t:ℝ} (ht:0≤t) : |psi K t - single K t| ≤ exp (t/2)*(d K*t):=by
  rw [psi,single_sum, ← Finset.sum_filter_add_sum_filter_not (through t) (fun q↦q.k=1),add_sub_cancel_left,abs_of_nonneg (Finset.sum_nonneg (fun _ _↦von_nonneg ..))]
  have hp:∀ q∈(through t).filter (fun q↦¬q.k=1),q.p∈primesLE (t/2):=by
    simp only [Finset.mem_filter,mem_through,mem_primesLE]
    rintro q ⟨hq,hk⟩
    (unfold PP.y at hq;have u:(2:ℝ)≤q.k:=(by exact_mod_cast show 2≤q.k by have v:=q.k_pos;omega);linarith [mul_le_mul_of_nonneg_right u (logp_pos q.p).le])
  rw [← Finset.sum_fiberwise_of_maps_to hp]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun p _↦von_sum_one K ht p _ ?_)).trans ?_
  · simp;aesop
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (primes_card _) (mul_nonneg (d_pos K).le ht)
lemma prime_limit:Tendsto (fun t↦exp (-t)*single K t) atTop (𝓝 1):=by
  refine (psi_limit K).congr_dist ?_
  have ht:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_div_const (show (0:ℝ)<2 by norm_num))).const_mul (2*d K)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _↦dist_nonneg)) ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.dist_eq, ← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (higher K ht) (exp_pos _).le).trans ?_
  simp only [Function.comp_apply,id_eq,pow_one]
  rw [← mul_assoc, ← exp_add,show -t+t/2 = -(t/2) by ring]
  linarith
local instance rinst91205273:rankInstanceType (@ratGal) := @ratGal
lemma basic:PNT.Basic:=by
  rw [PNT.Basic,Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards with t ht
    exact (exp_pos _).ne' ht |>.elim)]
  have h:=(prime_limit ℚ).sub_const 1
  rw [sub_self] at h
  refine h.congr (fun t ↦ ?_)
  rw [single_rat,exp_neg]
  (have u:=Real.exp_pos t;field_simp)
lemma effective (rh:RH ℚ):PNT.Effective:=by
  obtain ⟨C,hC,h⟩:=psi_effective ℚ rh
  refine ⟨C+1,by positivity,fun t ht ↦ ?_⟩
  have he:=higher ℚ ht
  rw [d_rat,single_rat] at he
  (rw [abs_le];have v:=mul_le_mul_of_nonneg_left (show t≤(1+t)^2 by nlinarith [sq_nonneg t]) (Real.exp_pos (t/2)).le;constructor <;> linarith [abs_le.mp he,abs_le.mp (h t ht)])
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Resolution Encoder Stage Real Filter
variable {K:Type} [Field K]
namespace Game
variable (G:Game K) [G.Live] {z:Zoom K} {C g:ℝ}
lemma triform (hf:Fuel z C) (hg:32≤g)
    {x y t:G.Signal} {a b c:ℝ}
    (hx:Width z a x) (hy:Width z b y) (ht:Width z c t) :
    G.Get g (fun U=>∃ d:G.Signal,Width z (a+b+c+2*C*g) d ∧
      ∀ w∈U, ∀ᶠ n in atTop, ∀ p:w.R.Point,
        p.e (w.e d)=w.tri n p (tray x y t)):=by
  have hc:=hf.big
  have h {x y a b}:=G.selector (x:=x) (y:=y) (a:=a) (b:=b) hf (show 32≤g+2 by linarith)
    (d:=corner) (by simp only [corner];(have t:(100:ℝ)≤exp (g+2):=(by have f:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10) (show 10≤exp ((g+2)/2) by linarith [Real.add_one_le_exp ((g+2)/2)]) 2;rw [sq,sq,← Real.exp_add,show (g+2)/2+(g+2)/2=g+2 by ring] at f;exact (by norm_num:(100:ℝ)≤10*10).trans f);rw [Real.exp_neg];exact (inv_anti₀ (by norm_num) t).trans (by norm_num)))
  refine ((h hx (hy.mul ht)).both
    ((h hy (ht.mul hx)).both (h ht (hx.mul hy)) (c:=g+1) (by linarith) (by linarith))
    (by norm_num) le_rfl).map ?_
  rintro U ⟨⟨s,hs,cs⟩,⟨u,hu,cu⟩,v,hv,cv⟩
  refine ⟨x*(y*t) - (s+(u+v)), ?_, ?_⟩
  · have w:=hu.add (hv.mono (by linarith))
    have w':=(hs.mono (by linarith)).add w
    exact (((hx.mul (hy.mul ht)).mono (by nlinarith)).sub w').mono (by nlinarith)
  intro w hw
  filter_upwards [cs w hw,cu w hw,cv w hw] with n e f k
  intro p
  simp only [map_sub,map_add,map_mul,e p,f p,k p,Watch.tri_tray,
    tri,tray0,tray1,tray2]
lemma triform_diff (hf:Fuel z C) (hg:32≤g)
    {X Y:Trio G.Signal} {a:Trio ℝ} {s:ℝ}
    (hx:∀ j,Width z (a j) (X j)) (hy:∀ j,Width z (a j) (Y j))
    (hs:∀ j,Width z (a j - s) (X j - Y j)) :
    G.Get g (fun U=>∃ d:G.Signal,Width z (a.total - s+4*C*g) d ∧
      ∀ w∈U, ∀ᶠ n in atTop, ∀ p:w.R.Point,
        p.e (w.e d)=w.tri n p X - w.tri n p Y):=by
  have hc:=hf.big
  have h:32≤g+2:=by linarith
  refine (((G.triform hf h (hs 0) (hx 1) (hx 2)).both
    (G.triform hf h (hy 0) (hs 1) (hx 2)) (c:=g+1) (by linarith) (by linarith)).both
    (G.triform hf h (hy 0) (hy 1) (hs 2)) le_rfl (by norm_num)).map ?_
  rintro U ⟨⟨⟨x,hx',f⟩,y,hy',k⟩,t,ht,c⟩
  refine ⟨x+y+t,
    ((hx'.add (hy'.mono (by linarith))).add (ht.mono (by linarith))).mono (by (simp only [Trio.total] at *; nlinarith )),
    ?_⟩
  intro w hw
  filter_upwards [f w hw,k w hw,c w hw] with n e d l
  intro p
  simp only [map_add,e p,d p,l p,Watch.tri_tray,map_sub]
  exact (tri.diff n p (w.triple X) (w.triple Y)).symm
lemma read6 (hf:Fuel z C) (hg:32≤g)
    {x:G.Signal} {a:ℝ}
    (hx:Width z a x) {u:Cuts} (hu:u.length=6) :
    G.Get g (fun U =>
      ∃ y:G.Signal,Width z (a+10*C*g) y∧(x=0→y=0) ∧
        ∀ w∈U,w.Reads u x y):=by
  by_cases e:x=0
  · rw [e]
    refine Get.pure (fun _=>⟨0,.zero,id,?_⟩)
    intro w _ p;rw [map_zero,map_zero,map_zero]
  refine (G.read hf hg hx u).map ?_
  rintro _ ⟨y,hy,h⟩
  exact ⟨y,hy.mono (by (rw [hu];push_cast;linarith [mul_le_mul_of_nonneg_left hg (show 0≤C by linarith [hf.big]),hf.big])),fun z=>(e z).elim,h⟩
end Game
variable {Ω:Type}
lemma Width.half {σ:Arch K} {a:ℝ} {d:Ω→K}
    (hd:Width (.focus σ) a d) :
    Width (.focus σ) a ((-2:K)⁻¹•d):=by
  have b:(Zoom.focus σ).Bound 0 (-2:K)⁻¹ :=
    ⟨by rw [inv_neg];exact Half.inv_two.neg,fun _ _=>by norm_num [map_ofNat]⟩
  simpa only [zero_add] using hd.smul b
structure Allows (z:Zoom K) (C p cost:ℝ) (v:Ω→K)
    (x:Children (Ω→K)):Prop where
  spare:Spare p v x
  paid s:∃ a:Trio ℝ, ∃ b:ℝ,
    (∀ j,0≤a j)∧0≤b ∧
    (∀ j,Width z (a j - b) (x s j - v)) ∧
    a.total - b+10^29*C*p≤cost
lemma Watch.Reads.fix {w:Watch K Ω} {u} {v y x d}
    (h:w.Reads u v y) (k:w.Reads u (x-v) d) :
    w.Reads u x (y+d):=by
  intro p
  rw [map_add,map_add,h p,k p, ← map_add, ← map_add, ← map_add,add_sub_cancel]
namespace Game
variable (G:Game K) [G.Live] {z:Zoom K} {r:Resolution} {C cost:ℝ}
    {v:G.Signal} {x:Children G.Signal}
lemma correct_one (hf:Fuel z C) (hx:Allows z C r.p cost v x)
    (a:Patch K G.Ω r) :
    G.Get (10^13*r.p) (fun U =>
      ∃ d:G.Signal,Width z (cost - 10^12*r.p) d ∧
        ∀ w∈U,a.tile.Sound w v →
          ∃ Z,a.Replaces w x Z ∧
            ∀ᶠ n in atTop, ∀ p:w.R.Point,p.e (w.e d) =
              a.value w n p Z - a.value w n p a.tile.x):=by
  obtain ⟨b,s,b0,s0,sm,le⟩:=hx.paid a.share
  have hr:=r.big
  have hc:=hf.big
  have hg:32≤10^14*r.p:=by linarith
  refine (Get.batch (fun j=>G.read6 hf hg (sm j) (a.tile.length j)) _
    (by rw [Fintype.card_fin];(push_cast;linarith [Real.add_one_le_exp (10^14*r.p-(10^13*r.p+1))]))).bind le_rfl ?_
  intro U h
  choose f fw f0 read using h
  let Z:=a.tile.x+f
  let B j:=b j+10^26*C*r.p
  have wy j:Width z (B j - 1) (a.tile.x j) :=
    ((a.tile.int j).width z).mono (by nlinarith [b0 j])
  have wz j:Width z (B j) (Z j) :=
    ((wy j).add ((fw j).mono (by nlinarith))).mono (by norm_num)
  have ws j:Width z (B j - s) (Z j - a.tile.x j):=by
    rw [show Z j=_+f j from rfl,add_sub_cancel_left]
    exact (fw j).mono (by nlinarith)
  refine (G.triform_diff hf hg wz
    (fun j=>(wy j).mono (by norm_num)) ws).bind (by linarith) ?_
  rintro V ⟨d,wd,h⟩
  refine (G.read hf hg wd a.post).use (by linarith) ?_
  rintro W ⟨d',wd',read'⟩ sv su
  refine ⟨d',wd'.mono ?_, ?_⟩
  · have l:a.post.length=2:=rfl
    rw [l]
    (unfold Trio.total B;unfold Trio.total at le;push_cast;have x:=mul_nonneg (sub_nonneg.mpr hc) (show 0≤r.p by linarith);have y:=mul_nonneg (show 0≤C by linarith) (sub_nonneg.mpr hr);linarith)
  intro w hw sound
  refine ⟨Z,⟨fun j=>(sound.read j).fix (read j w (su hw)),?_⟩,?_⟩
  · intro j e
    simp [Z,f0 j (sub_eq_zero.mpr (hx.spare _ j e))]
  · filter_upwards [h w (sv hw)] with n k
    intro p
    rw [read' w hw p,k p,map_sub]
    rfl
variable {σ:Arch K}
lemma correct_folio (hf:Fuel (.focus σ) C) (hx:Allows (.focus σ) C r.p cost v x)
    (f:r.Folio K G.Ω) :
    G.Get (2*r.p) (fun U =>
      ∃ y:G.Signal,Width (.focus σ) cost (y - v) ∧
        ∀ w∈U,f.Sound w v→f.Eval w x y):=by
  refine (Get.batch (fun i=>G.correct_one hf hx (f i)) _
    (by exact r.pages_size.trans (Real.exp_le_exp.mpr (by linarith [r.big])))).map ?_
  intro U h
  choose d wd hd using h
  refine ⟨v+(-2:K)⁻¹ • ∑ i,d i, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (Width.sum (fun i _=>wd i) (by rw [Finset.card_univ];exact r.pages_size.trans (Real.exp_le_exp.mpr (by linarith [r.big])))).half
  intro w hw sound
  choose Z g k using fun i=>hd i w hw (sound.sound i)
  refine ⟨Z,g,?_⟩
  filter_upwards [eventually_all.mpr k] with n hn
  intro p
  simp only [map_add,map_smul,map_sum,fun i=>hn i p]
  rw [sound.decomp n p,Finset.sum_sub_distrib,smul_sub,add_sub_cancel]
end Game
structure Correct (prec:ℝ) (w:Watch K Ω) (v:Ω→K)
    (x:Bool→Children (Ω→K)) (y:Bool→Ω→K):Prop where
  cross {c:w.R.Hue} {a b}:(∀ s j,c.Like (w.e (x a s j)) (w.e (x b s j))) →
    c.Like (w.e (y a)) (w.e (y b))
  base {c:w.R.Hue} {a}:(∀ s j,c.Like (w.e (x a s j)) (w.e v)) →
    c.Like (w.e (y a)) (w.e v)
  track {T:w.R.Track} {a} {p:w.R.Point} {k}:Funded prec w T (x a) p k →
    T.port k p.r (p.e (w.e (y a)))
namespace Game
lemma correct [CharZero K] (G:Game K) [G.Live] {σ:Arch K} {C p:ℝ}
    (hf:Fuel (.focus σ) C) (hp:32≤p) {v:G.Signal} (hv:Sign v)
    {x:Bool→Children G.Signal} {cost:Bool→ℝ}
    (hx:∀ a,Allows (.focus σ) C p (cost a) v (x a)) :
    G.Get p (fun U =>
      ∃ y:Bool→G.Signal,(∀ a,Width (.focus σ) (cost a) (y a - v)) ∧
        ∀ w∈U,Correct p w v x y):=by
  refine (G.folio ⟨p,hp⟩ hv).bind le_rfl ?_
  rintro U ⟨f,sound⟩
  refine (Get.pair (fun a=>G.correct_folio (r:=⟨p,hp⟩) hf (hx a) f)).use
    (by change _≤2*p-1;linarith) ?_
  intro V h sub
  choose y wy hy using h
  refine ⟨y,wy,?_⟩
  intro w hw
  have e:=sound w (sub hw)
  have g a:=hy a w hw e
  exact ⟨fun h=>(g _).like (g _) h,
    fun h=>(g _).like e.eval h,
    fun h=>(g _).track h⟩
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Encoder Stage Real
variable {K:Type} [Field K] {Ω:Type}
namespace Token
abbrev Slot (A:ℝ):Type:=Set.Icc (1/A) A
structure Sound {A:ℝ} (t:ℝ) (w:Watch K Ω)
    (v:Ω→K) (x:Bool→Slot A→Ω→K)
    (k:ℕ) (a:ℝ) (y:Bool→Ω→K):Prop where
  cross {c:w.R.Hue} {i j}:(∀ u,c.Like (w.e (x i u)) (w.e (x j u))) →
    c.Like (w.e (y i)) (w.e (y j))
  base {c:w.R.Hue} {i}:(∀ u,c.Like (w.e (x i u)) (w.e v)) →
    c.Like (w.e (y i)) (w.e v)
  track {T:w.R.Track} {i} (z:ℝ):T.On 0 (w.e v) →
    (∀ u:Slot A,T.Window 1 (z+log u.val) (exp (-4*t)) (w.e (x i u))) →
    T.Window k (z+a) (radius t k) (w.e (y i))
variable {A t:ℝ} {w:Watch K Ω} {v:Ω→K} {x:Bool→Slot A→Ω→K}
lemma Sound.leaf (ht:32≤t) (u:Slot A) {b}
    (e : |log u.val - b| ≤ 0.001*radius t 1) :
    Sound t w v x 1 b (fun i=>x i u):=by
  refine ⟨fun h=>h u,fun h=>h u,?_⟩
  intro T i z _ g p hp
  have:2*radius t 1≤exp (-4*t):=by (simp only [radius,Nat.cast_one,div_one];have u:=mul_le_mul_of_nonneg_right (show 2≤exp t by linarith [Real.add_one_le_exp t]) (Real.exp_pos (-5*t)).le;rw [← Real.exp_add,show t+ -5*t= -4*t by ring] at u;exact u)
  exact g u p (by (simp only [abs_le,abs_lt] at *; constructor <;> linarith ))
lemma Sound.zero (a):Sound t w v x 0 a (fun _=>v) :=
  ⟨fun _ => .refl _,fun _ => .refl _,fun _ h _=>h.window⟩
lemma Sound.join (ht:32≤t) {k a b}
    (m:∀ s,Allocation k s) {d:Bool→Children (Ω→K)} {y}
    (zero:∀ s j,(m s).n j=0 → ∀ i,d i s j=v)
    (good:∀ (s:Share) (j),
      Sound t w v x ((m s).n j) (a+log (s.val j)) (fun i=>d i s j))
    (h:Correct (precision t k) w v d y)
    (e : |a-b| ≤ 0.001*radius t k) :
    Sound t w v x k b y:=by
  refine ⟨fun g=>h.cross fun s j=>(good s j).cross g,
    fun g=>h.base fun s j=>(good s j).base g,?_⟩
  intro T i z hv g p hp
  apply h.track
  intro s
  refine ⟨(m s).n,(m s).total,fun _=>(m s).zero ht,?_⟩
  intro j q hq
  rcases Nat.eq_zero_or_pos ((m s).n j) with e0|pos
  · rw [e0,zero s j e0]
    exact hv q
  · exact (good s j).track (i:=i) z hv g q
      ((m s).window ht pos p.pos (by (simp only [abs_le,abs_lt] at *; constructor <;> linarith )) q.pos hq)
lemma allow {C:ℝ} (hC:1≤C) (hA:reserve C≤A) (ht:A≤t)
    {k} (hk:1≤k) (m:∀ s,Allocation k s)
    {d:Children (Ω→K)} {thin} {z:Zoom K}
    (zero:∀ s j,(m s).n j=0→d s j=v)
    (width:∀ s j,Width z (cost A t thin ((m s).n j)) (d s j - v)) :
    Allows z C (precision t k) (cost A t thin k) v d:=by
  have ht':=((reserve_big C).trans hA).trans ht
  refine ⟨fun s j h=>zero s j ((m s).zero ht' h), ?_⟩
  intro s
  obtain ⟨a,b,ha,hb,g,p⟩:=pay hC hA ht hk (m s) thin
  refine ⟨a,b,ha,hb,?_,p⟩
  intro j
  rcases Nat.eq_zero_or_pos ((m s).n j) with e|pos
  · rw [zero s j e,sub_self]
    exact .zero
  · exact (width s j).mono (g _ pos)
end Token
namespace Game
variable [CharZero K] (G:Game K) [G.Live] {σ:Arch K} {C A t:ℝ}
open Token
lemma grow_sign (hf:Fuel (.focus σ) C)
    (hA:reserve C≤A) (ht:A≤t)
    (thin:Bool→Bool)
    {v:G.Signal} (hv:Sign v)
    {x:Bool→Slot A→G.Signal}
    (hx:∀ i u,Width (.focus σ) (cost A t (thin i) 1) (x i u - v))
    {n:ℕ} (hn:1≤n) {b} (hb:Center n b) :
    G.Get t (fun U =>
      ∃ y:Bool→G.Signal,
        (∀ i,Width (.focus σ) (cost A t (thin i) n) (y i - v)) ∧
        ∀ w∈U,Sound t w v x n b y):=by
  have ht':=((reserve_big C).trans hA).trans ht
  let P (U:G.Scope) (k:ℕ) (a:ℝ) :=
    ∃ y:Bool→G.Signal,
      (∀ i,Width (.focus σ) (cost A t (thin i) k) (y i - v)) ∧
      ∀ w∈U,Sound t w v x k a y
  refine (share ht' P ?_ ?_ (n+1) (by omega)).map
    (fun _ h=>h n (by omega) hn b hb)
  · rintro _ _ sub _ _ ⟨y,g,s⟩
    exact ⟨y,g,fun w hw=>s w (sub hw)⟩
  intro k hk a ha U ih
  by_cases leaf:k=1
  · subst k
    let u:Slot A:=⟨exp a,ha.leaf hA⟩
    exact Get.pure fun _ _ _ e =>
      ⟨fun i=>x i u,fun i=>hx i u,
        fun _ _ => .leaf ht' u (by simpa only [u,log_exp])⟩
  let m (s:Share):Allocation k s:=(allocate (by omega) s).some
  have child (s:Share) (j:Fin 3) :
      ∃ y:Bool→G.Signal,
        ((m s).n j=0 → ∀ i,y i=v) ∧
        (∀ i,Width (.focus σ) (cost A t (thin i) ((m s).n j)) (y i - v)) ∧
        ∀ w∈U,Sound t w v x ((m s).n j) (a+log (s.val j)) y:=by
    rcases Nat.eq_zero_or_pos ((m s).n j) with e|pos
    · rw [e]
      exact ⟨fun _=>v,fun _ _=>rfl,fun _=>by rw [sub_self];exact .zero,fun _ _ => .zero _⟩
    · obtain ⟨y,h⟩:=ih _ ((m s).lt hk j) pos _ ((m s).center pos ha)
      exact ⟨y,fun _=>by omega,h⟩
  choose d zero width good using child
  refine (G.correct hf (precision_big ht' hk) hv (x:=fun i s j=>d s j i)
    (fun i=>allow hf.big hA ht hk m (fun s j e=>zero s j e i)
      (fun s j=>width s j i))).map ?_
  rintro V ⟨y,hy,cy⟩ sub b e
  exact ⟨y,hy,fun w hw => .join ht' m zero (fun s j=>good s j w (sub hw)) (cy w hw) e⟩
end Game
def Bit (v:Ω→K):=∀ i,v i=0∨v i=1
namespace Token
def signed (v:Ω→K):=1+(-2:K)•v
lemma sign {v:Ω→K} (h:Bit v):Sign (signed v):=by
  intro i
  rcases h i with g|g
  · left;simp [signed,g]
  · right;simp [signed,g];ring
def back (v:Ω→K):=(-2:K)⁻¹•(v - 1)
variable [CharZero K] {w:Watch K Ω} {A t:ℝ} {c:w.R.Hue} {x₁ x₂:Ω→K}
lemma forward_back (v:Ω→K):back (signed v)=v:=by
  rw [back,signed,add_sub_cancel_left,inv_smul_smul₀ (by norm_num:(-2:K)≠0)]
omit [CharZero K] in
lemma signed_like (h:c.Like (w.e x₁) (w.e x₂)) :
    c.Like (w.e (signed x₁)) (w.e (signed x₂)):=by
  simp only [signed,map_add,map_smul]
  exact .add (.refl _) (h.smul _)
omit [CharZero K] in
lemma back_like (h:c.Like (w.e x₁) (w.e x₂)) :
    c.Like (w.e (back x₁)) (w.e (back x₂)):=by
  simp only [back,map_smul,map_sub]
  exact (h.sub (.refl _)).smul _
lemma scale {x:Bool→Slot A→Ω→K} {k:ℕ} {a v y}
    (h:Sound t w (signed v) (fun i u=>signed (x i u)) k a y) :
    Sound t w v x k a (fun i=>back (y i)):=by
  refine ⟨fun g=>back_like (h.cross fun u=>signed_like (g u)), ?_, ?_⟩
  · intro c i g
    simpa only [forward_back] using back_like (h.base (i:=i) fun u=>signed_like (g u))
  · intro T i z hv hx
    rw [back,map_smul,map_sub,map_one]
    refine .smul (.sub (h.track z ?_ ?_) .one) _
    · intro p
      rw [signed,map_add,map_one,map_smul,map_add,p.one,map_smul,zero_add]
      exact T.scalar _ _ (hv p) _
    · intro u
      rw [signed,map_add,map_one,map_smul]
      exact .add .one ((hx u).smul _)
def allowance (A t:ℝ) (thin:Bool):=if thin then -A*t^2 else 100*t
omit [CharZero K] in
lemma cost_forward {σ:Arch K} (hA:1000≤A) (ht:A≤t) {thin}
    (hx:Width (.focus σ) (allowance A t thin) (x₁ - x₂)) :
    Width (.focus σ) (cost A t thin 1) (signed x₁ - signed x₂):=by
  rw [signed,signed,add_sub_add_left_eq_sub, ← smul_sub,neg_smul,two_smul K]
  exact (hx.add hx).neg.mono (one hA ht thin)
lemma cost_back {σ:Arch K} (hA:32≤A) (ht:A≤t) {thin k}
    (hx:Width (.focus σ) (cost A t thin k) (x₁ - signed x₂)) :
    Width (.focus σ) (tokError k A t thin) (back x₁ - x₂):=by
  rw [← forward_back x₂,back,back, ← smul_sub,sub_sub_sub_cancel_right]
  exact hx.half.mono (cost_le hA ht thin k)
end Token
open Token
lemma Game.grow [CharZero K] (G:Game K) [G.Live]
    {σ:Arch K} {C A t:ℝ} (hf:Fuel (.focus σ) C)
    (hA:reserve C≤A) (ht:A≤t)
    {m L:ℕ} (hm:1 ≤ m) (hle:m≤L) (hle':L≤2*m)
    (thin:Bool→Bool)
    {v:G.Signal} (hv:Bit v)
    {x:Bool→Slot A→G.Signal}
    (hx:∀ i u,Width (.focus σ) (allowance A t (thin i)) (x i u - v)) :
    G.Get t (fun U =>
      ∃ y:Bool→G.Signal,
        (∀ i,Width (.focus σ) (tokError m A t (thin i)) (y i - v)) ∧
        ∀ w∈U,Sound t w v x m (log L) y):=by
  refine (G.grow_sign hf hA ht thin (sign hv)
    (fun i u=>cost_forward ((reserve1000 C).trans hA) ht (hx i u))
    hm (.root hm hle hle')).map ?_
  rintro U ⟨y,width,h⟩
  exact ⟨_,fun i=>cost_back ((reserve_big C).trans hA) ht (width i),
    fun w hw=>scale (h w hw)⟩
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
variable {K:Type} [Field K]
def Watch.push {Ω Ω':Type} (w:Watch K Ω) (f:Ω→Ω') :
    Watch K Ω' where
  R:=w.R
  e:=w.e.comp
    { toFun:=fun x=>x ∘ f
      map_one':=rfl
      map_mul':=fun _ _=>rfl
      map_zero':=rfl
      map_add':=fun _ _=>rfl
      commutes':=fun _=>rfl }
  pos _:=w.pos _
  root _:=w.root _
namespace Game
variable {I:Type}
def product (G:I→Game K):Game K where
  Ω:=(i:I)×(G i).Ω
  State:=(i:I)→(G i).State
  sees s:={v | ∃ i, ∃ w∈(G i).sees (s i),v=w.push (fun t=>⟨i,t⟩)}
  Step s t c:=∀ i,(G i).Step (s i) (t i) c
  narrower h _:=by
    rintro ⟨i,w,g,e⟩
    exact ⟨i,w,(G i).narrower (h i) g,e⟩
  refl _ i:=(G i).refl _
  mono h e i:=(G i).mono (h i) e
  add h k i:=(G i).add (h i) (k i)
namespace product
variable {G:I→Game K}
abbrev inj (G:I→Game K) (i):(G i).Ω→(product G).Ω:=fun t=>⟨i,t⟩
lemma sees {s:(product G).State} {i} {w:Watch K (G i).Ω}
    (h:w∈(G i).sees (s i)) :
    w.push (inj G i)∈(product G).sees s :=
  ⟨i,w,h,rfl⟩
abbrev glue (x:∀ i,(G i).Signal):(product G).Signal :=
  fun t=>x t.1 t.2
instance [∀ i,(G i).Live]:(product G).Live where
  compact {g x} hg hx l:=by
    intro s
    choose t step h using fun i =>
      Live.compact (G:=G i) (s:=x ∘ inj G i) hg (fun _=>hx _) l (s i)
    refine ⟨t,step,?_⟩
    intro U sub v hv
    obtain ⟨i,w,hw,rfl⟩:=sub hv
    exact h i _ Set.Subset.rfl w hw
  split {g x} hg hx l a:=by
    intro s
    choose t step h using fun i =>
      Live.split (G:=G i) (s:=x ∘ inj G i) hg (fun _=>hx _) l a (s i)
    choose p q e hp hq sp using fun i=>h i _ Set.Subset.rfl
    refine ⟨t,step,fun U sub=>⟨glue p,glue q,?_,fun r=>hp r.1 r.2,fun r=>hq r.1 r.2,?_⟩⟩
    · funext r;exact congrFun (e r.1) r.2
    · intro v hv
      obtain ⟨i,w,hw,rfl⟩:=sub hv
      exact sp i w hw
end product
end Game
open Encoder Real
namespace Token
structure Request (addr:Address K) {A:ℝ} {Ω:Type} (v:Ω→K)
    (x:Bool→Slot A→Ω→K):Prop where
  bit:Bit v
  point i u j:x i u j - v j∈addr.pool ∧
    (Zoom.focus addr.focus).Bound (allowance A addr.t (i || addr.thin)) (x i u j - v j)
lemma Request.width {addr:Address K} {A:ℝ} {Ω:Type} {v:Ω→K}
    {x:Bool→Slot A→Ω→K} (h:Request addr v x) (i u) :
    Width (.focus addr.focus) (allowance A addr.t (i || addr.thin)) (x i u - v) where
  finite:=addr.pool.finite_toSet.subset (by rintro _ ⟨j,rfl⟩;exact (h.point i u j).1)
  integral j:=(h.point i u j).2.integral
  norm j:=(h.point i u j).2.norm
def Vocabulary (A:ℝ) (m L:ℕ) (addr:Address K) (F:Finset K) :=
  ∀ (G:Game K),G.Live → ∀ (v:G.Signal) (x:Bool→Slot A→G.Signal),
    Request addr v x→G.Get addr.t (fun U =>
      ∃ y:Bool→G.Signal,
        (∀ i j,y i j - v j∈F∧(Zoom.focus addr.focus).Bound
          (tokError m A addr.t (i || addr.thin)) (y i j - v j)) ∧
        ∀ w∈U,Sound addr.t w v x m (log L) y)
open Game Game.product
variable [CharZero K] {C A:ℝ} {m L:ℕ}
lemma vocabulary (addr:Address K)
    (hf:Fuel (.focus addr.focus) C) (hA:reserve C≤A) (ht:A≤addr.t)
    (hm:1 ≤ m) (hle:m≤L) (hle':L≤2*m) :
    ∃ F,Vocabulary A m L addr F:=by
  classical
  by_contra bad
  unfold Vocabulary at bad
  push Not at bad
  choose G live v x req fail using bad
  unfold Get Win at fail
  simp only [not_forall] at fail
  choose s fail using fail
  let V:=glue v
  let X i u:=glue (G:=G) (fun F=>x F i u)
  have r:Request addr V X:=⟨fun t=>(req t.1).bit t.2,
    fun i u t=>(req t.1).point i u t.2⟩
  obtain ⟨t,step,h⟩ :=
    (product G).grow hf hA ht hm hle hle' (fun i=>i || addr.thin)
      r.bit r.width s
  obtain ⟨y,hy,sound⟩:=h _ Set.Subset.rfl
  have finite:=Set.finite_iUnion (fun i=>(hy i).finite)
  let F:=finite.toFinset
  refine fail F ⟨t F,step F,?_⟩
  intro U sub
  refine ⟨fun i=>y i ∘ inj G F, ?_, ?_⟩
  · intro i j
    exact ⟨finite.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i,inj G F j,rfl⟩),
      (hy i).bound (inj G F j)⟩
  · intro w hw
    have h':=sound _ (product.sees (s:=t) (sub hw))
    exact ⟨h'.cross,h'.base,h'.track⟩
lemma responses (hf:∀ σ:Arch K,Fuel (.focus σ) C)
    (hA:reserve C≤A)
    (hm:1 ≤ m) (hle:m≤L) (hle':L≤2*m) :
    ∃ R:Responses K, ∀ addr:Address K,A≤addr.t→Vocabulary A m L addr (R addr):=by
  classical
  choose! R h using fun (addr:Address K) (ht:A≤addr.t) =>
    vocabulary addr (hf _) hA ht hm hle hle'
  exact ⟨R,h⟩
end Token
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Lane
open Real NumberField Module Encoder Stage Token
variable {K:Type} [Field K] {R:Stage K} {Ω:Type}
    {d:Design K} {m L:ℕ} {ϖ:𝓞 K} {soft:Bool} {a g:ℝ} {b:Band}
structure Supply (soft:Bool) (a:ℝ) (b:Band) (g:ℝ)
    (msg:(d.M→𝓞 K)→R.A) (X:d.I→R.A)
    (T:R.Track) (z:ℝ):Prop where
  base v:T.On 0 (msg v)
  sensor {u:ℝ} {i:d.I}:0<u→Supplies soft a g b u (d.band i) →
    T.Window 1 (z+log u) (exp (-4*g)) (X i)
structure Upshot (l:Layout L d) (ϖ:𝓞 K)
    (soft:Bool) (m:ℕ) (a:ℝ) (b:Band) (g:ℝ)
    (msg:(d.M→𝓞 K)→R.A) (X:d.I→R.A)
    (Y Z:R.A):Prop where
  track {T:R.Track} (o:R.Point) :
    Supply soft a b g msg X T (log o.r - log L)→T.port m o.r (o.e Y)
  specialize (h:R.Hue) :
    (∀ i,h.Like (X i) (msg (d.goal i)))→h.Like Y Z
  decode (h:R.Hue) :
    (∀ i,h.Like (X i) (msg (d.center i))) →
    ∃ U:Fin L→R.A,
      (∀ j,Crown.Pure L (msg (l.p j)) (U j)) ∧
      h.Like Y ((∑ j,((ϖ:K)^j.val)•U j) +
        (2^(l.k*L):K)•msg l.r)
structure Front (l:Layout L d) (ϖ:𝓞 K)
    (soft:Bool) (m:ℕ) (a:ℝ) (b:Band) (g:ℝ)
    (msg:(d.M→𝓞 K)→R.A) (X:d.I→R.A)
    (P:R.A):Prop where
  track {T:R.Track} (o:R.Point) :
    Supply soft a b g msg X T (log o.r - log L)→T.port m o.r (o.e P)
  decode (h:R.Hue) :
    (∀ i,h.Like (X i) (msg (d.center i))) →
    ∃ U:Fin L→R.A,
      (∀ j,Crown.Pure L (msg (l.p j)) (U j)) ∧
      h.Like P (∑ j,((ϖ:K)^j.val)•U j)
structure Input (d:Design K) (Ω:Type) where
  msg:Ω→d.M
  x:d.I→Ω→𝓞 K
  admissible i s:Admissible d i (x i s - d.center i (msg s))
variable {l:Layout L d}
abbrev Input.message (dta:Input d Ω) (w:Watch K Ω) (v:d.M→𝓞 K) :=
  w.oe (v ∘ dta.msg)
abbrev Input.sensor (dta:Input d Ω) (w:Watch K Ω) (i:d.I) :=
  w.oe (dta.x i)
def Input.bit (dta:Input d Ω) (j:l.T):Ω→K :=
  fun s=>l.bit j (dta.msg s)
structure Boost (dta:Input d Ω) (w:Watch K Ω)
    (soft:Bool) (m:ℕ) (a:ℝ) (b:Band) (g:ℝ)
    (j:l.T) (y:Bool→Ω→K):Prop where
  track {T:w.R.Track} (o:w.R.Point) :
    Supply soft a b g (dta.message w) (dta.sensor w) T (log o.r - log L) →
    T.port m o.r (o.e (w.e (y false)))
  specialize (h:w.R.Hue) :
    (∀ i,h.Like (dta.sensor w i) (dta.message w (d.goal i))) →
    h.Like (w.e (y false)) (w.e (y true))
  bit (h:w.R.Hue) :
    (∀ i,h.Like (dta.sensor w i) (dta.message w (d.center i))) →
    h.Like (w.e (y false)) (w.e (dta.bit j))
variable [NumberField K] (G:Game K) [G.Live]
    {A B C:ℝ} {table:Responses K}
open Game
def frontWidth (l:Layout L d) (B g:ℝ) :=
  L*l.z+B*L*(g+log L)
lemma front (f:Crown.Fuel ϖ) (hs:Scale m L a) (hg:32≤g)
    (valid:l.Valid ϖ soft m a b g A f.B C table)
    (dta:Input d G.Ω) :
    G.Get (g+1) (fun U =>
      ∃ p:G.Ω→𝓞 K,
        (∀ s (σ:Arch K), ‖σ (p s)‖ ≤ exp (frontWidth l f.B g)) ∧
        (∀ w∈U,Front l ϖ soft m a b g (dta.message w) (dta.sensor w) (w.oe p))):=by
  choose i supply center sm using valid.pre
  have hx j s (σ:Arch K) : ‖σ (dta.x (i j) s)‖ ≤ exp l.z:=by
    simpa only [add_sub_cancel] using
      sm j (dta.msg s) _ (dta.admissible (i j) s) σ
  refine (f.integral G hs hg hx (p:=fun j=>l.p j ∘ dta.msg)
    (fun j s=>valid.size j (dta.msg s))
    (t:=fun j=>tint ϖ m j) Crown.Fuel.tint_factor).map ?_
  rintro U ⟨p,wp,h⟩
  have hl:1≤L:=hs.pos.trans_le hs.lower
  refine ⟨p,fun s σ=>(wp s σ).trans (exp_le_exp.mpr ?_), ?_⟩
  · have hl':0≤log L:=by positivity
    (simp only [frontWidth,Crown.Fuel.B] at *; field_simp;nlinarith [f.budget_ok])
  intro w hw
  constructor
  · intro T o sup
    refine (h w hw).track T o ?_ (fun j=>sup.base (l.p j))
    intro j
    simpa only [log_one,add_zero] using sup.sensor zero_lt_one (supply j)
  · intro c cmp
    refine (h w hw).specialize c ?_
    intro j
    have eq:liftO (d.center (i j) ∘ dta.msg) =
        (tint ϖ m j:K)•liftO (l.p j ∘ dta.msg):=by
      funext s;simp [liftO,center]
    simpa only [Input.message,Watch.oe,eq,map_smul] using cmp (i j)
def Sized (dta:Input d Ω) (m:ℕ) (A:ℝ) (table:Responses K)
    (j:l.T) (y:Bool→Ω→K) :=
  ∀ h s,
    y h s - dta.bit j s∈table (l.atTok j) ∧
    (Zoom.focus (l.atTok j).focus).Bound
      (tokError m A (l.atTok j).t (h || (l.atTok j).thin)) (y h s - dta.bit j s)
omit [NumberField K] in
private lemma feed_size {c:K} {addr:Address K} (hc:Half c)
    (x:𝓞 K) {w} (h:c*x∈addr.pool ∧ ‖addr.focus (c*x)‖ ≤ exp w) :
    c*x∈addr.pool∧(Zoom.focus addr.focus).Bound w (c*x) :=
  ⟨h.1,hc.mul (.integral x),fun _ e=>(show _=addr.focus from e) ▸ h.2⟩
lemma boost (hA:1≤A) (hs:Scale m L a)
    (valid:l.Valid ϖ soft m a b g A B C table)
    (dta:Input d G.Ω) (j:l.T)
    (vocab:Vocabulary A m L (l.atTok j) (table (l.atTok j))) :
    G.Get (l.atTok j).t (fun U =>
      ∃ y,Sized dta m A table j y ∧
        ∀ w∈U,Boost dta w soft m a b g j y):=by
  choose i supplies c hc using
    fun u:Slot A=>valid.booster j u.val u.property.1 u.property.2
  let X:Bool→d.I→G.Ω→𝓞 K:=fun t i =>
    if t then d.goal i ∘ dta.msg else dta.x i
  have bit:Bit (dta.bit j):=by
    intro s
    rcases valid.bits j (dta.msg s) with h|h <;> simp [Input.bit,h]
  have eq (u:Slot A) :
      dta.bit j=c u•liftO (d.center (i u) ∘ dta.msg) :=
    funext fun s=>((hc u).center (dta.msg s)).symm
  let x t u:=c u•liftO (X t (i u))
  have req:Request (l.atTok j) (dta.bit j) x:=by
    refine ⟨bit, ?_⟩
    intro t u s
    have e:x t u s - dta.bit j s =
        c u*((X t (i u) s - d.center (i u) (dta.msg s):𝓞 K):K):=by
      rw [eq u]
      simp [x,liftO,mul_sub]
    rw [e]
    apply feed_size (hc u).half
    cases t
    · exact (hc u).normal _ (dta.admissible _ _)
    · exact (hc u).special _
  refine (vocab G inferInstance _ x req).map ?_
  rintro U ⟨y,sy,g⟩
  refine ⟨y,sy,fun w hw => ?_⟩
  constructor
  · intro T o sup
    have mb:T.On 0 (w.e (dta.bit j)):=by
      let v (s:d.M):𝓞 K:=l.bit j s
      have e:dta.bit j=liftO (v ∘ dta.msg):=by
        funext s;simp [Input.bit,liftO,v]
      rw [e];exact sup.base v
    refine (g w hw).track (log o.r - log L) mb ?_ o ?_
    · intro u
      have pos:0<u.val:=(one_div_pos.mpr (by positivity:0<A)).trans_le u.property.1
      dsimp only [x]
      rw [map_smul]
      exact ((sup.sensor pos (supplies u)).shrink
        (by exact Real.exp_le_exp.mpr (by linarith [valid.tokens j]))).smul _
    · rw [sub_add_cancel,sub_self,abs_zero]
      exact (radius_pos _ hs.pos).le
  · intro h cmp
    apply (g w hw).cross
    intro u
    simp only [x,map_smul]
    exact (cmp (i u)).smul _
  · intro h cmp
    apply (g w hw).base
    intro u
    rw [eq u]
    simp only [x,map_smul]
    exact (cmp (i u)).smul _
def targetWidth (d:Design K) (soft:Bool) (L:ℕ) (g C:ℝ) (special:Bool) :=
  d.v+L*if soft && !special then C*g else exp (-g)
lemma assemble
    (valid:l.Valid ϖ soft m a b g A B C table)
    (dta:Input d Ω)
    (p:Ω→𝓞 K)
    (wp:∀ s (σ:Arch K), ‖σ (p s)‖ ≤ exp (frontWidth l B g))
    (y:l.T→Bool→Ω→K)
    (wy:∀ j,Sized dta m A table j (y j))
    (t:Bool) :
    ∃ z:Ω→𝓞 K,(∀ s,Cube (targetWidth d soft L g C t) (z s)) ∧
      liftO z=liftO p+(2^(l.k*L):K) • ∑ j,l.coeff j•y j t:=by
  choose z eq cube using fun s=>valid.output (p s) (wp s)
    (dta.msg s) t (fun j=>y j t s - dta.bit j s)
    (fun j=>⟨(wy j t s).1,(wy j t s).2.integral⟩)
    (fun j=>(wy j t s).2.norm _ rfl)
  refine ⟨z,cube,?_⟩
  funext s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,liftO,eq,Layout.answer,mul_sub,
    Finset.sum_sub_distrib,Input.bit,valid.repr,add_sub_cancel]
lemma combine
    (valid:l.Valid ϖ soft m a b g A B C table)
    (dta:Input d Ω) (w:Watch K Ω)
    {p:w.R.A}
    (hp:Front l ϖ soft m a b g (dta.message w) (dta.sensor w) p)
    {y:l.T→Bool→Ω→K}
    (hy:∀ j,Boost dta w soft m a b g j (y j))
    {z:Bool→w.R.A}
    (eq:∀ t,z t=p+(2^(l.k*L):K) • ∑ j,l.coeff j•w.e (y j t)) :
    Upshot l ϖ soft m a b g (dta.message w) (dta.sensor w) (z false) (z true) where
  track {T} o sup:=by
    rw [eq,map_add,map_smul,map_sum]
    refine (hp.track o sup).add (T.scalar _ _ (Port.sum _ ?_) _)
    intro j _
    rw [map_smul]
    exact T.scalar _ _ ((hy j).track o sup) _
  specialize h cmp:=by
    rw [eq,eq]
    exact .add (.refl _) (.smul (.sum (fun j _=>((hy j).specialize h cmp).smul _)) _)
  decode h cmp:=by
    obtain ⟨u,pu,e⟩:=hp.decode h cmp
    have bit:liftO (l.r ∘ dta.msg) = ∑ j,l.coeff j•dta.bit j:=by
      funext s;simp [Input.bit,liftO,valid.repr]
    refine ⟨u,pu,?_⟩
    simp only [eq,Input.message,Watch.oe,bit,map_sum,map_smul]
    exact e.add (.smul (.sum (fun j _=>((hy j).bit h cmp).smul _)) _)
lemma perturb (f:Crown.Fuel ϖ) (hs:Scale m L a) (hA:32≤A) (hg:A≤g)
    (vocab:∀ addr:Address K,A≤addr.t→Vocabulary A m L addr (table addr))
    (valid:l.Valid ϖ soft m a b g A f.B C table)
    (dta:Input d G.Ω) :
    G.Win (0.9*(finrank ℚ K*L*exp (-g))) (fun U =>
      ∃ z:Bool→G.Ω→𝓞 K,
        (∀ t s,Cube (targetWidth d soft L g C t) (z t s)) ∧
        ∀ w∈U,Upshot l ϖ soft m a b g
          (dta.message w) (dta.sensor w) (w.oe (z false)) (w.oe (z true))):=by
  refine (((front G f hs (hA.trans hg) valid dta).win.both (Win.batch
    (fun j=>(boost G (by linarith) hs valid dta j
      (vocab _ (hg.trans (valid.tokens j)))).win))).weaken ?_).map ?_
  · have hl:1≤L:=hs.pos.trans_le hs.lower
    have d0:0<finrank ℚ K:=Module.finrank_pos
    have e:exp (-(g+1))≤0.4*(finrank ℚ K*L*exp (-g)):=by (have x:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/6+1) (Real.add_one_le_exp (1/6)) 6;rw [← Real.exp_nat_mul,show ((6:ℕ):ℝ)*(1/6)=1 by norm_num] at x;have a:(1:ℝ)≤finrank ℚ K:=(by exact_mod_cast d0);have b:(1:ℝ)≤L:=(by exact_mod_cast hl);have k:=mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le a b) (Real.exp_pos (-g)).le;rw [show -(g+1)= -g -1 by ring,Real.exp_sub,div_le_iff₀ (Real.exp_pos _)];linarith [mul_le_mul_of_nonneg_left (show 5/2≤exp 1 by linarith) (show 0≤(finrank ℚ K:ℝ)*L*exp (-g) by positivity)])
    linarith [valid.budget]
  rintro U ⟨⟨p,wp,h⟩,k⟩
  choose y wy hy using k
  choose z wz eq using assemble valid dta p wp y wy
  refine ⟨z,wz,fun w hw=>combine valid dta w (h w hw)
    (fun j=>hy j w hw) (z:=fun t=>w.oe (z t)) ?_⟩
  intro t
  simp only [Watch.oe,eq,map_add,map_smul,map_sum]
end Lane
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open OAI.NumberTheory.RankCircuits.Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
open Real
namespace Step
variable (K T) [Angular P] {g:ℝ}
lemma compact (hg:1≤g) (x:Desk P α) (l:Line) (f:α→Pad (exp g)) :
    ∃ y,Step K T x y id (exp (-g))∧Barrier T y l (-exp (32*g)) f:=by
  obtain ⟨y,k,b⟩:=Barrier.buy T x l (-exp (32*g)) f
  exact ⟨y,(k.mono (Pad.compact_cost hg)).vertical,b⟩
lemma split [Grading P] (hg:1≤g) (x:Desk P α) (l:Line)
    (f:α→Pad (exp g)) (t:ℝ) :
    ∃ y:Desk P (Pad (exp (8*g))×α),
      Step K T x y Prod.snd (exp (-g)) ∧
      Barrier T y l (t+exp (-32*g)) Prod.fst ∧
      Barrier T y (-l) (-t+exp (-32*g)) (fun a=>Pad.sub (f a.2) a.1):=by
  have:=Pad.ne (exp_pos (8*g)).le
  obtain ⟨p,k⟩:=Debit.fresh x (Pad (exp (8*g)))
  obtain ⟨q,m,a'⟩:=Barrier.buy T p l (t+exp (-32*g)) Prod.fst
  obtain ⟨y,n,b⟩:=Barrier.buy T q (-l) (-t+exp (-32*g)) (fun j=>Pad.sub (f j.2) j.1)
  have a:Barrier T y l (t+exp (-32*g)) Prod.fst:=a'.carry (n.carry.comp Prod.fst)
  refine ⟨y,(((k.post m).post n).mono (Pad.split_cost hg t)).step ?_,a,b⟩
  intro v s h frozen
  have z:s.u.Frozen h (Pad.read K ∘ Prod.fst ∘ s.sym):=by
    refine s.u.frozen_split h _ _ (by linarith [exp_pos (-32*g)]) (a.slope s _) (b.slope s (Pad.read K)) ?_
    convert frozen.comp (Pad.read K ∘ f) using 1
    ext
    simp [Pad.read_sub]
  exact fun _ _ e=>Prod.ext (Pad.inj (z e)) (frozen e)
private lemma tame (L:Finset Line) {a:ℝ} (ha:0<a) (x:Desk P α) :
    ∃ y,Step K T x y id a ∧ ∀ l∈L, ∃ t,Barrier T y l t id:=by
  have:=x.finite
  induction L using Finset.induction generalizing a with
  | empty=>exact ⟨x,Step.refl.mono ha.le,by simp⟩
  | @insert l L _ ih =>
    obtain ⟨z,k,h⟩:=ih (half_pos ha)
    obtain ⟨t,tp,large⟩:∃ t:ℝ,0<t∧log (Nat.card α)≤t*(a/2) :=
      ⟨max 1 (log (Nat.card α)/(a/2)),by positivity,by exact (div_le_iff₀ (half_pos ha)).mp (le_max_right ..)⟩
    obtain ⟨y,n,b⟩:=Barrier.buy T z l (-t) id
    have pay:Barrier.fee (-t)*log (Nat.card α)≤a/2:=by
      (have u:=mul_le_mul_of_nonneg_left large (Barrier.fee_pos (t:=-t)).le;linarith [mul_le_mul_of_nonneg_right ((le_div_iff₀ tp).mp (Barrier.cheap tp)) ha.le])
    refine ⟨y,(k.trans n.vertical).mono (by linarith), ?_⟩
    intro l' hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ⟨_,b⟩
    · obtain ⟨t',b'⟩:=h _ hl
      exact ⟨_,b'.carry n.carry⟩
lemma ground (x:Desk P α) {a:ℝ} (ha:0<a) :
    ∃ y,Step K T x y id a ∧ ∀ v (s:Station K T y v),s.Safe s.sym:=by
  let:=Fintype.ofFinite Line
  have:=x.finite
  obtain ⟨y,k,h⟩:=tame K T Finset.univ ha x
  refine ⟨y,k,?_⟩
  intro v s f i hi l
  obtain ⟨t,b⟩:=h l (Finset.mem_univ _)
  simpa only [mul_zero] using! b.mark s f hi
end Step
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
structure Cabins (Ω α:Type) where
  seat:(α×ℕ) ↪ Ω
namespace Cabins
variable {Ω α β γ:Type}
def room (r:Cabins Ω α) (a:α):Set Ω :=
  Set.range (fun n=>r.seat (a,n))
def Restrict (r:Cabins Ω α) (s:Cabins Ω β) (f:β→α) :=
  ∀ b,s.room b ⊆ r.room (f b)
lemma refl (r:Cabins Ω α):r.Restrict r id :=
  fun _=>Set.Subset.rfl
lemma Restrict.trans {r:Cabins Ω α} {s:Cabins Ω β} {t:Cabins Ω γ}
    {f:β→α} {g:γ→β}
    (h:r.Restrict s f) (k:s.Restrict t g) :
    r.Restrict t (f ∘ g) :=
  fun c=>(k c).trans (h _)
variable (r:Cabins Ω α)
lemma extend [Nonempty β] (f:α→β) :
    ∃ g:Ω→β, ∀ a i,i∈r.room a → g i=f a:=by
  refine ⟨Function.extend r.seat (f ∘ Prod.fst) (fun _=>Classical.ofNonempty),?_⟩
  rintro a _ ⟨n,rfl⟩
  exact r.seat.injective.extend_apply ..
lemma thin [Finite β] (g:Ω→β) :
    ∃ s,r.Restrict s id ∧ ∃ f:α→β, ∀ a i,i∈s.room a → g i=f a:=by
  have sub (a:α):∃ b, ∃ e:ℕ ↪ ℕ, ∀ n,g (r.seat (a,e n))=b:=by
    let p n:=g (r.seat (a,n))
    obtain ⟨b,h⟩:=Finite.exists_infinite_fiber p
    let e:=Infinite.natEmbedding (p ⁻¹' {b})
    exact ⟨b,e.trans (Function.Embedding.subtype _),fun n=>(e n).property⟩
  choose f e he using sub
  let k:(α×ℕ) ↪ (α×ℕ):=⟨fun i=>(i.1,e i.1 i.2),by
    rintro ⟨a,n⟩ ⟨b,m⟩ h
    obtain ⟨rfl,h⟩:=Prod.mk.inj h
    exact Prod.ext rfl ((e a).injective h)⟩
  refine ⟨⟨k.trans r.seat⟩, ?_,f,?_⟩
  · rintro a _ ⟨n,rfl⟩;exact ⟨e a n,rfl⟩
  · rintro a _ ⟨n,rfl⟩;exact he a n
lemma divide (β:Type) [Finite β] :
    ∃ s:Cabins Ω (β×α),r.Restrict s Prod.snd:=by
  obtain ⟨f,hf⟩:=Countable.exists_injective_nat (β×ℕ)
  let k:((β×α)×ℕ) ↪ (α×ℕ):=⟨fun i=>(i.1.2,f (i.1.1,i.2)),by
    intro i j h
    obtain ⟨e,h⟩:=Prod.mk.inj h
    obtain ⟨d,c⟩:=Prod.mk.inj (hf h)
    exact Prod.ext (Prod.ext d e) c⟩
  refine ⟨⟨k.trans r.seat⟩,?_⟩
  rintro x _ ⟨n,rfl⟩;exact ⟨f (x.1,n),rfl⟩
end Cabins
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open OAI.NumberTheory.RankCircuits.Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
open Real
namespace Console
variable (P K T)
structure State (Ω:Type) where
  Sym:Type
  x:Desk P Sym
  cabins:Cabins Ω Sym
abbrev machine (Ω:Type):Game K where
  Ω:=Ω
  State:=State P Ω
  sees p:={w | ∃ v, ∃ s:Station K T p.x v, ∃ g h,s.watch g h=w ∧
      ∀ a,g a∈p.cabins.room (s.sym a)}
  Step p q c:=∃ prev,p.cabins.Restrict q.cabins prev∧Step K T p.x q.x prev c
  narrower:=by
    rintro p q c ⟨prev,e,k⟩ _ ⟨v,s,g,h,rfl,t⟩
    exact ⟨v,s.post k.carry,g,h,rfl,fun a=>e _ (t a)⟩
  refl p:=⟨id,p.cabins.refl,Step.refl⟩
  mono:=by
    rintro _ _ _ _ ⟨prev,e,k⟩ h
    exact ⟨prev,e,k.mono h⟩
  add:=by
    rintro _ _ _ _ _ ⟨_,e,k⟩ ⟨_,e',k'⟩
    exact ⟨_,e.trans e',k.trans k'⟩
variable [Angular P] [Grading P]
instance runs (Ω:Type):(machine K T P Ω).Live where
  compact:=by
    intro g x hg hx l p
    obtain ⟨d,rfl⟩:=hx.pad
    obtain ⟨c,e,f,eq⟩:=p.cabins.thin d
    obtain ⟨y,k,b⟩:=Step.compact K T hg p.x l f
    refine ⟨⟨_,y,c⟩,⟨id,e,k⟩, ?_⟩
    intro U sub w hw
    obtain ⟨v,s,r,h,rfl,pick⟩:=sub hw
    change s.u.R.Slope _ _ (s.u.tune (Pad.read K ∘ d ∘ r))
    rw [show d ∘ r=f ∘ s.sym from funext fun a=>eq _ _ (pick a)]
    exact b.slope s _
  split:=by
    intro g x hg hx l t p
    obtain ⟨d,rfl⟩:=hx.pad
    obtain ⟨c,e,f,eq⟩:=p.cabins.thin d
    obtain ⟨y,k,b,b'⟩:=Step.split K T hg p.x l f t
    obtain ⟨c',e'⟩:=c.divide (Pad (exp (8*g)))
    refine ⟨⟨_,y,c'⟩,⟨Prod.snd,e.trans e',k⟩, ?_⟩
    have:=Pad.ne (exp_pos (8*g)).le
    obtain ⟨d',eq'⟩:=c'.extend Prod.fst
    intro U sub
    have hu:=Pad.integer (K:=K) d'
    refine ⟨Pad.read K ∘ d',Pad.read K ∘ d - Pad.read K ∘ d',add_sub_cancel ..,
      hu.mono (by linarith),((hx.mono (by linarith)).sub hu).mono (by linarith),?_⟩
    intro w hw
    obtain ⟨v,s,r,h,rfl,pick⟩:=sub hw
    have pad:d' ∘ r=Prod.fst ∘ s.sym:=funext fun a=>eq' _ _ (pick a)
    constructor
    · change s.u.R.Slope _ _ (s.u.tune (Pad.read K ∘ d' ∘ r))
      rw [pad];exact b.slope s _
    · have input:d ∘ r=f ∘ Prod.snd ∘ s.sym :=
        funext fun a=>eq _ _ (e' _ (pick a))
      change s.u.R.Slope _ _ (s.u.tune (Pad.read K ∘ d ∘ r - Pad.read K ∘ d' ∘ r))
      rw [pad,input]
      convert b'.slope s (Pad.read K) using 2
      ext
      exact (Pad.read_sub ..).symm
lemma supply:Games K T P:=by
  intro α x
  let start:Cabins (α×ℕ) α:=⟨.refl _⟩
  let G:=machine K T P (α×ℕ)
  refine ⟨{ G:=G,live:=runs .., base:=Prod.fst,
            section_:=⟨fun i=>(i,0),rfl⟩,play := ?_ }⟩
  intro a b task lt win
  obtain ⟨⟨β,z,c⟩,⟨prev,e,k⟩,done⟩:=win ⟨_,x,start⟩
  obtain ⟨y,m,safe⟩:=Step.ground K T z (sub_pos.mpr lt)
  let r (i:β):=c.seat (i,0)
  have pick i:r i∈c.room i:=⟨0,rfl⟩
  have base:Prod.fst ∘ r=prev:=by
    funext i
    obtain ⟨_,h⟩:=e i (pick i)
    exact congrArg Prod.fst h.symm
  refine ⟨β,y,r,_,by rw [base];exact (k.trans m).mono (by norm_num),
    done _ Set.Subset.rfl, ?_⟩
  intro v s
  have h:s.Safe (r ∘ s.sym):=fun f=>safe v s (f ∘ r)
  exact ⟨h,v,s.post m.carry,r ∘ s.sym,h,rfl,fun _=>pick _⟩
end Console
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open NumberField Encoder Real
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
  (u:Radio K S p α)
variable {I J:Type}
structure Routed (soft:Bool) (m L:ℕ) (a:ℝ) (b c:Band) (ε:ℝ)
    (msg:J→α→𝓞 K) (band:I→Band) (x:I→α→𝓞 K)
    (y:α→𝓞 K):Prop where
  scale:Scale m L a
  slack:0≤ε
  track (T:u.R.Track) (o:u.R.Point) :
    (∀ j,T.On 0 (u.hear (msg j))) →
    (∀ i (s:u.R.Point),
      (o.r∈b.scale L→s.r∈band i) →
      (soft=true→s.r*(a*(band i).mu)≤(o.r/L)*(a*c.mu+ε)) →
      T.port 1 s.r (s.e (u.hear (x i)))) →
    T.port m o.r (o.e (u.hear y))
namespace Routed
variable {u} {soft:Bool} {m L:ℕ} {a ε:ℝ} {b c:Band}
    {msg:J→α→𝓞 K} {band:I→Band}
    {x:I→α→𝓞 K} {y:α→𝓞 K}
lemma tag [PrismAPI] (r:u.Routed soft m L a b c ε msg band x y)
    {v:FinEmb K p} (hx:∀ i,u.Tagged v (band i) 1 (x i)) :
    u.Tagged v (b.scale L) m y:=by
  intro o lo hi
  refine r.track (u.tagTrack v) _ (fun _ _=>u.tag_free ..) ?_
  intro i s where_ _
  obtain ⟨l,h⟩:=where_ ⟨lo,hi⟩
  exact hx i s l h
lemma paid (r:u.Routed soft m L a b c ε msg band x y)
    (hs:soft=true) {σ:ℝ} (hσ:0≤σ) (D anchor:ℝ)
    (hp:∀ j,u.Paid (σ*D - anchor) (msg j))
    (hx:∀ i,u.Paid (σ*(D - a*(band i).mu) - anchor) (x i)) :
    u.Paid (σ*(D - (rate m L a c+ε)) - anchor) y:=by
  intro o
  let fee:=σ*((o.r/L)*(a*c.mu+ε))
  have done:=r.track (u.depthTrack (σ*D-anchor) fee) o
  dsimp only [depthTrack] at done
  refine u.depth_mono ?_ (done ?_ ?_)
  · have hm:(m:ℝ)/L≤1:=by exact (div_le_one (by exact_mod_cast lt_of_lt_of_le r.scale.pos r.scale.lower)).mpr (by exact_mod_cast r.scale.lower)
    dsimp [rate,fee]
    have hn:0≤σ*o.r*ε:=mul_nonneg (mul_nonneg hσ o.pos.le) r.slack
    (simp only [div_eq_mul_inv] at hm ⊢;linarith [mul_le_mul_of_nonneg_left hm hn])
  · intro j s
    simpa using hp j s
  · intro i s _ cost
    refine u.depth_mono ?_ (hx i s)
    dsimp [fee]
    (rify at *; nlinarith [hσ,cost hs])
lemma routing {slot δ s o:ℝ} {k:Band} (hl:0<L)
    (ho:0<o) (hs:0<s)
    (h : |log s - (log o - log L+log slot)| ≤ δ)
    (supply:∀ w,0<w → |log w - log slot| ≤ δ →
      (b.scale w).Inside k∧(soft=true→w*(a*k.mu)≤a*c.mu+ε)) :
    (o∈b.scale L→s∈k) ∧
    (soft=true→s*(a*k.mu)≤o/L*(a*c.mu+ε)):=by
  let w:=s/(o/L)
  have hw:0<w:=by unfold w;positivity
  have e:w*(o/L)=s:=div_mul_cancel₀ _ (by positivity)
  obtain ⟨inside,g⟩:=supply w hw (by dsimp [w];(rw [Real.log_div hs.ne' (by positivity),Real.log_div ho.ne' (by positivity)];convert h using 2;ring))
  rw [← e]
  constructor
  · intro hb
    exact inside.subset ((b.mul_mem_scale hw _).mpr
      ((b.mul_mem_scale (by positivity:(0:ℝ)<L) _).mp (by
        rwa [mul_div_cancel₀ o (by positivity)])))
  · intro soft
    rw [mul_comm w,mul_assoc]
    exact mul_le_mul_of_nonneg_left (g soft) (by positivity)
end Routed
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open NumberField Encoder Real Spectrum
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
  (u:Radio K S p α)
variable {ϖ:𝓞 K} {soft:Bool} {m L:ℕ} {a g:ℝ} {b:Band}
    {d:Design K} {l:Layout L d}
def Chord (l:Layout L d) (ϖ:𝓞 K) (soft:Bool) (m:ℕ)
    (a:ℝ) (b:Band) (g:ℝ)
    (msg:α→d.M) (x:d.I→α→𝓞 K) (y z:α→𝓞 K) :=
  Lane.Upshot l ϖ soft m a b g
    (fun v=>u.hear (v ∘ msg)) (fun i=>u.hear (x i)) (u.hear y) (u.hear z)
variable {u} {msg:α→d.M} {x:d.I→α→𝓞 K} {y z:α→𝓞 K}
lemma Chord.routed
    (h:u.Chord l ϖ soft m a b g msg x y z)
    (hs:Scale m L a) :
    u.Routed soft m L a b b (exp (-g))
      (fun v:d.M→𝓞 K=>v ∘ msg) d.band x y :=
  ⟨hs,(exp_pos _).le,fun _ o base sensor =>
    Lane.Upshot.track h o ⟨base,fun _ supply s near =>
      (Routed.routing (hs.pos.trans_le hs.lower) o.pos s.pos near supply).elim
        (sensor _ s)⟩⟩
lemma Chord.tie
    (h:u.Chord l ϖ soft m a b g msg x y z)
    (c:u.R.Hue) (tie:∀ i,u.Frozen c (x i - d.goal i ∘ msg)) :
    u.Frozen c (y-z) :=
  (u.like ..).mp (Lane.Upshot.specialize h c (fun i=>(u.like ..).mpr (tie i)))
variable {u:Radio K S two α} {r:ℕ}
lemma Decoder.resolve (dec:u.Decoder ϖ r)
    (k:ℕ) (f:Fin L→α→𝓞 K) (boost:α→𝓞 K)
    (lift:∀ j a b,(2:𝓞 K)^k ∣ f j a - f j b→f j a=f j b)
    (z:Fin L→u.R.A)
    (pure:∀ j,Crown.Pure L (u.hear (f j)) (z j))
    (quiet:dec.hue.ink.On ((∑ j,(ϖ:K)^j.val•z j)+(2^(k*L):K)•u.hear boost)) :
    (∀ j,u.Frozen dec.hue (f j))∧u.Frozen dec.hue boost:=by
  let g := ∑ j,(ϖ:K)^j.val•z j
  let t:=(2^(k*L):K)•u.hear boost
  have lg:dec.layers.Level 0 g :=
    Stage.Layers.Level.sum (fun j _ =>
      (dec.decoding.power j.val ((pure j).level _ _ (dec.level_zero _))).lower (Nat.zero_le _))
  have lt:dec.layers.Level (L*(k*r)) t:=by
    rw [← mul_assoc,mul_comm L k]
    exact dec.level_two_pow (k*L) boost
  have paid:dec.layers.Level (L*(k*r)) g :=
    dec.decoding.transfer (Stage.Port.On.neg lt) lg (by
      rw [Stage.Hue.Like,sub_neg_eq_add];exact quiet)
  have hf j:u.Frozen dec.hue (f j) :=
    (dec.frozen_quiet _).mpr (dec.quiet_of_digit k _
      (dec.decoding.recover pure (fun _=>dec.level_zero _) paid j) (lift j))
  have hg:dec.hue.ink.On g :=
    Stage.Port.On.sum (fun j _ =>
      ((pure j).quiet _ ((u.frozen_oa ..).mp (hf j))).smul dec.hue.ideal.scalar _)
  change dec.hue.ink.On (g+t) at quiet
  have ht:dec.hue.ink.On t:=by simpa using quiet.sub hg
  refine ⟨hf,(u.frozen_oa ..).mpr ?_⟩
  have hb:=ht.smul dec.hue.ideal.scalar ((2:K)^(k*L))⁻¹
  dsimp only [t] at hb
  rwa [inv_smul_smul₀ (pow_ne_zero _ (by norm_num:(2:K)≠0))] at hb
lemma octave (c:Band) (h:2*c.a<c.b) :
    ∃ k:Band,k.Inside c∧2*k.a<k.b:=by
  obtain ⟨d,lo,hi⟩:=exists_between h
  obtain ⟨e,he,he'⟩:=exists_between (show c.a<d/2 by linarith)
  have pos:=c.pos.trans he
  exact ⟨⟨e,d,pos,by linarith⟩,⟨he,hi⟩,show 2*e<d by linarith⟩
variable [PrismAPI] {A B C:ℝ} {table:Responses K}
lemma Chord.collapse (dec:u.Decoder ϖ r)
    (h:u.Chord l ϖ soft m a b g msg x y z)
    (valid:l.Valid ϖ soft m a b g A B C table)
    (v:FinEmb K two)
    (installed:∀ i∈d.pad, ∃ c:Band,2*c.a<c.b ∧
      u.Tagged v c 1 (d.goal i ∘ msg))
    (tie:∀ i,u.Frozen dec.hue (x i - d.goal i ∘ msg))
    (gone:u.Frozen dec.hue z) :
    u.Frozen dec.hue msg ∧ ∀ i,u.Frozen dec.hue (x i):=by
  have pad (i):u.Frozen dec.hue ((d.goal - d.center) i ∘ msg):=by
    by_cases hi:i∈d.pad
    · obtain ⟨c,big,hc⟩:=installed i hi
      obtain ⟨j,hj,big⟩:=octave c big
      rw [dec.frozen_quiet]
      refine dec.pad (d.center i ∘ msg) _ (fun s=>valid.divisible i hi (msg s))
        (fun s=>(valid.gap i (msg s)).imp_right And.right) v j big ?_
      rw [show d.center i ∘ msg+(d.goal - d.center) i ∘ msg=d.goal i ∘ msg by ext;simp]
      exact fun F=>(u.tagged_iff ..).mp hc F j hj
    · have e s:=(valid.gap i s).resolve_right (fun hh=>hi hh.1)
      exact fun _ _ _=>(e _).trans (e _).symm
  have cmp i:dec.hue.Like (u.hear (x i)) (u.hear (d.center i ∘ msg)) :=
    ((u.like ..).mpr (tie i)).trans ((u.like ..).mpr (pad i))
  have hy:dec.hue.ink.On (u.hear y) :=
    ((u.like ..).mpr (h.tie dec.hue tie)).ink ((u.frozen_oa ..).mp gone)
  obtain ⟨front,pure,agreement⟩:=Lane.Upshot.decode h dec.hue cmp
  obtain ⟨hp,hb⟩:=dec.resolve l.k (fun j=>l.p j ∘ msg) (l.r ∘ msg)
    (fun j s t=>valid.lift j (msg s) (msg t)) front pure (agreement.symm.ink hy)
  have hm:u.Frozen dec.hue msg:=fun _ _ blind =>
    valid.injective (Prod.ext (hb blind)
      (Prod.ext (funext (fun j=>hp j blind)) (funext (fun i=>pad i blind))))
  exact ⟨hm,fun i s t blind=>by simpa [hm blind] using tie i blind⟩
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open OAI.NumberTheory.RankCircuits.Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
namespace Purchase
variable {γ:Type} {d:ℝ}
section Hot
variable (z:Desk P γ) (v:FinPlace F)
def Gift (t q:Test (ports S (some v)) γ) :=
  ∀ u,z.ctx.Q (some v) 0 (t+u+q)≤z.ctx.Q (some v) 0 (t+u)
variable {z v} {t q r:Test (ports S (some v)) γ}
lemma Gift.add (hq:Gift z v t q) (hr:Gift z v t r) :
    Gift z v t (q+r):=by
  intro u
  refine le_trans ?_ (hq u)
  rw [← add_assoc,add_assoc t u q]
  exact hr _
lemma Gift.sum {I:Type} {s:Finset I} {q:I→Test (ports S (some v)) γ}
    (h:∀ i,Gift z v t (q i)):Gift z v t (∑ i∈s,q i):=by
  classical
  induction s using Finset.induction with
  | empty=>intro;simp
  | insert _ _ ne ih=>rw [Finset.sum_insert ne];exact (h _).add ih
lemma Gift.of_le [Flow.Laws P.flow] (h:Gift z v t q) (e:r≤q) :
    Gift z v t r :=
  fun u=>(Flow.Ctx.Q_mono _ _ _ (add_le_add le_rfl e)).trans (h u)
lemma Gift.separate [Flow.Laws P.flow] {A:Type} {f:γ→A}
    (h:∀ a b,f a≠f b →
      ∃ q,Gift z v t q ∧ ¬ q.Agree d a b) :
    Gift z v t (Test.exact d f):=by
  have:=z.finite
  let I:={p:γ×γ // f p.1≠f p.2}
  choose q g bad using fun i:I=>h _ _ i.property
  let:=Fintype.ofFinite I
  refine (Gift.sum (s:=Finset.univ) g).of_le (Test.exact_le.mpr ?_)
  intro a b he
  by_contra ne
  exact bad ⟨(a,b),ne⟩ (he.of_le (Test.le_total q _))
lemma paid_gift [Flow.Laws P.flow] [Finite γ]
    {u:Radio K S v.1 γ} {anchor:ℝ}
    (hs:Sound z.ctx v 0 t anchor u.w)
    (hd:anchor≤d)
    {N:Type} {y:γ→N→𝓞 K}
    (hy:∀ n,u.Paid (d-anchor) (fun a=>y a n)) :
    Gift z v t (Test.exact d y):=by
  apply Gift.separate
  intro a b ne
  obtain ⟨n,hn⟩:=Function.ne_iff.mp ne
  obtain ⟨i,hi⟩:=not_forall.mp (mt Radio.coeff_ext hn)
  let f (a):=Radio.coeff i (y a n)
  have hprime:=v.1.property.one_lt
  obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (f a - f b).natAbs hprime
  let g a:=(f a:ZMod (v.1.val^k))
  let c:Band:=⟨1,v.1.val,one_pos,by exact_mod_cast hprime⟩
  refine ⟨Test.exact d g,fun r =>
    hs.add_digit r d Classical.ofNonempty c k f (one_mul _) hd
      ((u.paid_hit ..).mp (hy n) i _),fun e=>hk.not_ge ?_⟩
  have h:((v.1.val^k:ℕ):ℤ) ∣ f a - f b :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (by rw [Int.cast_sub];exact sub_eq_zero.mpr (e.eq le_rfl))
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hi))
    (by simpa using Int.natAbs_dvd_natAbs.mpr h)
end Hot
end Purchase
namespace Station
variable {y:Desk P β} {v:FinPlace F}
def Funded (s:Station K T y v) (t:Exact β) (σ anchor:ℝ) :=
  ∀ ⦃A:Type⦄ ⦃g:β→A⦄ ⦃d:ℝ⦄, Read.exact d g∈t →
    ∀ l:A→𝓞 K,s.u.Paid (σ*d-anchor) (l ∘ g ∘ s.sym)
end Station
namespace Purchase
open Filter
variable [Flow.Laws P.flow] [Probing P]
lemma free {y:Desk P β} {t:Exact β}
    {N:Type} {Y:β→N→𝓞 K} {d:ℝ}
    (h:∀ v (s:Station K T y v) (σ anchor:ℝ),
      0<σ→s.Funded t σ anchor →
        ∀ n,s.u.Paid (σ*d-anchor) (fun a=>Y (s.sym a) n)) :
    Free y t Y d:=by
  intro γ z f carry r hr
  have:=z.finite
  let t':=t.pull f+r
  refine (z.ctx.Q_mono _ _ (add_le_add (show r≤t' from Test.snd_le) le_rfl)).trans ?_
  refine le_trans ?_ (z.ctx.Q_mono _ _ (show t'≤r from Test.add_le.mpr ⟨hr,le_rfl⟩))
  let v:FinPlace F:=Classical.ofNonempty
  refine le_of_tendsto_of_tendsto (Probing.cold z.ctx v _ _) (Probing.cold z.ctx v _ _) ?_
  apply (eventually_gt_atTop 0).mono
  intro σ hσ
  apply div_le_div_of_nonneg_right _ hσ.le
  rw [smul_zero,Test.add_retime,Test.exact_retime,map_add,widen_exact]
  let q:Test (ports S (some v)) γ:=widen (t'.retime (σ * ·))
  let anchor:=min 0 (σ*d)
  obtain ⟨w,hs⟩:=Probing.sound z.ctx v 0 q anchor (fun _=>min_le_left ..)
  let s:Station K T y v :=
    { Sym:=γ
      w:=w
      pos:=hs.forward
      sym:=f
      carry:=(carry v).trans ((hs.carry ()).comp f) }
  have bill:s.Funded t σ anchor:=by
    intro A g e read l
    have rq:Read.exact (σ*e) (g ∘ f)∈q:=by
      apply Multiset.mem_map.mpr
      refine ⟨Read.exact _ _,Test.mem_retime.mpr ?_,rfl⟩
      exact ⟨_,Test.mem_add.mpr (.inl (Test.mem_pull.mpr ⟨_,read,rfl⟩)),rfl⟩
    exact (s.u.paid_hit ..).mpr fun i label =>
      hs.exact (Test.mem_add.mpr (.inl rq)) (fun v=>Radio.coeff i (l v)) label
  have e:Gift z v q (Test.exact (σ*d) (Y ∘ f)) :=
    paid_gift (u:=s.u) hs (min_le_right ..) (h _ s _ _ hσ bill)
  simpa only [add_zero] using e 0
end Purchase
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open OAI.NumberTheory.RankCircuits.Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
variable {ϖ:𝓞 K} [PrismAPI] [Laws P]
    {soft:Bool} {m L:ℕ} {a g:ℝ} {b:Band}
    {d:Design K} {l:Layout L d} {table:Responses K} {A C:ℝ}
lemma Games.works (games:Games K T P) (ι:K →+* F)
    (fuel:Crown.Fuel ϖ) (loc:Localized S ϖ)
    (hs:Scale m L a) (hA:32≤A) (hg:A≤g)
    (vocab:∀ addr:Address K,A≤addr.t→Token.Vocabulary A m L addr (table addr))
    (valid:l.Valid ϖ soft m a b g A fuel.B C table) :
    d.Works P ι soft m L a b g C:=by
  intro α N _ x msg X inj tags size
  obtain ⟨c⟩:=games x
  let input (n:N):Lane.Input d c.G.Ω :=
    ⟨fun t=>msg (c.base t) n,fun i t=>X i (c.base t) n,fun i t=>size i _ n⟩
  have hl:=hs.pos.trans_le hs.lower
  have deg:0<Module.finrank ℚ K:=Module.finrank_pos
  obtain ⟨β,y,r,U,k,task,see⟩:=c.lanes (fun n =>
    Lane.perturb c.G fuel hs hA hg vocab valid (input n)) (by positivity)
  choose tape cube result using task
  let prev:=c.base ∘ r
  let Y t n:=tape n false (r t)
  let Z t n:=tape n true (r t)
  have played (v) (s:Station K T y v) (n:N) :
      s.u.Chord l ϖ soft m a b g (fun t=>msg (prev (s.sym t)) n)
        (fun i t=>X i (prev (s.sym t)) n)
        (fun t=>Y (s.sym t) n) (fun t=>Z (s.sym t) n):=by
    obtain ⟨root,mem⟩:=see n v s
    exact result n _ mem
  have routed v s n:=(played v s n).routed hs
  refine ⟨β,y,prev,Y,Z,k.upgrade, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine tag_home (T:=T) (fun v => ?_)
    let s:=Station.home K T y v
    exact (routed v s n).tag (fun i=>(s.post k.carry).tagged (tags i n))
  · intro t n;simpa [Y,Lane.targetWidth] using cube n false (r t)
  · intro t n;simpa [Z,Lane.targetWidth] using cube n true (r t)
  · intro mode
    refine Purchase.free (T:=T) ?_
    intro v s σ anchor hσ funded n
    simp only [Design.sends,Test.add_pull,Test.sum_pull,Test.exact_pull] at funded
    refine (routed v s n).paid mode hσ.le _ _ ?_ ?_
    · intro f
      exact funded (g:=msg ∘ prev) (by simp) (fun a=>f (a n))
    · intro i
      exact funded (g:=X i ∘ prev) (Test.mem_add.mpr (.inr
        (Test.mem_sum.mpr ⟨i,Finset.mem_univ i,by simp⟩))) (fun a=>a n)
  · intro z hz tie installed
    constructor
    · apply vanish_of (K:=K) (T:=T)
      intro v s t t' blind
      exact funext fun n=>(played v (s.post hz) n).tie s.u.zero
        (fun i=>(s.vanish (tie i) s.u.zero).comp (fun a=>a n)) blind
    · intro gone
      apply k.e_zero loc hz
      intro v s _ dec
      have both n:=(played _ (s.post hz) n).collapse dec valid (v.comp ι)
        (fun i hi=>by
          obtain ⟨c,hc,t⟩:=installed i hi n
          exact ⟨c,hc,s.tagged t⟩)
        (fun i=>(s.vanish (tie i) dec.hue).comp (fun a=>a n))
        ((s.vanish gone dec.hue).comp (fun a=>a n))
      intro t t' blind
      exact inj (Prod.ext
        (funext fun n=>(both n).1 blind)
        (funext fun i=>funext fun n=>(both n).2 i blind))
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open NumberField Encoder Real
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
  (u:Radio K S p α)
variable {ϖ:𝓞 K} {m L:ℕ} {a ε:ℝ} {b c:Band}
open Crown.Fuel (seedPrecision)
def Seeded (ϖ:𝓞 K) (m:ℕ) (ε:ℝ)
    (x msg:Fin L→α→𝓞 K) (y:α→𝓞 K) :=
  Crown.Prefix m (seedPrecision ε) (ϖ:K) (fun _=>1)
    (fun i=>u.hear (x i)) (fun i=>u.hear (msg i)) (u.hear y)
lemma seed_slack (ha:0<a) (fb:Fit a b) (fc:Fit a c)
    (hε:0<ε) (h1:ε≤1) (lo:c.a+ε*a≤b.a) (hi:b.b+ε*a≤c.b)
    {w:ℝ} (hw:0<w) (h : |log w| ≤ exp (-4*seedPrecision ε)) :
    (b.scale w).Inside c∧w*(a*c.mu)≤a*c.mu+ε:=by
  have near:=h.trans (Crown.Fuel.seed_small hε h1)
  have e : |w-1| ≤ ε/4:=by
    have lt:=log_le_sub_one_of_pos hw
    have gt:=log_le_sub_one_of_pos (inv_pos.mpr hw)
    rw [log_inv] at gt
    (have u:=mul_le_mul_of_nonneg_right gt hw.le;rw [sub_mul,inv_mul_cancel₀ hw.ne'] at u;have v:=mul_le_mul_of_nonneg_right (abs_le.mp near).2 hw.le;have b:w≤2:=(by linarith [mul_le_mul_of_nonneg_right h1 hw.le]);rw [abs_le];constructor <;>linarith [abs_le.mp near,mul_le_mul_of_nonneg_left b hε.le])
  constructor
  · rw [Band.Inside,b.a_scale hw,b.b_scale hw]
    constructor <;> (simp only [abs_le,abs_lt] at *; nlinarith [b.lt,b.pos,fb.upper])
  · have:a*c.mu≤2:=by (unfold Band.mu;have v:=c.pos;have z:=c.pos.trans c.lt;rw [mul_sub,←div_eq_mul_inv];linarith [(div_le_iff₀ v).mpr (show a≤2*c.a by linarith [fc.lower]),mul_pos ha (inv_pos.mpr z)])
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp e).2 (mul_pos ha c.mu_pos).le,mul_le_mul_of_nonneg_right this hε.le]
variable {u} {x msg:Fin L→α→𝓞 K} {y:α→𝓞 K}
lemma Seeded.routed (h:u.Seeded ϖ m ε x msg y)
    (hs:Scale m L a) (fb:Fit a b) (fc:Fit a c)
    (hε:0<ε) (h1:ε≤1) (lo:c.a+ε*a≤b.a) (hi:b.b+ε*a≤c.b) :
    u.Routed true m L a b c ε msg (fun _=>c) x y :=
  ⟨hs,hε.le,fun T o hm sensor =>
    Crown.Prefix.track h T o (by
      intro i s near
      refine (Routed.routing (slot:=1) (hs.pos.trans_le hs.lower) o.pos s.pos
        (by simpa using near) ?_).elim (sensor i s)
      intro w hw small
      exact (seed_slack hs.freq fb fc hε h1 lo hi hw (by simpa using small)).imp_right
        (fun g _=>g)) hm⟩
lemma Seeded.collapse {u:Radio K S two α} {r:ℕ} (d:u.Decoder ϖ r)
    (h:u.Seeded ϖ m ε x msg y)
    (tie:∀ i,u.Frozen d.hue (x i - msg i)) (gone:u.Frozen d.hue y)
    (i:Fin L) :
    u.Frozen d.hue (msg i)∧u.Frozen d.hue (x i):=by
  have e:d.hue.Like (u.hear y) 0:=by
    rw [Stage.Hue.Like,sub_zero]
    exact (u.frozen_oa _ _).mp gone
  have key:u.Frozen d.hue (msg i):=by
    rw [d.frozen_quiet]
    refine d.quiet_of_level _ fun n=>Crown.Prefix.decode h d.decoding
      (fun j=>by simp only [one_smul];exact (u.like ..).mpr (tie j))
      (fun _=>d.level_zero _) e (Stage.Port.On.zero) i
  refine ⟨key,fun a b blind => ?_⟩
  simpa [key blind] using tie i blind
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder Spectrum NumberField
open OAI.NumberTheory.RankCircuits.Flow (Test Read)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S:Scene} {T:Tripods S} {P:Setup F S} {α β:Type}
variable {ϖ:𝓞 K} [PrismAPI] [Laws P]
lemma Games.seed (games:Games K T P) (ι:K →+* F)
    (fuel:Crown.Fuel ϖ) {D:ℝ} (hD:fuel.B≤D) (loc:Localized S ϖ) :
    SeedGate P ι D:=by
  intro m L a hs b c fb fc ε hε h1 lo hi α N _ x X R inj tags w _ cx cr
  obtain ⟨g⟩:=games x
  let input (S:α→N→Fin L→𝓞 K) (n:N) (i:Fin L) :=
    fun t=>S (g.base t) n i
  have hl:=hs.pos.trans_le hs.lower
  obtain ⟨β,y,r,U,k,task,see⟩:=g.lanes (fun n:N =>
    fuel.seed g.G hs hε h1 hD (x:=input X n) (p:=input R n)
      (fun _ _=>cx _ _ _) (fun _ _=>cr _ _ _)) (mul_pos (by positivity) hε)
  choose tape cube result using task
  let prev:=g.base ∘ r
  let Y t n:=tape n (r t)
  have played (v) (s:Station K T y v) (n:N) :
      s.u.Seeded ϖ m ε (fun i t=>X (prev (s.sym t)) n i)
        (fun i t=>R (prev (s.sym t)) n i) (fun t=>Y (s.sym t) n):=by
    obtain ⟨root,mem⟩:=see n v s
    exact result n _ mem
  have routed v s n:=(played v s n).routed hs fb fc hε h1 lo hi
  refine ⟨β,y,prev,Y,k.upgrade, ?_,fun t n=>cube n (r t), ?_, ?_⟩
  · intro n
    refine tag_home (T:=T) (fun v => ?_)
    let s:=Station.home K T y v
    exact (routed v s n).tag (fun i=>(s.post k.carry).tagged (tags n i))
  · refine Purchase.free (T:=T) ?_
    intro v s σ anchor hσ funded n
    refine (routed v s n).paid rfl hσ.le _ _ ?_ ?_
    · intro i
      exact funded (g:=R ∘ prev) (by simp) (fun a=>a n i)
    · intro i
      exact funded (g:=X ∘ prev) (by simp) (fun a=>a n i)
  · intro z hz tie gone
    apply k.e_zero loc hz
    intro v s _ dec
    have both n:=(played _ (s.post hz) n).collapse dec
      (fun i=>(s.vanish tie dec.hue).comp (fun a=>a n i))
      ((s.vanish gone dec.hue).comp (fun a=>a n))
    intro t t' blind
    exact inj (Prod.ext
      (funext fun n=>funext fun i=>(both n i).2 blind)
      (funext fun n=>funext fun i=>(both n i).1 blind))
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Encoder NumberField
def ConsoleSupply:Prop :=
  ∀ (F:Type) [Field F] [NumberField F] (S:Scene) (T:Tripods S)
    (P:Setup F S) [Laws P]
    (K:Type) [Field K] [NumberField K] [IsGalois ℚ K],
      Games K T P
lemma transmission [PrismAPI] (local_:Local)
    (digits:DigitSupply) (layouts:Layouts) (games:ConsoleSupply) :
    ∃ C:ℝ,1≤C ∧
      ∀ (F:Type) [Field F] [NumberField F]
        (S:Scene),Tripods S →
          ∀ P:Setup F S,Laws P→Engines P C:=by
  obtain ⟨C₀,_,fuel⟩:=fuel_supply digits
  have hA:=Token.reserve_big C₀
  obtain ⟨C,hC,get⟩:=layouts (Token.reserve C₀) (by linarith)
  refine ⟨C,by linarith, ?_⟩
  intro F _ _ S T P laws K _ _ _ _ ι
  obtain ⟨focus,_,wide⟩:=fuel K
  obtain ⟨ϖ,r,hr,layers⟩:=local_ K
  have loc:Localized S ϖ:=by
    intro _ _ u
    exact ⟨r,⟨⟨(layers u.w u.pos).some,hr⟩⟩⟩
  have play:Games K T P:=games F S T P K
  obtain ⟨f⟩:=Crown.fuel ϖ wide
  obtain ⟨D,hD,supply⟩:=get K ϖ f.B f.big
  refine ⟨D,f.big.trans hD,play.seed ι f hD loc,?_⟩
  intro soft m L a hs g hg
  obtain ⟨table,vocab⟩:=Token.responses focus le_rfl hs.pos hs.lower hs.upper
  obtain ⟨U,hU,event⟩:=supply soft m L a hs g hg table
  refine ⟨U,hU,fun w=>(event w).mono ?_⟩
  intro v hv b fit
  obtain ⟨d,good,lo,hi,size,l,valid⟩:=hv b fit
  exact ⟨d,good,play.works ι f loc hs hA (hC.trans hg) vocab valid,lo,hi,size⟩
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Encoder
lemma gates [PrismAPI] (layers:Local) (digits:DigitSupply)
    (layouts:Layouts):GateStep:=by
  have games:ConsoleSupply:=by
    intro F _ _ S T P _ K _ _ _
    exact Console.supply K T P
  obtain ⟨C,hC,h⟩:=transmission layers digits layouts games
  exact ⟨C,hC,fun F _ _ _=>h F⟩
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
open OAI.NumberTheory.RFS
open Set
variable {α β:Type*} {r:TapeBits→α} {s:TapeBits→β}
variable {I J:Set ℕ}
lemma DependsOn.map (h:DependsOn r I) (f:α→β) :
    DependsOn (fun x=>f (r x)) I:=fun _ _ e=>congrArg f (h e)
lemma DependsOn.prod (h:DependsOn r I) (k:DependsOn s I) :
    DependsOn (fun x=>(r x,s x)) I:=fun _ _ e=>Prod.ext (h e) (k e)
lemma DependsOn.rename (h:DependsOn r I) (f:ℕ→ℕ) :
    DependsOn (fun x=>r (x ∘ f)) (f '' I) :=
  fun _ _ e=>h (fun i hi=>e _ ⟨i,hi,rfl⟩)
lemma DependsOn.inter (h:DependsOn r I) (k:DependsOn r J) :
    DependsOn r (I ∩ J):=by
  classical
  intro x y e
  let z:TapeBits:=fun i=>if i∈I then x i else y i
  have zx:r z=r x:=h fun _ hi=>ite_eq_left hi
  refine zx.symm.trans (k fun i hi => ?_)
  by_cases hi':i∈I
  · exact (ite_eq_left hi').trans (e i ⟨hi',hi⟩)
  · exact ite_eq_right hi'
lemma OAI.NumberTheory.RFS.Based.inter {f:TapeBits→TapeBits} (h:Based f I) (k:Based f J) :
    Based f (I ∩ J) where
  out w i hi:=by
    by_cases hi':i∈I
    · exact k.out w (fun hj=>hi ⟨hi',hj⟩)
    · exact h.out w hi'
  agree _ _ e i hi:=DependsOn.inter (r:=fun x=>f x i)
    (fun _ _ e'=>h.agree e' i hi.1) (fun _ _ e'=>k.agree e' i hi.2) e
lemma OAI.NumberTheory.RFS.exists_min_bits {P:Set ℕ→Prop} (h:∃ B:Finset ℕ,P B)
    (inter:∀ ⦃I J⦄, P I→P J→P (I ∩ J)) :
    ∃ B:Finset ℕ,P B ∧ ∀ I,P I → ↑B ⊆ I:=by
  classical
  obtain ⟨B,hB,hmin⟩:=WellFounded.has_min wellFounded_lt
    {B:Finset ℕ | P B} h
  refine ⟨B,hB,fun I hI => ?_⟩
  let J:=((B:Set ℕ) ∩ I)
  have fin:J.Finite:=B.finite_toSet.inter_of_left I
  have hj:P fin.toFinset:=by rw [fin.coe_toFinset];exact inter hB hI
  have eq:fin.toFinset=B:=by
    have sub:fin.toFinset≤B:=fun _ hi=>(fin.mem_toFinset.mp hi).1
    exact sub.eq_or_lt.resolve_right (hmin _ hj)
  exact fun i hi=>(fin.mem_toFinset.mp (by rwa [eq])).2
namespace OAI.NumberTheory.RFS
namespace Local
lemma minimal (h:Local r) :
    ∃ B:Finset ℕ,DependsOn r B ∧ ∀ I,DependsOn r I → ↑B ⊆ I :=
  exists_min_bits h fun _ _=>DependsOn.inter
lemma shrink (h:Local r) (k:DependsOn r I) :
    ∃ B:Finset ℕ,DependsOn r B ∧ ↑B ⊆ I:=by
  obtain ⟨B,hB,hmin⟩:=h.minimal
  exact ⟨B,hB,hmin I k⟩
lemma const (a:α):Local (fun _=>a):=⟨∅, fun _ _ _=>rfl⟩
lemma map (h:Local r) (f:α→β):Local (fun x=>f (r x)):=by
  obtain ⟨_,h⟩:=h
  exact ⟨_,h.map f⟩
lemma prod (h:Local r) (k:Local s):Local (fun x=>(r x,s x)):=by
  obtain ⟨I,h⟩:=h
  obtain ⟨J,k⟩:=k
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact (h.mono subset_union_left).prod (k.mono subset_union_right)
lemma rename (h:Local r) (f:ℕ→ℕ):Local (fun x=>r (x ∘ f)):=by
  obtain ⟨I,h⟩:=h
  exact ⟨I.image f,by rw [Finset.coe_image];exact h.rename _⟩
lemma pi [Finite α] {γ:α→Type*} {f:∀ i,TapeBits→γ i} (h:∀ i,Local (f i)) :
    Local (fun x i=>f i x):=by
  have:=Fintype.ofFinite α
  choose I hI using h
  exact ⟨Finset.univ.biUnion I,fun _ _ e=>funext fun i =>
    hI i fun j hj=>e j (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩)⟩
lemma gate (h:Local r) (g:Gate):Local (fun x=>r (g x)):=by
  obtain ⟨I,h⟩:=h
  obtain ⟨J,k⟩:=g.finite
  refine ⟨I ∪ J, ?_⟩
  rw [Finset.coe_union]
  exact fun _ _ e=>h.mono subset_union_left ((k.mono subset_union_right).agree e)
end Local
end OAI.NumberTheory.RFS
lemma DependsOn.gate {g:Gate} (h:DependsOn r I) (k:g.On I) :
    DependsOn (fun x=>r (g x)) I :=
  fun _ _ e=>h (k.agree e)
lemma OAI.NumberTheory.RFS.Based.disjoint {f:TapeBits→TapeBits} (h:Based f I) (k:Disjoint I J)
    (x:TapeBits):Agree J (f x) x :=
  fun _ hi=>h.out x (fun e=>disjoint_left.mp k e hi)
lemma DependsOn.gate_eq {g:Gate} (h:DependsOn r I) (k:g.On J)
    (d:Disjoint I J) (x:TapeBits):r (g x)=r x :=
  h (k.disjoint d.symm x)
namespace OAI.NumberTheory.RFS
namespace Gate
lemma minimal (g:Gate) :
    ∃ B:Finset ℕ,g.On B ∧ ∀ I,g.On I → ↑B ⊆ I :=
  exists_min_bits g.finite fun _ _=>Based.inter
def bits (g:Gate):=g.minimal.choose
lemma on_bits (g:Gate):g.On g.bits:=g.minimal.choose_spec.1
lemma on_iff (g:Gate):g.On I↔(g.bits:Set ℕ) ⊆ I :=
  ⟨g.minimal.choose_spec.2 I,g.on_bits.mono⟩
lemma On.mono {g:Gate} (h:g.On I) (k:I ⊆ J):g.On J:=Based.mono h k
lemma On.commute {g h:Gate} (a:g.On I) (b:h.On J) (d:Disjoint I J) :
    Commute g h:=by
  refine ext fun x => ?_
  funext i
  rw [mul_apply,mul_apply]
  by_cases hi:i∈I
  · exact (a.agree (b.disjoint d.symm x) i hi).trans (b.disjoint d.symm _ i hi).symm
  · rw [a.out _ hi]
    by_cases hj:i∈J
    · exact (b.agree (a.disjoint d x) i hj).symm
    · rw [b.out _ hj,b.out _ hj,a.out _ hi]
end Gate
namespace Reg
variable (q:Reg α) {g:Gate}
lemma factor {f:TapeBits→β} (h:DependsOn f q.bits):∃ F:α→β,f=F ∘ q :=
  ⟨fun a=>f (q.put default a),funext fun _=>h (q.eq_iff.mp (q.put_apply ..).symm)⟩
lemma exists_gate (h:g.On q.bits):∃ p,q.gate p=g:=by
  obtain ⟨f,e⟩:=q.factor (q.dep.gate h)
  have onto:=q.surjective.comp g.perm.surjective
  change Function.Surjective (fun x=>q (g x)) at onto
  rw [e] at onto
  have:=q.finite
  let p:=Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto.of_comp)
  refine ⟨p,Gate.ext fun x=>q.eq_of_eq_and_out ?_ ?_⟩
  · rw [gate_apply];exact (congrFun e x).symm
  · intro i hi;rw [(q.gate_on p).out _ hi,h.out _ hi]
def lower (h:g.On q.bits):Equiv.Perm α:=(q.exists_gate h).choose
@[simp] lemma gate_lower (h:g.On q.bits):q.gate (q.lower h)=g :=
  (q.exists_gate h).choose_spec
lemma lower_apply (h:g.On q.bits) (x:TapeBits):q.lower h (q x)=q (g x):=by
  rw [← gate_apply,gate_lower]
end Reg
instance gate_finite (B:Finset ℕ):Finite {g:Gate // g.On B}:=by
  refine Finite.of_injective (fun g=>(Reg.raw B).lower g.prop) fun x y e => ?_
  apply Subtype.ext
  exact ((Reg.raw B).gate_lower x.prop).symm.trans
    ((congrArg (Reg.raw B).gate e).trans ((Reg.raw B).gate_lower y.prop))
instance:Countable Gate:=by
  refine Function.Surjective.countable (f:=fun p:(B:Finset ℕ) × {g:Gate // g.On B} =>
    (p.2:Gate)) ?_
  intro g
  obtain ⟨B,h⟩:=g.finite
  exact ⟨⟨B,g,h⟩,rfl⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Function Filter Topology
variable {α β:Type*}
section Frac
lemma frac_equiv (e:α ≃ β) (p:β→Prop):frac (fun x=>p (e x))=frac p:=by
  unfold frac
  rw [Nat.card_congr e,Nat.card_congr (e.subtypeEquiv (q:=p) fun _=>Iff.rfl)]
lemma frac_nonneg (p:α→Prop):0≤frac p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
@[simp] lemma frac_false:frac (fun _:α=>False)=0:=by simp [frac]
lemma frac_card [Fintype α] (p:α→Prop) [DecidablePred p] :
    frac p=(Finset.univ.filter p).card/(Fintype.card α:ℝ):=by
  simp [frac,Nat.card_eq_fintype_card,Fintype.card_subtype]
lemma frac_sum [Fintype α] (p:α→Prop) [DecidablePred p] :
    frac p = ∑ x,(if p x then 1 else 0)/(Nat.card α:ℝ):=by
  rw [frac_card, ← Finset.sum_div,Finset.sum_boole,Nat.card_eq_fintype_card]
variable [Finite α]
lemma frac_mono {p q:α→Prop} (h:∀ x,p x→q x):frac p≤frac q:=by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (Set.inclusion h) (Set.inclusion_injective _))) (Nat.cast_nonneg _)
@[simp] lemma frac_true [Nonempty α]:frac (fun _:α=>True)=1:=by
  classical
  let:=Fintype.ofFinite α
  simp [frac_card,Fintype.card_ne_zero]
lemma frac_le_one [Nonempty α] (p:α→Prop):frac p≤1 :=
  (frac_mono (q:=fun _=>True) (fun _ _=>trivial)).trans_eq frac_true
lemma frac_or {p q:α→Prop} (h:∀ x,p x → ¬ q x) :
    frac (fun x=>p x∨q x)=frac p+frac q:=by
  classical
  let:=Fintype.ofFinite α
  rw [frac_sum,frac_sum,frac_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp:p x
  · simp [hp,h x hp]
  · simp [hp]
end Frac
private def cylinder (p:TapeBits→Prop) (I:Finset ℕ) :=
  frac (fun x:I→Bool=>p (truncBits x))
variable {p q:TapeBits→Prop}
private lemma tendsto_prob (p:TapeBits→Prop) :
    Tendsto (cylinder p) (Ultrafilter.of atTop).toFilter (𝓝 (prob p)):=by
  apply tendsto_nhds_limUnder
  have h:Set.Icc 0 1∈(Ultrafilter.of atTop).map (cylinder p):=by
    change ∀ᶠ I in (Ultrafilter.of atTop).toFilter,cylinder p I∈Set.Icc 0 1
    exact .of_forall fun _=>⟨frac_nonneg _,frac_le_one _⟩
  obtain ⟨x, -, k⟩:=isCompact_Icc.ultrafilter_le_nhds' _ h
  exact ⟨x,k⟩
lemma prob_congr (h:∀ w,p w↔q w):prob p=prob q :=
  congrArg prob (funext fun x=>propext (h x))
@[simp] lemma prob_true:prob (fun _=>True)=1 :=
  tendsto_nhds_unique (tendsto_prob _)
    (tendsto_const_nhds.congr' (.of_forall fun _=>frac_true.symm))
@[simp] lemma prob_false:prob (fun _=>False)=0 :=
  tendsto_nhds_unique (tendsto_prob _)
    (tendsto_const_nhds.congr' (.of_forall fun _=>frac_false.symm))
lemma prob_mono (h:∀ w,p w→q w):prob p≤prob q :=
  le_of_tendsto_of_tendsto' (tendsto_prob p) (tendsto_prob q)
    fun _=>frac_mono fun _=>h _
lemma prob_nonneg (p:TapeBits→Prop):0≤prob p :=
  prob_false ▸ prob_mono (fun _=>False.elim)
lemma prob_or (h:∀ w,p w → ¬ q w) :
    prob (fun w=>p w∨q w)=prob p+prob q :=
  tendsto_nhds_unique (tendsto_prob _)
    (((tendsto_prob p).add (tendsto_prob q)).congr' (.of_forall fun _ =>
      (frac_or (fun _=>h _)).symm))
lemma prob_split (p q:TapeBits→Prop) :
    prob (fun w=>p w∧q w)+prob (fun w=>p w ∧ ¬ q w)=prob p:=by
  rw [← prob_or (fun _ a b=>b.2 a.2)]
  exact prob_congr fun w=>by by_cases q w <;> simp [*]
lemma prob_not (p:TapeBits→Prop):prob (fun w=>¬ p w)=1 - prob p:=by
  rw [eq_sub_iff_add_eq, ← prob_or (fun _ h=>h), ← prob_true]
  exact prob_congr fun _=>iff_true_intro (not_or_of_imp (fun h=>h))
lemma prob_or_le (p q:TapeBits→Prop) :
    prob (fun w=>p w∨q w)≤prob p+prob q:=by
  rw [← prob_split (fun w=>p w∨q w) p]
  exact add_le_add (prob_mono fun _ h=>h.2) (prob_mono fun _ h=>h.1.resolve_left h.2)
lemma prob_exists_finset (s:Finset α) (p:α→TapeBits→Prop)
    (h:∀ i∈s, ∀ j∈s, ∀ w,p i w→p j w→i=j) :
    prob (fun w=>∃ i∈s,p i w) = ∑ i∈s,prob (p i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih =>
      simp only [Finset.mem_insert,exists_eq_or_imp,Finset.sum_insert hi] at *
      rw [prob_or,ih]
      · exact fun _ hj _ hk=>h _ (.inr hj) _ (.inr hk)
      · rintro w hw ⟨j,hj,hjw⟩
        exact hi (h j (.inr hj) i (.inl rfl) w hjw hw ▸ hj)
lemma prob_exists [Fintype α] (p:α→TapeBits→Prop)
    (h:∀ i j w,p i w→p j w→i=j) :
    prob (fun w=>∃ i,p i w) = ∑ i,prob (p i):=by
  simpa using prob_exists_finset Finset.univ p fun _ _ _ _=>h _ _
lemma prob_exists_finset_le (s:Finset α) (p:α→TapeBits→Prop) :
    prob (fun w=>∃ i∈s,p i w) ≤ ∑ i∈s,prob (p i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih =>
      simp only [Finset.mem_insert,exists_eq_or_imp,Finset.sum_insert hi]
      exact (prob_or_le ..).trans (add_le_add le_rfl ih)
lemma prob_exists_le [Fintype α] (p:α→TapeBits→Prop) :
    prob (fun w=>∃ i,p i w) ≤ ∑ i,prob (p i):=by
  simpa using prob_exists_finset_le Finset.univ p
lemma prob_partition [Fintype α] (r:TapeBits→α) (p:α→TapeBits→Prop) :
    prob (fun w=>p (r w) w) = ∑ a,prob (fun w=>r w=a∧p a w):=by
  rw [← prob_exists _ (fun _ _ _ h k=>h.1.symm.trans k.1)]
  simp
lemma Reg.raw_truncBits {I:Finset ℕ} (x:I→Bool) :
    raw I (truncBits x)=x :=
  funext fun i=>dite_eq_left i.property
lemma Gate.apply_truncBits {I:Finset ℕ} {g:Gate} (h:g.On I) (x:I→Bool) :
    g (truncBits x)=truncBits ((Reg.raw I).lower h x):=by
  refine (Reg.raw I).eq_of_eq_and_out ?_ ?_
  · rw [Reg.raw_truncBits, ← Reg.lower_apply (Reg.raw I) h,Reg.raw_truncBits]
  · intro i hi
    rw [h.out _ hi]
    change i∉I at hi
    simp [truncBits,hi]
lemma prob_gate (p:TapeBits→Prop) (g:Gate) :
    prob (fun w=>p (g w))=prob p:=by
  refine tendsto_nhds_unique ((tendsto_prob _).congr' ?_) (tendsto_prob p)
  apply Ultrafilter.of_le atTop
  filter_upwards [eventually_ge_atTop g.bits] with I hI
  have h:=g.on_bits.mono (Finset.coe_subset.mpr hI)
  unfold cylinder
  simp_rw [Gate.apply_truncBits h]
  exact frac_equiv _ (fun x=>p (truncBits x))
lemma prob_gate_congr (g:Gate) (h:∀ w,p (g w)↔q w):prob p=prob q :=
  (prob_gate p g).symm.trans (prob_congr h)
lemma prob_uniform_of_symm [Finite α] (r:TapeBits→α) (p:TapeBits→Prop)
    (h:∀ a b,prob (fun w=>r w=a∧p w)=prob (fun w=>r w=b∧p w))
    (a:α) :
    prob (fun w=>r w=a∧p w)=(Nat.card α:ℝ)⁻¹*prob p:=by
  let:=Fintype.ofFinite α
  have:Nonempty α:=⟨a⟩
  rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      prob_partition r (fun _=>p)]
  rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ _=>h _ _
lemma prob_frac_mul [Finite α] (r:TapeBits→α) (p:TapeBits→Prop)
    (h:∀ a,prob (fun w=>r w=a∧p w)=(Nat.card α:ℝ)⁻¹*prob p)
    (q:α→Prop) :
    prob (fun w=>q (r w)∧p w)=frac q*prob p:=by
  classical
  let:=Fintype.ofFinite α
  rw [prob_partition r (fun a w=>q a∧p w),frac_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha:q a <;> simp [ha,h]
lemma Balanced.prob_eq_frac {r:TapeBits→α} (h:Balanced r) (q:α→Prop) :
    prob (fun w=>q (r w))=frac q:=by
  have:=h.finite
  simpa using prob_frac_mul r (fun _=>True) (by simp [h.prob_eq]) q
lemma Reg.prob_eq_and (r:Reg α) (hp:DependsOn p (r.bits:Set ℕ)ᶜ) (a:α) :
    prob (fun w=>r w=a∧p w)=(Nat.card α:ℝ)⁻¹*prob p:=by
  classical
  have:=r.finite
  refine prob_uniform_of_symm r p (fun a b =>
    prob_gate_congr (r.gate (Equiv.swap b a)) fun w => ?_) a
  rw [hp.gate_eq (r.gate_on _) disjoint_compl_left,gate_apply,
    ← Equiv.eq_symm_apply]
  simp
lemma Reg.balanced (r:Reg α):Balanced r where
  isLocal:=r.isLocal
  finite:=r.finite
  prob_eq a:=by simpa using r.prob_eq_and (p:=fun _=>True) (fun _ _ _=>rfl) a
lemma prob_and_disjoint {I J:Set ℕ} (lp:Local p) (hp:DependsOn p I)
    (hq:DependsOn q J) (d:Disjoint I J) :
    prob (fun w=>p w∧q w)=prob p*prob q:=by
  obtain ⟨B,hB,bi⟩:=lp.shrink hp
  obtain ⟨P,rfl⟩:=(Reg.raw B).factor hB
  unfold Function.comp
  rw [prob_frac_mul _ _ ((Reg.raw B).prob_eq_and
    (hq.mono (fun _ hj hb=>Set.disjoint_left.mp d (bi hb) hj))) P,
    (Reg.raw B).balanced.prob_eq_frac P]
lemma prob_rename (h:Local p) (e:ℕ ↪ ℕ) :
    prob (fun w=>p (w ∘ e))=prob p:=by
  obtain ⟨B,hB⟩:=h
  obtain ⟨P,rfl⟩:=(Reg.raw B).factor hB
  exact (((Reg.raw B).rename e).balanced.prob_eq_frac P).trans
    ((Reg.raw B).balanced.prob_eq_frac P).symm
lemma prob_trunc {I:Finset ℕ} (h:DependsOn p I) :
    prob p=frac (fun x:I→Bool=>p (truncBits x)):=by
  rw [← (Reg.raw I).balanced.prob_eq_frac]
  exact prob_congr fun _=>(h ((Reg.raw I).eq_iff.mp (Reg.raw_truncBits _).symm)).to_iff
lemma prob_trunc_card {I:Finset ℕ} (h:DependsOn p I) :
    prob p*2^I.card=Nat.card {x:I→Bool // p (truncBits x)}:=by
  rw [prob_trunc h,frac,(Reg.raw I).card_eq,Reg.raw_bits,Nat.cast_pow,Nat.cast_ofNat]
  exact div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)
lemma prob_pos_iff (h:Local p):0<prob p ↔ ∃ w,p w:=by
  obtain ⟨B,hB⟩:=h
  obtain ⟨P,rfl⟩:=(Reg.raw B).factor hB
  unfold Function.comp
  rw [(Reg.raw B).balanced.prob_eq_frac P,frac,
    div_pos_iff_of_pos_right (Nat.cast_pos.mpr Nat.card_pos),
    Nat.cast_pos,Nat.card_pos_iff,and_iff_left (inferInstanceAs (Finite _)),
    nonempty_subtype,(Reg.raw B).surjective.exists]
lemma prob_zero_iff (h:Local p):prob p=0 ↔ ∀ w, ¬ p w:=by
  rw [← not_exists, ← prob_pos_iff h,not_lt]
  exact ⟨le_of_eq,fun k=>k.antisymm (prob_nonneg p)⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
variable {α β:Type*} {I J:Set ℕ} {r s:TapeBits→α}
lemma exists_gate_on_of_law
    (lr:Local r) (ls:Local s) (dr:DependsOn r I) (ds:DependsOn s I)
    (h:∀ a,prob (fun w=>r w=a)=prob (fun w=>s w=a)) :
    ∃ g:Gate,g.On I ∧ ∀ w,r (g w)=s w:=by
  obtain ⟨B,d,bi⟩:=(lr.prod ls).shrink (dr.prod ds)
  let q:=Reg.raw B
  obtain ⟨u,he⟩:=q.factor d
  let R:=fun b=>(u b).1
  let S:=fun b=>(u b).2
  have er (w):r w=R (q w):=congrArg Prod.fst (congrFun he w)
  have es (w):s w=S (q w):=congrArg Prod.snd (congrFun he w)
  have card (a):Nat.card {b // S b=a}=Nat.card {b // R b=a}:=by
    specialize h a
    simp_rw [er,es] at h
    rw [q.balanced.prob_eq_frac (fun b=>R b=a),
      q.balanced.prob_eq_frac (fun b=>S b=a),frac,frac,
      div_left_inj' (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
    exact Nat.cast_injective h.symm
  let e:=fun a=>(Finite.card_eq.mp (card a)).some
  refine ⟨q.gate (Equiv.ofFiberEquiv e),(q.gate_on _).mono bi,fun w => ?_⟩
  rw [er,es,Reg.gate_apply,Equiv.ofFiberEquiv_map e]
lemma exists_gate_of_law (lr:Local r) (ls:Local s)
    (h:∀ a,prob (fun w=>r w=a)=prob (fun w=>s w=a)) :
    ∃ g:Gate, ∀ w,r (g w)=s w:=by
  obtain ⟨g, -, e⟩:=exists_gate_on_of_law lr ls (dependsOn_univ _) (dependsOn_univ _) h
  exact ⟨g,e⟩
namespace Balanced
variable (hr:Balanced r)
include hr
lemma exists_gate_on (hs:Balanced s) (dr:DependsOn r I) (ds:DependsOn s I) :
    ∃ g:Gate,g.On I ∧ ∀ w,r (g w)=s w :=
  exists_gate_on_of_law hr.isLocal hs.isLocal dr ds fun _ =>
    (hr.prob_eq _).trans (hs.prob_eq _).symm
lemma exists_gate (hs:Balanced s):∃ g:Gate, ∀ w,r (g w)=s w :=
  exists_gate_of_law hr.isLocal hs.isLocal fun _=>(hr.prob_eq _).trans (hs.prob_eq _).symm
omit hr in
lemma nonempty (_:Balanced r):Nonempty α:=⟨r default⟩
lemma card_pos:0<Nat.card α:=Nat.card_pos_iff.mpr ⟨hr.nonempty,hr.finite⟩
lemma surjective:Function.Surjective r:=fun a =>
  (prob_pos_iff (hr.isLocal.map (· = a))).mp
    (by rw [hr.prob_eq];exact inv_pos.mpr (Nat.cast_pos.mpr hr.card_pos))
lemma dvd_card {B:Finset ℕ} (d:DependsOn r B):Nat.card α ∣ 2^B.card:=by
  have h:=prob_trunc_card (d.map (· = r default))
  rw [hr.prob_eq,inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr hr.card_pos.ne')] at h
  refine ⟨Nat.card {x:B→Bool // r (truncBits x)=r default}, ?_⟩
  exact_mod_cast h
lemma card_pow_two:∃ n,Nat.card α=2^n:=by
  obtain ⟨_,h⟩:=hr.isLocal
  obtain ⟨n,-,e⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (hr.dvd_card h)
  exact ⟨n,e⟩
lemma exists_reg (d:DependsOn r I):∃ q:Reg α, ↑q.bits ⊆ I:=by
  obtain ⟨B,dB,hB⟩:=hr.isLocal.shrink d
  obtain ⟨n,hn,e⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (hr.dvd_card dB)
  obtain ⟨C,-,hc,rfl⟩:=Finset.exists_subsuperset_card_eq (Finset.empty_subset B) (by simp) hn
  obtain ⟨q,rfl⟩:=Reg.exists_bits C e
  exact ⟨q,(Finset.coe_subset.mpr hc).trans hB⟩
lemma exists_reg_fresh (B:Finset ℕ):∃ q:Reg α,Disjoint q.bits B:=by
  obtain ⟨_,e⟩:=hr.card_pow_two
  exact Reg.exists_disjoint e B
lemma gate (g:Gate):Balanced (fun w=>r (g w)) where
  isLocal:=hr.isLocal.gate _
  finite:=hr.finite
  prob_eq a:=(prob_gate (fun w=>r w=a) g).trans (hr.prob_eq a)
lemma rename (e:ℕ ↪ ℕ):Balanced (fun w=>r (w ∘ e)) where
  isLocal:=hr.isLocal.rename _
  finite:=hr.finite
  prob_eq a:=(prob_rename (hr.isLocal.map (· = a)) e).trans (hr.prob_eq a)
lemma equiv (e:α ≃ β):Balanced (fun w=>e (r w)) where
  isLocal:=hr.isLocal.map e
  finite:=letI:=hr.finite;Finite.of_equiv α e
  prob_eq b:=by
    simp_rw [← e.eq_symm_apply]
    rw [hr.prob_eq,Nat.card_congr e]
lemma prod {u:TapeBits→β} (hu:Balanced u)
    (dr:DependsOn r I) (du:DependsOn u J) (d:Disjoint I J) :
    Balanced (fun w=>(r w,u w)) where
  isLocal:=hr.isLocal.prod hu.isLocal
  finite:=letI:=hr.finite;letI:=hu.finite;inferInstance
  prob_eq:=by
    rintro ⟨a,b⟩
    simp only [Prod.mk.injEq]
    rw [prob_and_disjoint (hr.isLocal.map (· = a)) (dr.map (· = a)) (du.map (· = b)) d,
      hr.prob_eq,hu.prob_eq,Nat.card_prod,Nat.cast_mul,mul_inv]
end Balanced
lemma balanced_of_prob_constant [Finite α] (lr:Local r)
    (h:∀ a b,prob (fun w=>r w=a)=prob (fun w=>r w=b)) :
    Balanced r where
  isLocal:=lr
  finite:=inferInstance
  prob_eq a:=by
    simpa using prob_uniform_of_symm r (fun _=>True) (by simpa using h) a
lemma balanced_subsingleton [Subsingleton α] (r:TapeBits→α) :
    Balanced r :=
  balanced_of_prob_constant ⟨∅, fun _ _ _=>Subsingleton.elim ..⟩
    fun a b=>by rw [Subsingleton.elim a b]
lemma balanced_bit (i:ℕ):Balanced (fun w=>w i) :=
  (Reg.bit i).balanced
namespace Balanced
lemma map (hr:Balanced r) (f:α→β) (h:∀ b c,
    Nat.card {a // f a=b}=Nat.card {a // f a=c}):Balanced (fun w=>f (r w)):=by
  have:=hr.finite
  have onto:Function.Surjective f:=by
    intro b
    obtain ⟨e⟩:=Finite.card_eq.mp (h (f (r default)) b)
    exact ⟨_,(e ⟨_,rfl⟩).property⟩
  have:=Finite.of_surjective _ onto
  refine balanced_of_prob_constant (hr.isLocal.map f) fun b c => ?_
  rw [hr.prob_eq_frac (fun a=>f a=b),hr.prob_eq_frac (fun a=>f a=c),
    frac,frac,h b c]
lemma map_symm (hr:Balanced r) (f:α→β)
    (h:∀ b c, ∃ e:Equiv.Perm α, ∀ a,f a=b↔f (e a)=c) :
    Balanced (fun w=>f (r w)):=by
  refine hr.map f fun b c => ?_
  obtain ⟨e,he⟩:=h b c
  exact Nat.card_congr (e.subtypeEquiv he)
lemma fst {u:TapeBits→α×β} (hu:Balanced u) :
    Balanced (fun w=>(u w).1):=by
  classical
  exact hu.map_symm Prod.fst fun b c =>
    ⟨Equiv.prodCongr (Equiv.swap b c) (Equiv.refl _),fun a=>by
      change a.1=b↔(Equiv.swap b c) a.1=c
      rw [← Equiv.eq_symm_apply]
      simp⟩
lemma snd {u:TapeBits→α×β} (hu:Balanced u) :
    Balanced (fun w=>(u w).2) :=
  (hu.equiv (Equiv.prodComm ..)).fst
lemma apply {γ:α→Type*} {u:TapeBits → ∀ i,γ i} (hu:Balanced u) (i:α) :
    Balanced (fun w=>u w i):=by
  classical
  refine hu.map_symm (fun f=>f i) fun b c => ?_
  let e:=Function.update (fun j=>Equiv.refl (γ j)) i (Equiv.swap b c)
  exact ⟨Equiv.piCongrRight e,fun f=>by
    change f i=b↔e i (f i)=c
    rw [← Equiv.eq_symm_apply];simp [e]⟩
end Balanced
lemma prob_forall_finset {p:α→TapeBits→Prop} (lp:∀ i,Local (p i))
    {B:α→Set ℕ} (dp:∀ i,DependsOn (p i) (B i))
    (d:Pairwise (fun i j=>Disjoint (B i) (B j))) (t:Finset α) :
    prob (fun w=>∀ i∈t,p i w) = ∏ i∈t,prob (p i):=by
  classical
  induction t using Finset.induction_on with
  | empty=>simp
  | @insert i t hi ih =>
      simp only [Finset.forall_mem_insert,Finset.prod_insert hi]
      rw [← ih]
      refine prob_and_disjoint (lp i) (dp i) ?_ disjoint_compl_right
      intro x y e
      apply propext
      refine forall_congr' fun j=>imp_congr_ctx Iff.rfl fun hj => ?_
      have ne:i≠j:=by rintro rfl;contradiction
      exact (dp j fun _ hk=>e _ fun h=>Set.disjoint_left.mp (d ne) h hk).to_iff
namespace Balanced
lemma pi [Finite α] {γ:α→Type*} {u:∀ i,TapeBits→γ i}
    (h:∀ i,Balanced (u i)) {B:α→Set ℕ}
    (hu:∀ i,DependsOn (u i) (B i)) (d:Pairwise (fun i j=>Disjoint (B i) (B j))) :
    Balanced (fun w i=>u i w) where
  isLocal:=Local.pi fun i=>(h i).isLocal
  finite:=by have hf (i):=(h i).finite;infer_instance
  prob_eq a:=by
    let:=Fintype.ofFinite α
    have k:=prob_forall_finset (fun i=>(h i).isLocal.map (· = a i))
      (fun i=>(hu i).map (· = a i)) d Finset.univ
    simp only [Finset.mem_univ,forall_true_left] at k
    simp_rw [funext_iff]
    rw [k,Nat.card_pi,Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _=>(h i).prob_eq _
lemma fiber_card {f:α→β} (hr:Balanced r)
    (h:Balanced (fun w=>f (r w))) (b:β) :
    Nat.card {a // f a=b}*Nat.card β=Nat.card α:=by
  have k:=h.prob_eq b
  rw [hr.prob_eq_frac (fun a=>f a=b),frac, ← one_div,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hr.card_pos.ne')
      (Nat.cast_ne_zero.mpr h.card_pos.ne'),one_mul] at k
  exact_mod_cast k
lemma eq_of_finer {u:TapeBits→β} (hr:Balanced r) (hu:Balanced u)
    (h:∀ x y,r x=r y→u x=u y) :
    ∃ e:α ≃ β×Fin (Nat.card α/Nat.card β), ∀ w,(e (r w)).1=u w:=by
  have ne:=hu.nonempty
  have:=hr.finite
  obtain ⟨f,rfl⟩:=(Function.factorsThrough_iff _).mp
    (show Function.FactorsThrough u r from fun x y=>h x y)
  have card (b:β):Nat.card {a // f a=b}=Nat.card (Fin (Nat.card α/Nat.card β)):=by
    rw [Nat.card_fin, ← hr.fiber_card hu b,Nat.mul_div_cancel _ hu.card_pos]
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun b=>(Finite.card_eq.mp (card b)).some).trans
      (Equiv.sigmaEquivProd ..)),fun _=>rfl⟩
end Balanced
end OAI.NumberTheory.RFS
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
variable {ι:K →+* F} {w:ℝ} {x:Batch P K}
lemma entropy_bound [Laws P] {t:Wing} (f:t.Fly ι w x)
    (big:4*HR.rad K≤exp w) :
    t.e x≤(w+1)/t.L:=by
  have c:=f.cubic.cap x.desk big
  rw [x.desk.H_inj x.inj,←lane_e] at c
  have e:x.e≤((Module.finrank ℚ K:ℕ):ℝ)*(w+1) :=
    (le_of_mul_le_mul_left c (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith [rdLog_nonneg K,(div_le_one (Real.exp_pos w)).mpr big]) (by positivity))
  unfold Wing.e;(have j:=deg_one K;have l:=((mL t).1.trans (Lm t));field_simp;linarith)
namespace Kite
variable (k:Kite) {u:ℝ} (h:u∈Set.Icc (0:ℝ) 1)
include h
lemma ell :
    (k.wing u).b.ell - k.base.b.ell≤4*k.r:=by
  have d:k.drift u≤k.base.a*k.r:=by
    rw [k.drift_eq ⟨h.1,h.2.trans (by norm_num)⟩]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (spread k).1.le h.2) (span k.base).1.le
  have a:k.base.b.a/(k.wing u).b.a≤1+2*k.r:=by
    apply (div_le_iff₀ (by exact (k.wing u).b.pos)).mpr
    have s:=(k.wing u).fit.lower
    rw [k.a] at s
    linarith [mul_le_mul_of_nonneg_left s (spread k).1.le,(k.endpoints u).1]
  have b:(k.wing u).b.b/k.base.b.b≤1+2*k.r:=by
    apply (div_le_iff₀ (by exact k.base.b.pos.trans k.base.b.lt)).mpr
    linarith [mul_le_mul_of_nonneg_left (show k.base.a≤k.base.b.b by rw [← k.left];exact k.base.b.lt.le) (spread k).1.le,mul_nonneg (spread k).1.le k.base.b.pos'.le,(k.endpoints u).2]
  unfold Band.ell
  (have m:=k.base.b.pos;have n:=k.base.b.pos';have p:=(k.wing u).b.pos;have q:=(k.wing u).b.pos';have e:=Real.log_le_sub_one_of_pos (div_pos m p);have f:=Real.log_le_sub_one_of_pos (div_pos q n);rw [Real.log_div m.ne' p.ne'] at e;rw [Real.log_div q.ne' n.ne'] at f;rw [Real.log_div q.ne' p.ne',Real.log_div n.ne' m.ne'];linarith)
lemma fold [Laws P] (f:(k.wing u).Fly ι w x)
    (big:4*HR.rad K≤exp w) :
    k.base.Fly ι w x ∧
    k.base.cost x≤(k.wing u).cost x+16*k.r*(w+1) ∧
    k.base.deficit w x≤(k.wing u).deficit w x+4*k.r:=by
  refine ⟨f.narrow (k.high u),?_,?_⟩
  · have q:0≤(k.wing u).q - k.base.q ∧
        (k.wing u).q - k.base.q≤16*k.r:=by
      rw [Wing.q_eq,Wing.q_eq,k.m,k.L,←mul_sub]
      have r:=k.bounds ⟨h.1,h.2.trans (by norm_num)⟩
      constructor <;> (have l:=(mL k.base).1.trans (Lm k.base);have q:=sub_nonneg.mpr r.1;first | positivity | exact (mul_le_of_le_one_left q ((div_le_one (zero_lt_one.trans_le l)).mpr (Lm k.base))).trans (by linarith [r.2]))
    have b:0≤w+1:=by (have h:=Real.one_le_exp_iff.mp (show 1≤exp w by linarith [HR.one_le_rad K]);linarith)
    have e:k.base.e x≤w+1 :=
      (entropy_bound f big).trans (by exact div_le_self b ((mL (k.wing u)).1.trans (Lm (k.wing u))))
    rw [Wing.cost,Wing.cost]
    change _≤(k.base.h x - _*k.base.e x)+_
    nlinarith
  · suffices s:k.base.fuel K w - (k.wing u).fuel K w≤4*k.r by
      rw [Wing.deficit,Wing.deficit]
      change _≤(_ - k.base.e x)+_
      linarith
    rw [Wing.fuel,Wing.fuel,k.L,k.m]
    have b:k.base.m*((k.wing u).b.ell - k.base.b.ell)/((Module.finrank ℚ K:ℕ):ℝ)/k.base.L≤4*k.r:=by
      (have l:=(mL k.base).1.trans (Lm k.base);have j:=deg_one K;have a:=mul_le_mul_of_nonneg_left (k.ell h) (Nat.cast_nonneg (α:=ℝ) k.base.m);have b:=mul_le_mul_of_nonneg_left j (mul_nonneg (spread k).1.le (Nat.cast_nonneg (α:=ℝ) k.base.L));have c:=mul_le_mul_of_nonneg_left (Lm k.base) (spread k).1.le;field_simp;linarith)
    grind
end Kite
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
open Encoder
structure Plan (K:Type) [Field K] [NumberField K] extends Design K where
  t:Wing
  C:ℝ
  D:ℝ
  B:ℝ
  g:ℝ
  soft:Bool
  abs:1≤C
  field:1≤D
  bound:1≤B
  large:C≤g
  good:toDesign.Good soft t.m t.L t.a t.b g C D B
  roomy:∀ i,B≤toDesign.w i
namespace Plan
variable (p:Plan K)
abbrev d:=p.toDesign
def u:=1/(((Module.finrank ℚ K:ℕ):ℝ)*p.t.L)
def h:=p.t.a/p.t.L
def θ:=2*p.fee
def price (i):=p.t.a*(p.band i).mu
def eps:=exp (-p.g)
def size:=log (Nat.card p.M)
def error (i) := ∑ σ,exp (-p.prec i σ)
def ideal (i):=HR.vol K (p.w i) - (p.band i).ell
def shelf (i):=p.ideal i+4*p.error i
def limit (i):=p.u*p.shelf i
def refCost (i):=p.h*(p.band i).target K
lemma eps_pos:0<p.eps∧p.eps≤1:=by unfold eps;constructor <;> (first | exact Real.exp_pos _ | exact Real.exp_le_one_iff.mpr (by linarith [p.abs,p.large]))
lemma θ_pos:0<p.θ:=by unfold θ;linarith [p.good.fee_pos]
lemma u_pos:0<p.u:=by unfold u;(have l:=(mL p.t).1.trans (Lm p.t);have k:=deg_one K;positivity)
lemma h_pos:0<p.h:=by unfold h;exact div_pos p.t.scale.freq (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t)))
lemma price_bound (i):0<p.price i∧p.price i≤p.C:=by
  unfold price
  let b:=p.band i
  exact ⟨by exact mul_pos p.t.scale.freq (p.band i).mu_pos,by (have c:=zero_lt_one.trans_le p.abs;have r:=(div_le_iff₀ c).mp (p.good.lower i);have u:= mul_le_mul_of_nonneg_right r b.mu_pos.le;have x:=mul_le_mul_of_nonneg_left (band_ell b).1 c.le;have y:=mul_le_mul_of_nonneg_left (ell_one b (p.good.ratio i)) c.le;change p.t.a*b.mu≤p.C;linarith)⟩
lemma error_bound (i):0≤p.error i∧p.error i≤((Module.finrank ℚ K:ℕ):ℝ):=by
  constructor
  · exact Finset.sum_nonneg fun _ _=>(exp_pos _).le
  · have m:p.error i ≤ ∑ _σ:Arch K,(1:ℝ) :=
      Finset.sum_le_sum fun σ _=>by exact Real.exp_le_one_iff.mpr (by linarith [p.good.lo i σ,p.large,p.abs])
    simpa [NumberField.Embeddings.card] using m
end Plan
namespace Plan
variable (p:Plan K)
lemma errors : ∑ i,p.u*p.error i≤p.eps:=by
  rw [←Finset.mul_sum,u]
  have b : ∑ i,p.error i≤((Module.finrank ℚ K:ℕ):ℝ)*p.t.L*p.eps:=p.good.errors
  (have l:=(mL p.t).1.trans (Lm p.t);have k:=deg_one K;field_simp;linarith)
lemma mass (c:ℝ) :
    p.u*(((Module.finrank ℚ K:ℕ):ℝ)*p.t.L*c)=c:=by
  have d:0<((Module.finrank ℚ K:ℕ):ℝ):=by exact zero_lt_one.trans_le (deg_one K)
  have l:0<(p.t.L:ℝ):=by exact (zero_lt_one.trans_le ((mL p.t).1.trans (Lm p.t)))
  unfold u;field_simp
lemma price_eq (i) :
    p.h*((p.band i).mu/((Module.finrank ℚ K:ℕ):ℝ))=p.price i*p.u:=by unfold h price u;ring
lemma price_batch (i) (x:Batch P K) :
    p.h*x.excess (p.band i) 1 =
    p.h*x.h - p.price i*(p.u*x.e):=by
  rw [Batch.excess,Nat.cast_one,one_mul,mul_sub,←mul_assoc,p.price_eq,mul_assoc]
variable [Fintype N] [Nonempty N]
lemma emul (c:ℝ):p.t.eu K N*((Fintype.card N:ℝ)*c)=p.u*c:=by
  rw [←mul_assoc,(p.t.per_lane N).1];rfl
lemma hmul (c:ℝ):p.t.hu N*((Fintype.card N:ℝ)*c)=p.h*c:=by
  rw [←mul_assoc,(p.t.per_lane (K:=K) N).2];rfl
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
structure Gap (t s:Wing) (ε:ℝ):Prop where
  a:t.a=s.a
  m:t.m=s.m
  L:t.L=s.L
  pos:0<ε
  small:ε≤1
  left:s.b.a+ε*t.a≤t.b.a
  right:t.b.b+ε*t.a ≤ s.b.b
  price:s.p - t.p≤8*ε
def delay (t:Wing) (D ε:ℝ):=D*log (2*t.L/ε)
variable {t s:Wing} {D ε v:ℝ} {ι:K →+* F} [Fintype N]
namespace Gap
variable (g:Gap t s ε)
include g
lemma rate:s.q+ε - t.q≤9*ε:=by
  rw [Wing.q_eq,Wing.q_eq,g.m,g.L]
  have r:s.m/(s.L:ℝ)≤1:=by exact (div_le_one (zero_lt_one.trans_le ((mL s).1.trans (Lm s)))).mpr (Lm s)
  linarith [mul_le_mul_of_nonneg_left g.price (show (0:ℝ) ≤ s.m/(s.L:ℝ) by positivity),mul_le_mul_of_nonneg_right r g.pos.le]
lemma delay_nonneg (d:1≤D):0≤delay t D ε:=by
  unfold delay
  exact mul_nonneg (zero_le_one.trans d) (Real.log_nonneg ((one_le_div g.pos).mpr (by linarith [g.small,(mL t).1.trans (Lm t)])))
lemma eu:t.eu K N=s.low.eu K (N×Fin t.L):=by
  simp [Wing.eu,Wing.low]
  ring
lemma hu:t.hu N=s.low.hu (N×Fin t.L):=by
  simp [Wing.hu,Wing.low,g.a]
variable [Nonempty N]
lemma energy (x:Batch.On P K (N×Fin t.L)) :
    t.eu K N*x.desk.e=s.low.e x.batch:=by rw [g.eu,Wing.energy]
lemma height (x:Batch.On P K (N×Fin t.L)) :
    t.hu N*x.desk.ht=s.low.h x.batch:=by rw [g.hu,Wing.height]
lemma mass (y:ℝ) :
    t.eu K N*((Fintype.card ((N×Fin t.L)):ℝ)*(((Module.finrank ℚ K:ℕ):ℝ)*y))=y:=by
  rw [g.eu,Wing.eu_mass]
  simp [Wing.low]
lemma loss :
    t.eu K N*((Fintype.card N:ℝ)*(t.L*ε))≤ε:=by
  unfold Wing.eu
  (have x:=lane_pos N;have d:=deg_one K;have l:=(mL t).1.trans (Lm t);have p:=g.pos;field_simp;linarith [mul_le_mul_of_nonneg_right d p.le])
end Gap
variable [Laws P]
structure Seeder (ι:K →+* F) (t s:Wing) (D ε v:ℝ)
    (z f:Batch.On P K (N×Fin t.L)) where
  β:Type
  y:Desk P β
  p:β→z.α×f.α
  Y:β→N→𝓞 K
  up:Encoder.Upgrade (z.desk.pair f.desk) y p ((Fintype.card N:ℝ)*(t.L*ε))
  tag:Mark ι t.high t.m y Y
  cube:Cubic (t.L*v+t.L*delay t D ε) Y
  free:Encoder.Free y (Test.exact 10 (f.signal ∘ Prod.snd ∘ p) +
    Test.exact (10-s.p) (z.signal ∘ Prod.fst ∘ p)) Y (10 - (s.q+ε))
  decode (k:Desk P β):y.Carries id k id →
    k.Vanish ((z.signal ∘ Prod.fst - f.signal ∘ Prod.snd) ∘ p)→k.Vanish Y →
    k.e=0
lemma exact_via (X:α→A) (e:A→B) (d:ℝ) :
    Test.exact d (e ∘ X)≤(Test.exact d X:Exact α) :=
  Test.exact_le.mpr fun _ _ a=>congrArg e (a.eq le_rfl)
omit [Laws P] in
lemma free_weaken {x:Desk P α} {Y:α→A} {t u:Exact α} {d:ℝ}
    (h:Encoder.Free x t Y d) (e:t≤u) :
    Encoder.Free x u Y d :=
  fun z f c k b=>h z f c k ((Test.pull_mono e _).trans b)
open Function (curry curry_injective)
lemma Gap.seed [Nonempty N] [Spectrum.WAPI] [IsGalois ℚ K]
    (g:Gap t s ε) (gate:Encoder.SeedGate P ι D) (p:0≤v)
    {z f:Batch.On P K (N×Fin t.L)}
    (zf:s.low.Fly ι v z.batch) (ff:Cubic v f.signal) :
    Nonempty (Seeder ι t s D ε v z f):=by
  let x:=z.desk.pair f.desk
  let X:=curry ∘ z.signal ∘ Prod.fst (β:=f.α)
  let R:=curry ∘ f.signal ∘ Prod.snd (α:=z.α)
  have inj:Function.Injective (fun a=>(X a,R a)):=by
    intro a b e
    exact Prod.ext (z.inj (curry_injective (Prod.mk.inj e).1))
      (f.inj (curry_injective (Prod.mk.inj e).2))
  have m:Mark ι s.b 1 z.desk z.signal:=by
    rw [←s.low_high];exact zf.marked
  obtain ⟨β,y,r,Y,up,tag,cube,free,dec⟩:=gate _ _ _ t.scale _ _ t.fit
    (g.a.symm ▸ s.fit) ε g.pos g.small g.left g.right x X R inj
    (fun i j=>m.holds (Holds.fst ..) (i,j)) v p
    (fun _ i j=>zf.cubic _ (i,j)) (fun _ i j=>ff _ (i,j))
  refine ⟨β,y,r,Y,up,tag,cube,?_,?_⟩
  · rw [add_comm,Wing.q,Wing.p,←g.a,←g.m,←g.L]
    exact free_weaken free (add_le_add (exact_via _ curry _) (exact_via _ curry _))
  · exact fun k c h=>dec k c (h.comp curry)
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.Stage.Motion
open Obj
variable {H:Stage} (M:H.Motion) {X Y:H.Obj} (s:ℝ)
def twistCut (U:X.Cut):(M.twist s X).Cut :=
  ⟨U.sg,(M.tw_adm ..).mpr U.adm⟩
def untwistCut (U:(M.twist s X).Cut):X.Cut :=
  ⟨U.sg,(M.tw_adm ..).mp U.adm⟩
def twistMap (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):(OAI.NumberTheory.RFS.Stage.Obj.Hom (M.twist s X) (M.twist s Y)) :=
  ⟨f,as_src.mp ((M.push s Y).pre f.isHom)⟩
@[simp] theorem mem_twistCut {U:X.Cut} {a}:a∈M.twistCut s U↔a∈U:=Iff.rfl
@[simp] theorem mem_untwistCut {U:(M.twist s X).Cut} {a} :
    a∈M.untwistCut s U↔a∈U:=Iff.rfl
lemma range_twistMap (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)) :
    (M.twistMap s f).range=M.twistCut s f.range:=rfl
@[simp] theorem len_twistCut (U:X.Cut) :
    len (M.twistCut s U)=len U:=by
  have:=Hom.len_map_of_injective (f:=M.twistMap s U.incl) U.incl_injective ⊤
  simpa [range_twistMap] using this
end OAI.NumberTheory.RFS.Stage.Motion
end
