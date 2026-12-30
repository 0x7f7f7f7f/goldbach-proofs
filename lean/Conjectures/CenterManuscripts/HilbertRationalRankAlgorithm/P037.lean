import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ARSum
import Conjectures.Bsd.ClosureExportRadcomC03ext5e.ShaFlags
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP_Exchange
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_RankCircuits_Sharp_LP_Reach
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P033
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P034
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P035
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P036
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.GroupTheory.CosetCover
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Order.CompleteSublattice
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.Monotone
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits Ram Real IntermediateField
local instance rinstbf0d6203:rankInstanceType (@pads) := @pads
variable {ι:Type} [Finite ι]
  (F:Amb) [NumberField F] (L:ι→Amb) [∀ i,NumberField (L i)]
def batch:Amb:=hull (F ⊔ ⨆ i,L i)
instance:NumberField (batch F L):=by unfold batch;infer_instance
instance:IsGalois ℚ (batch F L):=by unfold batch;infer_instance
omit [Finite ι] [NumberField F] [∀ i,NumberField (L i)] in
lemma base_le:F≤batch F L:=le_sup_left.trans (le_hull _)
omit [Finite ι] [NumberField F] [∀ i,NumberField (L i)] in
lemma batch_le (i):L i≤batch F L :=
  (le_iSup L i).trans (le_sup_right.trans (le_hull _))
variable {q:Nat.Primes}
lemma batch_bound {r:ℝ} (hF:∀ e:Pad q,localDiff F e≤r)
    (h:∀ i (e:Pad q),localDiff (L i) e≤r) :
    diffLog (batch F L) q≤2*r:=by
  let e:Pad q:=Classical.ofNonempty
  rw [← localDiff_galois _ e]
  have hr:=(diff_nonneg ..).trans (hF e)
  by_contra! hbad
  obtain ⟨g,_,hg,hmax⟩:=last_break ((mul_nonneg (by norm_num) hr).trans_lt hbad).ne'
  apply hg
  rw [batch,fixes_hull_iff]
  intro z
  have aux (K:Amb) [NumberField K] (hK:K≤batch F L)
      (hk:∀ d:Pad q,localDiff K d≤r):Fixes (z⁻¹*g*z) K:=by
    have le:K.map z.toRingHom.toRatAlgHom≤batch F L:=by
      rintro _ ⟨x,hx,rfl⟩
      exact map_mem_galois _ z (hK hx)
    have fix:Fixes g (K.map z.toRingHom.toRatAlgHom):=by
      by_contra nf
      have cost:=hmax _ le nf
      rw [localDiff_map] at cost
      exact hbad.not_ge (cost.trans (by gcongr;exact hk _))
    exact fixes_conj.mpr fun x hx=>fix _ ⟨x,hx,rfl⟩
  refine fixes_sup.mpr ⟨aux F (base_le ..) hF,fixes_iff_le.mpr (iSup_le fun i => ?_)⟩
  exact fixes_iff_le.mp (aux (L i) (batch_le ..) (h i))
lemma batch_unram (hF:Unram F q) (h:∀ i,Unram (L i) q) :
    Unram (batch F L) q:=by
  have b:=batch_bound F L (fun e=>(Pads.unram_iff.mp hF e).le)
    (fun i e=>(Pads.unram_iff.mp (h i) e).le)
  rw [mul_zero] at b
  exact Pads.unram_iff.mpr fun e =>
    ((localDiff_galois _ e).le.trans b).antisymm (diff_nonneg ..)
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits Ram OAI.NumberTheory.RankCircuits.EC
variable {K:Amb} {p:Nat.Primes}
def Covers (g:AutC) (σ:Gal(K/ℚ)):Prop :=
  ∀ x:K,g x=σ x
variable {g h:AutC} {σ τ:Gal(K/ℚ)}
lemma Covers.one:Covers (K:=K) 1 1:=fun _=>rfl
lemma Covers.mul (hg:Covers g σ) (hh:Covers h τ):Covers (g*h) (σ*τ) :=
  fun x=>(congrArg g (hh x)).trans (hg (τ x))
lemma Covers.inv (hg:Covers g σ):Covers g⁻¹ σ⁻¹ :=
  fun x=>g.symm_apply_eq.mpr (by rw [hg];simp)
lemma Covers.twist {E:Geo} {T:Twist E} {x} (hg:Covers g σ) (hh:Covers h σ)
    (hx:T.Defined K x):T.twist g x=T.twist h x :=
  hx.twist_congr fun y hy=>(hg ⟨y,hy⟩).trans (hh ⟨y,hy⟩).symm
lemma Covers.auto {E:Geo} {x} (hg:Covers g σ) (hh:Covers h σ)
    (hx:x∈Defined E K):E.auto g x=E.auto h x:=by
  have hf:=hg.inv.mul hh
  rw [inv_mul_cancel] at hf
  have t:=hx (g⁻¹*h) (fun y hy=>hf ⟨y,hy⟩)
  rw [← t]
  rw [← E.auto_mul,mul_inv_cancel_left,t]
variable [NumberField K] {e:Pad p} {w:FinEmb K p}
def above (σ:Gal(K/ℚ)):AutC :=
  (embC_surjective K (K.val.comp σ.toAlgHom)).choose
lemma covers_above (σ:Gal(K/ℚ)):Covers (above σ) σ :=
  fun x=>AlgHom.congr_fun (embC_surjective K (K.val.comp σ.toAlgHom)).choose_spec x
lemma lift_inertia (h:IsInertia (padRes K e) σ) :
    ∃ g∈inertia e,Covers g σ:=by
  have hv:(padRes K e).comp σ∈cluster (padRes K e) :=
    mem_cluster.mpr (fun x=>h _ (finEmb_norm_le_one ..))
  obtain ⟨a,ha⟩:=cluster_iff.mp hv
  obtain ⟨g,rfl⟩:=mk_surjective a
  exact ⟨g,g.property,fun x=>e.injective
    ((emb_mk g x).symm.trans (RingHom.congr_fun ha x))⟩
lemma self_inertia (w:FinEmb K p) (τ:Gal(K/ℚ)):IsInertia w (τ*τ⁻¹):=by
  rw [mul_inv_cancel];intro x _;simp
lemma lift_vertical (he:padRes K e=w.comp τ) (h:IsInertia w (σ*τ⁻¹)) :
    ∃ g∈inertia e,Covers g (σ⁻¹*τ):=by
  have hi:IsInertia (padRes K e) (τ⁻¹*σ):=by
    rw [he]
    intro x hx
    change ‖w (τ (τ⁻¹ (σ x))) - w (τ x)‖ < 1
    have a : ‖w (σ (τ⁻¹ (τ x))) - w (τ x)‖ < 1:=h _ hx
    simpa using a
  obtain ⟨g,hg,hc⟩:=lift_inertia hi
  exact ⟨g⁻¹,(inertia e).inv_mem hg,by simpa using hc.inv⟩
lemma lifts_vertical (he:padRes K e=w.comp τ) :
    ∃ g:Gal(K/ℚ)→AutC,Fixes (g τ) (loc K e) ∧
      ∀ σ,IsInertia w (σ*τ⁻¹) → g σ∈inertia e∧Covers (g σ) (σ⁻¹*τ):=by
  choose! g hg hc using fun σ h=>lift_vertical he (σ:=σ) h
  refine ⟨g,?_,fun σ h=>⟨hg σ h,hc σ h⟩⟩
  have h:=self_inertia w τ
  have c:=hc τ h
  rw [inv_mul_cancel] at c
  exact fixes_sup.mpr ⟨fun x hx=>c ⟨x,hx⟩,hg τ h⟩
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real
local instance rinstb7534c7d:rankInstanceType (@pads) := @pads
variable {L N:Amb} [NumberField N] {q:Nat.Primes}
lemma calm_sup (h:Unram N q):Calm L (L⊔N) q :=
  ⟨le_sup_left,fun e g hg hf=>hf.sup (Pads.unram_iff_inertia.mp h e g hg)⟩
private lemma supGen {k F:Type} [Field k] [Field F] [Algebra k F]
    (M N:IntermediateField k F) (_h:IsGalois k M) (_h':IsGalois k N) :
    IsGalois k ↥(M⊔N):=inferInstance
lemma normal_sup (M N:Amb) [h:IsGalois ℚ M] [h':IsGalois ℚ N] :
    IsGalois ℚ ↥(M⊔N):=supGen M N h h'
lemma pole (E:Geo) (L:Amb) [NumberField L] [IsGalois ℚ L]
    (S T:Finset Nat.Primes) (good:∀ q∉S,E.Good q)
    (Z:Set Pt) (hf:Z.Finite) (hz:∀ z∈Z,z∈Algebraic E) :
    ∃ (K:Amb) (_:NumberField K) (_:IsGalois ℚ K) (b:Pt),
      L≤K∧(∀ q∈T,q∉S→Calm L K q) ∧
      (∀ q∈S,diffLog K q≤diffLog L q+2*fee S q) ∧
      b∈Defined E K∧IsOfFinAddOrder b ∧
      ∀ z∈Z, ∀ q∉S,q∈T ∨ ¬Unram K q →
        ∀ (e:Pad q) (k:ℕ),E.delta (.fin e) ((2^k:ℕ)•(b+z))=1:=by
  classical
  obtain ⟨U,hU⟩:=out_finset (cofinite_unram L)
  let V:=S ∪ (T ∪ U)
  obtain ⟨l,hl,h2,hc⟩:=fresh E S V Finset.subset_union_left
  obtain ⟨l',hl',h2',hc'⟩:=fresh E S (insert l V)
    (Finset.subset_union_left.trans (Finset.subset_insert ..))
  rw [Finset.mem_insert,not_or] at hl'
  obtain ⟨B,hB⟩:=red_all E (insert l (insert l' V)) Z hf hz
  obtain ⟨x,hx⟩:=exists_order (l.val^B) (NeZero.pos _)
  obtain ⟨y,hy⟩:=exists_order (l'.val^B) (NeZero.pos _)
  let M:=gridField E (l.val^B)
  let N:=gridField E (l'.val^B)
  let K:=L⊔(M⊔N)
  have:=normal_sup M N
  have calm (q) (hq:q∉S) (ha:q≠l) (hb:q≠l'):Calm L K q :=
    calm_sup (Pads.unram_sup
      (unram_gridField (good q hq)
        (fun h=>prime_not_dvd ha (q.property.dvd_of_dvd_pow h)))
      (unram_gridField (good q hq)
        (fun h=>prime_not_dvd hb (q.property.dvd_of_dvd_pow h))))
  refine ⟨K,inferInstance,normal_sup L (M⊔N),x+y,le_sup_left,?_,?_,?_,?_,?_⟩
  · intro q hq hs
    have hv:q∈V:=by simp [V,hq]
    exact calm q hs (ne_of_mem_of_not_mem hv hl) (ne_of_mem_of_not_mem hv hl'.2)
  · intro q hq
    apply (Ram.diffLog_sup ..).trans
    rw [two_mul]
    exact add_le_add le_rfl
      ((Ram.diffLog_sup ..).trans (add_le_add (hc B q hq) (hc' B q hq)))
  · exact (Defined E K).add_mem
      (Defined.mono (le_sup_left.trans le_sup_right) (grid_defined E _ (grid_of_order hx)))
      (Defined.mono (le_sup_right.trans le_sup_right) (grid_defined E _ (grid_of_order hy)))
  · exact (addOrderOf_pos_iff.mp (hx.symm ▸ NeZero.pos _)).add
      (addOrderOf_pos_iff.mp (hy.symm ▸ NeZero.pos _))
  · intro z hz' q hs hq e k
    rw [E.delta_good e (good q hs)]
    refine avoid_pair E (Ne.symm hl'.1) h2 h2' hx hy e (hB q ?_ e z hz') k
    simp [V,hs]
    refine or_iff_not_imp_left.mpr fun a=>or_iff_not_imp_left.mpr fun b => ?_
    refine or_iff_not_imp_right.mpr fun c => ?_
    exact hq.resolve_right (not_not.mpr ((calm q hs a b).unram (hU q c)))
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC IntermediateField Filter
def starter (E:Geo):Amb:=gridField E 15⊔ℚ⟮Complex.I⟯
variable (E:Geo)
lemma starter_grid:grid 15≤Defined E (starter E):=gridField_le.mp le_sup_left
lemma starter_I:Complex.I∈starter E:=adjoin_simple_le_iff.mp le_sup_right
instance:NumberField (starter E):=by
  have:NumberField ℚ⟮Complex.I⟯ :=
    numberField_adjoin (Set.finite_singleton _) (by
      rintro _ rfl
      exact Complex.isIntegral_I ℚ)
  unfold starter;infer_instance
structure Suitable (S:Finset Nat.Primes):Prop where
  five:(⟨5,by decide⟩:Nat.Primes)∈S
  good:∀ q∉S,E.Good q
  unram:∀ q∉S,Unram (starter E) q
lemma exists_suitable:∃ S,Suitable E S:=by
  classical
  obtain ⟨S,hS⟩:=out_finset ((cofinite_good E).and (cofinite_unram (starter E)))
  exact ⟨insert ⟨5,by decide⟩ S,Finset.mem_insert_self ..,
    fun q h=>(hS q (mt (Finset.mem_insert_of_mem) h)).1,
    fun q h=>(hS q (mt (Finset.mem_insert_of_mem) h)).2⟩
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.LP
open Real Finset
namespace Integral
structure Grid (z:ℝ) where
  hz:0<z
  small:z≤1/2
  N:ℕ
  q:ℕ
  qpos:0<q
  ratio:z*q=2^N
variable {z:ℝ}
namespace Grid
def scale (g:Grid z) (i:ℕ):=z^2/2^g.N*2^i
def point (g:Grid z) (j:ℕ):=z*g.scale 0*j
def total (g:Grid z):ℕ:=g.q+2^g.N
lemma total_eq (g:Grid z):(g.total:ℝ)=(1+z)*g.q:=by
  unfold total
  push_cast
  linear_combination -g.ratio
lemma last (g:Grid z):g.scale g.N=z^2:=div_mul_cancel₀ _ (by positivity)
lemma scale_pos (g:Grid z) (i:ℕ):0<g.scale i:=by
  have:=g.hz
  unfold scale
  positivity
lemma lt (g:Grid z):z<1:=by linarith [g.small]
lemma scale_le (g:Grid z) {i:ℕ} (hi:i≤g.N):g.scale i≤1:=by
  calc
    _≤g.scale g.N:=by unfold scale;gcongr;norm_num
    _=z^2:=g.last
    _≤1:=pow_le_one₀ g.hz.le g.lt.le
lemma mem (g:Grid z) {j:ℕ} (hj:j<g.total):g.point j∈Set.Icc 0 1:=by
  have:=g.hz
  have:=g.scale_pos 0
  unfold point
  refine ⟨by positivity, ?_⟩
  calc
    _≤z*g.scale 0*g.total:=by gcongr
    _=(1+z)*(g.scale 0*(z*g.q)):=by rw [total_eq];ring
    _=(1+z)*z^2:=by rw [g.ratio,scale,pow_zero,mul_one,div_mul_cancel₀];positivity
    _≤(1+(1:ℝ)/2)*(1/2)^2:=by gcongr <;> exact g.small
    _≤1:=by norm_num
lemma high (g:Grid z) {j:ℕ} (hj:j<g.q):g.point j∈Set.Icc 0 1 :=
  g.mem (hj.trans_le (Nat.le_add_right ..))
lemma low (g:Grid z) {j:ℕ} (hj:j<g.total):g.point j∈Set.Icc 0 2 :=
  ⟨(g.mem hj).1,(g.mem hj).2.trans (by norm_num)⟩
lemma shift (g:Grid z) (i j:ℕ):g.point (j+2^i) - g.point j=z*g.scale i:=by
  unfold point scale
  push_cast
  ring
lemma sum_shift {m q r:ℕ} (hr:q+r ≤ m) {f t:ℕ→ℝ}
    (h:∀ j<q,f j≤t (j+r)) (ht:∀ j < m,0≤t j) :
    ∑ j∈range q,f j ≤ ∑ j∈range m,t j:=by
  calc
    _ ≤ ∑ j∈range q,t (j+r):=sum_le_sum fun j hj=>h j (mem_range.mp hj)
    _ = ∑ j∈(range q).image (·+r),t j:=by rw [sum_image];intro i _ j _;exact add_right_cancel
    _≤_:=sum_le_sum_of_subset_of_nonneg (by
      intro j hj
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
      rw [mem_range] at hi ⊢; omega) (fun j hj _=>ht j (mem_range.mp hj))
def gap (g:Grid z) (K:ℝ) (H L:ℝ→Set Pair) (s:ℝ) :=
  (∑ j∈range g.q,margin K z (H (g.point j)) s) -
  (∑ j∈range g.total,B (L (g.point j)) ((1-z)*s))
variable {K X:ℝ} {H L:ℝ→Set Pair}
lemma step (g:Grid z) (a:AtWidth H L X K) (hk:1≤K)
    {i:ℕ} (hi:i≤g.N) :
    g.gap K H L (g.scale (i+1))≤g.gap K H L (g.scale i):=by
  obtain ⟨_,hiH⟩:=a.high
  have hr:g.q+2^i≤g.total:=by unfold total;gcongr
  have hs:=g.scale_pos i
  have hz:=g.hz
  have hz':=g.lt
  rw [show g.scale (i+1)=2*g.scale i by unfold scale;ring]
  unfold gap
  have aux:∀ a b c d:ℝ,a-c≤b-d→a-b≤c-d:=by intros;linarith
  apply aux
  rw [ ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_shift hr
  · intro j hj
    have hl:=g.low (j:=j+2^i) (by omega)
    have hstep:=a.exchange _ (g.high hj) _ ⟨?_,hl.2⟩
    · rw [g.shift] at hstep
      exact exchange (okay_of (hiH _ (g.high hj))) (okay_of (a.low _ hl))
        hz hz' hs (g.scale_le hi) hk hstep
    · rw [← sub_pos,g.shift]
      positivity
  · intro j hj
    exact sub_nonneg.mpr ((okay_of (a.low _ (g.low hj))).mono (by positivity)
      (by gcongr;linarith))
lemma telescope (g:Grid z) (a:AtWidth H L X K) (hk:1≤K) :
    g.gap K H L (z^2)≤g.gap K H L (g.scale 0):=by
  rw [← g.last]
  suffices ∀ i≤g.N,g.gap K H L (g.scale i)≤g.gap K H L (g.scale 0) from this _ le_rfl
  intro i hi
  induction i with
  | zero=>exact le_rfl
  | succ i ih =>
    have hi':i≤g.N:=Nat.le_of_succ_le hi
    exact (g.step a hk hi').trans (ih hi')
lemma initial (g:Grid z) (a:AtWidth H L X K) (hk:1≤K)
    (hint:∀ u∈Set.Icc 0 1,B (H u) (g.scale 0)≤z) :
    g.gap K H L (g.scale 0)≤g.q*z:=by
  have hz:=g.hz
  have hz':=g.lt
  have hs:=g.scale_pos 0
  unfold gap
  refine (sub_le_self _ (sum_nonneg fun j hj =>
    (okay_of (a.low _ (g.low (mem_range.mp hj)))).nonneg (by positivity))).trans ?_
  conv_rhs=>rw [← nsmul_eq_mul, ← card_range g.q, ← sum_const]
  apply sum_le_sum
  intro j hj
  have ll:=hint _ (g.high (mem_range.mp hj))
  have hw:=w_nonneg hz hz'.le hs (g.scale_le (Nat.zero_le _)) hk
  unfold margin
  linear_combination (1-z)*ll+(1-z)*hw+sq_nonneg z
lemma terminal (g:Grid z) (a:AtWidth H L X K) (hk:1≤K) (hx:0≤X)
    (highB:∀ u∈Set.Icc 0 1,X+100*z*(X+K)≤B (H u) (z^2)) :
    g.q*z<g.gap K H L (z^2):=by
  have hz:=g.hz
  have hz':=g.lt
  let Y:=X+2*z*K
  have lowB:∀ j<g.total,B (L (g.point j)) ((1-z)*z^2)≤Y:=by
    intro j hj
    have h:=a.low _ (g.low hj)
    calc
      _≤X+(1-z)*z^2*(K+1):=(okay_of h).le (by positivity) h.2
      _≤X+1*z*(2*K):=by gcongr <;> nlinarith
      _=_:=by unfold Y;ring
  unfold gap
  rw [lt_sub_iff_add_lt]
  calc
    _≤g.q*z + ∑ _j∈range g.total,Y:=add_le_add le_rfl (sum_le_sum fun j hj=>lowB j (mem_range.mp hj))
    _ = ∑ _j∈range g.q,(z+(1+z)*Y):=by
        simp only [sum_const,card_range,nsmul_eq_mul,total_eq];ring
    _<_ := ?_
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr g.qpos.ne')
  intro j hj
  unfold margin
  calc
    _≤z*K+(1+z)*X+2*(2*z*K):=by
        unfold Y
        linear_combination z*hk+2*z*K*hz'.le
    _<(1-z)*(X+100*z*X+70*z*K):=by
        have hp:0<48*z*X+30*z*K:=by positivity
        linear_combination hp+(100*z*X+70*z*K)*g.small
    _≤_:=by
        gcongr 1
        linarith only [w_small hz hz'.le hk,highB _ (g.high (mem_range.mp hj))]
end Grid
lemma width {K X:ℝ} {H L:ℝ→Set Pair} (a:AtWidth H L X K)
    (hk:1≤K) (hx:0≤X)
    (n:ℕ) (hn:(2:ℝ)≤n) (hz:z=1/n) :
    ∃ u∈Set.Icc 0 1, ∃ h∈H u,
      h.x≤X+100*z*(X+K)∧h.d≤(X+100*z*(X+K))/z^2:=by
  have np:0<n:=by exact_mod_cast (by linarith:(0:ℝ)<n)
  have zp:0<z:=by rw [hz];positivity
  obtain ⟨D,hi⟩:=a.high
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (z*(D+1)) (by norm_num:(1:ℝ)<2)
  let g:Grid z:={
    hz:=zp
    small:=by rw [hz];gcongr
    N:=N
    q:=n*2^N
    qpos:=by positivity
    ratio:=by rw [hz];push_cast;field_simp
  }
  have hint:∀ u∈Set.Icc 0 1,B (H u) (g.scale 0)≤z:=by
    intro u hu
    have high:=hi u hu
    refine ((okay_of high).le (g.scale_pos 0).le high.2).trans ?_
    rw [zero_add,Grid.scale,pow_zero,mul_one,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    change z^2*(D+1)≤z*2^N
    linear_combination z*hN.le
  by_contra no
  apply ((g.telescope a hk).trans (g.initial a hk hint)).not_gt
  apply g.terminal a hk hx
  intro u hu
  have ok:=okay_of (hi u hu)
  apply ok.inf
  intro h hh
  obtain ⟨hx',hd⟩:=ok.pos h hh
  by_contra! bad
  unfold value at bad
  refine no ⟨u,hu,h,hh,?_,(le_div_iff₀ (by positivity)).mpr ?_⟩
  · linear_combination bad.le+z^2*hd
  · linarith only [hx',bad,sq_nonneg z]
end Integral
open Filter
variable {K X p:ℝ} {R:Region}
lemma Seed.integrate (seed:Seed R X K) (hk:1≤K) (hx:0≤X)
    (n:ℕ) (hn:(2:ℝ)≤n) :
    let z:ℝ:=1/n
    Reach R (X+100*z*(X+K)) ((X+100*z*(X+K))/z^2):=by
  apply Eventually.frequently
  filter_upwards [seed] with w hw
  obtain ⟨_,a⟩:=hw
  exact Integral.width a hk hx n hn rfl
lemma Seed.precise (seed:Seed R X K) (hk:1≤K) (hx:0≤X)
    (hp:0<p):∃ d,Reach R (X+p) d:=by
  obtain ⟨n,hn⟩:=exists_nat_gt (max 2 (100*(X+K)/p))
  obtain ⟨hn,bd⟩:=max_le_iff.mp hn.le
  refine ⟨_,(seed.integrate hk hx n hn).mono (add_le_add le_rfl ?_) le_rfl⟩
  rw [show 100*(1/(n:ℝ))*(X+K)=100*(X+K)/n by ring]
  exact (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hp).mp bd)
end LP
end Sharp
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.LP
open Real Filter
namespace Coarse
variable {C y t M X K:ℝ} {R:Region}
def fee (C t M g d:ℝ) :=
  C*g^4*(d+exp (-g)+M⁻¹)+C*(t+g)
lemma step (law:Hard R M C (fun g=>C*(t+g))) (hC:1≤C)
    {x d g:ℝ} (r:Reach R x d) (hg:C≤g) (hd:0≤d) :
    Reach R (x+fee C t M g d) (exp (-g)):=by
  rw [fee, ← add_assoc]
  exact r.hard law hC hg hd
lemma first (hC:1≤C) (ht:C≤t) (hm:M⁻¹≤1) :
    fee C t M C (404*C*t)≤(406*C^6+2*C)*t:=by
  have h1:1≤t:=hC.trans ht
  have he:exp (-C)≤1:=exp_le_one_iff.mpr (by linarith)
  have hi:=one_le_mul_of_one_le_of_one_le hC h1
  unfold fee
  calc
    _≤C*C^4*(404*C*t+C*t+C*t)+C*(t+t):=by
        have he':=he.trans hi
        have hm':=hm.trans hi
        gcongr
    _=_:=by ring
lemma second (hC:1≤C) (hy:C≤y) (hyt:y≤t) (ht:y^4=t) (hm:M⁻¹≤1) :
    fee C t M y (exp (-C))≤5*C*t:=by
  have h1:1≤t:=by linarith
  have he:exp (-C)≤1:=exp_le_one_iff.mpr (by linarith)
  have he':exp (-y)≤1:=exp_le_one_iff.mpr (by linarith)
  rw [fee,ht]
  calc
    _≤C*t*(1+1+1)+C*(t+t):=by gcongr
    _=_:=by ring
lemma third (h:Large C y) (hyt:y≤t) (ht:y^4=t) (hm:M⁻¹≤exp (-y)) :
    fee C t M (10*t) (exp (-y))≤14*C*t:=by
  obtain ⟨ci,cy,ten,rate⟩:=h
  have h1:1≤t:=by linarith
  have he:exp (-(10*t))≤exp (-y):=exp_le_exp.mpr (by linarith)
  have hprod:(10*t)^4*exp (-y)≤t:=by
    refine le_trans ?_ h1
    rw [exp_neg, ← div_eq_mul_inv,div_le_one (exp_pos _)]
    calc
      _≤(y*t)^4:=by gcongr
      _=y^20:=by rw [← ht];ring
      _≤_:=rate
  unfold fee
  linear_combination C*(10*t)^4*he+C*(10*t)^4*hm+3*C*hprod
def factor (C:ℝ):=122*C+406*C^6
lemma run (h:Large C y) (ht:y^4=t) (hm:exp (t/10)≤M)
    (hx:0≤X) (hk:1≤K) (hxt:X≤C*t) (hkt:K≤C*t)
    (seed:Seed R X K) (law:Hard R M C (fun g=>C*(t+g))) :
    Reach R (factor C*t) (exp (-10*t)):=by
  have ci:=h.ci
  have cy:=h.cy
  have ten:=h.ten
  have hy2:y^2≤t:=by rw [← ht];exact pow_le_pow_right₀ (by linarith) (by decide)
  have hy:y≤t/10:=by nlinarith only [hy2,ten]
  have hyt:y≤t:=by linarith
  have ht1:1≤t:=by linarith
  have hm':M⁻¹≤exp (-y):=by
    rw [exp_neg]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr hy).trans hm)
  have hm1:M⁻¹≤1:=hm'.trans (exp_le_one_iff.mpr (by linarith))
  have r0:Reach R (101*C*t) (404*C*t):=by
    apply (seed.integrate hk hx 2 (by norm_num)).mono <;> push_cast
    · linear_combination 51*hxt+50*hkt
    · linear_combination 204*hxt+200*hkt
  have r1:=step law ci r0 le_rfl (by positivity)
  have r2:=step law ci r1 cy (by positivity)
  have r3:=step law ci r2 (by linarith:C≤10*t) (by positivity)
  rw [neg_mul]
  refine r3.mono ?_ le_rfl
  unfold factor
  linarith only [first ci (cy.trans hyt) hm1,second ci cy hyt ht hm1,third h hyt ht hm']
lemma main (C:ℝ) (hC:1≤C) :
    ∃ D:ℝ,1≤D ∧
      ∀ᶠ t:ℝ in atTop, ∀ M:ℝ,exp (t/10)≤M →
      ∀ R X K,0≤X→X≤C*t→1≤K→K≤C*t →
      Seed R X K →
      Hard R M C (fun g=>C*(t+g)) →
      Reach R (D*t) (exp (-10*t)):=by
  refine ⟨factor C,by unfold factor;linarith [show 0≤C^6 by positivity], ?_⟩
  have large:∀ᶠ t in atTop,Large C (sqrt (sqrt t)) :=
    (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop).eventually (large_eventually hC)
  filter_upwards [large,eventually_ge_atTop 0] with t h ht
  intro M hm R X K hx hxt hk hkt seed law
  exact run h (by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg t),sq_sqrt ht])
    hm hx hk hxt hkt seed law
end Coarse
end LP
end Sharp
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.LP
open Real
namespace Iterate
lemma exp_step (y:ℝ):2*exp (-(y+1))≤exp (-y):=by
  calc
    _≤exp 1*exp (-(y+1)):=by gcongr;linarith [add_one_le_exp (1:ℝ)]
    _=_:=by rw [← exp_add];congr 1;ring
variable {C p X K M y d G:ℝ} {R:Region}
lemma softFee (h:Large C y) (hd:d≤C*(5*(y+1))) :
    exp (-(5*y))*(2+d)≤exp (-4*y):=by
  obtain ⟨ci,cy,ten,rate⟩:=h
  have y1:1≤y:=by linarith
  have bd:2+d≤exp y:=by
    calc
      _≤2+y*(5*(y+1)):=add_le_add le_rfl (hd.trans (by gcongr))
      _≤y^3:=by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr ten)]
      _≤y^20:=by gcongr;decide
      _≤_:=rate
  calc
    _≤exp (-(5*y))*exp y:=by gcongr
    _=_:=by rw [← exp_add];congr 1;ring
lemma downStep (h:Large C y) (law:Soft R p C)
    (r:Reach R (X+p+2*exp (-(y+1))) (C*(5*(y+1)))) :
    Reach R (X+p+2*exp (-y)) (C*(5*y)):=by
  have hg:C≤5*y:=by linarith [h.cy,h.ten]
  apply (r.soft law h.ci hg).mono _ le_rfl
  have:exp (-4*y)≤exp (-y):=exp_le_exp.mpr (by linarith [h.ten])
  linarith only [softFee h le_rfl,this,exp_step y]
lemma down (big:∀ y≥G,Large C y) (hp:exp (-G)≤p) (hx:0≤X) (hk:1≤K)
    (seed:Seed R X K) (law:Soft R p C) :
    Reach R (X+3*p) (C*(5*G)):=by
  let P (y:ℝ):=Reach R (X+p+2*exp (-y)) (C*(5*y))
  have ci:=(big G le_rfl).ci
  have hG:=(big G le_rfl).ten
  have desc (n:ℕ):P (G+n)→P G:=by
    induction n with
    | zero=>simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact fun h=>ih (downStep (big _ (by simp)) law h)
  obtain ⟨d,r⟩:=seed.precise hk hx ((exp_pos _).trans_le hp)
  obtain ⟨n,hn⟩:=exists_nat_gt d
  have atG:P G:=by
    apply desc n
    exact r.mono (by simp;positivity) (by nlinarith)
  exact Reach.mono atG (by linarith) le_rfl
lemma clip (big:∀ y≥G,Large C y) (hp:exp (-G)≤p) (hx:0≤X) (hk:1≤K)
    (seed:Seed R X K) (law:Soft R p C) :
    Reach R (X+(4+10*C*G)*p) (exp (-2*G)):=by
  have h:=big G le_rfl
  have hG:=h.ten
  have hp0:0<p:=(exp_pos _).trans_le hp
  let cost d:=X+3*p+p*(C*(5*G)-d)
  let S:={d | d≤C*(5*G)∧Reach R (cost d) d}
  have ne:S.Nonempty:=⟨_,le_rfl,by simpa [cost] using down big hp hx hk seed law⟩
  have bd:BddBelow S:=⟨-1,fun _ hd=>hd.2.lower seed⟩
  obtain ⟨d,hdS,near⟩:=exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ (exp_pos (-3*G)))
  have hd:=hdS.1
  have hg:C≤5*G:=by linarith [h.cy]
  rcases hdS.2.split (exp (-3*G)+exp (-(5*G))) law h.ci hg with r | r
  ·
    exfalso
    have hd':d≤C*(5*(G+1)):=by linarith only [hd,h.ci]
    have better:d - exp (-3*G)∈S:=by
      refine ⟨(sub_le_self _ (exp_pos _).le).trans hd,r.mono ?_ (by linarith)⟩
      have fee:=softFee h hd'
      rw [show -4*G = -G + -3*G by ring,exp_add] at fee
      unfold cost
      linear_combination fee+exp (-3*G)*hp
    linarith only [csInf_le bd better,near]
  ·
    refine r.mono ?_ ?_
    · unfold cost
      linear_combination p*(hdS.2.lower seed)
    · have:exp (-(5*G))≤exp (-3*G):=exp_le_exp.mpr (by linarith)
      calc
        _≤3*exp (-3*G):=by linarith
        _≤exp G*exp (-3*G):=by gcongr;linarith [add_one_le_exp G]
        _=_:=by rw [← exp_add];congr 1;ring
lemma hardFactor (h:Large C y) :
    2*(C*(2*(y+1))^4)≤exp y ∧
    C*(2*(y+1))^4≤16*((y+1)^6-y^6):=by
  obtain ⟨ci,cy,ten,rate⟩:=h
  have y1:1≤y:=by linarith
  constructor
  · have hy:2*(y+1)≤y^2:=by nlinarith
    calc
      _≤y*(y*(y^2)^4):=by gcongr;linarith
      _=y^10:=by ring
      _≤y^20:=by gcongr;decide
      _≤_:=rate
  · have cy':C≤y+1:=by linarith
    have pow:y^5≤(y+1)^5:=by gcongr;linarith
    linear_combination (2*(y+1))^4*cy'+16*y*pow
def upCost (M X y:ℝ):=X - 2*exp (-y)+16*y^6*M⁻¹
lemma upStep (h:Large C y) (hm:1≤M) (law:Hard R M C (fun _=>0))
    (r:Reach R (upCost M X y) (exp (-2*y))) :
    Reach R (upCost M X (y+1)) (exp (-2*(y+1))):=by
  have hg:C≤2*(y+1):=by linarith [h.cy,h.ten]
  rw [neg_mul]
  apply (r.hard law h.ci hg (exp_pos _).le).mono _ le_rfl
  obtain ⟨factor,dy⟩:=hardFactor h
  have ci:=h.ci
  have he:exp (-(2*(y+1)))≤exp (-2*y):=exp_le_exp.mpr (by linarith)
  have hid:exp y*exp (-2*y)=exp (-y):=by rw [← exp_add];congr 1;ring
  unfold upCost
  linear_combination exp (-2*y)*factor+M⁻¹*dy+C*(2*(y+1))^4*he+hid+exp_step y
lemma up (big:∀ y≥G,Large C y) (hm:1≤M)
    (law:Hard R M C (fun _=>0)) (r:Reach R X (exp (-2*G))) (g:ℝ) :
    Reach R (X+2*exp (-G)+16*g^6*M⁻¹) (exp (-g)):=by
  have hG:=(big G le_rfl).ten
  rcases le_total g (2*G) with hg|hg
  · exact r.mono ((le_add_of_nonneg_right (by positivity:0≤2*exp (-G))).trans
      (le_add_of_nonneg_right (by positivity))) (exp_le_exp.mpr (by linarith))
  have iterate (n:ℕ) :
      Reach R (upCost M (X+2*exp (-G)) (G+n)) (exp (-2*(G+n))):=by
    induction n with
    | zero =>
      rw [Nat.cast_zero,add_zero,upCost,add_sub_cancel_right]
      exact r.mono (le_add_of_nonneg_right (by positivity)) le_rfl
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact upStep (big _ (by simp)) hm law ih
  have hy:G + ⌈g/2-G⌉₊ ≤ g:=by
    linarith [Nat.ceil_lt_add_one (by linarith:0≤g/2-G)]
  refine (iterate ⌈g/2-G⌉₊).mono ?_ (exp_le_exp.mpr (by linarith [Nat.le_ceil (g/2-G)]))
  unfold upCost
  exact add_le_add (sub_le_self _ (by positivity)) (by gcongr)
end Iterate
end LP
end Sharp
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.LP
open Real Filter
lemma solution:Solution where
  coarse:=Coarse.main
  sharp C ci:=by
    obtain ⟨A,hA⟩:=eventually_atTop.mp (large_eventually ci)
    have ten:=(hA A le_rfl).ten
    let D:=16+20*C*A
    have hd:16≤D:=le_add_of_nonneg_right (by positivity)
    refine ⟨D,by linarith, ?_⟩
    intro M p hm hp hp' R X K hx hk seed hard soft g _
    have hl:1≤2*log (3/p):=by
      have ge:3≤3/p:=(le_div_iff₀ hp).mpr (by linarith)
      linarith [log_le_log (by norm_num) ge,
        one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<3)]
    let G:=A*(2*log (3/p))
    have hG:A≤G:=le_mul_of_one_le_right (by positivity) hl
    have big:∀ y≥G,Large C y:=fun y hy=>hA y (hG.trans hy)
    have fee:exp (-G)≤p:=by
      rw [← le_log_iff_exp_le hp]
      have ge:2*log (3/p)≤G :=
        le_mul_of_one_le_left (by linarith) (by linarith)
      have e:=log_div (by norm_num:(3:ℝ)≠0) hp.ne'
      linarith [log_nonneg (by norm_num:(1:ℝ)≤3)]
    have r:=Iterate.up big hm hard (Iterate.clip big fee hx hk seed soft) g
    apply r.mono _ le_rfl
    rw [mul_add, ← add_assoc,div_eq_mul_inv _ M]
    apply add_le_add
    · unfold G at fee ⊢
      unfold D
      linear_combination 2*fee+8*p*hl+2*hp.le
    · rw [mul_assoc]
      gcongr
end LP
end Sharp
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet
open scoped Matrix
variable {E:Geo} {P Q:Pt} {d j k:ℕ} {f g:FF E} {R:Type*} [CommRing R]
abbrev Block (d j:ℕ) (R:Type*):=Matrix (Coord d j) (Coord d j) R
lemma card_coord [NeZero d]:Fintype.card (Coord d j)=j*d^2:=by
  simp [Coord,Grid.card,mul_comm]
open Classical
def RegularGrid (d:ℕ) (P:Pt) (f:FF E):=∀ t:Grid d,f.Reg (P+t.val)
def UnitGrid (d:ℕ) (P:Pt) (f:FF E):=∀ t:Grid d,f.Jump (P+t.val) 0
lemma UnitGrid.regular (h:UnitGrid d P f):RegularGrid d P f:=fun t=>(h t).reg
lemma UnitGrid.ne (h:UnitGrid d P f):f≠0:=(h 0).ne
lemma UnitGrid.inv (h:UnitGrid d P f):UnitGrid d P f⁻¹:=fun t=>(h t).inv
lemma RegularGrid.add (hf:RegularGrid d P f) (hg:RegularGrid d P g) :
    RegularGrid d P (f+g):=fun t=>(hf t).add (hg t)
lemma RegularGrid.mul (hf:RegularGrid d P f) (hg:RegularGrid d P g) :
    RegularGrid d P (f*g):=fun t=>(hf t).times (hg t)
lemma RegularGrid.shift (hf:RegularGrid d P f) (t:Grid d) :
    (shift t.val f).Reg P:=(reg_shift ..).mpr (hf t)
namespace Read
variable [Algebra ℂ R] (A:Read E P R)
def obs (d j:ℕ) (f:FF E) (i:Coord d j):R :=
  cf i.2 ((A.move j).get (shift i.1.val f))
lemma obs_add (hf:RegularGrid d P f) (hg:RegularGrid d P g) :
    A.obs d j (f+g)=A.obs d j f+A.obs d j g:=by
  ext;rw [obs,map_add,Read.add _ (hf.shift _) (hg.shift _),map_add];rfl
lemma obs_smul (hf:RegularGrid d P f) (c:ℂ) :
    A.obs d j (c•f)=c•A.obs d j f:=by
  ext;rw [obs,map_smul,Read.smul _ (hf.shift _),cf_smul];rfl
lemma obs_atPoint (f) :
    (A.atPoint Q).obs d j f=A.obs d j (shift (Q-P) f):=by
  ext;rw [obs,move_atPoint,atPoint_get,obs,shift_shift,shift_shift,add_comm (Q-P)]
lemma move_here:(here E P).move j=taylorAt E j P:=by
  apply Read.ext
  intro f hf
  apply Jet.ext;intro i;rw [cf_move _ hf,here_get,moving_eval _ hf]
lemma obs_here (f:FF E) (i) :
    (here E P).obs d j f i=cf i.2 ((taylorAt E j (P+i.1.val)).get f):=by
  rw [obs,move_here,taylor_shift]
lemma obs_constant (f:FF E) :
    (constantAt E P R).obs d j f=algebraMap ℂ R ∘ (here E P).obs d j f:=by
  ext;rw [obs,move_constantAt,cf_extend,Function.comp_apply,obs,move_here]
end Read
section
variable {ι κ S:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Ring S]
def separate :
    (ι→Matrix κ κ S) →+* Matrix (ι×κ) (ι×κ) S :=
  (Matrix.reindexRingEquiv S (Equiv.prodComm _ _)).toRingHom.comp
    (Matrix.blockDiagonalRingHom _ _ _)
lemma separate_apply (M:ι→Matrix κ κ S) (x y) :
    separate M x y=if x.1=y.1 then M x.1 x.2 y.2 else 0:=by rfl
lemma separate_vec (M:ι→Matrix κ κ S) (v) (x) :
    (separate M *ᵥ v) x = ∑ i,M x.1 x.2 i*v (x.1,i):=by
  simp [Matrix.mulVec,dotProduct,separate_apply,Fintype.sum_prod_type,
    ite_mul]
lemma separate_mul (M:ι→Matrix κ κ S) (N:Matrix (ι×κ) (ι×κ) S) (x y) :
    (separate M*N) x y = ∑ i,M x.1 x.2 i*N (x.1,i) y :=
  separate_vec M (fun z=>N z y) x
lemma mul_separate (M:ι→Matrix κ κ S) (N:Matrix (ι×κ) (ι×κ) S) (x y) :
    (N*separate M) x y = ∑ i,N x (y.1,i)*M y.1 i y.2:=by
  simp [Matrix.mul_apply,separate_apply,Fintype.sum_prod_type,
    mul_ite]
end
namespace Read
variable [Algebra ℂ R] (A:Read E P R)
def mult (d j:ℕ) [NeZero d] (f:FF E):Block d j R :=
  separate (fun t=>regular ((A.move j).get (shift t.val f)))
variable [NeZero d]
lemma mult_apply (f) (x y:Coord d j) :
    A.mult d j f x y =
      if x.1=y.1∧y.2≤x.2 then A.obs d j f (x.1,diff x.2 y.2) else 0:=by
  rw [mult,separate_apply,regular_apply,cf_mul_ind_pow]
  simp only [← Fin.le_def, ← ite_and,obs]
lemma mult_mul (hf:RegularGrid d P f) (hg:RegularGrid d P g) :
    A.mult d j (f*g)=A.mult d j f*A.mult d j g:=by
  unfold mult
  rw [← map_mul]
  congr 1
  funext t
  rw [map_mul,Read.mul _ (hf.shift _) (hg.shift _),map_mul];rfl
@[simp] lemma mult_one:A.mult d j 1=1:=by
  unfold mult
  rw [← map_one separate]
  congr 1;ext;simp
lemma mult_unit (hf:UnitGrid d P f):IsUnit (A.mult d j f):=by
  refine ⟨⟨A.mult d j f,A.mult d j f⁻¹, ?_, ?_⟩,rfl⟩
  · rw [← A.mult_mul hf.regular hf.inv.regular,mul_inv_cancel₀ hf.ne,mult_one]
  · rw [← A.mult_mul hf.inv.regular hf.regular,inv_mul_cancel₀ hf.ne,mult_one]
lemma obs_mul (hf:RegularGrid d P f) (hg:RegularGrid d P g) :
    A.obs d j (f*g)=A.mult d j f *ᵥ A.obs d j g:=by
  ext
  rw [obs,map_mul,Read.mul _ (hf.shift _) (hg.shift _),mult,separate_vec,cf_mul]
  simp only [regular_apply,obs]
end Read
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet Divisor Classical Module
open scoped Matrix
structure Packet (E:Geo) (d j:ℕ) [NeZero d] where
  b:Pt
  nonzero:(j*d)•b≠0
namespace Packet
lemma eq_of_b {E:Geo} {d j:ℕ} [NeZero d] {A B:Packet E d j} (h:A.b=B.b):A=B:=by
  cases A;cases B;simp_all
variable {E:Geo} {d j:ℕ} [NeZero d] (H:Packet E d j)
  {P Q:Pt} {f g:FF E}
def α:=(j*d)•H.b
lemma b_ne:H.b≠0:=fun e=>H.nonzero (by rw [e,smul_zero])
include H in
lemma j_pos:0<j:=Nat.pos_of_ne_zero fun e=>H.nonzero (by simp [e])
def poles:Divisor:=j•fiber d (-H.b)
lemma poles_apply (P) :
    H.poles P=if H.b+d•P=0 then (j:ℤ) else 0:=by
  simp [poles,fiber_apply,atom,Finsupp.single_apply, ← neg_eq_iff_add_eq_zero]
lemma poles_degree:degree H.poles=j*(d:ℤ)^2:=by simp [poles]
def Clear (P:Pt):Prop:=H.b+d•P≠0
def Safe (P:Pt):Prop:=(j*d)•(H.b+d•P)≠0
lemma Safe.clear {H:Packet E d j} (h:H.Safe P):H.Clear P :=
  fun e=>h (by rw [e,smul_zero])
lemma safe0:H.Safe 0:=by simpa [Safe] using H.nonzero
lemma clear0:H.Clear 0:=H.safe0.clear
@[simp] lemma clear_grid (t:Grid d) :
    H.Clear (P+t.val)↔H.Clear P:=by simp [Clear,smul_add,t.val_killed]
lemma safe_grid (t:Grid d):H.Safe t.val:=by simpa [Safe,t.val_killed] using H.nonzero
lemma regular (h:H.Clear P) (hf:f.Fits H.poles):f.Reg P :=
  hf.reg (by rw [poles_apply,ite_eq_right h])
lemma regular_grid (h:H.Clear P) (hf:f.Fits H.poles):RegularGrid d P f :=
  fun t=>H.regular (by simpa) hf
def slide (h:H.Safe P):Packet E d j:=⟨H.b+d•P,h⟩
@[simp] lemma slide_b (h:H.Safe P):(H.slide h).b=H.b+d•P:=rfl
lemma slide_poles (h:H.Safe P) (Q) :
    (H.slide h).poles Q=H.poles (Q+P):=by
  simp [poles_apply,add_comm Q P,smul_add,add_assoc]
lemma slide_fits (h:H.Safe P) (hf:f.Fits H.poles) :
    (shift P f).Fits (H.slide h).poles:=by
  intro Q;rw [slide_poles,van_shift];exact hf _
lemma slide_clear (h:H.Safe P):(H.slide h).Clear Q↔H.Clear (P+Q):=by
  simp [Clear,smul_add,add_assoc]
lemma shift_grid (t:Grid d) (hf:f.Fits H.poles) :
    (shift t.val f).Fits H.poles:=by
  have h:H.slide (H.safe_grid t)=H:=by apply Packet.eq_of_b;simp [t.val_killed]
  simpa [h] using H.slide_fits (H.safe_grid t) hf
abbrev V:=space E H.poles
lemma dim:finrank ℂ H.V=Fintype.card (Coord d j):=by
  have:=H.j_pos
  have hd:=NeZero.pos d
  rw [rr E (by rw [poles_degree];positivity),card_coord,poles_degree]
  norm_cast
def diff:Divisor:=H.poles - j•fiber d 0
lemma diff_degree:degree H.diff=0:=by simp [diff,poles_degree]
lemma diff_abel:abelSum H.diff = -H.α:=by
  simp [diff,poles,abel_fiber d E,α,mul_smul]
lemma diff_grid (t:Grid d):H.diff t.val = -j:=by
  simp [diff,poles_apply,t.val_killed,H.b_ne,fiber_apply]
lemma diff_outside (h:d•P≠0):H.diff P=H.poles P:=by
  simp [diff,fiber_apply,h]
end Packet
def input (d j:ℕ) {E:Geo} (f:FF E):Coord d j→ℂ :=
  (Read.here E 0).obs d j f
lemma input_apply {E:Geo} {d j} (f:FF E) (i) :
    input d j f i=cf i.2 ((taylorAt E j i.1.val).get f):=by
  rw [input,Read.obs_here,zero_add]
namespace Packet
variable {E:Geo} {d j:ℕ} [NeZero d] (H:Packet E d j)
  {P Q:Pt} {f g:FF E} {R:Type*} [CommRing R] [Algebra ℂ R]
lemma unique_zero (hf:f.Fits H.poles) (hz:input d j f=0):f=0:=by
  have h:f.Fits H.diff:=by
    intro P
    by_cases hP:d•P=0
    · let t:Grid d:=⟨P,mem_grid.mpr hP⟩
      have hr:=H.regular (H.safe_grid t).clear hf
      change f.Van t.val (-H.diff t.val)
      rw [diff_grid,neg_neg,(Chart.std E _).van_iff hr]
      apply Jet.ext;intro i
      have hi:=congrFun hz (t,i)
      rw [input_apply] at hi
      rw [map_zero];exact hi
    rw [H.diff_outside hP];exact hf _
  exact h.zero_of_abel H.diff_degree.le (by rw [diff_abel,neg_ne_zero];exact H.nonzero)
def observe (h:H.Clear P) (A:Read E P R) :
    H.V →ₗ[ℂ] (Coord d j→R) where
  toFun x:=A.obs d j x.val
  map_add' x y:=A.obs_add (H.regular_grid h x.property) (H.regular_grid h y.property)
  map_smul' c x:=A.obs_smul (H.regular_grid h x.property) c
lemma observe_bijective :
    Function.Bijective (H.observe H.clear0 (Read.here E 0)):=by
  have hi:Function.Injective (H.observe H.clear0 (Read.here E 0)):=by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    exact fun x h=>Subtype.ext (H.unique_zero x.property h)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dim,finrank_fintype_fun_eq_card])).mp hi⟩
def encode:H.V ≃ₗ[ℂ] (Coord d j→ℂ) :=
  LinearEquiv.ofBijective _ H.observe_bijective
lemma encode_apply (x:H.V):H.encode x=input d j x.val:=by rfl
lemma unique (hf:f.Fits H.poles) (hg:g.Fits H.poles)
    (he:input d j f=input d j g):f=g :=
  congrArg Subtype.val (show (⟨f,hf⟩:H.V)=⟨g,hg⟩ from
    H.encode.injective (by rw [encode_apply,encode_apply];exact he))
def column (i:Coord d j):FF E:=(H.encode.symm (Pi.single i 1)).val
lemma column_fits (i):(H.column i).Fits H.poles:=space_fits _
@[simp] lemma input_column (i):input d j (H.column i)=Pi.single i 1:=by
  rw [column, ← H.encode_apply,LinearEquiv.apply_symm_apply]
lemma taylor_column (i) (t:Grid d) :
    (taylorAt E j t.val).get (H.column i) =
      if t=i.1 then ind^i.2.val else 0:=by
  rcases i with ⟨u,n⟩
  apply Jet.ext;intro k
  rw [← input_apply (d:=d) _ (t,k),input_column]
  by_cases e:t=u <;> simp [Pi.single_apply,e,Fin.val_inj]
lemma column_vanish {i} {t:Grid d} (hne:t≠i.1) :
    (H.column i).Van t.val j:=by
  have hr:=H.regular (H.safe_grid t).clear (H.column_fits i)
  exact ((Chart.std E _).van_iff hr).mpr ((H.taylor_column i t).trans (ite_eq_right hne))
lemma column_center (n:Fin j) :
    (H.column (0,n) - u E^n.val).Van 0 j:=by
  have hr:=H.regular H.clear0 (H.column_fits (0,n))
  rw [← (Chart.std E _).get_eq_iff hr ((reg_u E).power _),
    Read.pow _ (reg_u E)]
  change (taylorAt E j 0).get _=(taylorAt E j 0).get _^_
  rw [taylor_u]
  exact (H.taylor_column _ 0).trans (ite_eq_left rfl)
lemma column_translate (i:Coord d j) :
    shift i.1.val (H.column i)=H.column (0,i.2):=by
  apply H.unique (H.shift_grid _ (H.column_fits _)) (H.column_fits _)
  funext k
  rw [input_apply,taylor_shift,input_apply,show k.1.val+i.1.val=(k.1+i.1).val from rfl,
    H.taylor_column i (k.1+i.1),taylor_column]
  simp
variable {K:Amb}
structure Based (K:Amb) (H:Packet E d j):Prop where
  point:H.b∈Defined E K
  grid_le:grid d≤Defined E K
variable {H}
lemma Based.grid (h:H.Based K) (t:Grid d):t.val∈Defined E K :=
  h.grid_le t.property
lemma Based.galois (h:H.Based K) (hf:f.Fits H.poles) {s} (hs:Fixes s K) :
    (FF.galois s f).Fits H.poles:=by
  intro Q
  obtain ⟨Q,rfl⟩:=(E.auto s).surjective Q
  have he:H.poles (E.auto s Q)=H.poles Q:=by
    rw [poles_apply,poles_apply]
    have:H.b+d•E.auto s Q=E.auto s (H.b+d•Q):=by
      rw [map_add,map_nsmul,h.point s hs]
    simp only [this,map_eq_zero_iff _ (E.auto s).injective]
  rw [van_galois,he]
  exact hf Q
lemma Based.column (h:H.Based K) (i):(H.column i).Based K:=by
  intro s hs
  apply H.unique (h.galois (H.column_fits i) hs) (H.column_fits i)
  funext k
  rw [input_apply, ← h.grid k.1 s hs,Chart.taylor_galois,cf_extend,
    ← input_apply _ k,input_column]
  simp [Pi.single_apply]
end Packet
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.Packet
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Divisor Filter
variable {E:Geo} {w:World} {d j:ℕ} [NeZero d]
  {H:Packet E d j} {P Q:Pt} {M:ℝ}
def residueDiv (H:Packet E d j) (P:Pt):Divisor:=H.diff+atom (P+H.α) - atom P
structure Dual (H:Packet E d j) (w:World) (P) where
  g:FF E
  div:g.HasDiv (H.residueDiv P)
  c:ℝ
  pos:0<c
  formula:∀ᶠ X in cofinite,g.Jump X 0 ∧
    w.v (g.eval X)=c*(E.delta w (H.b+d•X)/E.delta w (d•X))^j *
      (E.delta w (X-P-H.α)/E.delta w (X-P))
lemma dual_exists (H:Packet E d j) (w:World) (P):Nonempty (H.Dual w P):=by
  have h:degree (H.residueDiv P)=0:=by simp [residueDiv,diff_degree]
  obtain ⟨g,hg⟩:=principal_exists E h (by simp [residueDiv,diff_abel])
  obtain ⟨c,hc,eg⟩:=hg.green_eq w
  obtain ⟨a,ha,ea⟩:=green_fiber d E w (-H.b)
  obtain ⟨b,hb,eb⟩:=green_fiber d E w 0
  refine ⟨g,hg,c*(a/b)^j,by positivity,?_⟩
  have avoid (R:Pt):∀ᶠ X in cofinite,X≠R:=le_cofinite_iff_eventually_ne.mp le_rfl _
  filter_upwards [generic_zero (H.residueDiv P),avoid P,avoid (P+H.α),
    (tendsto_mul d).eventually (avoid (-H.b)),(tendsto_mul d).eventually (avoid 0)]
    with X hx hxP hxα hxb hx0
  refine ⟨(hg X).congr hx, ?_⟩
  rw [eg X hx,residueDiv,diff,poles,green_sub,green_add,green_sub,
    green_atom _ _ hxP,green_atom _ _ hxα,green_nsmul,green_nsmul,
    ea _ hxb,eb _ hx0, ← sub_sub,sub_neg_eq_add,add_comm _ H.b,sub_zero]
  simp only [div_eq_mul_inv,mul_inv, ← inv_pow,mul_pow]
  ring
namespace Dual
variable (L:H.Dual w P)
lemma at_target (hn:d•P≠0) (hp:H.Clear P) :
    L.g.Jump P (-1):=by
  have ne:P≠P+H.α:=by simpa using (show H.α≠0 from H.nonzero)
  apply (L.div P).congr
  simp [residueDiv,H.diff_outside hn,poles_apply,ne,(show _≠_ from hp)]
lemma off (hne:Q≠P):L.g.Van Q (H.diff Q):=by
  apply (L.div Q).van.mono
  simpa [residueDiv,hne] using (atom_nonneg (P+H.α) Q:0≤atom (P+H.α) Q)
lemma zero (hne:P≠0):L.g.Van 0 (-j):=by
  rw [← H.diff_grid 0]
  exact L.off hne.symm
lemma reg (hne:Q≠P) (hn:d•Q≠0):L.g.Reg Q :=
  (L.off hne).reg (by rw [H.diff_outside hn,poles_apply];split <;> omega)
lemma inv (hQ:H.Clear Q) (hne:Q≠P+H.α):L.g⁻¹.Reg Q:=by
  apply (L.div Q).inv.van.reg
  rw [neg_nonneg,residueDiv,Finsupp.sub_apply,Finsupp.add_apply,atom_ne hne,add_zero,sub_nonpos]
  apply le_trans _ (atom_nonneg P Q)
  rcases eq_or_ne (d•Q) 0 with hn|hn
  · let t:Grid d:=⟨Q,hn⟩
    change H.diff t.val≤0
    rw [diff_grid];omega
  rw [H.diff_outside hn,poles_apply,ite_eq_right hQ]
  exact le_rfl
lemma cancel (n:Fin j) (Q) (hq:Q≠0) (hne:Q≠P) :
    (H.column (0,n)*L.g).Reg Q:=by
  have hv:(H.column (0,n)).Van Q (-H.diff Q):=by
    rcases eq_or_ne (d•Q) 0 with hn|hn
    · let t:Grid d:=⟨Q,hn⟩
      have ht:t≠0:=fun he=>hq (congrArg Subtype.val he)
      change (H.column (0,n)).Van t.val (-H.diff t.val)
      rw [diff_grid,neg_neg]
      exact H.column_vanish ht
    rw [H.diff_outside hn]
    exact H.column_fits _ _
  exact (hv.mul (L.off hne)).reg (by omega)
lemma estimate {D:Disk E w} (hd:D.Tiny) (h0:D.center=0)
    (hn:d•P≠0) (hp:H.Clear P) {B:ℝ}
    (hb:D.Holds (L.g/pole E j) B) (n:Fin j) :
    w.v ((H.column (0,n)).eval P)*w.v (coeff L.g P) ≤
      B*(E.slack w^40/D.r)^j:=by
  have hu:D.Holds (u E) 1:=by
    have:=hd.param
    rw [h0,param_zero] at this
    exact this.mono (by exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (E.one_le_slack w) (by decide:12≤32)) D.pos.le).trans hd)
  have hp0:P≠0:=by rintro rfl;simp at hn
  have hf:=H.regular hp (H.column_fits (0,n))
  have hv:=(L.at_target hn hp).van
  rw [← map_mul,coeff, ← eval_mul hf (show (L.g*param E P).Reg P from
    hv.mul (jump_param E P).van), ← mul_assoc]
  have k:=(hu.pow n.val).mul hb
  rw [one_pow,one_mul] at k
  apply peel hd h0 hp0 H.j_pos (hf.mul_right hv) (L.cancel n) k
  rw [mul_assoc,div_mul_cancel₀ _ (jump_pole E j).ne, ← sub_mul]
  exact ((H.column_center n).mul (L.zero hp0)).reg (by omega)
end Dual
end OAI.NumberTheory.RFS.Jets.Packet
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.Packet
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter
variable {E:Geo} {w:World} {d j:ℕ} [NeZero d]
  {H:Packet E d j} {P Q:Pt} {M:ℝ}
structure Budget (H:Packet E d j) (w:World) (P:Pt) (M:ℝ):Prop where
  slack:E.slack w≤M
  loss:w.loss d≤M
  inv:1≤w.v (d:ℂ)*M
  alpha:1≤E.rho w H.α*M
  site:1≤E.rho w (H.b+d•P)*M
private lemma smallerInv {x y:ℝ} (hy:0<y):x<y⁻¹↔x*y<1:=by
  rw [←one_div,lt_div_iff₀ hy]
private lemma boundDelta {X:Pt} {n:ℕ} (hs:E.slack w≤M)
    (u:1≤E.rho w X*M^n):1≤E.delta w X*M^(n+1):=by
  have hM:=zero_le_one.trans ((E.one_le_slack _).trans hs)
  have a:=(E.delta_compare w X).2.trans (mul_le_mul_of_nonneg_right hs (E.delta_nonneg ..))
  convert u.trans (mul_le_mul_of_nonneg_right a (pow_nonneg hM _)) using 1
  rw [pow_succ];ring
private lemma awayDelta {X Y:Pt} (n:ℕ) (hs:E.slack w≤M) (small:n+1≤32)
    (u:1≤E.rho w X*M^n) (v:E.rho w Y<(M^32)⁻¹) :
    1≤E.delta w (Y-X)*M^(n+2):=by
  have hM:=(E.one_le_slack _).trans hs
  have h0:=zero_le_one.trans hM
  apply boundDelta (n:=n+1) hs
  have d:=(E.rho_sub_rules w Y X).2.2
  have l:=(E.slack_basic w).2.trans hs
  have a:=d.trans (mul_le_mul_of_nonneg_right l ((E.rho_nonneg ..).trans (le_max_left _ _)))
  have t:=u.trans (mul_le_mul_of_nonneg_right a (pow_nonneg h0 _))
  rw [mul_comm M,mul_assoc,mul_comm M,←pow_succ,max_mul_of_nonneg _ _ (pow_nonneg h0 _)] at t
  apply (le_max_iff.mp t).resolve_left
  exact ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM small) (E.rho_nonneg ..)).trans_lt
    ((smallerInv (pow_pos (zero_lt_one.trans_le hM) _)).mp v)).not_ge
private lemma divideDelta {X Y:Pt} {n:ℕ} (hs:E.slack w≤M)
    (u:1≤E.delta w Y*M^n):E.delta w X/E.delta w Y≤M^(n+1):=by
  have hM:=zero_le_one.trans ((E.one_le_slack _).trans hs)
  have p:0<E.delta w Y:=lt_of_le_of_ne (E.delta_nonneg ..)
    (fun z=>by norm_num [←z] at u)
  rw [div_le_iff₀ p,pow_succ]
  apply ((E.delta_le ..).trans hs).trans
  convert le_mul_of_one_le_right hM u using 1
  ring
namespace Budget
lemma one (h:H.Budget w P M):1≤M:=(E.one_le_slack w).trans h.slack
lemma clear (h:H.Budget w P M):H.Clear P:=by
  unfold Clear;have u:=h.site;exact fun z=>by norm_num [z] at u
lemma mono (h:H.Budget w P M) {N} (hle:M≤N):H.Budget w P N :=
  ⟨h.slack.trans hle,h.loss.trans hle,by exact h.inv.trans (mul_le_mul_of_nonneg_left hle (w.v.nonneg _)),
    by exact h.alpha.trans (mul_le_mul_of_nonneg_left hle (E.rho_nonneg ..)),by exact h.site.trans (mul_le_mul_of_nonneg_left hle (E.rho_nonneg ..))⟩
lemma grid (h:H.Budget w P M) (t:Grid d):H.Budget w (P+t.val) M :=
  { h with site:=by simpa [smul_add,t.val_killed] using h.site }
lemma near (h:H.Budget w P M) (hq:E.rho w (Q-P)*M^4<1) :
    H.Budget w Q (M^2):=by
  refine { h.mono (show M≤M^2 by exact le_self_pow₀ h.one (by decide)) with site := ?_ }
  have s:=h.site
  rw [show H.b+d•P=H.b+d•Q - d•(Q-P) by rw [smul_sub];abel] at s
  have hsmall:E.rho w (d•(Q-P))*M^2<1:=by
    have q:=(E.rho_nsmul w d (Q-P)).trans (mul_le_mul_of_nonneg_right h.loss (E.rho_nonneg ..))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right q (sq_nonneg _))
    rw [mul_comm M,mul_assoc,←pow_succ']
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide:2+1≤4)) (E.rho_nonneg ..)).trans_lt hq
  have pk:=(E.rho_sub_rules w (H.b+d•Q) (d•(Q-P))).1
  have g:=s.trans (mul_le_mul_of_nonneg_right
    (pk.trans (mul_le_mul_of_nonneg_right ((E.slack_basic w).2.trans h.slack)
      ((E.rho_nonneg ..).trans (le_max_left _ _)))) (zero_le_one.trans h.one))
  rw [mul_comm M,mul_assoc,←sq,max_mul_of_nonneg _ _ (sq_nonneg _)] at g
  exact (le_max_iff.mp g).resolve_right hsmall.not_ge
def disk (h:H.Budget w P M):Disk E w :=
  ⟨P,(M^32)⁻¹,by exact inv_pos.mpr (pow_pos (zero_lt_one.trans_le h.one) _),by rw [←div_eq_mul_inv,div_le_one (pow_pos (zero_lt_one.trans_le h.one) _)];exact ((E.slack_basic _).2.trans h.slack).trans (le_self_pow₀ h.one (by decide:32≠0))⟩
@[simp] lemma center (h:H.Budget w P M):h.disk.center=P:=rfl
@[simp] lemma r (h:H.Budget w P M):h.disk.r=(M^32)⁻¹:=rfl
lemma tiny (h:H.Budget w P M):h.disk.Tiny:=by
  rw [Disk.Tiny,r];exact (inv_mul_le_one₀ (pow_pos (zero_lt_one.trans_le h.one) _)).mpr (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack w)) h.slack _)
lemma of_mem (h:H.Budget w P M) (hq:Q∈h.disk):H.Budget w Q (M^2):=by
  rw [Disk.mem_iff,center,r] at hq
  exact h.near (by exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide:4≤32)) (E.rho_nonneg ..)).trans_lt ((smallerInv (pow_pos (zero_lt_one.trans_le h.one) _)).mp hq))
end Budget
namespace Dual
private lemma raise {n k:ℕ} {x:ℝ} (hx:0≤x) (hle:x≤M^k) :
    x^n≤(M^n)^k:=by
  rw [pow_right_comm]
  exact pow_le_pow_left₀ hx hle _
variable (L:H.Dual w P)
lemma reciprocal (h:H.Budget w P M) (hn:d•P≠0) :
    L.c≤w.v (coeff L.g P)*(M^j)^20:=by
  have hj:(L.g*param E P).Jump P 0 :=
    (L.at_target hn h.clear).mul (jump_param E P)
  suffices hb:w.v ((L.g*param E P)⁻¹.eval P)≤(M^j)^20/L.c by
    rw [eval_inv,map_inv₀] at hb
    rw [coeff]
    rw [inv_le_iff_one_le_mul₀ (w.v.pos hj.eval_ne),mul_comm,←mul_div_assoc,one_le_div L.pos] at hb
    exact hb
  have far X (hx:X∈h.disk):1≤E.delta w (X-P-H.α)*M^3:=by
    rw [Disk.mem_iff,Budget.center,Budget.r] at hx
    apply awayDelta 1 h.slack (by decide) _ hx
    simpa only [pow_one] using h.alpha
  apply h.disk.maximum _ h.disk.mem
  · filter_upwards [h.disk.near,h.disk.avoid P,L.formula.filter_mono h.disk.generic]
      with X hx hne hf
    obtain ⟨hu,_,hu'⟩:=param_local (P:=P) (h.tiny.lt hx)
    rw [eval_inv,eval_mul hf.1.reg hu,map_inv₀,map_mul,hf.2]
    simp only [mul_inv, ← inv_pow,inv_div]
    have hb:(E.delta w (d•X)/E.delta w (H.b+d•X))^j≤(M^j)^4:=by
      apply raise (by exact div_nonneg (E.delta_nonneg ..) (E.delta_nonneg ..))
      exact divideDelta h.slack (boundDelta h.slack (h.of_mem hx).site)
    have hp:=w.v.pos_iff.mpr (jump_zero_iff.mp (param_jump (P:=P) (h.tiny.lt hx) hne))
    have d:=((E.delta_compare w (X-P)).1.trans
      (mul_le_mul_of_nonneg_left hu' (zero_le_one.trans (E.one_le_slack _))))
    have vp:E.delta w (X-P)*(w.v ((param E P).eval X))⁻¹≤M^13:=by
      rw [←div_eq_mul_inv,div_le_iff₀ hp]
      apply d.trans
      rw [show E.slack w*(w.v ((param E P).eval X)*E.slack w^12) =
        E.slack w^13*w.v ((param E P).eval X) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack _)) h.slack _) hp.le
    have fp:0<E.delta w (X-P-H.α):=lt_of_le_of_ne (E.delta_nonneg ..)
      (fun z=>by have t:=far X hx;norm_num [←z] at t)
    have t:=(inv_le_iff_one_le_mul₀ fp).mpr (show 1≤M^3*E.delta w (X-P-H.α) by rw [mul_comm];exact far X hx)
    have vn:=zero_le_one.trans h.one
    have f:=mul_le_mul vp t (inv_pos.mpr fp).le (pow_nonneg vn _)
    have e:=(mul_le_mul_of_nonneg_right hb
      (mul_nonneg (mul_nonneg (E.delta_nonneg w (X-P)) (inv_pos.mpr hp).le) (inv_pos.mpr fp).le)).trans
      (mul_le_mul_of_nonneg_left f (pow_nonneg (pow_nonneg vn _) _))
    have u:M^13*M^3≤(M^j)^16:=by
      rw [←pow_add]
      exact pow_le_pow_left₀ vn (le_self_pow₀ h.one H.j_pos.ne') _
    have s:=e.trans (mul_le_mul_of_nonneg_left u (pow_nonneg (pow_nonneg vn _) _))
    rw [←pow_add] at s
    convert mul_le_mul_of_nonneg_right s (inv_pos.mpr L.pos).le using 1 <;> simp only [div_eq_mul_inv] <;> ring
  · intro X hx
    rcases eq_or_ne X P with e|e
    · rw [e];exact hj.inv.reg
    rw [mul_inv]
    have ne:X≠P+H.α:=by
      intro eq;have:=far X hx;norm_num [eq] at this
    exact (L.inv (h.of_mem hx).clear ne).times
      (param_jump (P:=P) (h.tiny.lt hx) e).inv.reg
lemma localize (h:H.Budget w P M) (hm:1<M) (hp:1≤E.rho w P*M^16) :
    (h.disk.recenter 0).Holds (L.g/pole E j) (L.c*(M^j)^56):=by
  have ne:P≠0:=by exact fun z=>by norm_num [z] at hp
  let D:=h.disk.recenter 0
  have hr X (hx:X∈D):E.rho w X<(M^32)⁻¹:=by
    simpa [Disk.mem_iff,D] using hx
  have far X (hx:X∈D):1≤E.delta w (X-P)*M^18:=by
    exact awayDelta 16 h.slack (by decide) hp (hr X hx)
  have hd X (hx:X∈D):E.rho w X≤E.rho w (d•X)*M :=
    rho_nsmul h.slack h.loss h.inv (by exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide:2≤32)) (E.rho_nonneg ..)).trans_lt ((smallerInv (pow_pos (zero_lt_one.trans_le h.one) _)).mp (hr X hx)))
  have hl X (hx:X∈D) (hne:X≠0):1≤w.v ((pole E j).eval X) :=
    pole_large hne (by exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack w)) h.slack 32) (E.rho_nonneg ..)).trans_lt ((smallerInv (pow_pos (zero_lt_one.trans_le h.one) _)).mp (hr X hx))) j
  have hj X hx hne:(pole E j).Jump X 0 :=
    jump_zero_iff.mpr (w.v.pos_iff.mp (one_pos.trans_le (hl X hx hne)))
  apply D.holds_of_shell
  · intro X hx
    rcases eq_or_ne X 0 with rfl|hne
    · exact ((L.zero ne).div (jump_pole E j)).reg (by omega)
    have ne':X≠P:=by rintro rfl;have:=far X hx;norm_num at this
    exact (L.reg ne' (by intro z;have a:=hd X hx;rw [z,Model.rho_zero,zero_mul] at a;exact (E.rho_pos w hne).not_ge a)).over (hj X hx hne)
  have hD:(M^33)⁻¹<D.r:=by simp only [D,Disk.recenter_r,Budget.r];exact inv_strictAnti₀ (pow_pos (zero_lt_one.trans hm) _) (pow_lt_pow_right₀ hm (by decide))
  filter_upwards [D.near,D.far hD,D.avoid 0,L.formula.filter_mono D.generic]
    with X hx hx' hne hf
  have hx'':(M^33)⁻¹<E.rho w X:=by simpa [D] using hx'
  rw [eval_div hf.1.reg (hj X hx hne),map_div₀,hf.2]
  have hb:(E.delta w (H.b+d•X)/E.delta w (d•X))^j≤(M^j)^36:=by
    apply raise (by exact div_nonneg (E.delta_nonneg ..) (E.delta_nonneg ..))
    apply divideDelta (n:=35) h.slack
    apply boundDelta (n:=34) h.slack
    have u:=(inv_lt_iff_one_lt_mul₀ (pow_pos (zero_lt_one.trans hm) _)).mp hx''
    convert u.le.trans (mul_le_mul_of_nonneg_right (hd X hx) (pow_nonneg (zero_le_one.trans h.one) 33)) using 1
    ring
  have vn:=zero_le_one.trans h.one
  have b:=divideDelta (X:=X-P-H.α) h.slack (far X hx)
  have b':=b.trans ((pow_le_pow_right₀ h.one (by decide:18+1≤20)).trans
    (pow_le_pow_left₀ vn (le_self_pow₀ h.one H.j_pos.ne') _))
  apply (div_le_self (mul_nonneg (mul_nonneg L.pos.le
    (pow_nonneg (div_nonneg (E.delta_nonneg ..) (E.delta_nonneg ..)) _))
    (div_nonneg (E.delta_nonneg ..) (E.delta_nonneg ..))) (hl X hx hne)).trans
  convert mul_le_mul (mul_le_mul_of_nonneg_left hb L.pos.le) b'
    (div_nonneg (E.delta_nonneg ..) (E.delta_nonneg ..))
    (mul_nonneg L.pos.le (pow_nonneg (pow_nonneg vn _) _)) using 1
  rw [mul_assoc,←pow_add]
end Dual
namespace Budget
private lemma separated (h:H.Budget w P M) (hm:1<M)
    (hp:1≤E.rho w P*M^16) (n:Fin j) :
    w.v ((H.column (0,n)).eval P)≤(M^j)^150:=by
  rcases eq_or_ne (d•P) 0 with hn|hn
  · let t:Grid d:=⟨P,hn⟩
    have ne:P≠0:=by exact fun z=>by norm_num [z] at hp
    have ht:t≠0:=fun e=>ne (congrArg Subtype.val e)
    have hv:(H.column (0,n)).Van P j:=H.column_vanish (t:=t) ht
    have:=H.j_pos
    rw [(hv.mono (by omega:(1:ℤ)≤j)).eval_eq,map_zero]
    exact pow_nonneg (pow_nonneg (by linarith) _) _
  obtain ⟨L⟩:=H.dual_exists w P
  have hb:=L.estimate (h.tiny.recenter 0) rfl hn h.clear (L.localize h hm hp) n
  rw [Disk.recenter_r] at hb
  have hr:(E.slack w^40/h.disk.r)^j≤(M^j)^72 :=
    Dual.raise (by exact div_nonneg (pow_nonneg (zero_le_one.trans (E.one_le_slack w)) _) h.disk.pos.le) (by rw [r];rw [div_inv_eq_mul,show 72=40+32 from rfl,pow_add];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack w)) h.slack _) (pow_nonneg (zero_le_one.trans h.one) _))
  have vm:=one_le_pow₀ (n:=j) h.one
  apply le_of_mul_le_mul_left _ L.pos
  have a:=mul_le_mul_of_nonneg_right (L.reciprocal h hn) (w.v.nonneg ((H.column (0,n)).eval P))
  apply a.trans
  have b:=mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hr
    (mul_nonneg L.pos.le (pow_nonneg (zero_le_one.trans vm) _)))) (pow_nonneg (zero_le_one.trans vm) 20)
  convert b.trans (show L.c*(M^j)^56*(M^j)^72*(M^j)^20≤L.c*(M^j)^150 by
    rw [mul_assoc,←pow_add,mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ vm (by decide)) L.pos.le) using 1
  ring
private lemma zero_column (h:H.Budget w P M) (hm:1<M) (n:Fin j) :
    w.v ((H.column (0,n)).eval P)≤(M^j)^300:=by
  rcases le_or_gt 1 (E.rho w P*M^16) with hp|hp
  · exact (h.separated hm hp n).trans (pow_le_pow_right₀ (one_le_pow₀ h.one) (by decide))
  let D:Disk E w:=⟨0,(M^8)⁻¹,by exact inv_pos.mpr (pow_pos (zero_lt_one.trans_le h.one) _),by rw [←div_eq_mul_inv,div_le_one (pow_pos (zero_lt_one.trans_le h.one) _)];exact ((E.slack_basic _).2.trans h.slack).trans (le_self_pow₀ h.one (by decide:8≠0))⟩
  have hq X (hx:X∈D):H.Budget w X (M^2):=by
    have hr:E.rho w X<(M^8)⁻¹:=by simpa [D,Disk.mem_iff] using hx
    exact h.near (by
      have b:=(E.rho_sub_rules w X P).1
      have a:=((E.slack_basic _).2.trans h.slack)
      have u:=b.trans (mul_le_mul_of_nonneg_right a ((E.rho_nonneg ..).trans (le_max_left _ _)))
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (pow_nonneg (zero_le_one.trans h.one) _))
      rw [mul_comm M,mul_assoc,←pow_succ',max_mul_of_nonneg _ _ (pow_nonneg (zero_le_one.trans h.one) _)]
      exact max_lt ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide:4+1≤8))
        (E.rho_nonneg ..)).trans_lt ((smallerInv (pow_pos (zero_lt_one.trans hm) _)).mp hr))
        ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide:4+1≤16))
          (E.rho_nonneg ..)).trans_lt hp))
  have hD:P∈D:=by
    change E.rho w (P-0)<(M^8)⁻¹
    rw [sub_zero];rw [smallerInv (pow_pos (zero_lt_one.trans hm) _)];exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide:8≤16)) (E.rho_nonneg ..)).trans_lt hp
  apply D.maximum (fun X hx=>H.regular (hq X hx).clear (H.column_fits _)) hD
  have hr:(M^9)⁻¹<D.r:=by change _<(M^8)⁻¹;exact inv_strictAnti₀ (pow_pos (zero_lt_one.trans hm) _) (pow_lt_pow_right₀ hm (by decide))
  filter_upwards [D.near,D.far hr] with X hx hx'
  change _<E.rho w (X-0) at hx'
  rw [sub_zero] at hx'
  have:=(hq X hx).separated (by exact one_lt_pow₀ hm (by decide)) (by rw [←pow_mul];have t:=(inv_lt_iff_one_lt_mul₀ (pow_pos (zero_lt_one.trans hm) _)).mp hx';exact t.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide:9≤2*16)) (E.rho_nonneg ..))) n
  rwa [pow_right_comm M, ← pow_mul] at this
open Topology in
lemma value (h:H.Budget w P M) (i:Coord d j) :
    w.v ((H.column i).eval P)≤(M^j)^300:=by
  have ht:Tendsto (fun x:ℝ=>(x^j)^300) (𝓝[>] M) (𝓝 ((M^j)^300)) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow _).pow _
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  change M<x at hx
  have hb:=((h.grid (-i.1)).mono hx.le).zero_column (h.one.trans_lt hx) i.2
  simpa [← H.column_translate i] using hb
lemma column (h:H.Budget w P M) (i:Coord d j) :
    h.disk.Holds (H.column i) ((M^j)^600):=by
  refine ⟨fun hq=>H.regular (h.of_mem hq).clear (H.column_fits i), ?_⟩
  intro Q hq
  have:=(h.of_mem hq).value i
  rwa [pow_right_comm M, ← pow_mul] at this
end Budget
end OAI.NumberTheory.RFS.Jets.Packet
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Classical
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
structure Fixture (A:Arena E u K) (d:ℕ) where
  dvd:d ∣ u.D
  b:Pt
  mem:b∈Defined E K
  tors:IsOfFinAddOrder b
  avoid:A.Avoid b
namespace Fixture
variable {A:Arena E u K} {d j:ℕ} (F:Fixture A d) {P:Pt}
include F in
lemma dyad:Dyad d:=(Dyad.D _).of_dvd F.dvd
include F in
lemma grid_le:grid d≤Defined E K:=(grid_mono F.dvd).trans A.grid_le
structure Site (P:Pt):Prop where
  point:P∈Defined E K
  avoids:A.Avoid (F.b+d•P)
lemma zero:F.Site 0:=⟨zero_mem _,by simpa using F.avoid⟩
lemma site_grid (hp:P∈grid u.D):F.Site P :=
  ⟨A.grid_le hp,F.avoid.grid (Dyad.D u) (nsmul_mem hp _)⟩
variable [NeZero d]
def packet (hj:Dyad j):Packet E d j :=
  ⟨F.b,(F.avoid.dyad (hj.mul F.dyad)).ne⟩
lemma based (hj:Dyad j):(F.packet hj).Based K :=
  ⟨F.mem,F.grid_le⟩
lemma Site.safe {F:Fixture A d} (hp:F.Site P) (hj:Dyad j) :
    (F.packet hj).Safe P:=(hp.avoids.dyad (hj.mul F.dyad)).ne
end Fixture
def reference (A:Arena E u K) {d} (hd:d ∣ u.D):Fixture A d :=
  ⟨hd,A.b15,A.b15_mem,addOrderOf_pos_iff.mp (by rw [A.b15_order];decide),
    A.avoid_fifteen⟩
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets.Packet
open OAI.NumberTheory.RankCircuits.EC FF Jet Divisor Classical Module
open scoped Matrix
variable {E:Geo} {d j k:ℕ} [NeZero d] (H:Packet E d j)
  {P Q:Pt} {f:FF E} {R:Type*} [CommRing R] [Algebra ℂ R]
def transfer (A:Read E P R):Block d j R :=
  Matrix.of fun x y=>A.obs d j (H.column y) x
def center (P:Pt):Block d j ℂ:=H.transfer (Read.here E P)
lemma transfer_apply (A:Read E P R) (x y) :
    H.transfer A x y=A.obs d j (H.column y) x:=rfl
lemma center_apply (P) (x y) :
    H.center P x y=cf x.2 ((taylorAt E j (P+x.1.val)).get (H.column y)) :=
  Read.obs_here _ _
lemma transfer_constantAt :
    H.transfer (Read.constantAt E P R)=(H.center P).map (algebraMap ℂ R):=by
  ext;rw [transfer_apply,Read.obs_constant];rfl
def function (x y:Coord d j):=cf x.2 (moving j (shift x.1.val (H.column y)))
lemma transfer_eq (h:H.Clear P) (A:Read E P R) (x y) :
    H.transfer A x y=A.get (H.function x y) :=
  A.cf_move ((H.regular_grid h (H.column_fits y)).shift _) _
lemma function_eval (h:H.Clear P) (x y) :
    (H.function x y).eval P=H.center P x y :=
  (H.transfer_eq h (Read.here E P) x y).symm
lemma transfer_post (h:H.Clear P) {S:Type*} [CommRing S] [Algebra ℂ S]
    (A:Read E P R) (l:R →ₐ[ℂ] S) :
    H.transfer (A.post l)=(H.transfer A).map l:=by
  ext;simp [transfer_eq H h]
lemma transfer_zero_coeff [NeZero k] (A:Read E P (Jet k ℂ)) (x y) :
    cf 0 (H.transfer A x y)=H.center P x y:=by
  rw [transfer_apply,Read.obs,Read.cf_eval_move,taylor_shift,center_apply]
lemma center_grid (t:Grid d) (x y:Coord d j) :
    H.center t.val x y=if (x.1+t,x.2)=y then 1 else 0:=by
  rw [center_apply,add_comm]
  exact (input_apply (H.column y) (x.1+t,x.2)).symm.trans (by
    rw [input_column,Pi.single_apply])
@[simp] lemma center_zero:H.center 0=1:=by
  ext x y
  simpa [Matrix.one_apply] using H.center_grid 0 x y
lemma action (h:H.Clear P) (A:Read E P R) (hf:f.Fits H.poles) :
    H.transfer A *ᵥ (algebraMap ℂ R ∘ input d j f)=A.obs d j f:=by
  let L:=(H.observe h A).comp H.encode.symm.toLinearMap
  have hcol (y) (x):L (Pi.single y 1) x=H.transfer A x y:=rfl
  have hv:L (input d j f)=A.obs d j f:=by
    rw [← H.encode_apply ⟨f,hf⟩]
    change H.observe h A (H.encode.symm _)=_
    rw [LinearEquiv.symm_apply_apply];rfl
  rw [← hv]
  generalize input d j f=v
  conv_rhs =>
    rw [show v = ∑ y,v y•Pi.single y (1:ℂ) by ext;simp [Pi.single_apply],map_sum]
  ext x
  rw [Matrix.mulVec,dotProduct,Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul,Pi.smul_apply,hcol,Algebra.smul_def,mul_comm];rfl
lemma shift_column (y) (P) :
    input d j (shift P (H.column y))=(H.center P).col y:=by
  funext x;rw [input_apply,taylor_shift,add_comm]
  exact (H.center_apply P x y).symm
lemma slide_transfer {T} (h:H.Safe P) (A:Read E Q R) (he:P+Q=T)
    (hc:H.Clear T) :
    (H.slide h).transfer A*((H.center P).map (algebraMap ℂ R)) =
      H.transfer (A.atPoint T):=by
  have hc':(H.slide h).Clear Q:=by rwa [slide_clear,he]
  ext x y
  rw [Matrix.mul_apply,transfer_apply H,Read.obs_atPoint,show T-Q=P by simp [← he]]
  have hh:=(H.slide h).action hc' A (H.slide_fits h (H.column_fits y))
  rw [shift_column] at hh
  simpa only [Matrix.mulVec,dotProduct,Function.comp_apply,Matrix.map_apply,Matrix.col_apply] using
    congrFun hh x
lemma slide_back (h:H.Safe P) :
    (H.slide h).center (-P)*H.center P=1:=by
  have hh:=H.slide_transfer h (Read.here E (-P)) (add_neg_cancel _) H.clear0
  have he:(Read.here E (-P)).atPoint 0=Read.here E 0:=by
    apply Read.ext;intro f hf;simp [Read.atPoint_get]
  rw [he, ← center, ← center,center_zero] at hh
  exact hh
lemma center_unit (h:H.Safe P):IsUnit (H.center P) :=
  IsUnit.of_mul_eq_one_right _ (H.slide_back h)
lemma transfer_unit (h:H.Safe P) (A:Read E P (Jet k ℂ)) :
    IsUnit (H.transfer A):=by
  rcases eq_zero_or_neZero k with rfl | hk
  · have he:H.transfer A=1:=by apply Matrix.ext;intro x y;apply Jet.ext;intro i;exact Fin.elim0 i
    rw [he];exact isUnit_one
  have he:(augmentation k).mapMatrix (H.transfer A)=H.center P:=by
    ext x y
    change augmentation k (H.transfer A x y)=_
    rw [augmentation_eq,transfer_zero_coeff]
  rw [Matrix.isUnit_iff_isUnit_det,Jet.unit, ← augmentation_eq,RingHom.map_det,
    he, ← Matrix.isUnit_iff_isUnit_det]
  exact H.center_unit h
namespace Based
variable {K:Amb} {H}
lemma function (h:H.Based K) (x y):(H.function x y).Based K :=
  ((h.column y).shift (h.grid x.1)).moving_cf _
lemma center (h:H.Based K) (hP:P∈Defined E K) (x y) :
    H.center P x y∈K:=by
  rw [center_apply]
  exact ((Chart.based_std ((Defined E K).add_mem hP (h.grid x.1))).jet j).get (h.column y) _
lemma transfer (h:H.Based K) {A:Read E P (Jet k ℂ)} (ha:A.Based K) (x y) :
    (H.transfer A x y).Based K :=
  ha.move ((h.column y).shift (h.grid x.1)) x.2
end Based
lemma move_poles (G:Packet E d j) (hc:H.Clear P) (hc':G.Clear P)
    (A:Read E P R) {D:Divisor} (hd:0≤D) {r:FF E}
    (hr:r.Fits (G.poles - H.poles+D))
    (h0:RegularGrid d 0 r) (hP:UnitGrid d P r) :
    Thin (degree D).toNat
      (H.transfer A - A.mult d j r⁻¹*G.transfer A *
        (Read.constantAt E 0 R).mult d j r):=by
  let i:=Submodule.inclusion (space_mono (E:=E) (sub_le_self H.poles hd))
  refine thin_of_kernel _ (H.encode.toLinearMap.comp i)
    (H.encode.injective.comp (Submodule.inclusion_injective _)) ?_ ?_
  · have h:=degree_le_finrank E (H.poles - D)
    rw [map_sub,poles_degree] at h
    have:(Fintype.card (Coord d j):ℤ)=j*(d:ℤ)^2:=by
      rw [card_coord];norm_cast
    omega
  intro x
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,encode_apply]
  let f:=x.val
  have hf:f.Fits H.poles:=(i x).property
  have hg:(r*f).Fits G.poles:=(hr.mul (space_fits x)).mono (by apply le_of_eq;abel)
  change _ *ᵥ (algebraMap ℂ R ∘ input d j f)=_
  have he (g) :
      (Read.constantAt E 0 R).obs d j g=algebraMap ℂ R ∘ input d j g :=
    Read.obs_constant _
  rw [Matrix.sub_mulVec,sub_eq_zero,H.action hc A hf,
    ← Matrix.mulVec_mulVec, ← he,
    ← Read.obs_mul _ h0 (H.regular_grid H.clear0 hf),he,
    ← Matrix.mulVec_mulVec,G.action hc' A hg,
    ← A.obs_mul hP.inv.regular (G.regular_grid hc' hg),inv_mul_cancel_left₀ hP.ne]
end OAI.NumberTheory.RFS.Jets.Packet
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet
variable {E:Geo} {w:World} {d j k:ℕ} [NeZero d] {H:Packet E d j}
  {P:Pt} {M:ℝ}
lemma pow_raise {x y:ℝ} {m n:ℕ} (hx:0≤x) (hle:x≤y) (hy:1≤y) (hm:m≤n) :
    x^m≤y^n :=
  (pow_le_pow_left₀ hx hle _).trans (pow_le_pow_right₀ hy hm)
namespace Chart
def scaled (E:Geo) (P:Pt) (m:ℕ) [NeZero m]:Chart E P :=
  ⟨(m:ℂ)⁻¹•param E P,(jump_param E P).smul (by simp [NeZero.ne m])⟩
variable (m:ℕ) [NeZero m]
lemma based_scaled {K:Amb} (hP:P∈Defined E K):(scaled E P m).Based K :=
  ⟨hP,fun s hs=>by simp only [scaled,galois_smul,map_inv₀,map_natCast,based_param hP s hs]⟩
lemma scaled_price {D:Disk E w} (h:D.Tiny) :
    D.Price (scaled E D.center m) (E.slack w^13/D.r*w.v m):=by
  apply h.price.change
  have eq:(std E D.center).t/(scaled E D.center m).t=constant (m:ℂ):=by
    rw [div_eq_iff (scaled E D.center m).jump.ne]
    simp only [std_t,scaled,smul_def, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (NeZero.ne (m:ℂ)),map_one,one_mul]
  rw [eq]
  exact Disk.holds_constant le_rfl
end Chart
namespace Packet.Budget
lemma shift_column (h:H.Budget w P M) (t:Grid d) (i:Coord d j) :
    h.disk.Holds (shift t.val (H.column i)) ((M^j)^600):=by
  apply ((h.grid t).column i).shift
  simp [Disk.mem_iff]
lemma function (h:H.Budget w P M) (x y:Coord d j) :
    h.disk.half.Holds (H.function x y) ((M^650)^j):=by
  apply ((h.shift_column x.1 y).moving h.tiny x.2).mono
  rw [r,pow_right_comm M,show (650:ℕ)=600+50 from rfl,pow_add,mul_pow]
  have m:=one_pos.trans_le h.one
  exact mul_le_mul_of_nonneg_left (pow_raise (by rw [div_inv_eq_mul];exact mul_nonneg (pow_nonneg (zero_lt_one.trans_le (E.one_le_slack w)).le _) (pow_nonneg m.le _))
    (by rw [div_inv_eq_mul];exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_lt_one.trans_le (E.one_le_slack w)).le h.slack 14) (pow_nonneg m.le 32)).trans (by rw [←pow_add];exact pow_le_pow_right₀ h.one (by decide))) (by exact one_le_pow₀ h.one) x.2.isLt.le) (by positivity)
lemma bound (h:H.Budget w P M) (x y:Coord d j) :
    w.v (H.center P x y)≤(M^650)^j:=by
  rw [← H.function_eval h.clear]
  exact (h.function x y).center
lemma scaled (h:H.Budget w P M) (m:ℕ) [NeZero m] (x y:Coord d j) (i:Fin k) :
    w.v (cf i (H.transfer ((Chart.scaled E P m).jet k) x y)) ≤
      (M^650)^j*(M^46*w.v m)^i.val:=by
  rw [H.transfer_eq h.clear]
  have hp:=(Chart.scaled_price m h.tiny.half).mono
    (show _≤M^46*w.v m by rw [Disk.half_r,r];rw [div_div_eq_mul_div,div_inv_eq_mul];apply mul_le_mul_of_nonneg_right _ (w.v.nonneg _);have hM:=zero_le_one.trans h.one;exact (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (zero_lt_one.trans_le (E.one_le_slack w)).le h.slack 13) ((E.slack_basic _).2.trans h.slack) (by rcases w.loss_cases 2 with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> norm_num) (pow_nonneg hM _)) (pow_nonneg hM 32)).trans (by exact le_of_eq (by ring)))
  exact (h.function x y).cauchy hp i
end Packet.Budget
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC Jet FF Classical
lemma flat_mem {ι R:Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {k:ℕ}
    {S:Type*} [SetLike S R] [SubringClass S R] {s:S} {M:Matrix ι ι (Jet k R)}
    (h:∀ x y,(M x y).Based s) (x y) :
    flat M x y∈s:=by
  rw [flat_apply,toe_coeff]
  split
  · exact h _ _ _
  · exact zero_mem _
abbrev Leaf (d j k:ℕ):=Coord d j×Fin k
lemma card_leaf {d j k:ℕ} [NeZero d]:Fintype.card (Leaf d j k)=j*d^2*k:=by
  rw [Fintype.card_prod,card_coord,Fintype.card_fin]
namespace Disk
variable {E:Geo} {w:World} {d j k:ℕ} [NeZero d] {P:Pt} {D:Disk E w}
  {A:Read E P (Jet k ℂ)} {B C M:ℝ} {f:FF E}
structure Gain (D:Disk E w) (A:Read E P (Jet k ℂ)) (C:ℝ):Prop where
  mem:P∈D
  one:1≤C
  le {B:ℝ} {f:FF E}:D.Holds f B → ∀ i,w.v (cf i (A.get f))≤B*C
lemma Gain.mono (h:D.Gain A B) (hle:B≤C):D.Gain A C :=
  ⟨h.mem,h.one.trans hle,fun hf i =>
    (h.le hf i).trans (mul_le_mul_of_nonneg_left hle hf.nonneg)⟩
lemma gain_constant (hp:P∈D):D.Gain (Read.constantAt E P (Jet k ℂ)) 1:=by
  refine ⟨hp,le_rfl, ?_⟩
  intro B f hf i
  rw [Read.constantAt_get,Jet.algebraMap_eq,cf_con,mul_one]
  split
  · exact hf.le hp
  · rw [map_zero];exact hf.nonneg
lemma Price.gain {L:Chart E P} (h:D.Price L C) (hc:1≤C) :
    D.Gain (L.jet k) (C^k) :=
  ⟨h.mem,one_le_pow₀ hc,fun hf i =>
    (hf.cauchy h i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc i.isLt.le) hf.nonneg)⟩
omit [NeZero d] in
lemma Gain.obs (h:D.half.Gain A C) (ht:D.Tiny) (hm:E.slack w^14/D.r≤M)
    (x:Coord d j) (hf:D.Holds (shift x.1.val f) B) (i) :
    w.v (cf i (A.obs d j f x))≤B*M^j*C:=by
  rw [Read.obs,A.cf_move (hf.reg (D.half_sub _ h.mem))]
  have ha:1≤E.slack w^14/D.r:=by exact (one_le_div D.pos).mpr (D.le_one.trans (one_le_pow₀ (E.one_le_slack w)))
  apply h.le
  exact (hf.moving ht _).mono (mul_le_mul_of_nonneg_left
    (pow_raise (one_pos.trans_le ha).le hm (ha.trans hm) x.2.isLt.le) hf.nonneg)
lemma Gain.mult (h:D.half.Gain A C) (ht:D.Tiny) (hm:E.slack w^14/D.r≤M)
    (x y:Leaf d j k)
    (hf:D.Holds (shift x.1.1.val f) B∨D.Holds (shift y.1.1.val f) B) :
    w.v (flat (A.mult d j f) x y)≤B*M^j*C:=by
  have hB:=hf.elim Holds.nonneg Holds.nonneg
  have h0:w.v 0≤B*M^j*C:=by
    rw [map_zero]
    exact mul_nonneg (mul_nonneg hB (pow_nonneg (by exact (div_nonneg (pow_nonneg (zero_lt_one.trans_le (E.one_le_slack w)).le _) D.pos.le).trans hm) _))
      (zero_le_one.trans h.one)
  rw [flat_coeff,Read.mult_apply]
  split
  · split
    · next he =>
        apply h.obs ht hm
        rw [← he.1] at hf
        exact or_self_iff.mp hf
    · rw [map_zero];exact h0
  · exact h0
end Disk
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC Jet FF Filter Classical
variable {E:Geo} {d j k:ℕ} [NeZero d] {H:Packet E d j}
  {P Q Z:Pt}
namespace Packet
def test (H:Packet E d j) (P:Pt) (m:ℕ) [NeZero m] (k):Matrix (Leaf d j k) (Leaf d j k) ℂ :=
  (m:ℂ)^j•flat (H.transfer ((Chart.scaled E P m).jet k))
variable (m:ℕ) [NeZero m]
lemma test_displace (h:H.Clear P) {f:FF E} (hf:RegularGrid d 0 f)
    (hf':UnitGrid d P f) {D:Divisor} (hD:0≤D) (hfD:f.Fits D) :
    (H.test P m k - flat (((Chart.scaled E P m).jet k).mult d j f⁻¹)*H.test P m k *
        flat ((Read.constantAt E 0 _).mult d j f)).rank≤(Divisor.degree D).toNat*k:=by
  unfold test
  rw [Matrix.mul_smul,Matrix.smul_mul, ← smul_sub, ← map_mul, ← map_mul, ← map_sub]
  apply (rank_scalar ..).trans
  exact (H.move_poles H h h _ hD (by simpa using hfD) hf hf').flat_rank
end Packet
structure Focus (E:Geo) where
  e:AutC
  b:ℝ
  pos:0<b
  small:b≤1
namespace Focus
variable (F:Focus E)
abbrev w:World := .inf F.e
abbrev s:ℝ:=E.slack F.w
lemma two:2≤F.s:=by simp [s,w]
def r:=F.b/F.s^40
lemma r_pos:0<F.r:=by unfold r;exact div_pos F.pos (pow_pos (zero_lt_one.trans_le (E.one_le_slack F.w)) _)
lemma r_tiny:F.r*F.s^32≤1:=by unfold r;rw [div_mul_eq_mul_div,div_le_one (pow_pos (zero_lt_one.trans_le (E.one_le_slack F.w)) _)];exact (mul_le_of_le_one_left (pow_nonneg (zero_lt_one.trans_le (E.one_le_slack F.w)).le _) F.small).trans (pow_le_pow_right₀ (E.one_le_slack F.w) (by decide))
def disk (P:Pt):Disk E F.w :=
  ⟨P,F.r,F.r_pos,by rw [World.loss_inf,mul_comm];exact (mul_le_mul_of_nonneg_left (F.two.trans (le_self_pow₀ (E.one_le_slack F.w) (by decide:32≠0))) F.r_pos.le).trans F.r_tiny⟩
lemma tiny (P):(F.disk P).Tiny:=F.r_tiny
lemma pole (P Q:Pt) (d:ℕ) [NeZero d] :
    ∃ Z∈F.disk Q,UnitGrid d P (shift (-Z) (x E))∧UnitGrid d 0 (shift (-Z) (x E)):=by
  have hx:∀ᶠ X in cofinite,(x E).Jump X 0 :=
    (generic_ne (jump_x E).ne).mono fun _=>jump_zero_iff.mpr
  have good (P:Pt):∀ᶠ Z in (F.disk Q).shell,UnitGrid d P (shift (-Z) (x E)):=by
    unfold UnitGrid
    rw [eventually_all]
    intro t
    simp only [jump_shift]
    have:Tendsto (fun Z=>P+t.val + -Z) cofinite cofinite :=
      Function.Injective.tendsto_cofinite (fun _ _ h=>by simpa using h)
    exact (this.eventually hx).filter_mono (F.disk Q).generic
  exact ((F.disk Q).near.and ((good P).and (good 0))).exists
def outer:=F.s^10/F.b^2
def inner:=F.b^2/F.s^20
lemma outer_bound (hz:Z∈F.disk Q) (hp:F.b/2≤E.rho F.w (P-Q)) :
    (F.disk P).Holds (shift (-Z) (x E)) F.outer:=by
  have far X (hx:X∈F.disk P):F.b≤E.rho F.w (X+-Z)*F.s^3:=by
    change E.rho F.w (X-P)<F.r at hx
    change E.rho F.w (Z-Q)<F.r at hz
    rw [show P-Q=(X+-Z)+(Z-Q) - (X-P) by abel] at hp
    have t:=E.rho_triangle F.w ((X+-Z)+(Z-Q)) (-(X-P))
    rw [←sub_eq_add_neg,Model.rho_neg] at t
    have u:=E.rho_triangle F.w (X+-Z) (Z-Q)
    have c:4≤F.s^3:=by
      exact (by norm_num:(4:ℝ)≤2^3).trans (pow_le_pow_left₀ (by norm_num) F.two 3)
    have k:8≤F.s^40:=(by norm_num:(8:ℝ)≤2^3).trans
      ((pow_le_pow_left₀ (by norm_num) F.two 3).trans (pow_le_pow_right₀ (E.one_le_slack _) (by decide:3≤40)))
    have small:F.r≤F.b/8:=div_le_div_of_nonneg_left F.pos.le (by norm_num) k
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_left c (E.rho_nonneg _ (X+-Z)))
  constructor
  · intro X hx
    rw [reg_shift]
    exact reg_x (by have k:=far X hx;exact fun h=>by rw [h,Model.rho_zero,zero_mul] at k;exact F.pos.not_ge k)
  · intro X hx
    rw [eval_shift]
    unfold outer
    rw [le_div_iff₀ (pow_pos F.pos _)]
    have t:=pow_le_pow_left₀ F.pos.le (far X hx) 2
    rw [mul_pow,←pow_mul] at t
    apply (mul_le_mul_of_nonneg_left t (F.w.v.nonneg _)).trans
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (x_upper E F.w (X+-Z)) (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _)).trans
      (by rw [←pow_add];exact pow_le_pow_right₀ (E.one_le_slack _) (by decide))
lemma inner_bound (hz:Z∈F.disk Q) (hp:E.rho F.w (P-Q)≤F.r) :
    (F.disk P).Holds (shift (-Z) (x E))⁻¹ F.inner:=by
  rw [← map_inv₀]
  have both X (hx:X∈F.disk P) :
      (x E)⁻¹.Reg (X+-Z)∧F.w.v ((x E)⁻¹.eval (X+-Z))≤F.inner:=by
    rcases eq_or_ne (X+-Z) 0 with e|hne
    · rw [e]
      have hv:=(jump_x E).inv.van
      exact ⟨hv.reg (by decide),by
        rw [(hv.mono (by decide:(1:ℤ) ≤ - -2)).eval_eq]
        rw [map_zero];exact div_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _)⟩
    have h:E.rho F.w (X+-Z)*F.s^38≤F.b:=by
      change E.rho F.w (X-P)<F.r at hx
      change E.rho F.w (Z-Q)<F.r at hz
      rw [show X+-Z=(X-P)+(P-Q) - (Z-Q) by abel]
      have t:=E.rho_triangle F.w ((X-P)+(P-Q)) (-(Z-Q))
      rw [←sub_eq_add_neg,Model.rho_neg] at t
      have u:=E.rho_triangle F.w (X-P) (P-Q)
      have c:E.rho F.w (X-P+(P-Q)-(Z-Q))≤3*F.r:=by linarith
      apply (mul_le_mul_of_nonneg_right c (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _)).trans
      have a:3≤F.s^2:=(by norm_num:(3:ℝ)≤2^2).trans (pow_le_pow_left₀ (by norm_num) F.two 2)
      have q:=mul_le_mul_of_nonneg_right a (mul_nonneg F.r_pos.le (pow_nonneg (zero_le_one.trans (E.one_le_slack F.w)) 38))
      have d:=div_mul_cancel₀ F.b (pow_pos (zero_lt_one.trans_le (E.one_le_slack F.w)) 40).ne'
      convert q.trans_eq (show F.s^2*(F.r*F.s^38)=F.b by unfold Focus.r;convert d using 1;ring) using 1
      ring
    have ht:E.rho F.w (X+-Z)*E.slack F.w^32<1:=by
      exact (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by linarith [F.two]:1<F.s) (by decide:32<38))
        (E.rho_pos F.w hne)).trans_le (h.trans F.small)
    refine ⟨(xy_jump hne ht).1.inv.reg, ?_⟩
    rw [eval_inv]
    rw [map_inv₀]
    let v:=F.w.v ((x E).eval (X+-Z))
    have t:=x_lower hne ht
    have hv:0<v:=lt_of_le_of_ne (F.w.v.nonneg _) (fun e=>by
      change 1≤v*_*_ at t
      norm_num [←e] at t)
    rw [inner,inv_le_iff_one_le_mul₀ hv,mul_comm,←mul_div_assoc,le_div_iff₀ (pow_pos (zero_lt_one.trans_le (E.one_le_slack F.w)) _),one_mul]
    have q:=pow_le_pow_left₀ (mul_nonneg (E.rho_nonneg ..) (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _)) h 2
    have j:=mul_le_mul_of_nonneg_right t (show 0≤F.s^73 from pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _)
    apply (pow_le_pow_right₀ (E.one_le_slack F.w) (by decide:20≤73)).trans
    rw [one_mul] at j
    apply j.trans
    convert mul_le_mul_of_nonneg_left q hv.le using 1
    ring
  exact ⟨fun hx=>(reg_shift ..).mpr (both _ hx).1,
    fun hx=>by rw [eval_shift];exact (both _ hx).2⟩
variable (m:ℕ) [NeZero m]
def cost (m:ℕ):=(F.s^14/F.r)*m
lemma cost_big:E.slack F.w^14/F.r≤F.cost m:=by
  have:(1:ℝ) ≤ m:=by exact_mod_cast NeZero.pos m
  exact le_mul_of_one_le_right (div_nonneg (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _) F.r_pos.le) this
lemma cost_one:1≤F.cost m:=by
  exact le_trans ((one_le_div F.r_pos).mpr (((F.disk 0).le_one).trans
    (one_le_pow₀ (E.one_le_slack _)))) (F.cost_big m)
lemma gain (P):(F.disk P).half.Gain ((Chart.scaled E P m).jet k) (F.cost m^k):=by
  apply Disk.Price.gain _ (F.cost_one m)
  apply (Chart.scaled_price m (F.tiny P).half).mono
  rw [Disk.half_r,World.inf_nat]
  change E.slack F.w^13/(F.r/F.w.loss 2)*_≤_
  rw [cost,div_div_eq_mul_div,pow_succ F.s 13]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (E.slack_basic _).2 (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _)) F.r_pos.le)
    (Nat.cast_nonneg _)
lemma shift_bound (P T) {f:FF E} {B} (hf:(F.disk (P+T)).Holds f B) :
    (F.disk P).Holds (shift T f) B:=by
  apply hf.shift
  simp [Disk.mem_iff,disk]
private lemma product {ι:Type*} [Fintype ι] (A B:Matrix ι ι ℂ) (i j)
    {a b:ℝ} (ha:∀ k,F.w.v (A i k)≤a) (hb:∀ k,F.w.v (B k j)≤b) :
    F.w.v ((A*B) i j)≤Fintype.card ι*(a*b):=by
  have ha0:=(F.w.v.nonneg _).trans (ha i)
  have hb0:=(F.w.v.nonneg _).trans (hb i)
  rw [Matrix.mul_apply, ← Finset.card_univ]
  exact F.w.v_sum _ _ (mul_nonneg ha0 hb0) (fun k _ =>
    by rw [map_mul];exact mul_le_mul (ha k) (hb k) (F.w.v.nonneg _) ha0)
def error (m j k n:ℕ) (N C:ℝ) :=
  N*((N*((F.inner^n*F.cost m^j*F.cost m^k)*C)) *
    (F.outer^n*F.cost m^j*1))
lemma approximate (h:H.Clear P) (Q) (n:ℕ) {C:ℝ}
    (hc:∀ i j,F.w.v (H.test P m k i j)≤C) :
    ∃ M:Matrix (Leaf d j k) (Leaf d j k) ℂ,
      M.rank≤(n*2)*k ∧
      ∀ i l,E.rho F.w (P+i.1.1.val - Q)≤F.r →
        F.b/2≤E.rho F.w (l.1.1.val - Q) →
        F.w.v (H.test P m k i l - M i l)≤F.error m j k n (Fintype.card (Leaf d j k)) C:=by
  obtain ⟨Z,hz,hP,h0⟩:=F.pole P Q d
  let f:=(shift (-Z) (x E))^n
  have hf:f.Fits (n•(2:ℕ)•Divisor.atom Z):=by
    apply Fits.pow
    intro T
    rw [van_shift]
    simpa [Divisor.atom_apply, ← sub_eq_add_neg,sub_eq_zero] using fits_x E (T-Z)
  have hfP:UnitGrid d P f:=fun t=>((hP t).pow n).congr (mul_zero _)
  have hd:=Packet.test_displace (k:=k) m h (fun t=>(h0 t).reg.power n) hfP
    (smul_nonneg (Nat.zero_le _) (smul_nonneg (Nat.zero_le _) (Divisor.atom_nonneg _))) hf
  have he:(Divisor.degree (n•(2:ℕ)•Divisor.atom Z)).toNat=n*2:=by
    rw [map_nsmul,map_nsmul,Divisor.degree_atom,nsmul_eq_mul,nsmul_eq_mul,mul_one,
      ← Nat.cast_mul,Int.toNat_natCast]
  rw [he] at hd
  refine ⟨_,hd,?_⟩
  intro i l hi hl
  rw [Matrix.sub_apply,sub_sub_cancel]
  apply F.product
  · intro p
    apply F.product _ _ _ _ _ (fun k=>hc k p)
    intro q
    apply (F.gain m P).mult (F.tiny P) (F.cost_big m)
    left
    apply F.shift_bound
    rw [show f⁻¹=_ from (inv_pow _ n).symm]
    exact (F.inner_bound hz hi).pow n
  · intro p
    apply (Disk.gain_constant (F.disk 0).half.mem).mult (F.tiny 0) (F.cost_big m)
    right
    apply F.shift_bound
    rw [zero_add]
    exact (F.outer_bound hz hl).pow n
end Focus
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet Divisor Classical
open scoped Matrix
structure Patch (E:Geo) (K:Amb) (d:ℕ) [NeZero d] (a:ℕ) (P b c:Pt) where
  v:FF E
  based:v.Based K
  unit0:UnitGrid d 0 v
  unitP:UnitGrid d P v
  corrected:∃ T,v.Fits (a•(fiber d (-c) - fiber d (-b))+fiber d T)
namespace Patch
variable {E:Geo} {K:Amb} {d a:ℕ} [NeZero d] {P b c:Pt}
private lemma invariant_fiber {R:Pt} (h:R∈Defined E K) {s} (hs:Fixes s K) (Q) :
    fiber d R (E.auto s Q)=fiber d R Q:=by
  rw [fiber_apply,fiber_apply,atom_apply,atom_apply, ← map_nsmul]
  have:E.auto s (d•Q)=R↔d•Q=R:=calc
    _↔E.auto s (d•Q)=E.auto s R:=by rw [h s hs]
    _↔_:=(E.auto s).injective.eq_iff
  simp only [this]
private lemma fresh (hc:c∈Defined E K) (ho:addOrderOf c=15) (x y z w:Pt) :
    ∃ S∈Defined E K,x≠S∧y≠S∧z≠S∧w≠S:=by
  let t:Finset Pt:={x,y,z,w}
  have hs:t.card≤4:=by
    dsimp [t]
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
      ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (by
        simpa using Finset.card_insert_le z ({w}:Finset Pt)))))
  have hl:t.card<((Finset.range 15).image (fun i=>i•c)).card:=by
    rw [Finset.card_image_iff.mpr,Finset.card_range]
    · omega
    intro i hi j hj he
    rw [nsmul_eq_nsmul_iff_modEq,ho] at he
    exact he.eq_of_lt_of_lt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  obtain ⟨S,hS,k⟩:=Finset.exists_mem_notMem_of_card_lt_card hl
  obtain ⟨i,-,rfl⟩:=Finset.mem_image.mp hS
  simp [t] at k
  exact ⟨_,nsmul_mem hc i,Ne.symm k.1,Ne.symm k.2.1,Ne.symm k.2.2.1,Ne.symm k.2.2.2⟩
lemma exists_patch (a:ℕ) (hb:b∈Defined E K) (hc:c∈Defined E K)
    (ho:addOrderOf c=15)
    (hb0:b≠0) (hbP:b+d•P≠0) (hcP:c+d•P≠0) :
    Nonempty (Patch E K d a P b c):=by
  have hc0:c≠0:=by rintro rfl;simp at ho
  let h:=a•(c - b)
  obtain ⟨S,hS,hS0,hSP,hT0,hTP⟩:=fresh hc ho 0 (d•P) (0 - h) (d•P - h)
  let T:=S+h
  have hT:T∈Defined E K:=add_mem hS (nsmul_mem (sub_mem hc hb) a)
  rw [Ne,sub_eq_iff_eq_add] at hT0 hTP
  let D := -(a•(fiber d (-c) - fiber d (-b))+fiber d T)+fiber d S
  have hd:degree D=0:=by simp [D]
  have he:abelSum D=0:=by
    simp only [D,map_add,map_neg,map_nsmul,map_sub,abel_fiber d E]
    rw [show T=S+a•(c-b) from rfl,smul_add,smul_comm d a]
    simp only [smul_sub,smul_neg]
    abel
  have hz (Q) (hn:d•Q=0∨d•Q=d•P):D Q=0:=by
    simp only [D,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.smul_apply,
      Finsupp.sub_apply,fiber_apply]
    rcases hn with hn | hn
    · rw [hn,atom_ne hS0,atom_ne hT0]
      rw [atom_ne (Ne.symm (neg_ne_zero.mpr hc0)),atom_ne (Ne.symm (neg_ne_zero.mpr hb0))]
      simp
    · rw [hn,atom_ne hSP,atom_ne hTP]
      rw [atom_ne (Ne.symm (mt neg_eq_iff_add_eq_zero.mp hcP)),
          atom_ne (Ne.symm (mt neg_eq_iff_add_eq_zero.mp hbP))]
      simp
  have hz0:=hz 0 (Or.inl (smul_zero _))
  obtain ⟨v,hv,hv0⟩:=normalized_exists E hd he hz0
  refine ⟨⟨v, ?_,fun t=>(hv _).congr (hz _ (Or.inl (by simp [t.val_killed]))),
    fun t=>(hv _).congr (hz _ (Or.inr (by rw [smul_add,t.val_killed,add_zero]))),
    T,hv.fits.mono ?_⟩⟩
  · intro s hs
    refine (hv.normalized ?_ hz0 ?_).symm
    · intro Q
      obtain ⟨Q,rfl⟩:=(E.auto s).surjective Q
      have hD:D (E.auto s Q)=D Q:=by
        simp only [D,Finsupp.add_apply,Finsupp.neg_apply,Finsupp.smul_apply,
          Finsupp.sub_apply,invariant_fiber (neg_mem hb) hs,invariant_fiber (neg_mem hc) hs,
          invariant_fiber hS hs,invariant_fiber hT hs]
      rw [jump_galois,hD]
      exact hv Q
    · simpa [hv0] using (eval_galois s v 0).symm
  · rw [show -D=_ from neg_add_rev .., neg_neg]
    exact add_le_of_nonpos_left (neg_nonpos.mpr (fiber_nonneg d S))
variable {R:Type*} [CommRing R] [Algebra ℂ R]
variable (p:Patch E K d a P b c)
def left (A:Read E P R) (j:ℕ):=A.mult d j (p.v⁻¹^(j/a))
def right (R:Type*) [CommRing R] [Algebra ℂ R] (j:ℕ) :=
  (Read.constantAt E 0 R).mult d j (p.v^(j/a))
omit [NeZero d] in
lemma unit_pow {Q} {f:FF E} (h:UnitGrid d Q f) (n:ℕ) :
    UnitGrid d Q (f^n):=fun t=>((h t).pow n).congr (mul_zero _)
lemma left_unit (A:Read E P R) (j):IsUnit (p.left A j) :=
  Read.mult_unit _ (unit_pow p.unitP.inv _)
lemma right_unit (j):IsUnit (p.right R j) :=
  Read.mult_unit _ (unit_pow p.unit0 _)
lemma compare {j} (hj:a ∣ j) (H G:Packet E d j)
    (h:H.Clear P) (h':G.Clear P) (hb:H.b=b) (hc:G.b=c)
    (A:Read E P R) :
    Thin (j/a*d^2)
      (H.transfer A - p.left A j*G.transfer A*p.right R j):=by
  obtain ⟨T,hT⟩:=p.corrected
  let D:=(j/a)•fiber d T
  have hD:(degree D).toNat=j/a*d^2:=by simp [D];norm_cast
  rw [← hD,left,inv_pow]
  exact H.move_poles G h h' A
    (nsmul_nonneg (fiber_nonneg d T) _)
    (by simpa only [Packet.poles,D,hb,hc,smul_add,smul_smul,Nat.div_mul_cancel hj,
          smul_sub] using hT.pow (j/a))
    (unit_pow p.unit0 _).regular (unit_pow p.unitP _)
end OAI.NumberTheory.RFS.Jets.Patch
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet Classical Module
open scoped Matrix
variable {E:Geo} {K:Amb} {k:ℕ}
namespace Jet
def rows (S:End ℂ (Jet k ℂ)) {ι:Type*} [Fintype ι] [DecidableEq ι] :
    Matrix (ι×Fin k) (ι×Fin k) ℂ :=
  separate (fun _=>scan S)
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma rows_apply (S:End ℂ (Jet k ℂ)) (x y:ι×Fin k) :
    rows S x y=if x.1=y.1 then cf x.2.rev (S (ind^y.2.rev.val)) else 0:=by
  rw [rows,separate_apply,scan_apply]
lemma change_flat (S:Jet k ℂ →ₐ[ℂ] Jet k ℂ) (M:Matrix ι ι (Jet k ℂ)) :
    rows S.toLinearMap*flat M=flat (M.map S)*rows S.toLinearMap:=by
  ext x y
  rw [rows,separate_mul,mul_separate]
  have e:=congrArg (fun N=>N x.2 y.2) (scan_toe S (M x.1 y.1))
  simpa only [flat_apply,Matrix.map_apply,Matrix.mul_apply] using e
lemma rows_inverse (S:Jet k ℂ ≃ₐ[ℂ] Jet k ℂ) :
    rows (ι:=ι) S.toAlgHom.toLinearMap*rows S.symm.toAlgHom.toLinearMap=1:=by
  rw [rows,rows, ← map_mul, ← map_one separate]
  congr 1
  funext i
  rw [Pi.mul_apply, ← map_mul,Pi.one_apply, ← map_one scan]
  exact congrArg scan (LinearMap.ext S.apply_symm_apply)
lemma rows_unit (S:Jet k ℂ ≃ₐ[ℂ] Jet k ℂ) :
    IsUnit (rows (ι:=ι) S.toAlgHom.toLinearMap) :=
  IsUnit.of_mul_eq_one _ (rows_inverse S)
lemma rows_upper (S:Jet k ℂ →ₐ[ℂ] Jet k ℂ) (x y:ι×Fin k)
    (h:y.2<x.2):rows S.toLinearMap x y=0:=by
  rw [rows,separate_apply];split
  · apply scan_upper _ _ h
    have:NeZero k:=⟨by omega⟩
    rw [ind_dvd, ← augmentation_eq]
    exact eq_zero_of_pow_eq_zero (n:=k) (by rw [← map_pow, ← map_pow,ind_pow,map_zero,map_zero])
  · rfl
end Jet
variable {d j:ℕ} [NeZero d]
lemma Packet.reparam (H:Packet E d j) (a:Arc E K) (L:Chart E 0) (k) :
    flat (H.transfer (a.read k)) =
      rows (a.change L k).toAlgHom.toLinearMap *
        flat (H.transfer (L.jet k)) *
        rows (a.change L k).symm.toAlgHom.toLinearMap:=by
  rw [change_flat, ← H.transfer_post H.clear0,a.post_change,
    mul_assoc,rows_inverse,mul_one]
namespace Patch
variable {n:ℕ} {b c:Pt} (p:Patch E K d n 0 b c)
  (a:Arc E K) (L:Chart E 0)
def before (j k) :=
  flat (p.left (a.read k) j)*rows (a.change L k).toAlgHom.toLinearMap
def after (j k) :=
  rows (a.change L k).symm.toAlgHom.toLinearMap*flat (p.right (Jet k ℂ) j)
lemma before_unit (j k):IsUnit (p.before a L j k) :=
  ((p.left_unit _ _).map flat).mul (rows_unit _)
lemma after_unit (j k):IsUnit (p.after a L j k) :=
  (rows_unit _).mul ((p.right_unit _).map flat)
lemma ordinary (hj:n ∣ j) (k) (H G:Packet E d j) {P} (h:H.Safe P)
    (hb:H.b+d•P=b) (hc:G.b=c) :
    (flat (H.transfer (along P (some a) k)) -
      p.before a L j k*flat (G.transfer (L.jet k))*p.after a L j k *
        flat ((H.center P).map (con k))).rank≤(j/n*d^2)*k:=by
  have ht:=p.compare hj (H.slide h) G (H.slide h).clear0 G.clear0 hb hc (a.read k)
  have hr:=(ht.right ((H.center P).map (con k))).flat_rank
  rw [sub_mul, ← Jet.algebraMap_eq,H.slide_transfer h _ (add_zero _) h.clear,
      map_sub,map_mul,map_mul,map_mul,G.reparam a L] at hr
  simpa only [Jet.algebraMap_eq,along,before,after,mul_assoc] using hr
end Patch
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet Classical Filter
variable {E:Geo} {K:Amb} {d j k:ℕ}
namespace Stamp
structure Label (x:Stamp E) (K:Amb) (n:ℕ) (p:Prop) (z:ℂ):Prop where
  paid:x.Paid n z
  mem:z∈K
  shape:z≠0→p
namespace Label
variable {x:Stamp E} {n m:ℕ} {p q r:Prop} {z z':ℂ}
lemma zero:x.Label K n p 0:=⟨paid_zero,zero_mem _,fun h=>(h rfl).elim⟩
lemma mul (h:x.Label K n p z) (h':x.Label K m q z') (hr:p→q → r) :
    x.Label K (n+m) r (z*z') :=
  ⟨h.paid.mul h'.paid,mul_mem h.mem h'.mem,
    fun ne=>hr (h.shape (left_ne_zero_of_mul ne)) (h'.shape (right_ne_zero_of_mul ne))⟩
lemma raise [NeZero m] (h:x.Label K n p z) (hle:n ≤ m*k) :
    (x.boost m).Label K k p z :=
  ⟨h.paid.raise hle,h.mem,h.shape⟩
lemma sum {f:Fin k→ℂ} (h:∀ i,x.Label K n p (f i)) :
    x.Label K (k+n) p (∑ i,f i):=by
  refine ⟨paid_sum (fun i=>(h i).paid),sum_mem (fun i _=>(h i).mem),fun ne => ?_⟩
  obtain ⟨i,_,hi⟩:=Finset.exists_ne_zero_of_sum_ne_zero ne
  exact (h i).shape hi
lemma scale (h:x.Label K n p z) (hc:z'∈K) (hx:x.w.v z'≤x.M) (j:ℕ) :
    x.Label K (j+n) p (z'^j*z) :=
  mul (p:=True) ⟨paid_pow hx j,pow_mem hc _,fun _=>trivial⟩ h fun _=>id
end Label
end Stamp
open Stamp
structure Margin {ι:Type*} [Fintype ι] [DecidableEq ι] (r:ι→ι→Prop) (b:ℝ)
    (B:Matrix ι ι K):Prop where
  tag:Tag B b
  unit:IsUnit B
  shape:∀ x y,B x y≠0 → r x y
instance:(postage E).NeBot:=by
  apply Filter.NeBot.mk
  intro h
  obtain ⟨f,-,k,hf⟩:=Postage.extract
    (show ∀ᶠ _ in postage E,False by rw [h];simp)
  exact hf ⟨.inf (RingEquiv.refl _),_,k _⟩ le_rfl
lemma Postage.margin (K:Amb) {p:Stamp E→Prop} (h:∀ᶠ x in postage E,p x) :
    ∃ c:ℝ, ∀ {ι:Type} [Fintype ι] [DecidableEq ι] {B:Matrix ι ι ℂ},
      IsUnit B → ∀ {n:ℕ} {r:ι→ι→Prop},
        (∀ x,p x → ∀ i j,x.Label K n (r i j) (B i j)) →
        ∃ A:Matrix ι ι K,Copy A B∧Margin r (n*c) A:=by
  obtain ⟨c,-,t⟩:=Postage.tag (K:=K) h
  obtain ⟨x,hx⟩:=h.exists
  refine ⟨c, ?_⟩
  intro ι _ _ B hu n r hr
  have hc:=copy_of_mem (fun i j=>(hr x hx i j).mem)
  refine ⟨_,hc,t _ _ ?_,hc.unit hu, ?_⟩
  · intro y hy i j
    rw [hc i j]
    exact (hr y hy i j).paid
  · intro i j ne
    exact (hr x hx i j).shape fun e=>ne (Subtype.ext ((hc i j).trans e))
def edge (i v:(Coord d j×Fin k)):Prop :=
  i.1.1=v.1.1∧i.2≤v.2
lemma edge.trans {i y v:(Coord d j×Fin k)} (h:edge i y) (h':edge y v) :
    edge i v:=⟨h.1.trans h'.1,h.2.trans h'.2⟩
variable [NeZero d] {P:Pt}
structure GridFunds (x:Stamp E) (K:Amb) (d:ℕ) (P:Pt) (f:FF E):Prop where
  point:P∈Defined E K
  based (t:Grid d):(shift t.val f).Based K
  holds (t:Grid d):(x.disk P).Holds (shift t.val f) x.M
namespace GridFunds
lemma eventual [NumberField K] (hp:P∈Defined E K) (hd:grid d≤Defined E K)
    {f:FF E} (hf:f.Based K) (hu:UnitGrid d P f) :
    ∀ᶠ x in postage E,GridFunds x K d P f:=by
  have b (t:Grid d):=hf.shift (hd t.property)
  have h:∀ᶠ x in postage E, ∀ t:Grid d,(x.disk P).Holds (shift t.val f) x.M :=
    eventually_all.mpr fun t=>Postage.unit (b t) hp ((jump_shift ..).mpr (hu t))
  exact h.mono fun _ hx=>⟨hp,b,hx⟩
variable {x:Stamp E} {f:FF E} (h:GridFunds x K d P f)
include h
lemma here (n:ℕ) (i v:Coord d j) :
    x.Label K (46*j) (i.1=v.1) ((Read.here E P).mult d j (f^(j/n)) i v):=by
  rw [Read.mult_apply]
  split
  next he =>
    rw [Read.obs,Read.move_here,map_pow]
    refine ⟨?_,((Chart.based_std h.point).jet j).get ((h.based _).pow _) _,fun _=>he.1⟩
    apply (((h.holds _).pow _).taylor x.tiny _).trans
    rw [Stamp.radius]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by rw [div_inv_eq_mul];exact mul_nonneg (pow_nonneg (zero_le_one.trans (E.one_le_slack _)) _) (pow_nonneg x.pos.le _))
      (show _≤x.M^45 by rw [div_inv_eq_mul,show 45=13+32 from rfl,pow_add];exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_slack _)) x.ok _) (pow_nonneg x.pos.le _)) _) (pow_nonneg x.pos.le _))
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ x.one (by have:=Nat.div_le_self j n;omega)
  exact Label.zero
lemma path (n:ℕ) {a:Option (Arc E K)} (ha:x.Funded a) (i v:Coord d j×Fin k) :
    x.Label K (47*j+96*k) (edge i v)
      (flat ((along P a k).mult d j (f^(j/n))) i v):=by
  rw [flat_coeff]
  split
  next hv =>
    rw [Read.mult_apply]
    split
    next he =>
      rw [Read.obs,map_pow]
      exact ⟨(ha.move ((h.holds _).pow _) _ _).inc (by have:=Nat.div_le_self j n;omega),
        (based_along h.point a k).move ((h.based _).pow _) _ _,fun _=>⟨he.1,hv⟩⟩
    rw [map_zero];exact Label.zero
  exact Label.zero
end GridFunds
namespace Jet
lemma rows_label {S:Jet k ℂ →ₐ[ℂ] Jet k ℂ} {x:Stamp E} {n}
    (hS:∀ i v:Fin k,x.Paid n (cf i (S (ind^v.val))))
    (hb:∀ v,(S (ind^v)).Based K) (i v:Coord d j×Fin k) :
    x.Label K n (edge i v) (rows S.toLinearMap i v):=by
  rcases lt_or_ge v.2 i.2 with hl|hl
  · rw [rows_upper _ _ _ hl];exact Label.zero
  rw [rows_apply]
  split
  next he=>exact ⟨hS _ _,hb _ _,fun _=>⟨congrArg Prod.fst he,hl⟩⟩
  exact Label.zero
lemma label_mul_rows {x:Stamp E} {n m:ℕ} {S:Module.End ℂ (Jet k ℂ)}
    {B:Matrix (Coord d j×Fin k) (Coord d j×Fin k) ℂ}
    (hb:∀ i v,x.Label K n (edge i v) (B i v))
    (hs:∀ i v:Coord d j×Fin k,x.Label K m (edge i v) (rows S i v))
    (i v:Coord d j×Fin k) :
    x.Label K (k+(n+m)) (edge i v) ((B*rows (ι:=Coord d j) S) i v) ∧
    x.Label K (k+(m+n)) (edge i v) ((rows (ι:=Coord d j) S*B) i v):=by
  rw [rows,mul_separate,separate_mul]
  constructor <;> apply Label.sum <;> intro r
  · specialize hs (v.1,r) v
    rw [rows,separate_apply,ite_eq_left rfl] at hs
    exact (hb _ _).mul hs edge.trans
  · specialize hs i (i.1,r)
    rw [rows,separate_apply,ite_eq_left rfl] at hs
    exact hs.mul (hb _ _) edge.trans
end Jet
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet Classical
open scoped Matrix
variable {j k:ℕ}
namespace Jet
variable {R:Type*} [CommRing R] {m n:ℕ} {p q:Jet j (Jet k R)}
def Depth (n:ℕ) (p:Jet j (Jet k R)):Prop :=
  ∀ (a:Fin j) (b:Fin k),a.val+b.val<n→cf b (cf a p)=0
lemma depth_zero (p:Jet j (Jet k R)):Depth 0 p:=by simp [Depth]
lemma Depth.mul (hp:Depth m p) (hq:Depth n q):Depth (m+n) (p*q):=by
  intro a b h
  rw [convolution p,map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  split
  · rw [convolution]
    refine Finset.sum_eq_zero fun d _ => ?_
    split
    · by_cases hn:c.val+d.val<n
      · rw [hq c d hn,mul_zero]
      · rw [hp _ _ (by simp;omega),zero_mul]
    · rfl
  · rw [map_zero]
lemma Depth.pow (hp:Depth 1 p) (m:ℕ):Depth m (p^m):=by
  induction m with
  | zero=>exact depth_zero _
  | succ m ih=>rw [pow_succ];exact ih.mul hp
lemma Depth.dvd (hp:Depth m p) (h:p ∣ q):Depth m q:=by
  obtain ⟨r,rfl⟩:=h
  exact hp.mul (depth_zero r)
end Jet
variable {E:Geo} {P:Pt} {d:ℕ} [NeZero d]
namespace Read
variable (A:Read E P (Jet k ℂ))
lemma move_depth {n:ℕ} {f:FF E} (hf:f.Van P n) :
    Depth n ((A.move j).get f):=by
  have hu:Depth 1 ((A.move j).get (param E P)):=by
    intro a b h
    have:NeZero j:=⟨by omega⟩
    have:NeZero k:=⟨by omega⟩
    rw [show a=0 by ext;rw [Fin.val_zero];omega,show b=0 by ext;rw [Fin.val_zero];omega,
      cf_zero_move,cf_zero,(jump_param E P).van.eval_eq]
  exact (hu.pow n).dvd ((Chart.std E P).read_dvd _ hf)
def overlap (d j:ℕ) [NeZero d]:Block d j (Jet k ℂ) :=
  separate (fun _=>Matrix.of fun a c =>
    cf a ((A.move j).get ((param E P)^c.val)))
lemma overlap_apply (x y:Coord d j) :
    A.overlap d j x y =
      if x.1=y.1 then cf x.2 ((A.move j).get ((param E P)^y.2.val)) else 0 :=
  separate_apply _ _ _
lemma overlap_depth (x y:Coord d j) (b:Fin k) (h:x.2.val+b.val<y.2.val) :
    cf b (A.overlap d j x y)=0:=by
  rw [overlap_apply];split
  · exact A.move_depth ((Chart.std E P).pow y.2.val).van _ _ h
  · rw [map_zero]
lemma overlap_based {K:Amb} (ha:A.Based K) (x y:Coord d j) :
    (A.overlap d j x y).Based K:=by
  rw [overlap_apply];split
  · exact ha.move ((based_param ha.point).pow _) _
  · exact Jet.based_zero _
end Read
namespace Packet
variable (H:Packet E d j) (A:Read E P (Jet k ℂ))
lemma overflow_depth (hc:H.Clear P) (x y:Coord d j) (b:Fin k)
    (h:x.2.val+b.val<j) :
    cf b ((H.transfer A - A.overlap d j*(H.center P).map (con k)) x y)=0:=by
  let f:=shift x.1.val (H.column y)
  have hf:f.Reg P:=(H.regular_grid hc (H.column_fits y)).shift _
  let L:=Chart.std E P
  have he:(A.overlap d j*(H.center P).map (con k)) x y =
      cf x.2 ((A.move j).get (L.realize ((L.jet j).get f))):=by
    rw [Read.overlap,separate_mul,L.read_realize,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.of_apply,Matrix.map_apply,Jet.algebraMap_apply,cf_con_mul,
      Jet.algebraMap_eq, ← Read.pow _ L.reg,mul_comm,center,transfer_apply,
      Read.obs,Read.move_here]
    rfl
  rw [Matrix.sub_apply,he,transfer_apply,Read.obs, ← map_sub,
    ← Read.sub _ hf (L.realize_reg _)]
  exact A.move_depth (L.realize_approx hf j) _ _ h
lemma overflow (hc:H.Clear P) (x y)
    (h:(flat (H.transfer A) - flat (A.overlap d j) *
      flat ((H.center P).map (con k))) x y≠0) :
    j+x.2.val≤x.1.2.val+y.2.val:=by
  contrapose! h
  rw [← map_mul, ← map_sub,flat_coeff]
  split
  · exact H.overflow_depth A hc _ _ _ (by rw [diff_val];omega)
  · rfl
end Packet
lemma Read.overlap_total (A:Read E P (Jet k ℂ)) (x y)
    (h:flat (A.overlap d j) x y≠0) :
    y.1.2.val+x.2.val≤x.1.2.val+y.2.val:=by
  contrapose! h
  rw [flat_coeff]
  split
  · exact A.overlap_depth _ _ _ (by rw [diff_val];omega)
  · rfl
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
structure Blocks (L:Type*) [RankLat L] (ι:Type*) [Fintype ι] where
  block:ι→L
  cover : ⨆ i,block i = ⊤
  mass : ∑ i,len (block i)=total L
namespace Blocks
variable {L:Type*} [RankLat L] {ι:Type*} [Fintype ι]
variable (b:Blocks L ι)
def glue (A:ι→L):L := ⨆ i,b.block i⊓A i
def Split (A:L):Prop:=b.glue (fun _=>A)=A
lemma len_iSup {A:ι→L} (h:∀ i,A i≤b.block i) :
    len (⨆ i,A i) = ∑ i,len (A i):=by
  have hb:redundancy Finset.univ b.block=0:=by
    simp [redundancy,Finset.sup_eq_iSup,b.mass,b.cover]
  have ha:redundancy Finset.univ A=0 :=
    le_antisymm ((redundancy_mono (fun i _=>h i)).trans_eq hb) (redundancy_nonneg ..)
  symm
  simpa [redundancy,sub_eq_zero,Finset.sup_eq_iSup] using ha
lemma len_glue (A:ι→L):len (b.glue A) = ∑ i,len (b.block i⊓A i) :=
  b.len_iSup (fun _=>inf_le_left)
lemma iSup_inf {A B:ι→L} (ha:∀ i,A i≤b.block i) (hb:∀ i,B i≤b.block i) :
    (⨆ i,A i)⊓(⨆ i,B i) = ⨆ i,A i⊓B i:=by
  symm
  apply eq_of_len_eq (iSup_le (fun i=>inf_le_inf (le_iSup _ i) (le_iSup _ i)))
  have hs:(⨆ i,A i)⊔(⨆ i,B i) = ⨆ i,A i⊔B i:=by rw [iSup_sup_eq]
  have h:=len_val (⨆ i,A i) (⨆ i,B i)
  rw [hs,b.len_iSup (fun i=>sup_le (ha i) (hb i)),b.len_iSup ha,b.len_iSup hb] at h
  rw [b.len_iSup (fun i=>inf_le_of_left_le (ha i))]
  apply add_right_cancel (b := ∑ i,len (A i⊔B i))
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [len_val]
@[simp] lemma block_inf_glue (A:ι→L) (i:ι) :
    b.block i⊓b.glue A=b.block i⊓A i:=by
  classical
  let B (j:ι):=if j=i then b.block j else ⊥
  have hj (j:ι):B j≤b.block j:=by dsimp [B];split <;> simp
  have hi:B i=b.block i:=ite_eq_left rfl
  have hs:(⨆ j,B j)=b.block i:=by
    refine le_antisymm (iSup_le fun j => ?_) (le_trans hi.symm.le (le_iSup _ i))
    by_cases j=i <;> simp [B, *]
  unfold glue
  conv_lhs=>lhs;rw [← hs]
  rw [b.iSup_inf hj (by exact fun _=>inf_le_left)]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
  · by_cases j=i <;> simp [B, *]
  · simp [hi]
lemma glue_le_iff {A:ι→L} {X:L} :
    b.glue A≤X ↔ ∀ i,b.block i⊓A i≤b.block i⊓X:=by simp [glue]
lemma glue_le {A:ι→L} {X:L} (h:∀ i,b.block i⊓A i≤X):b.glue A≤X:=iSup_le h
lemma glue_le_glue {A B:ι→L} (h:∀ i,b.block i⊓A i≤b.block i⊓B i) :
    b.glue A≤b.glue B :=
  b.glue_le_iff.mpr fun i=>by simpa using h i
lemma mono_glue:Monotone b.glue:=fun _ _ h=>b.glue_le_glue fun i=>inf_le_inf_left _ (h i)
lemma split_glue (A:ι→L):b.Split (b.glue A):=by
  change (⨆ i,b.block i⊓b.glue A)=_
  simp only [block_inf_glue];rfl
lemma split_of_le {A:L} {i:ι} (h:A≤b.block i):b.Split A:=by
  refine le_antisymm (b.glue_le fun _=>inf_le_right) ?_
  unfold glue
  exact le_iSup_of_le i (le_inf h le_rfl)
@[simp] lemma split_bot:b.Split ⊥ := by simp [Split,glue]
@[simp] lemma split_top:b.Split ⊤ := by simp [Split,glue,b.cover]
@[simp] lemma split_block (i:ι):b.Split (b.block i):=b.split_of_le le_rfl
lemma glue_inf (A B:ι→L) :
    b.glue A⊓b.glue B=b.glue (fun i=>A i⊓B i):=by
  unfold glue
  rw [b.iSup_inf (fun _=>inf_le_left) (fun _=>inf_le_left)]
  refine iSup_congr fun i => ?_
  dsimp;ac_rfl
namespace Split
variable {b} {X Y:L}
lemma le_iff (hx:b.Split X):X≤Y ↔ ∀ i,b.block i⊓X≤b.block i⊓Y:=by
  conv_lhs=>rw [← hx]
  exact b.glue_le_iff
lemma ext (hx:b.Split X) (hy:b.Split Y) (h:∀ i,b.block i⊓X=b.block i⊓Y):X=Y :=
  le_antisymm (hx.le_iff.mpr fun i=>(h i).le) (hy.le_iff.mpr fun i=>(h i).ge)
lemma len_eq (hx:b.Split X):len X = ∑ i,len (b.block i⊓X) :=
  (congrArg len hx).symm.trans (b.len_glue _)
lemma inf (hx:b.Split X) (hy:b.Split Y):b.Split (X⊓Y):=by
  rw [← hx, ← hy,glue_inf];apply split_glue
lemma sup (hx:b.Split X) (hy:b.Split Y):b.Split (X⊔Y) :=
  le_antisymm (b.glue_le fun _=>inf_le_right)
    (sup_le (hx.le_iff.mpr fun i=>by rw [block_inf_glue];gcongr;exact le_sup_left)
      (hy.le_iff.mpr fun i=>by rw [block_inf_glue];gcongr;exact le_sup_right))
lemma iSup {α:Sort*} {f:α→L} (h:∀ j,b.Split (f j)):b.Split (⨆ j,f j) :=
  le_antisymm (b.glue_le fun _=>inf_le_right) (iSup_le fun j =>
    (h j).le_iff.mpr fun i=>by rw [block_inf_glue];exact inf_le_inf_left _ (le_iSup _ _))
lemma block_inf_iSup {α:Sort*} {f:α→L} (h:∀ j,b.Split (f j)) (i:ι) :
    b.block i⊓(⨆ j,f j) = ⨆ j,b.block i⊓f j:=by
  have hle:(⨆ j,f j)≤b.glue fun i => ⨆ j,b.block i⊓f j :=
    iSup_le fun j=>(h j).le_iff.mpr fun i=>by
      rw [block_inf_glue];exact le_inf inf_le_left (le_iSup_of_le j le_rfl)
  apply le_antisymm
  · refine (inf_le_inf_left _ hle).trans ?_
    rw [block_inf_glue];exact inf_le_right
  · exact iSup_le fun j=>inf_le_inf_left _ (le_iSup _ j)
lemma block_inf_sup (hx:b.Split X) (hy:b.Split Y) (i:ι) :
    b.block i⊓(X⊔Y)=b.block i⊓X⊔b.block i⊓Y:=by
  have h:∀ j:Bool,b.Split (cond j X Y):=by rintro (_|_) <;> assumption
  simpa [iSup_bool_eq] using block_inf_iSup h i
lemma gap_eq (hx:b.Split X) (hy:b.Split Y) :
    gap X Y = ∑ i,gap (b.block i⊓X) (b.block i⊓Y):=by
  rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap_eq,hx.len_eq,(hx.inf hy).len_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap_eq];ac_rfl
end Split
lemma split_iff_len (A:L):b.Split A↔len A = ∑ i,len (b.block i⊓A):=by
  refine ⟨Split.len_eq,fun h => ?_⟩
  exact eq_of_len_eq (b.glue_le fun _=>inf_le_right) ((b.len_glue _).trans h.symm)
lemma isClosed_split:IsClosed {A | b.Split A}:=by
  simp_rw [split_iff_len]
  apply isClosed_eq continuous_len
  exact continuous_finsetSum _ (fun i _=>continuous_len.comp (continuous_const.inf continuous_id))
def mask (s:Set ι):L := ⨆ i∈s,b.block i
lemma block_le_mask {s:Set ι} {i:ι} (h:i∈s):b.block i≤b.mask s :=
  le_iSup₂_of_le i h le_rfl
lemma mask_eq_glue (s:Set ι) [DecidablePred (· ∈ s)] :
    b.mask s=b.glue (fun i=>if i∈s then ⊤ else ⊥):=by
  unfold mask glue
  apply iSup_congr
  intro i
  by_cases h:i∈s <;> simp [h]
@[simp] lemma mask_empty:b.mask ∅ = ⊥ := by simp [mask]
@[simp] lemma mask_univ:b.mask Set.univ = ⊤ := by simp [mask,b.cover]
lemma split_mask (s:Set ι):b.Split (b.mask s):=by classical rw [mask_eq_glue];apply split_glue
lemma block_inf_mask (s:Set ι) (i:ι) [Decidable (i∈s)] :
    b.block i⊓b.mask s=if i∈s then b.block i else ⊥ := by
  classical
  rw [mask_eq_glue,block_inf_glue]
  by_cases i∈s <;> simp [*]
@[simp] lemma mask_singleton (i:ι):b.mask {i}=b.block i:=by simp [mask]
lemma mono_mask:Monotone b.mask:=fun _ _ h=>iSup₂_le fun _ hi=>b.block_le_mask (h hi)
lemma mask_union (s t:Set ι):b.mask (s ∪ t)=b.mask s⊔b.mask t :=
  le_antisymm
    (iSup₂_le fun _ h=>h.elim (fun hs=>le_sup_of_le_left (b.block_le_mask hs))
      (fun ht=>le_sup_of_le_right (b.block_le_mask ht)))
    (sup_le (b.mono_mask Set.subset_union_left) (b.mono_mask Set.subset_union_right))
lemma mask_inter (s t:Set ι):b.mask (s ∩ t)=b.mask s⊓b.mask t:=by
  classical
  simp_rw [b.mask_eq_glue,glue_inf]
  congr;funext i
  by_cases i∈s <;> by_cases i∈t <;> simp [*]
lemma len_mask (s:Set ι) [DecidablePred (· ∈ s)] :
    len (b.mask s) = ∑ i,if i∈s then len (b.block i) else 0:=by
  rw [(b.split_mask _).len_eq]
  simp [block_inf_mask,apply_ite len]
lemma mask_inf_split {A:L} (h:b.Split A) (s:Set ι) :
    b.mask s⊓A = ⨆ i∈s,b.block i⊓A:=by
  classical
  rw [mask_eq_glue, ← h,glue_inf,h]
  unfold glue
  exact iSup_congr fun i=>by by_cases i∈s <;> simp [*]
variable {κ:Type*} [Fintype κ]
def coarsen (p:ι→κ):Blocks L κ where
  block k:=b.mask {i | p i=k}
  cover:=top_unique (b.cover.ge.trans (iSup_le fun i =>
    le_iSup_of_le (p i) (b.block_le_mask (show p i=p i from rfl))))
  mass:=by
    classical
    simp_rw [len_mask]
    rw [Finset.sum_comm]
    simpa using b.mass
lemma Split.coarsen {b:Blocks L ι} {A:L} (h:b.Split A) (p:ι→κ) :
    (b.coarsen p).Split A:=by
  refine le_antisymm ((b.coarsen p).glue_le fun _=>inf_le_right) ?_
  refine h.ge.trans (b.glue_le fun i => ?_)
  unfold glue
  exact le_iSup_of_le (p i) (inf_le_inf_right _ (b.block_le_mask (show p i=p i from rfl)))
def joint (c:Blocks L κ) (h:∀ j,b.Split (c.block j)):Blocks L (ι×κ) where
  block ij:=b.block ij.1⊓c.block ij.2
  cover:=top_unique (c.cover.ge.trans (iSup_le fun j=>(h j).ge.trans
    (b.glue_le fun i=>le_iSup_of_le (i,j) le_rfl)))
  mass:=by
    rw [Fintype.sum_prod_type,Finset.sum_comm, ← c.mass]
    exact Finset.sum_congr rfl fun j _=>(h j).len_eq.symm
section Grade
variable [LinearOrder ι]
def grade (A:L):L:=b.glue fun i=>b.mask (Set.Iio i)⊔A
lemma split_grade (A:L):b.Split (b.grade A):=b.split_glue _
lemma block_inf_grade (i:ι) (A:L) :
    b.block i⊓b.grade A=b.block i⊓(b.mask (Set.Iio i)⊔A) :=
  b.block_inf_glue _ _
lemma mono_grade:Monotone b.grade :=
  fun _ _ h=>b.mono_glue fun _=>sup_le_sup_left h _
lemma Split.grade {b:Blocks L ι} {A:L} (h:b.Split A):b.grade A=A:=by
  apply (b.split_grade A).ext h
  intro i
  rw [block_inf_grade,(b.split_mask _).block_inf_sup h,block_inf_mask]
  simp
lemma sum_prefix_diff (f:Set ι→ℝ) :
    ∑ i,(f (Set.Iic i) - f (Set.Iio i))=f Set.univ - f ∅ := by
  suffices ∀ (s:Finset ι),IsLowerSet (s:Set ι) →
      ∑ i∈s,(f (Set.Iic i) - f (Set.Iio i))=f s - f ∅ by
    simpa using this Finset.univ (by simp [IsLowerSet])
  intro s
  induction s using Finset.induction_on_max with
  | empty=>simp
  | insert a s hlt ih =>
    intro h
    have hic:Set.Iic a=(insert a s:Finset ι):=by
      apply Set.Subset.antisymm
      · exact fun _ hi=>h hi (Finset.mem_insert_self ..)
      · rintro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact le_rfl
        · exact (hlt i hi).le
    have hio:Set.Iio a=(s:Set ι):=by
      apply Set.Subset.antisymm
      · rintro i (hi:i<a)
        exact (Finset.mem_insert.mp (hic.le hi.le)).resolve_left hi.ne
      · exact fun i hi=>hlt i hi
    rw [Finset.sum_insert (fun ha=>(hlt a ha).false),ih (by rw [← hio];exact isLowerSet_Iio _),
      hic,hio]
    ring
lemma mask_Iic (i:ι):b.mask (Set.Iic i)=b.block i⊔b.mask (Set.Iio i):=by
  rw [← b.mask_singleton i, ← b.mask_union]
  congr
  ext
  simp [le_iff_eq_or_lt]
lemma len_grade (A:L):len (b.grade A)=len A:=by
  have h (i:ι) :
      len (b.block i⊓(b.mask (Set.Iio i)⊔A)) =
        len (b.block i) - (len (b.mask (Set.Iic i)⊔A) - len (b.mask (Set.Iio i)⊔A)):=by
    rw [mask_Iic,sup_assoc]
    linarith [len_val (b.block i) (b.mask (Set.Iio i)⊔A)]
  rw [grade,len_glue]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,b.mass,sum_prefix_diff (fun s=>len (b.mask s⊔A))]
  simp
end Grade
end Blocks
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
lemma edge (b:Band) :
    b.edge≤b.mu*((1+log (1/(b.a*b.mu)))/2):=by
  have e:b.a⁻¹ - b.b⁻¹=b.mu:=rfl
  have e₂:log (1/(b.a*b.mu))=log b.a⁻¹ - log b.mu:=by (rw [one_div,Real.log_inv,Real.log_mul b.pos.ne' b.mu_pos.ne',Real.log_inv];ring)
  rw [e₂,Band.edge]
  have f:log b.a⁻¹ - log b.b⁻¹≤b.a⁻¹/b.b⁻¹ - 1:=by (have x:=inv_pos.mpr b.pos;have y:=inv_pos.mpr (b.pos.trans b.lt);rw [← Real.log_div x.ne' y.ne'];exact Real.log_le_sub_one_of_pos (div_pos x y))
  have g:b.b⁻¹*(log b.a⁻¹ - log b.b⁻¹)≤b.mu:=by
    rw [←e]
    (have hb:=inv_pos.mpr (b.pos.trans b.lt);refine (mul_le_mul_of_nonneg_left f hb.le).trans ?_;rw [mul_sub,mul_div_cancel₀ _ hb.ne',mul_one])
  (rw [← e] at g ⊢; linarith)
lemma gaussian:0≤HR.gaussianVol∧HR.gaussianVol≤3:=by
  unfold HR.gaussianVol
  constructor <;> (have h0:=Real.log_nonneg (show 1≤2*π by linarith [Real.two_le_pi]);have hp:=Real.pi_pos;have h1:=Real.log_mul (show (2:ℝ)≠0 by norm_num) hp.ne';linarith [Real.log_le_sub_one_of_pos hp,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),Real.pi_le_four])
lemma ell_one (b:Band) (r:b.b≤2*b.a):b.ell≤1:=by
  unfold Band.ell
  (have ha:=b.pos;have hb:=ha.trans b.lt;have u:b.b/b.a≤2:=(div_le_iff₀ ha).mpr r;linarith [Real.log_le_sub_one_of_pos (div_pos hb ha)])
lemma target (b:Band) (r:b.b≤2*b.a) :
    b.target K≤b.mu*(rdLog K/2+2*log (3/(b.a*b.mu))):=by
  rw [Band.target]
  apply (add_le_add_right (edge b) _).trans
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ b.mu_pos.le
  have pi:0≤log (2*π):=by exact Real.log_nonneg (by linarith [Real.two_le_pi])
  have wt:wt K*b.ell≤1:=by unfold DeskTheory.wt;exact mul_le_one₀ (inv_le_one_of_one_le₀ (deg_one K)) b.ell_pos.le (ell_one b r)
  (have ha:=mul_pos b.pos b.mu_pos;have h1:=Real.log_nonpos ha.le ((band_ell b).1.trans (ell_one b r));have h3:=Real.log_le_sub_one_of_pos (show (0:ℝ)<3⁻¹ by norm_num);rw [Real.log_inv] at h3;rw [Real.log_div (by norm_num) ha.ne',Real.log_div (by norm_num) ha.ne',Real.log_one];linarith [one_half_lt_eulerMascheroniConstant])
lemma coarse_target (b:Band) (r:b.b≤2*b.a) :
    b.a*b.target K≤rdLog K/2+10:=by
  apply (mul_le_mul_of_nonneg_left (target b r) b.pos.le).trans
  have h:b.a*b.mu≤1:=(band_ell b).1.trans (ell_one b r)
  rw [←mul_assoc]
  generalize hp:b.a*b.mu=p at h ⊢
  have pp:0<p:=hp ▸ mul_pos b.pos b.mu_pos
  have t:p*log (3/p)≤3:=by (have e:=Real.log_le_sub_one_of_pos (show (0:ℝ)<3/p by positivity);have t:=mul_le_mul_of_nonneg_left e pp.le;rw [mul_sub,mul_div_cancel₀ _ pp.ne'] at t;linarith)
  (have i:=mul_nonneg (sub_nonneg.mpr h) (rdLog_nonneg K);linarith)
variable (t:Wing)
lemma Wing.ratio:t.b.b≤2*t.b.a:=by linarith [(span t).2.2.2,t.b.pos]
lemma Wing.target {p:ℝ} (pos:0<p) (small:p≤1) (lo:p≤t.p) :
    t.a*t.b.target K≤t.p*(rdLog K/2+4*log (3/p)):=by
  apply (mul_le_mul_of_nonneg_left (Protocols.target t.b t.ratio) t.scale.freq.le).trans
  rw [←mul_assoc,←Wing.p]
  apply mul_le_mul_of_nonneg_left _ (price t).1.le
  have h:p≤2*(t.b.a*t.b.mu):=by
    apply lo.trans
    rw [Wing.p]
    linarith [mul_le_mul_of_nonneg_right (span t).2.1 t.b.mu_pos.le]
  (have hu:=mul_pos t.b.pos t.b.mu_pos;have lh:=Real.log_le_log pos h;rw [Real.log_mul (by norm_num) hu.ne'] at lh;have hl:=Real.log_le_log (by norm_num:(0:ℝ)<2) (by norm_num:(2:ℝ)≤3);have lp:=Real.log_nonpos pos.le small;rw [Real.log_div (by norm_num) hu.ne',Real.log_div (by norm_num) pos.ne'];linarith)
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
open Spectrum
structure Overlap (b l r:Band):Prop where
  left:l.a=b.a
  right:r.b=b.b
  overlap:r.a<l.b
variable {b l r:Band} {ι:K →+* F} {m:ℕ}
lemma Overlap.tag (h:Overlap b l r) {x:Desk P α} {X:α→𝓞 K}
    (left:PowerTag ι l m x X) (right:PowerTag ι r m x X) :
    PowerTag ι b m x X:=by
  obtain ⟨z,p,q⟩:=exists_between h.overlap
  intro v G c hc
  rcases le_or_gt z c.a with low|low
  · exact right v G c ⟨p.trans_le low,by rw [h.right];exact hc.2⟩
  rcases le_or_gt c.b z with high|high
  · exact left v G c ⟨by rw [h.left];exact hc.1,high.trans_lt q⟩
  let i:Band:=⟨c.a,z,c.pos,low⟩
  let j:Band:=⟨z,c.b,c.pos.trans low,high⟩
  have e:G.slab c ∩ half G.H z=G.slab i:=by
    ext k
    rw [Set.mem_inter_iff,G.mem_slab,G.mem_slab,mem_half,G.inner_H]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.trans high⟩,h.2⟩⟩
  have f:G.slab c ∩ half (-G.H) (-z)=G.slab j:=by
    ext k
    rw [Set.mem_inter_iff,G.mem_slab,G.mem_slab,mem_half,inner_neg_left,G.inner_H,
      neg_lt_neg_iff]
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨low.trans h.1,h.2⟩,h.1⟩⟩
  have cut:IsCut (G.slab c) G.H z:=⟨G.slab_cell _,G.H_ne_zero,fun _=>j.pos.ne'⟩
  let component (b:Band):=(x.world v).M.oe G (G.slab b) ((x.world v).signal X)
  have eq:component i+component j=component c:=by
    apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
    intro a
    rw [map_add]
    unfold component
    rw [Model.coord_oe,Model.coord_oe,Model.coord_oe,←e,←f]
    exact (x.world v).M.wact.cut G cut _
  unfold component at eq
  rw [World.Tag,←eq]
  exact add_mem (left v G i ⟨by rw [h.left];exact hc.1,q⟩)
    (right v G j ⟨p,by rw [h.right];exact hc.2⟩)
lemma Overlap.batch (h:Overlap b l r) {x:Batch P K}
    (left:x.Tagged ι l m) (right:x.Tagged ι r m) :
    x.Tagged ι b m:=fun a=>h.tag (left a) (right a)
structure HalfBand (b c:Band):Prop where
  short:c.b≤(3/2)*c.a
  length:b.ell≤16*c.ell
private lemma tangent (b:Band) :
    (b.b - b.a)/b.b≤b.ell∧b.ell≤(b.b - b.a)/b.a:=by
  rw [Band.ell,sub_div,sub_div]
  constructor <;> (have a:=b.pos;have h:=b.pos';have d:=Real.log_le_sub_one_of_pos (div_pos h a);have e:=Real.log_le_sub_one_of_pos (div_pos a h);rw [Real.log_div a.ne' h.ne'] at e;rw [Real.log_div h.ne' a.ne'] at d ⊢;rw [div_self (by positivity)] <;>linarith)
private lemma length (b c:Band)
    (endpt:c.b≤2*b.a) (span:(b.b-b.a)/2≤c.b-c.a) :
    b.ell≤16*c.ell:=by
  apply (tangent b).2.trans
  (have h:=b.pos;have k:=c.pos';have x:=(div_le_iff₀ k).mp (tangent c).1;rw [div_le_iff₀ h];linarith [mul_le_mul_of_nonneg_left endpt c.ell_pos.le,mul_pos h c.ell_pos])
open Filter Topology
lemma split_band (b:Band) (ratio:b.b≤2*b.a)
    {ε:ℝ} (p:0<ε) (x:ℝ) :
    ∃ l r,HalfBand b l∧HalfBand b r∧Overlap b l r ∧
      l.ell+r.ell≤b.ell+ε∧(l.mu+r.mu)*x≤b.mu*(x+1):=by
  let l:Band:=⟨b.a,(b.a+b.b)/2,b.pos,by linarith [b.lt]⟩
  have mid:l.b=(b.a+b.b)/2:=rfl
  have m:(2/3)*b.b<l.b:=by linarith [b.pos]
  have i:∀ᶠ t in 𝓝 l.b,log l.b - log t<ε :=
    ((continuousAt_const.sub (continuousAt_id.log l.pos'.ne')).eventually
      (gt_mem_nhds (by simpa using p)))
  have j:∀ᶠ t in 𝓝 l.b,(t⁻¹ - l.b⁻¹)*x<b.mu :=
    (((continuousAt_id.inv₀ l.pos'.ne').sub continuousAt_const).mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using b.mu_pos))
  obtain ⟨t,hi,⟨ht,he⟩,hf⟩:=(self_mem_nhdsWithin (a:=l.b) (s:=Set.Iio l.b)
    |> Eventually.and <| (((lt_mem_nhds m).and i).and j).filter_mono nhdsWithin_le_nhds).exists
  let r:Band:=⟨t,b.b,by linarith [b.pos'],by (change t<l.b at hi;linarith [b.lt])⟩
  refine ⟨l,r,⟨?_,length b l ?_ ?_⟩,⟨?_,length b r ratio ?_⟩,⟨rfl,rfl,hi⟩,?_,?_⟩
  · dsimp only [l];linarith
  · linarith
  · dsimp only [l];linarith
  · dsimp only [r];linarith
  · dsimp only [r];linarith
  · rw [Band.ell_eq,Band.ell_eq,Band.ell_eq]
    dsimp only [l,r] at he ⊢
    linarith
  · unfold Band.mu at hf ⊢
    dsimp only [l,r] at hf ⊢
    linarith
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
variable [Laws P]
lemma H_determine (x:Desk P α) (X:α→A) {R:α→B} (gone:x.Vanish R)
    (recover:∀ a b,X a=X b→R a=R b→a=b) :
    x.H X=x.e:=by
  have inj:Function.Injective (fun a=>(X a,R a)) :=
    fun _ _ h=>recover _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2
  refine le_antisymm (x.H_le_e X) ?_
  rw [←x.H_inj inj]
  calc
    _≤x.H X+x.H R:=x.ctx.ent_pair_le X R
    _=_:=by rw [gone.H_zero,add_zero]
namespace Sealed
variable [IsGalois ℚ K] [Spectrum.WAPI] [Harvest P]
variable {ι:K →+* F} {b:Band} {m n:ℕ} {w v:ℝ}
private lemma move {k:ℕ} [NeZero k] [Fintype N] [Nonempty N]
    {x:Batch.On P K (N×Fin k)}
    (h:Sealed ι b m w x.batch) (big:4*HR.rad K≤exp w)
    (p:2≤n) (size:exp w/(n-1)+2*HR.rad K≤exp v) :
    ∃ y:Batch P K,Sealed ι b m v y∧y.excess b m≤x.batch.excess b m ∧
      x.batch.e≤y.e+((Module.finrank ℚ K:ℕ):ℝ)*(log n+(w+1)/k):=by
  let f (i:N) a j:=x.signal a (i,j)
  let R a i:=Cashbox.roll n (f i a) k
  let Y a (ij:N×Fin k):=Cashbox.digit n (f ij.1 a) ij.2
  have width i a j:Encoder.Cube w (f i a j):=h.cubic _ _
  have tagged i:Mark ι b m x.desk (f i):=fun j=>h.marked (i,j)
  have mR:Mark ι b m x.desk R:=fun i=>Cashbox.tag_roll (tagged i) n k
  have cR:Cubic (w+k*log n) R:=fun a i=>Cashbox.last p (width i a)
  let r:=x.desk.reveal R
  have income:r.k.H Y=x.desk.e - x.desk.H R:=by
    rw [←r.kernel.e]
    apply H_determine _ _ r.kernel.vanish
    intro a b ab cd
    apply x.inj
    funext ⟨i,j⟩
    exact congrFun (Cashbox.decode (f:=f i a) (g:=f i b) (congrFun cd i)
      (fun l=>congrFun ab (i,l))) j
  have mY:Mark ι b m r.k Y:=fun ⟨i,j⟩ =>
    Cashbox.tag_digit ((tagged i).holds r.holds)
      (r.kernel.vanish.comp (fun z=>z i)) j
  have cY:Cubic v Y:=fun _ _=>Cashbox.smaller p (width _ _) size _
  obtain ⟨y,yok,e,c⟩:=mY.image cY
  rw [income] at e
  refine ⟨y,yok,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (lane_pos (N×Fin k))
    rw [lanes_excess,Batch.excess,mul_sub,mul_left_comm ((Fintype.card ((N×Fin k)):ℝ)) (_/_),e]
    linarith [mR.harvest r,r.kernel.ht',c]
  · apply le_of_mul_le_mul_left _ (lane_pos (N×Fin k))
    rw [lanes_e,mul_add,e,sub_add_eq_add_sub,le_sub_iff_add_le,add_le_add_iff_left,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_assoc,mul_left_comm (k:ℝ)]
    have hw:4*HR.rad K≤exp (w+k*log n):=by (refine big.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right ?_));exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))))
    refine (cR.cap x.desk hw).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
    (have hk:(k:ℝ)≠0:=(by exact_mod_cast NeZero.ne k);rw [mul_add,mul_div_cancel₀ _ hk];linarith [rdLog_nonneg K,(div_le_one (Real.exp_pos _)).mpr hw])
omit [Laws P] [IsGalois ℚ K] [Spectrum.WAPI] [Harvest P] in
private lemma radix (big:4*HR.rad K≤exp v) :
    ∃ n:ℕ,2≤n∧exp w/(n-1)+2*HR.rad K≤exp v ∧
      log n≤w-v+(4*HR.rad K/exp v+2*exp (v-w)):=by
  let t:=exp w/(exp v - 2*HR.rad K)
  let n := ⌈t⌉₊+1
  have lo:t≤n-1:=by (unfold n;rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right];exact Nat.le_ceil t)
  have hi:(n:ℝ)≤t+2:=by
    have p:0≤t:=by exact div_nonneg (Real.exp_pos _).le (by linarith [HR.one_le_rad K])
    (unfold n;rw [Nat.cast_add,Nat.cast_one];linarith [Nat.ceil_lt_add_one p])
  have p:2≤n:=by (have ht:0<t:=div_pos (Real.exp_pos _) (by linarith [HR.one_le_rad K]);have hn:(1:ℝ)<n:=(by linarith);have h:1<n:=(by exact_mod_cast hn);exact h)
  refine ⟨n,p,by (have h:0<exp v - 2*HR.rad K:=(by linarith [HR.one_le_rad K]);have hn:(0:ℝ)<n-1:=(div_pos (Real.exp_pos _) h).trans_le lo;exact le_sub_iff_add_le.mp ((div_le_iff₀ hn).mpr (by rw [mul_comm];exact (div_le_iff₀ h).mp lo))),?_⟩
  have q:t/exp (w-v)≤1+4*HR.rad K/exp v:=by
    unfold t
    rw [exp_sub]
    have s:0<exp v - 2*HR.rad K:=by linarith [HR.one_le_rad K]
    field_simp
    linarith [mul_le_mul_of_nonneg_left big (show 0≤HR.rad K by linarith [HR.one_le_rad K])]
  have r:(n:ℝ)/exp (w-v) ≤
      (1+4*HR.rad K/exp v)+2*exp (v-w):=by
    apply (div_le_div_of_nonneg_right hi (exp_pos _).le).trans
    rw [add_div]
    exact add_le_add q (by (rw [div_eq_mul_inv,← Real.exp_neg,neg_sub]))
  (have hp:(0:ℝ)<n:=(by exact_mod_cast (show 0<n by omega));have h:=Real.log_le_sub_one_of_pos (div_pos hp (Real.exp_pos (w-v)));rw [Real.log_div hp.ne' (Real.exp_pos _).ne',Real.log_exp] at h;linarith)
lemma descend {x:Batch P K} (h:Sealed ι b m w x)
    (le:v≤w) (big:4*HR.rad K≤exp v) :
    ∃ y:Batch P K,Sealed ι b m v y∧y.excess b m≤x.excess b m ∧
      x.e≤y.e+((Module.finrank ℚ K:ℕ):ℝ)*(w-v+(4*HR.rad K/exp v+3*exp (v-w))):=by
  obtain ⟨n,p,size,cost⟩:=radix (w:=w) big
  obtain ⟨k,kbig⟩:=exists_nat_gt ((w+1)/exp (v-w))
  have wp:0<w:=by exact (Real.one_lt_exp_iff.mp (by linarith [HR.one_le_rad K]:1<exp v)).trans_le le
  have:NeZero k:=⟨by (have hh:=(show (0:ℝ)<(w+1)/exp (v-w) by positivity).trans kbig;exact (show 0<k by exact_mod_cast hh).ne')⟩
  have copy:=x.copy_spread (Equiv.refl (x.I×Fin k))
  obtain ⟨y,yok,c,e⟩:=move (h.copy copy) (by exact big.trans (Real.exp_le_exp.mpr le)) p size
  refine ⟨y,yok,c.trans (copy_excess copy),?_⟩
  rw [←copy.e]
  apply e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by positivity)))
  have l:(w+1)/k≤exp (v-w):=by (apply (div_le_iff₀ (show (0:ℝ)<k from (show (0:ℝ)<(w+1)/exp (v-w) by positivity).trans kbig)).mpr;rw [mul_comm];exact ((div_lt_iff₀ (Real.exp_pos _)).mp kbig).le)
  linarith
end Sealed
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k:Kit C}
omit [WAPI] in
lemma arch_count:wt K*Fintype.card (Arch K)=1:=by
  simp [wt,Arch,NumberField.Embeddings.card,Module.finrank_pos.ne']
namespace Estate
variable (E:Estate k) [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
include E
lemma reward (hx:x.Ready) (b:Band) (f:α→𝓞 K) (r:ℝ)
    (h:Reward (k.desk hx) b f v r) :
    (x.upgrade (mask b f 0 1)).price (.fin v) 0+r*x.loss (mask b f 0 1) ≤
      x.price (.fin v) 0:=by
  rcases h with rfl|⟨pos,j,hj,F,h⟩
  · rw [zero_mul,add_zero]
    exact hx.upgrade_na .fin (by simp) good_zero
  exact hx.reward_pos b f (E.watch hx v) hj pos F (by
    simpa [radialNorm,World.N,zone,Model.Symbol.eval] using h)
variable [IsGalois ℚ K]
lemma step_reel (hx:x.Ready) (b:Band) (f:α→𝓞 K) :
    ∃ y,SensorStep (k.desk hx) b f y:=by
  have hT:(mask (S:=S) b f 0 1).Good:=by simp
  refine ⟨k.desk (hx.upgrade hT), ?_⟩
  constructor
  · exact k.dom_of_extension _ _ (hx.upgrade_ext hT)
  · exact E.upgrade hx hT
  · exact E.plant hx.toStock hT (by simp [mask]) (shutter_zero b)
  · rw [desk_e,desk_e]
    exact hx.mask_loss (E.arena Classical.ofNonempty) b f
  · intro h d hh hw hd s r hr
    rw [desk_e,desk_e,desk_ht,desk_ht]
    have pay:=hx.liquid_rebate (hx.upgrade hT) (t:=0) (u:=0)
      (fun _=>hx.upgrade_na .fin hT good_zero) s (fun v=>r v*x.loss (mask b f 0 1))
      (fun _=>_)
      (fun v m=>E.reward hx b f _ (hr v m))
      (fun σ=>hx.arch_discount b f σ hh hw hd)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← mul_assoc (wt K) (Fintype.card (Arch K):ℝ),arch_count,
      ← Finset.sum_mul,Reel.Ready.liquid_zero,Reel.Ready.liquid_zero] at pay
    unfold Reel.loss at pay
    linarith only [pay,hx.upgrade_cap hT]
lemma sensors:Sensors k.setup where
  cap x v b f:=by
    have:=E.grading
    have:=E.probing
    exact SpreadCap.ceiling x v b f
  marker _ _ _:=E.marker
  sensor x:=E.step_reel (st x).ready
end Estate
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Spectrum
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K] {S:Scene}
lemma harvest [PrismAPI] (pnt:PNT.Basic) (P:Setup K S) [Laws P] :
    Harvest P:=by
  have:=wapi_of_prism
  exact {
    high:=fun _ _ s _ t=>Fieldwork.high pnt s t
    highSub:=Fieldwork.highSub pnt
    low:=fun _ _ s _ t _ h=>Fieldwork.low pnt s t h
  }
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
