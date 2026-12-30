import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P043
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P045
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P046
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P047
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Bertrand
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
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
private def neutral (E:Geo):Twist E where
  coc:=fun _=>0
  coc_mul:=by simp
  coc_alg:=fun _=>(Algebraic E).zero_mem
  smooth:=⟨⊥,inferInstance,fun _ _=>rfl⟩
  ctr:=fun _=>0
  cov:=by simp
  fix:=by simp
  atInfinity:=⟨0,by simp⟩
private lemma neutral_act (E:Geo) (g P):(neutral E).twist g P=E.auto g P:=add_zero _
variable {ι:Type*} {E:Geo} {K:Amb} [NumberField K] {p:Nat.Primes}
  {A:Pad p→ι→Pt} {P:Pt} {J k:ℕ} {C H:ℝ}
private lemma neutral_defined (K:Amb) (h:P∈Algebraic E) :
    P∈Defined E ((neutral E).field K P) :=
  fun g hg=>(neutral_act E g P).symm.trans ((neutral E).defined_field K h g hg)
variable [Pads]
private lemma Harvest.field (h:Harvest E K A k J H P)
    (hun:Unram K p) (hc:CheapSpan E C) (hJ:3≤J) :
    ∃ (L:Amb) (_:NumberField L),K≤L∧P∈Defined E L ∧
      Unram L p∧finrank ℚ L≤J*finrank ℚ K ∧
      rdLog L≤2*(2*(C*J+J*H)+(adelicCost K+1) +
        (log J+log (finrank ℚ K))):=by
  let L:=(neutral E).field K P
  have:NumberField L:=(neutral E).numberField_field K h.alg
  obtain ⟨Z,hz,hZ⟩:=h.orbit
  have horb:((neutral E).orbit K P).ncard≤J:=by
    rw [← hz, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ Z.finite_toSet
    intro x hx
    obtain ⟨g,hg,rfl⟩:=(neutral E).mem_orbit.mp hx
    rw [neutral_act]
    exact hZ g hg
  have hdeg:finrank ℚ L≤J*finrank ℚ K:=by
    rw [(neutral E).finrank_field K h.alg]
    gcongr
  refine ⟨L,inferInstance,Twist.le_field ..,neutral_defined K h.alg,?_,hdeg,?_⟩
  · apply Pads.unram_le _ hun
    intro e
    exact Pads.localDiff_local (((neutral E).field_le h.alg).mpr
      ⟨le_sup_left,fun g hg=>(neutral_act E g P).trans (h.defined e g hg)⟩)
  · have hh:=section_discr (neutral E) K P h.alg id Function.injective_id h.alg
      (hc.span K J) (by simpa) (by simpa) (H:=C*J)
      (fun _ hf g hg=>by rw [neutral_act];exact (Cheap.cov hf) g hg P)
      (fun f hf w=>by
        cases w with
        | inf g=>exact Cheap.arch hf g _
        | fin e=>simpa [winf,wbase] using Cheap.fin hf e P)
    have hlog:log (finrank ℚ L)≤log J+log (finrank ℚ K):=by
      have hL:0<(finrank ℚ L:ℝ):=Nat.cast_pos.mpr finrank_pos
      have hj:0<(J:ℝ):=Nat.cast_pos.mpr (by omega)
      rw [← log_mul hj.ne' (Nat.cast_pos.mpr finrank_pos).ne']
      apply log_le_log hL
      exact_mod_cast hdeg
    simp only [id_eq,Nat.cast_one,one_pow,one_mul] at hh
    apply hh.trans
    gcongr
    exact h.ht
lemma division_extension (hun:Unram K p) (hp:P∈Defined E K)
    (S:Finset Nat.Primes) (hgood:∀ q∉S,E.Good q) (hclean:p∉S)
    (n:ℕ) [NeZero n] (hn:∀ q∉S, ¬ q.val ∣ n) :
    ∃ (L:Amb) (_:NumberField L) (Q:Pt),n•Q=P∧K≤L∧Q∈Defined E L ∧
      Unram L p∧finrank ℚ L≤n^2*finrank ℚ K ∧
      rdLog L≤rdLog K + ∑ q∈S,(log q.val+2*log n):=by
  classical
  let Q:=DivisibleBy.div P n
  have he:n•Q=P:=DivisibleBy.div_cancel P (NeZero.ne _)
  have ha:Q∈Algebraic E:=by
    rw [← nsmul_mem_algebraic n,he]
    exact Defined.algebraic K hp
  let L:=(neutral E).field K Q
  have:NumberField L:=(neutral E).numberField_field K ha
  have hg (g:AutC) (hf:Fixes g K):E.auto g Q - Q∈grid n:=by
    rw [mem_grid,smul_sub,← map_nsmul,he,hp g hf,sub_self]
  have hdeg:finrank ℚ L≤n^2*finrank ℚ K:=by
    let Z:=Finset.univ.image (fun t:Grid n=>t.val+Q)
    have hZ (g:AutC) (hf:Fixes g K):(neutral E).twist g Q∈Z:=by
      rw [neutral_act]
      exact Finset.mem_image.mpr ⟨⟨_,hg g hf⟩,Finset.mem_univ _,sub_add_cancel _ _⟩
    refine ((neutral E).finrank_field_le K Z hZ).trans (Nat.mul_le_mul_right _ ?_)
    exact Finset.card_image_le.trans (by simp [Grid.card])
  have hd (q) (hq:q∉S) (e:Pad q):localDiff L e≤localDiff K e :=
    Pads.localDiff_le fun g hi hf=>((neutral E).fixes_field_iff ha).mpr
      ⟨hf,(neutral_act E g Q).trans (auto_inertia (hgood q hq) (hn q hq) ha hi (hg g hf))⟩
  have hKL:=(neutral E).le_field K Q
  refine ⟨L,inferInstance,Q,he,hKL,neutral_defined K ha,
    Pads.unram_le (hd p hclean) hun,hdeg,
    Pads.rdLog_le S _ (fun q _ e => ?_) hd⟩
  have hl:=Pads.localDiff_extension e hKL hdeg
  simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat,add_assoc] using hl
lemma Harvest.release {T:Twist E} {U:Pt} {t:ι→Pt} {n:ℕ} [NeZero n]
    (h:Harvest E K (pins (p:=p) T U n t) k J H P)
    (hun:Unram K p) (hc:CheapSpan E C) (hJ:3≤J) (hU:T.Defined K U)
    (S:Finset Nat.Primes) (hgood:∀ q∉S,E.Good q) (hclean:p∉S)
    (hn:∀ q∉S, ¬ q.val ∣ n) :
    ∃ (L:Amb) (_:NumberField L) (X:Pt),K≤L∧T.Defined L X ∧
      Unram L p∧finrank ℚ L≤(n^2*J)*finrank ℚ K ∧
      rdLog L≤2*(2*(C*J+J*H)+(adelicCost K+1) +
        (log J+log (finrank ℚ K))) +
        ∑ q∈S,(log q.val+2*log n) ∧
      height E X≤2*(height E U+H/(n:ℝ)^2) ∧
      ∀ i,Often L ((k:ℝ)/J) (fun e:Pad p =>
        E.rho (.fin e) (n•(X - T.ctr e) - t i)<1):=by
  obtain ⟨F,_,hKF,hP,huF,hdF,hrF⟩:=h.field hun hc hJ
  obtain ⟨L,_,Q,he,hFL,hQ,hu,hd,hr⟩ :=
    division_extension huF hP S hgood hclean n hn
  have hKL:=hKF.trans hFL
  refine ⟨L,inferInstance,U+Q,hKL,(hU.mono hKL).add hQ,hu,?_,?_,?_,?_⟩
  · rw [mul_assoc];exact hd.trans (Nat.mul_le_mul_left _ hdF)
  · exact hr.trans (by gcongr)
  · have ha:=Defined.algebraic L hQ
    apply (height_add_le hU.algebraic ha).trans
    have ht:height E Q≤H/(n:ℝ)^2:=by
      rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) 2),mul_comm, ← height_nsmul n ha,he]
      exact h.ht
    gcongr
  · intro i
    refine (h.often L hKL (Defined.mono hFL hP) i).imp le_rfl (fun e hnear => ?_)
    rw [dst,pins,smul_sub] at hnear
    rw [smul_sub,smul_add,he]
    convert hnear.trans_lt (rad_lt p) using 2
    abel
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
lemma good_not_dvd_D {E:Geo} {p:Nat.Primes} (hp:E.Good p) (u:Param) :
    ¬ p.val ∣ u.D:=by
  rw [u.D_dyadic]
  exact fun h=>Nat.not_dvd_of_pos_of_lt (by decide) ((by decide:2<5).trans_le hp.1)
    (p.property.dvd_of_dvd_pow h)
lemma log_finrank_nonneg (K:Amb) [NumberField K] :
    0≤log (finrank ℚ K) :=
  log_nonneg (Nat.one_le_cast.mpr finrank_pos)
lemma log_finrank_map (K:Amb) (g:ℂ →ₐ[ℚ] ℂ) :
    log (finrank ℚ (K.map g))=log (finrank ℚ K):=by
  rw [(K.equivMap g).toLinearEquiv.finrank_eq]
lemma log_finrank_sup (K L:Amb) [NumberField K] [NumberField L] :
    log (finrank ℚ ↥(K⊔L))≤log (finrank ℚ K)+log (finrank ℚ L):=by
  rw [← log_mul (Nat.cast_pos.mpr finrank_pos).ne' (Nat.cast_pos.mpr finrank_pos).ne',
    ← Nat.cast_mul]
  exact log_le_log (Nat.cast_pos.mpr finrank_pos)
    (Nat.cast_le.mpr (K.finrank_sup_le L))
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
local instance rinst335517e3:rankInstanceType (@pads) := @pads
variable {K:Amb} [NumberField K] (E:Geo) {u:Param} (i:u.Γ ≃+ Grid u.D)
def gridAuto (g:AutC):Grid u.D ≃+ Grid u.D :=
  { (E.auto g).toEquiv.subtypeEquiv (fun _=>(E.auto_grid g).symm) with
    map_add':=fun x y=>Subtype.ext (map_add (E.auto g) x.val y.val) }
def action (σ:Gal(K/ℚ)):u.Γ ≃+ u.Γ :=
  i.trans ((gridAuto E (above σ)).trans i.symm)
lemma action_def (σ:Gal(K/ℚ)) (t) :
    (i (action E i σ t)).val=E.auto (above σ) (i t) :=
  congrArg Subtype.val (i.apply_symm_apply _)
lemma action_eq (hD:grid u.D≤Defined E K)
    {q} (good:E.Good q) (w:FinEmb K q) (σ τ:Gal(K/ℚ))
    (h:IsInertia w (σ*τ⁻¹)) :
    action E i σ=action E i τ:=by
  obtain ⟨e,rfl⟩:=padRes_surjective K q w
  obtain ⟨g,hg,hc⟩:=lift_inertia h
  have hn:¬ q.val ∣ u.D:=by
    rw [u.D_dyadic]
    exact fun hd=>Nat.not_dvd_of_pos_of_lt (by decide)
      (lt_of_lt_of_le (by decide) good.1) (q.property.dvd_of_dvd_pow hd)
  have hf:=Pads.unram_iff_inertia.mp (unram_gridField good hn) e g hg
  have cv:=hc.mul (covers_above τ)
  rw [inv_mul_cancel_right] at cv
  refine AddEquiv.ext fun t=>i.injective (Subtype.ext ?_)
  rw [action_def,action_def,(covers_above σ).auto cv (hD (i t).property),E.auto_mul]
  exact fixes_gridField.mp hf _ ((E.auto_grid _).mpr (i t).property)
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Filter Module
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
structure Source (E:Geo) (S:Finset Nat.Primes) (u:Param) (p:Nat.Primes)
    (L:Amb) [NumberField L]:Prop where
  grid_le:grid u.D≤Defined E L
  unram:Unram L p
  logdeg:log (finrank ℚ L)≤u.P^110
  disc:rdLog L≤u.P^900
  exc:∀ q∈S, ∀ e:Pad q,localDiff L e≤u.L * √u.L
def mark:u.Γ →+ Pt :=
  (grid u.D).subtype.comp Grid.ofPair.toAddMonoidHom
lemma mark_grid (t:u.Γ):mark t∈grid u.D:=(Grid.ofPair t).property
structure Centered (B:Arena E u K):Prop where
  iso (t):(B.iso t).val=mark t
  act (σ) (t):mark (B.action σ t)=E.auto (above σ) (mark t)
structure Ready (B:Arena E u K) (L:Amb) [NumberField L]:Prop where
  le:L≤K
  disc:rdLog L≤u.P^900
  protect:∀ q,B.Hot q → ¬Unram L q →
    Opens K q B.theta∧diffLog K q≤2*(log q.val+u.P^110)
structure Pole (B:Arena E u K) (Z:Set Pt) (b:Pt):Prop where
  mem:b∈Defined E K
  tors:IsOfFinAddOrder b
  avoid:B.Avoid b
  add:∀ z∈Z,B.Avoid (b+z)
def Wide (E:Geo) (S:Finset Nat.Primes) (u:Param):Prop :=
  ∀ (p:Nat.Primes),p∉S→u.P≤log p.val→log p.val≤2*u.P →
  ∀ {ι:Type} [Finite ι] [Nonempty ι] (L:ι→Amb) [∀ i,NumberField (L i)],
    (∀ i,Source E S u p (L i)) →
  ∀ Z:Set Pt,Z.Finite→(∀ z∈Z,z∈Algebraic E) →
    ∃ (K:Amb) (_:NumberField K) (_:IsGalois ℚ K)
      (B:Arena E u K) (b:Pt),
      B.p=p∧Centered B∧Pole B Z b ∧ ∀ i,Ready B (L i)
local instance rinstf9375a9b:rankInstanceType (@pads) := @pads
variable {S:Finset Nat.Primes}
private lemma starter_exc (E:Geo) (S:Finset Nat.Primes) :
    ∀ᶠ u in large, ∀ q∈S, ∀ e:Pad q,localDiff (starter E) e≤u.L * √u.L:=by
  rw [eventually_all_finset]
  intro q _
  filter_upwards [Param.tendsto_L.eventually
    (eventually_ge_atTop (log q.val+log (finrank ℚ (starter E))))] with u hu e
  exact (Pads.localDiff_bound ..).trans (hu.trans (by (simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr u.L0) u.L_pos.le)))
private lemma room (S:Finset Nat.Primes) :
    ∀ᶠ u in large, ∑ q∈S,(2*(u.L * √u.L)+2*fee S q)≤u.L^2:=by
  filter_upwards [
    Param.tendsto_L.eventually (eventually_ge_atTop ((S.card:ℝ)^4)),
    Param.tendsto_L.eventually (eventually_ge_atTop (∑ q∈S,2*fee S q))
  ] with u hu h
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  grw [h]
  (have hl:=u.L_pos
   have ha:(S.card:ℝ)≤u.L^(1/4:ℝ):=by
     apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
     rw [← Real.rpow_natCast (u.L^(1/4:ℝ)) 4, ← Real.rpow_mul hl.le,show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one]
     exact hu
   refine (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity)) le_rfl).trans ?_
   have e:u.L^(1/4:ℝ)*(2*(u.L*√u.L))=2*u.L^(1/4+(1+1/2):ℝ):=by
     rw [Real.sqrt_eq_rpow,Real.rpow_add hl,Real.rpow_add hl,Real.rpow_one]
     ring
   rw [e]
   have a:=u.slackL zero_le_one (1/4+(1+1/2)) 2 4 (by norm_num) (by norm_num)
   simp only [one_mul,Real.rpow_two] at a
   have b:=u.coefLN (a:=1) (b:=2) (c:=2) (by decide) (by norm_num)
   rw [pow_one] at b
   linarith only [a,b])
lemma wide (hS:Suitable E S):∀ᶠ u in large,Wide E S u:=by
  classical
  filter_upwards [starter_exc E S,room S] with u hstart hroom
  intro p hp hlo hhi ι _ _ L _ hL Z hf hz
  let F:=starter E
  let K₀:=batch F L
  obtain ⟨U,hU⟩:=out_finset (cofinite_unram K₀)
  let T:=insert p (S ∪ U)
  obtain ⟨K₁,_,_,θ,h₁,hθ,hu,ha,ht⟩:=theta K₀ T
  obtain ⟨K,_,_,b,h₂,hc,hfee,hb,htors,havoid⟩ :=
    pole E K₁ S T hS.good (insert 0 Z) (hf.insert 0) (by
      rintro z (rfl|h)
      · exact (Algebraic E).zero_mem
      · exact hz z h)
  have hpT:p∈T:=Finset.mem_insert_self ..
  have hunram:Unram K p:=(hc p hpT hp).unram <| (ht p hpT).1.unram <|
    batch_unram F L (hS.unram p hp) (fun i=>(hL i).unram)
  have hexc : ∑ q∈S,diffLog K q≤u.L^2:=by
    apply le_trans _ hroom
    apply Finset.sum_le_sum
    intro q hq
    have hqT:q∈T:=by simp [T,hq]
    exact (hfee q hq).trans (add_le_add ((ht q hqT).1.cost.trans
      (batch_bound F L (hstart q hq) (fun i=>(hL i).exc q hq))) le_rfl)
  have hfK:F≤K:=(base_le F L).trans (h₁.trans h₂)
  have hlK (i):L i≤K:=(batch_le F L i).trans (h₁.trans h₂)
  have hD:grid u.D≤Defined E K :=
    let i:ι:=Classical.ofNonempty
    (hL i).grid_le.trans (Defined.mono (hlK i))
  obtain ⟨b15,h15⟩:=exists_order 15 (by decide)
  let B:Arena E u K :=
    { p:=p
      p_good:=hS.good p hp
      p_large:=hlo
      p_small:=hhi
      unram:=hunram
      imag:=⟨⟨_,hfK (starter_I E)⟩,Subtype.ext Complex.I_sq⟩
      theta:=⟨θ,h₂ hθ⟩
      theta_unit:=fun q v=>by
        obtain ⟨e,rfl⟩:=padRes_surjective _ _ v
        exact hu q e
      theta_arch:=fun v=>by
        obtain ⟨g,hg⟩:=embC_surjective K v.toRatAlgHom
        exact le_of_eq_of_le (congrArg _ (AlgHom.congr_fun hg _).symm) (ha g)
      exc:=S
      exc_good:=hS.good
      exc_cost:=hexc
      grid_le:=hD
      iso:=Grid.ofPair
      b15:=b15
      b15_mem:=Defined.mono hfK (starter_grid E (grid_of_order h15))
      b15_order:=h15
      action:=action E Grid.ofPair
      action_inertia:=fun q hq=>action_eq E Grid.ofPair hD (hS.good q hq) }
  have avoid (z) (hz:z∈insert 0 Z):B.Avoid (b+z):=by
    rintro q (rfl|⟨hq,h⟩)
    · exact havoid z hz _ hp (Or.inl hpT)
    · exact havoid z hz q hq (Or.inr h)
  refine ⟨K,inferInstance,inferInstance,B,b,rfl,⟨fun _=>rfl,action_def E Grid.ofPair⟩,
    ⟨hb,htors,by simpa using avoid 0 (Set.mem_insert ..),
      fun z hz=>avoid z (Set.mem_insert_of_mem _ hz)⟩,
    fun i=>⟨hlK i,(hL i).disc, ?_⟩⟩
  intro q hq hn
  have hs:q∉S:=hq.1
  have hqU:q∈U:=by
    by_contra h
    exact hn (Pads.unram_mono (batch_le F L i) (hU q h))
  have hqT:q∈T:=by simp [T,hqU]
  refine ⟨(hc q hqT hs).opens (ht q hqT).2,
    (hc q hqT hs).cost.trans ((ht q hqT).1.cost.trans (batch_bound F L ?_ ?_))⟩
  · intro e
    change localDiff (starter E) e≤_
    rw [Pads.unram_iff.mp (hS.unram q hs) e]
    positivity
  · exact fun j e=>(Pads.localDiff_bound ..).trans (add_le_add le_rfl (hL j).logdeg)
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
structure Term (E:Geo) where
  T:Twist E
  hor:Pt
  ver:Pt
namespace Term
variable {E:Geo} {u:Param} {K L:Amb} {q:Nat.Primes}
variable (t:Term E)
def arg (g:AutC):Pt:=t.ver - t.T.twist g⁻¹ t.hor
def z [NumberField K] (σ:Gal(K/ℚ)):Pt:=t.arg (above σ)
structure Proper (u:Param) (Z:Set Pt) (K:Amb) (i:u.Index) (t:Term E):Prop where
  ver:t.T.Defined K t.ver
  height (g):height E (t.arg g)≤u.allowance i
  used (g):u.lvl i•t.arg g∈Z
def Over (L:Amb):Prop:=t.T.Defined L t.hor
variable {t}
lemma Over.mono (h:t.Over L) (hle:L≤K):t.Over K :=
  Twist.Defined.mono h hle
lemma Over.alg [NumberField L] (h:t.Over L):t.hor∈Algebraic E :=
  Twist.Defined.algebraic h
variable [NumberField K]
omit [NumberField K] in
lemma Over.twist [IsGalois ℚ K] (h:t.Over K) (g:AutC) :
    t.T.Defined K (t.T.twist g t.hor) :=
  Ram.map_of_normal (K:=K) g ▸ Twist.Defined.twist h g
lemma Over.mem [IsGalois ℚ K] (h:t.Over K) {Z:Set Pt} {i}
    (hp:Proper u Z K i t) (σ:Gal(K/ℚ)) :
    t.z σ∈Defined E K :=
  hp.ver.sub (h.twist _)
lemma Over.lift (h:t.Over K) {σ:Gal(K/ℚ)} {g} (hg:Covers g σ) :
    t.z σ=t.arg g :=
  congrArg _ ((covers_above σ).inv.twist hg.inv h)
lemma Over.movement (h:t.Over L) (hle:L≤K)
    {σ τ:Gal(K/ℚ)} (e:Pad q)
    (hi:IsInertia (padRes K e) (σ*τ⁻¹)) (hne:t.z σ≠t.z τ) :
    ∃ g∈inertia e, ¬ Fixes g L:=by
  obtain ⟨g,hg,hc⟩:=lift_inertia hi
  refine ⟨g,hg,fun hf=>hne ?_⟩
  have cv:=hc.mul (covers_above τ)
  rw [inv_mul_cancel_right] at cv
  rw [(h.mono hle).lift cv,arg,mul_inv_rev,Twist.twist_mul,h g⁻¹ hf.inv]
  rfl
end Term
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Ram Polynomial
variable {K:Amb} [NumberField K] {q:Nat.Primes}
private lemma int_poly (e:Pad q) (P:ℂ[X])
    (h:∀ i, ‖e (P.coeff i)‖ ≤ 1) (n i:ℕ) :
    ‖e ((P.comp (X^n - 1)).coeff i)‖ ≤ 1:=by
  let R:=Subring.comap e.toRingHom (cpInt q).toSubring
  have hh:(P.coeffs:Set ℂ) ⊆ R:=by
    intro x hx
    obtain ⟨k,_,rfl⟩:=mem_coeffs_iff.mp hx
    exact h k
  have he:((P.toSubring R hh).comp (X^n - 1)).map R.subtype =
      P.comp (X^n - 1):=by simp [Polynomial.map_comp]
  rw [← he,coeff_map]
  exact (((P.toSubring R hh).comp (X^n - 1)).coeff i).property
lemma Opens.expand {θ} (h:Opens K q θ)
    (e:Pad q) (z:AutC) {x} (hx:x∈loc K e) (hi : ‖e x‖ ≤ 1) :
    ∃ P:ℂ[X],(∀ i, ‖e (P.coeff i)‖ ≤ 1) ∧
      ∀ g∈inertia e,P.eval (g (z θ))=g x:=by
  obtain ⟨n,hn⟩:=h
  obtain ⟨P,hP,hval⟩:=(hn e z).expand hx hi
  refine ⟨_,int_poly e P hP n,fun g hg => ?_⟩
  have t:=hval (mk K ⟨g,hg⟩)
  rw [rep_mk _ (hn e z).mem,rep_mk _ hx] at t
  simpa using t
namespace Term.Over
variable {E:Geo} {u:Param} {t:Term E} {σ τ:Gal(K/ℚ)}
private lemma difference (h:t.Over K) (e:Pad q)
    {g} (hg:g∈inertia e) (hc:Covers g (σ⁻¹*τ)) :
    let A:=t.T.ctr e - t.T.twist (above τ)⁻¹ t.hor
    t.z σ - t.z τ=E.auto g A - A:=by
  dsimp only
  have cv:=hc.mul (covers_above τ).inv
  rw [mul_inv_cancel_right] at cv
  rw [← t.T.sub_twist,t.T.defined_ctr e g (fixes_padQ_of_inertia hg),
    ← t.T.twist_mul,cv.twist (covers_above σ).inv h,z,z,arg,arg]
  abel
variable [IsGalois ℚ K] {B:Arena E u K}
lemma follows_open (h:t.Over K) (w:FinEmb K q) (τ:Gal(K/ℚ))
    (ho:Opens K q B.theta) :
    B.Follows w τ t.z:=by
  obtain ⟨e,he⟩:=padRes_surjective K q (w.comp τ)
  obtain ⟨g,hτ,hg⟩:=lifts_vertical he
  have ctr:padQ e≤loc K e :=
    (le_sup_left:padQ e≤ur e).trans ur_le_loc
  refine ⟨e,RingHom.congr_fun he,loc K e,le_loc,_,
    ((t.T.defined_ctr e).mono ctr).sub ((h.twist (above τ)⁻¹).mono le_loc),
    g,hτ,fun σ hi=>difference h e (hg σ hi).1 (hg σ hi).2, ?_⟩
  intro x hx hi
  obtain ⟨P,hP,hv⟩:=ho.expand e (above τ)⁻¹ hx hi
  refine ⟨P,hP,fun σ hσ => ?_⟩
  obtain ⟨hin,hc⟩:=hg σ hσ
  have cv:=hc.mul (covers_above τ).inv
  rw [mul_inv_cancel_right] at cv
  have ht:g σ ((above τ)⁻¹ B.theta)=B.h σ:=cv B.theta
  rw [← ht]
  exact hv _ hin
lemma follows {L:Amb} [NumberField L] (h:t.Over L) (r:Ready B L)
    (hq:B.Hot q) (w:FinEmb K q) (τ:Gal(K/ℚ)) :
    (∀ σ,IsInertia w (σ*τ⁻¹)→t.z σ=t.z τ)∨B.Follows w τ t.z:=by
  obtain ⟨e,rfl⟩:=padRes_surjective K q w
  apply or_iff_not_imp_left.mpr
  intro hn
  push Not at hn
  obtain ⟨σ,hi,hne⟩:=hn
  obtain ⟨g,hg,nf⟩:=h.movement r.le e hi hne
  have:=pads
  exact (h.mono r.le).follows_open _ _
    (r.protect q hq (fun hu=>nf (Pads.unram_iff_inertia.mp hu e g hg))).1
end Term.Over
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real
open scoped BigOperators
variable {E:Geo} {u:Param} {K L:Amb}
  [NumberField K] [IsGalois ℚ K] [NumberField L]
  {B:Arena E u K} {q:Nat.Primes}
local instance rinst3a0dc784:rankInstanceType (@pads) := @pads
set_option maxRecDepth 16384 in
lemma sum_diffLog_le (s:Finset Nat.Primes) :
    ∑ q∈s,diffLog L q≤rdLog L:=by
  classical
  obtain ⟨t,ht⟩:=out_finset (cofinite_unram L)
  rw [rdLog_sum (s ∪ t) (fun q h=>ht q (fun hq=>h (Finset.mem_union_right _ hq)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _=>diffLog_nonneg ..)
set_option maxRecDepth 16384 in
lemma Term.Over.pay {t:Term E} (h:t.Over L) (r:Ready B L) (hq:B.Hot q)
    {σ τ:Gal(K/ℚ)} (e:Pad q)
    (hi:IsInertia (padRes K e) (σ*τ⁻¹)) (hne:t.z σ≠t.z τ) :
    diffLog K q≤u.P^111*localDiff L e:=by
  obtain ⟨g,hg,nf⟩:=h.movement r.le e hi hne
  have hn:¬Unram L q:=fun hu=>nf (Pads.unram_iff_inertia.mp hu e g hg)
  have lb:log q.val/2≤localDiff L e :=
    Ram.diff_lb ⟨Ram.mk L ⟨g,hg⟩,fun he=>nf (Ram.mk_eq_one.mp he)⟩
  apply (r.protect q hq hn).2.trans
  (have l:=Real.log_two_gt_d9.le.trans (Real.log_le_log (by norm_num) (show (2:ℝ)≤q.val by exact_mod_cast q.property.two_le))
   have hd:0.3≤localDiff L e:=by linarith only [l,lb]
   have hp:=pow_pos u.P_pos 110
   have h:=mul_le_mul_of_nonneg_left hd (pow_pos u.P_pos 111).le
   have h2:=u.coefP (a:=110) (b:=111) (c:=100) (by decide) (by norm_num)
   have h3:=mul_le_mul_of_nonneg_right (show 10≤u.P^111 by linarith only [h2,one_le_pow₀ u.P0 (n:=110)]) (show 0≤localDiff L e by linarith only [hd])
   linarith only [lb,h,h2,h3,hp])
set_option maxRecDepth 16384 in
lemma light (t:u.Index→Term E)
    {ι:Type} [Finite ι] (L:ι→Amb) [∀ i,NumberField (L i)]
    (small:Nat.card ι≤u.d+1)
    (r:∀ i,Ready B (L i))
    (h:∀ j, ∃ i,(t j).Over (L i)) :
    B.Light (fun j=>(t j).z):=by
  classical
  intro s hs
  let:=Fintype.ofFinite ι
  refine le_trans (b := ∑ q∈s,u.P^111 * ∑ i,diffLog (L i) q) ?_ ?_
  · apply Finset.sum_le_sum
    intro q hq
    conv_rhs =>
      arg 2
      arg 2
      ext i
      rw [Ram.diffLog_avg_up _ (IntermediateField.inclusion (r i).le).toRingHom]
    rw [← Finset.expect_sum_comm,Finset.mul_expect,Finset.mul_expect]
    refine Finset.expect_le_expect fun w _ => ?_
    obtain ⟨e,rfl⟩:=padRes_surjective K q w
    change _≤u.P^111 * ∑ i,localDiff (L i) e
    have hP:=pow_nonneg u.P_pos.le 111
    split
    · next hex =>
        rw [mul_one]
        obtain ⟨j,σ,τ,hi,hne⟩:=hex
        obtain ⟨i,hh⟩:=h j
        exact (hh.pay (r i) (hs q hq) e hi hne).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _=>Ram.diff_nonneg (L i) e) (Finset.mem_univ i)) hP)
    · rw [mul_zero]
      exact mul_nonneg hP (Finset.sum_nonneg (fun _ _=>Ram.diff_nonneg _ _))
  · rw [← Finset.mul_sum,Finset.sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _=>(sum_diffLog_le _).trans (r i).disc))
      (pow_nonneg u.P_pos.le _)) ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ, ← Nat.card_eq_fintype_card]
    (have hp:=u.P_pos
     have h:(Nat.card ι:ℝ)≤(u.d:ℝ)+1:=by exact_mod_cast small
     have e:(u.d:ℝ)=u.P^100:=by rw [u.d_real,Param.P,←pow_mul]
     rw [e] at h
     have h1:(Nat.card ι:ℝ)≤u.P^101:=by linarith only [h,one_le_pow₀ u.P0 (n:=100),u.coefP (a:=100) (b:=101) (c:=2) (by decide) (by norm_num)]
     refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (pow_pos hp _).le) (pow_pos hp _).le).trans ?_
     rw [←pow_add,←pow_add]
     exact pow_le_pow_right₀ u.P0 (by norm_num [Param.A]))
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
    {B:Arena E u K} {M:Type}
structure Table (S:Switch B M) (t:u.Index→Term E)
    (β:u.Index→M→ℤ):Prop where
  z:S.z=fun i=>(t i).z
  coeff:S.β=β
lemma Pole.table {Z b} (p:Pole B Z b)
    {ι:Type} [Finite ι] (L:ι→Amb) [∀ i,NumberField (L i)]
    (sm:Nat.card ι≤u.d+1) (r:∀ i,Ready B (L i))
    (t) (hp:∀ j,Term.Proper u Z K j (t j)) (h:∀ j, ∃ i,(t j).Over (L i))
    (β:u.Index→M→ℤ) (hb:∀ j m, |β j m| ≤ u.r) :
    ∃ S:Switch B M,Table S t β:=by
  refine ⟨⟨β,hb,fun j=>(t j).z,?_,fun j _=>(hp j).height _,
    b,p.mem,p.tors,p.avoid,fun j _=>p.add _ ((hp j).used _),
    light t L sm r h,?_⟩,rfl,rfl⟩
  · intro j σ
    obtain ⟨i,hi⟩:=h j
    exact (hi.mono (r i).le).mem (hp j) σ
  · intro q hq w τ j
    obtain ⟨i,hi⟩:=h j
    exact hi.follows (r i) hq w τ
def Stamp {q} (e:Pad q) (T:Twist E) (P:Pt) (x:u.Γ):Prop :=
  red E e (P - T.ctr e)=red E e (mark x)
lemma Stamp.transfer {e:Pad B.p} {T:Twist E} {P:Pt} {x:u.Γ} (h:Stamp e T P x)
    (c:Centered B) (σ:Gal(K/ℚ)) :
    Stamp ((above σ).trans e) T (T.twist (above σ)⁻¹ P) ((B.action σ).symm x):=by
  rw [Stamp,red_eq] at h ⊢
  change E.rho (wact (.fin e) (above σ)) _<_
  rw [rho_wact,map_sub, ← T.sub_twist,T.twist_twist_inv,T.twist_ctr,
    ← c.act σ,AddEquiv.apply_symm_apply]
  exact h
omit [IsGalois ℚ K] in
lemma vertical_res {q} (e:Pad q) (σ:Gal(K/ℚ)) :
    padRes K ((above σ).trans e)=(padRes K e).comp σ :=
  RingHom.ext fun x=>congrArg e (covers_above σ x)
lemma Table.shift {S:Switch B M} {t β}
    (h:Table S t β) (c:Centered B)
    (e:Pad B.p) (σ:Gal(K/ℚ)) (tag sh:M→u.Γ)
    (v w:u.Index→u.Γ)
    (sv:∀ i,Stamp ((above σ).trans e) (t i).T (t i).ver (v i))
    (sw:∀ i,Stamp e (t i).T (t i).hor (w i))
    (hv:∀ m,tag m = ∑ i,β i m•v i)
    (hw:∀ m,sh m = ∑ i,β i m•w i) :
    S.CanShift (padRes K e) σ tag sh:=by
  refine ⟨fun i=>v i - (B.action σ).symm (w i),
    ⟨(above σ).trans e,RingHom.congr_fun (vertical_res e σ),?_⟩,
    B.action σ, ?_⟩
  · intro i
    rw [h.z,c.iso,E.delta_good _ B.p_good, ← red_eq,map_sub,map_sub,
      ← sv i, ← (sw i).transfer c σ, ← map_sub,sub_sub_sub_cancel_right]
    rfl
  · intro m
    rw [h.coeff,hv,hw]
    simp only [smul_sub,Finset.sum_sub_distrib,map_neg,map_sub,map_sum,
      map_zsmul,AddEquiv.apply_symm_apply]
    abel
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits EC Real Filter
variable {E:Geo} {u:Param}
set_option maxRecDepth 16384 in
structure Timing (S:Finset Nat.Primes) (u:Param) (p:Nat.Primes) (m:ℕ):Prop where
  clean:p∉S
  low:u.P≤log p.val
  high:log p.val≤2*u.P
  ple:p.val ≤ m
  lo:u.P^101≤log m
  hi:log m≤u.P^103
set_option maxRecDepth 16384 in
lemma Timing.input {S p m} (s:Timing S u p m)
    (T:Twist E) (h:T.period=m) (k:T.Killed m) (i:Requests u) :
    Seed.Input E S u p m (T.scale (scale i)) where
  clean:=s.clean
  low:=s.low
  high:=s.high
  ple:=s.ple
  logM:=s.hi
  killed:=k.scale _
  hard:=by
    apply Twist.hard
    have:=h ▸ T.period_le_scale (scale_bounds i).1
    have hsc:(scale i).natAbs<2^u.d:=by
      exact_mod_cast (Int.natCast_natAbs (scale i)).trans_lt (scale_bounds i).2
    have hm:0 < m:=p.prop.pos.trans_le s.ple
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^u.d by positivity)
    refine le_trans (b:=(m:ℝ)) ?_ ?_
    · (apply (Real.log_le_log_iff (mul_pos (pow_pos (by norm_num) _) (pow_pos u.P_pos _)) (by positivity)).mp;rw [Real.log_mul (by positivity) (by have:=u.P_pos;positivity),Real.log_pow,Real.log_pow,u.logP_eq,u.d_real];push_cast;rw [Param.B];push_cast;have hd:u.X^10000=u.P^100:=(by rw [Param.P,← pow_mul]);rw [hd];refine le_trans ?_ s.lo;have a:=u.coefP (a:=100) (b:=101) (c:=1e10) (by decide) (by norm_num);have b:=le_self_pow₀ u.P0 (by decide:100≠(0:ℕ));have c:=mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (pow_nonneg u.P_pos.le 100);linarith only [a,b,c,u.LP,u.P_pos])
    exact_mod_cast this.trans (Nat.mul_le_mul_right _ hsc.le)
set_option maxRecDepth 16384 in
private lemma dyadic {P:Param→Prop} (h:∀ᶠ u in large,P u) :
    ∀ᶠ m:ℕ in atTop, ∃ u,P u∧u.P^101≤log m∧log m≤u.P^103:=by
  let f (m:ℕ):=log (log m)/(10200*log 2)
  let t (m:ℕ) := ⌊f m⌋₊
  have hlog:Tendsto (fun m:ℕ=>log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf:Tendsto f atTop atTop :=
    (tendsto_log_atTop.comp hlog).atTop_div_const (by positivity)
  have ht:Tendsto t atTop atTop:=tendsto_nat_floor_atTop.comp hf
  filter_upwards [
    ht.eventually (eventually_comap.mp h),
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop (exp 1e100)),
    hf.eventually (eventually_ge_atTop 0),
    hlog.eventually (eventually_gt_atTop 0)
  ] with m hm hbig h0 hpos
  let u:Param:=⟨_,hbig⟩
  have hlo:u.t≤log (log m)/(10200*log 2):=Nat.floor_le h0
  have hhi:log (log m)/(10200*log 2)<u.t+1:=Nat.lt_floor_add_one _
  refine ⟨u,hm u rfl,?_,?_⟩
  · (apply (Real.log_le_log_iff (pow_pos u.P_pos _) hpos).mp;rw [Real.log_pow,u.logP_eq,Param.L,Param.h,Param.X,u.r_eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow];have a:=(le_div_iff₀ (show (0:ℝ)<10200*log 2 by positivity)).mp hlo;push_cast;linarith only [a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) u.t) (Real.log_nonneg (by norm_num:(1:ℝ)≤2))])
  · (apply (Real.log_le_log_iff hpos (pow_pos u.P_pos _)).mp;rw [Real.log_pow,u.logP_eq,Param.L,Param.h,Param.X,u.r_eq,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow];have a:=(div_lt_iff₀ (show (0:ℝ)<10200*log 2 by positivity)).mp hhi;have t:(102:ℝ)≤u.t:=(by linarith only [(Real.add_one_le_exp 1e100).trans u.t_big]);push_cast;linarith only [a,mul_le_mul_of_nonneg_right t (Real.log_nonneg (by norm_num:(1:ℝ)≤2))])
set_option maxRecDepth 16384 in
private lemma pick_prime (u:Param) :
    ∃ p:Nat.Primes,u.P≤log p.val∧log p.val≤2*u.P:=by
  obtain ⟨p,hp,hlo,hhi⟩:=Nat.exists_prime_lt_and_le_two_mul_eventually ⌈exp u.P⌉₊
    (by (have h:(512:ℝ)≤(⌈exp u.P⌉₊:ℝ):=(by linarith only [u.ubP,(Real.add_one_le_exp u.P).trans (Nat.le_ceil _) ]);exact_mod_cast h))
  refine ⟨⟨p,hp⟩,show u.P≤log p from ?_,show log p≤_ from ?_⟩
  · (rw [Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)];exact (Nat.le_ceil _).trans (by exact_mod_cast hlo.le))
  · (rw [Real.log_le_iff_le_exp (by exact_mod_cast hp.pos),two_mul,Real.exp_add];have h:(p:ℝ)≤2*(⌈exp u.P⌉₊:ℝ):=(by exact_mod_cast hhi);have k:4≤exp u.P:=(by linarith only [Real.add_one_le_exp u.P,u.ubP]);refine le_trans ?_ (mul_le_mul_of_nonneg_right k (exp_pos _).le);linarith only [k,h,Nat.ceil_lt_add_one (exp_pos u.P).le])
set_option maxRecDepth 16384 in
lemma timing (S:Finset Nat.Primes) {P:Param→Prop} (h:∀ᶠ u in large,P u) :
    ∀ᶠ m in atTop, ∃ u,P u ∧ ∃ p,Timing S u p m:=by
  have hout:∀ᶠ u in large, ∀ p∈S,log p.val<u.P:=by
    rw [eventually_all_finset]
    exact fun _ _=>Param.tendsto_P.eventually (eventually_gt_atTop _)
  filter_upwards [dyadic (h.and hout),eventually_gt_atTop 0] with m hm hpos
  obtain ⟨u,⟨hu,hout⟩,hl,hh⟩:=hm
  obtain ⟨p,hlo,hhi⟩:=pick_prime u
  exact ⟨u,hu,p,fun h=>(hout p h).not_ge hlo,hlo,hhi,
    by (have e:(p.val:ℝ)≤(m:ℝ):=(by apply (Real.log_le_log_iff (by exact_mod_cast p.prop.pos) (by exact_mod_cast hpos)).mp;refine hhi.trans (le_trans ?_ hl);simpa only [pow_one] using u.coefP (a:=1) (b:=101) (c:=2) (by decide) (by norm_num));exact_mod_cast e),hl,hh⟩
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits EC Real Filter Seed
variable {E:Geo} {u:Param}
def targetHeight:Requests u→ℝ
  | .inl _=>u.P^2/(u.D:ℝ)^2
  | .inr _=>u.X^20 * √u.X
structure Catalog (E:Geo) (u:Param) where
  T:Twist E
  killed:T.Killed T.period
  L:Requests u→Amb
  [nf:∀ i,NumberField (L i)]
  point:Requests u→Pt
  defined (i):(T.scale (scale i)).Defined (L i) (point i)
  bound (i):height E (point i)≤targetHeight i
  code:Encoding u
instance rinst5aeca1ef:rankInstanceType (@Catalog.nf) := @Catalog.nf
def Rates (p:Nat.Primes) (T:Twist E) (L:Amb) [NumberField L] (P:Pt) :
    Requests u→Prop
  | .inl _=>Often L (1 - (u.P^200)⁻¹)
      (fun e:Pad p=>∃ x:u.Γ,Stamp e T P x)
  | .inr j=>∀ ℓ,Often L (u.X^40)⁻¹ (fun e:Pad p=>Stamp e T P (j.shift ℓ))
def Catalog.Rated (C:Catalog E u) (p:Nat.Primes):Prop :=
  ∀ i,Rates p (C.T.scale (scale i)) (C.L i) (C.point i) i
def Supplied (E:Geo) (S:Finset Nat.Primes) (u:Param):Prop :=
  ∀ (p:Nat.Primes) (T:Twist E),Timing S u p T.period→T.Killed T.period →
    ∃ C:Catalog E u,C.Rated p ∧ ∀ i,Source E S u p (C.L i)
lemma supplied (approx:Approx) {S} (hS:Suitable E S) :
    ∀ᶠ u in large,Supplied E S u:=by
  filter_upwards [approx E S hS.good] with u hu p T h k
  have get (i:Requests u) :
      ∃ (L:Amb) (_:NumberField L) (P:Pt),
        Fine E S u p (T.scale (scale i)) L P ∧
        height E P≤targetHeight i ∧
        Rates p (T.scale (scale i)) L P i:=by
    have hh:=hu p _ _ (h.input T rfl k i)
    cases i with
    | inl i =>
      obtain ⟨L,_,P,f,b,a⟩:=hh.1
      refine ⟨L,inferInstance,P,f,b,a.imp le_rfl ?_⟩
      rintro e ⟨τ,hτ,he⟩
      obtain ⟨x,hx⟩:=Grid.ofPair.surjective ⟨_,hτ⟩
      refine ⟨x,?_⟩
      rwa [Stamp,red_eq,show mark x=τ from congrArg Subtype.val hx]
    | inr j =>
      obtain ⟨L,_,P,f,b,a,c⟩:=hh.2 _ (mark_grid j.τ)
      refine ⟨L,inferInstance,P,f,b,?_⟩
      rintro (_|_)
      · simpa only [Stamp,Job.shift,Bool.false_eq_true, ↓reduceIte,map_zero,red_eq_zero]
          using a
      · simpa only [Stamp,red_eq,Job.shift, ↓reduceIte] using c
  choose L nf P f b a using get
  exact ⟨⟨T,k,L,P,fun i=>(f i).defined,b,(encoding u).some⟩,a,
    fun i=>⟨(f i).grid,(f i).unram,(f i).logdeg,(f i).disc,(f i).exc⟩⟩
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits EC Seed Module
variable {K:Amb} [NumberField K] {p:Nat.Primes}
lemma both {f g:Pad p→Prop} {a b}
    (hf:Often K (1-a) f) (hg:Often K b g) :
    Often K (b-a) (fun e=>f e∧g e):=by
  classical
  obtain ⟨s,hs,hf⟩:=hf
  obtain ⟨t,ht,hg⟩:=hg
  refine ⟨s ∩ t, ?_,fun e he=>⟨hf _ (Finset.mem_inter.mp he).1,
    hg _ (Finset.mem_inter.mp he).2⟩⟩
  have h:=Finset.card_le_univ (s ∪ t)
  rw [NumberField.Embeddings.card] at h
  have eq:=Finset.card_union_add_card_inter s t
  rify at h eq
  linarith!
lemma every {ι:Type} [Fintype ι] {f:ι→Pad p→Prop} {a}
    (h:∀ i,Often K (1-a) (f i)) :
    Often K (1-Fintype.card ι*a) (fun e=>∀ i,f i e):=by
  classical
  suffices ∀ s:Finset ι,Often K (1-s.card*a) (fun e=>∀ i∈s,f i e) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Finset.univ,by simp [NumberField.Embeddings.card],by simp⟩
  | @insert i s hi ih =>
    simpa only [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul, ← sub_sub,Finset.forall_mem_insert] using both (h i) ih
variable [IsGalois ℚ K]
lemma branches {f:Pad p→Prop} {r} (h:Often K r f) (e:Pad p) :
    ∃ s:Finset Gal(K/ℚ),r*Nat.card Gal(K/ℚ) ≤ s.card ∧
      ∀ σ∈s,f ((above σ).trans e):=by
  let w:=padRes K e
  let E:Gal(K/ℚ) ≃ FinEmb K p :=
    Equiv.ofBijective (fun σ=>w.comp σ) (by
      rw [Nat.bijective_iff_injective_and_card,IsGalois.card_aut_eq_finrank,
        Nat.card_eq_fintype_card,NumberField.Embeddings.card]
      exact ⟨fun _ _ h=>AlgEquiv.ext fun x=>w.injective (RingHom.congr_fun h x),rfl⟩)
  obtain ⟨s,hs,h⟩:=h
  refine ⟨s.map E.symm.toEmbedding, ?_,fun σ hσ=>h _ ?_⟩
  · rwa [Finset.card_map,IsGalois.card_aut_eq_finrank]
  · obtain ⟨_,hw,rfl⟩:=Finset.mem_map.mp hσ
    rw [vertical_res]
    change E (E.symm _)∈_
    rwa [E.apply_symm_apply]
variable {E:Geo} {u:Param} {B:Arena E u K} {M:Type}
lemma event (S:Switch B M)
    (sh:FinEmb K B.p→M→u.Γ) (tag:VPlace K B.p→M→u.Γ)
    {f g:Pad B.p→Prop}
    (hf:Often K (1 - (u.P^100)⁻¹) f)
    (hg:Often K (u.X^40)⁻¹ g)
    (h:∀ (e:Pad B.p) (σ:Gal(K/ℚ)),f e → g e→f ((above σ).trans e) →
      S.CanShift (padRes K e) σ (tag (VPlace.mk (padRes K ((above σ).trans e))))
        (sh (padRes K e))) :
    ∃ ev,S.Realizes ev sh tag:=by
  have ev:Often K (2*u.X^40)⁻¹ (fun e=>f e∧g e) :=
    (both hf hg).imp (by rw [le_sub_iff_add_le];(have hx:=u.X_pos;rw [Param.P,←pow_mul];have a:=u.coefX (a:=40) (b:=100*100) (c:=2) (by decide) (by norm_num);refine (add_le_add le_rfl (inv_anti₀ (by positivity) a)).trans_eq ?_;field_simp;ring)) (fun _=>id)
  have ok:Often K (1 - 1/u.X) f :=
    hf.imp (sub_le_sub le_rfl (by (rw [←one_div];exact one_div_le_one_div_of_le u.X_pos (u.XP.trans (by simpa only [pow_one] using pow_le_pow_right₀ u.P0 (show 1≤100 by decide)))))) (fun _=>id)
  obtain ⟨s,hs,hs'⟩:=ev
  refine ⟨s,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,NumberField.Embeddings.card,mul_comm]
    exact (inv_mul_le_iff₀ (by (have:=u.X_pos;positivity))).mp hs
  · intro w hw
    obtain ⟨e,rfl⟩:=padRes_surjective _ _ w
    obtain ⟨s',hs,hh⟩:=branches ok e
    exact ⟨s',hs,fun σ hσ=>vertical_res e σ ▸
      h e σ (hs' e hw).1 (hs' e hw).2 (hh _ hσ)⟩
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits EC
variable {E:Geo} {u:Param}
def Job.restrict (j:Job u):Option (Fin u.d)→Requests u
  | none => .inr j
  | some i => .inl i
namespace Catalog
variable (C:Catalog E u)
def twist (i:Requests u):Twist E:=C.T.scale (scale i)
def ordinary (r:Row u):Term E where
  T:=(C.twist (.inl r.i)).scale r.c
  hor:=r.c•C.point (.inl r.i)
  ver:=r.c•C.point (.inl r.i)+mark r.t
def fekete (j:Job u):Term E where
  T:=C.twist (.inr j)
  hor:=C.point (.inr j)
  ver := ∑ i,j.edge i•C.point (.inl i)
def terms (j:Job u):u.Index→Term E
  | none=>C.fekete j
  | some k=>C.ordinary (C.code.row k)
lemma alg_point (i):C.point i∈Algebraic E :=
  (C.defined i).algebraic
lemma ordinary_over (r:Row u):(C.ordinary r).Over (C.L (.inl r.i)):=by
  intro g hg
  simp only [ordinary,Twist.twist,map_zsmul,Twist.scale_coc, ← smul_add]
  exact congrArg _ (C.defined _ g hg)
variable (j:Job u)
lemma over_terms (k):∃ i,(C.terms j k).Over (C.L (j.restrict i)):=by
  cases k with
  | none=>exact ⟨none,C.defined (.inr j)⟩
  | some k=>exact ⟨some _,C.ordinary_over (C.code.row k)⟩
lemma killed_terms (k):(C.terms j k).T.Killed C.T.period:=by
  cases k with
  | none=>exact C.killed.scale _
  | some _=>exact (C.killed.scale _).scale _
lemma ver {K:Amb} (h:∀ i,C.L i≤K) (hg:grid u.D≤Defined E K) (k) :
    (C.terms j k).T.Defined K (C.terms j k).ver:=by
  cases k with
  | none =>
    intro g hx
    simp only [terms,fekete,twist,Twist.twist,map_sum,map_zsmul,Twist.scale_coc,
      scale,Sum.elim_inr,Job.weight,Finset.sum_smul,mul_smul, ← Finset.sum_add_distrib,
      ← smul_add]
    exact Finset.sum_congr rfl fun i _=>congrArg _ ((C.defined (.inl i)).mono (h _) g hx)
  | some k =>
    exact Twist.Defined.add ((C.ordinary_over (C.code.row k)).mono (h _)) (hg (mark_grid _))
lemma alg_hor (k):(C.terms j k).hor∈Algebraic E:=by
  obtain ⟨_,h⟩:=C.over_terms j k
  exact h.alg
lemma alg_ver (k):(C.terms j k).ver∈Algebraic E :=
  (Twist.defined_iff (Twist.defined_zero_alg _)).mp
    (C.ver j (fun i=>le_alg (C.L i)) (grid_algebraic E u.D) k)
def allArgs:Set Pt := ⋃ (j:Job u) (k:u.Index),
  Set.range fun g=>u.lvl k•(C.terms j k).arg g
lemma mem_allArgs (k g):u.lvl k•(C.terms j k).arg g∈C.allArgs :=
  Set.mem_iUnion₂.mpr ⟨j,k,g,rfl⟩
lemma finite_allArgs:C.allArgs.Finite:=by
  refine Set.finite_iUnion (fun j=>Set.finite_iUnion (fun k => ?_))
  let t:=C.terms j k
  apply ((t.T.finite_orbit ⊥ (C.alg_hor j k)).image
    (fun P=>u.lvl k•(t.ver - P))).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨_,t.T.mem_orbit.mpr ⟨g⁻¹,fixes_bot _,rfl⟩,rfl⟩
lemma alg_allArgs:∀ z∈C.allArgs,z∈Algebraic E:=by
  intro z hz
  obtain ⟨j,k,g,rfl⟩:=Set.mem_iUnion₂.mp hz
  exact (Algebraic E).nsmul_mem ((Algebraic E).sub_mem (C.alg_ver j k)
    ((Twist.twist_mem_algebraic ..).mpr (C.alg_hor j k))) _
end Catalog
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits EC
variable {E:Geo} {u:Param}
private lemma arg_height (t:Term E) {m} [NeZero m] (k:t.T.Killed m)
    (h:t.hor∈Algebraic E) (v:t.ver∈Algebraic E) (g) :
    height E (t.arg g)≤2*(height E t.ver+height E t.hor):=by
  refine (height_sub_le v ((t.T.twist_mem_algebraic _).mpr h)).trans ?_
  rw [Twist.twist,height_add_grid ((auto_mem_algebraic _).mpr h)
    (mem_grid.mpr (k _)),height_auto _ h]
namespace Catalog
variable (C:Catalog E u)
private lemma bits (i:Fin u.d) (c:ℤ) (hc : |c| ≤ u.W) :
    height E (c•C.point (.inl i))≤1/u.D:=by
  rw [height_zsmul _ (C.alg_point (.inl i))]
  grw [C.bound]
  rw [targetHeight]
  (have hx:=u.X_pos
   have e : |(c:ℝ)| ≤ u.W:=by exact_mod_cast hc
   have e2:=pow_le_pow_left₀ (abs_nonneg _) e 2
   rw [sq_abs,u.W_real] at e2
   rw [u.D_real,Param.P]
   refine (mul_le_mul_of_nonneg_right e2 (by positivity)).trans ?_
   field_simp
   skip
   exact pow_le_pow_right₀ u.X0 (by norm_num [Param.B]))
private lemma vertical (j:Job u):height E (C.fekete j).ver≤1:=by
  simp only [fekete]
  refine (height_sum_le (fun i _=>(Algebraic E).zsmul_mem
    (C.alg_point (.inl i)) (j.edge i))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _=>C.bits i _ ((j.valid.1 i).trans (by exact_mod_cast u.W_pos))))
      (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  (have hx:=u.X_pos;rw [u.d_real,u.D_real];field_simp;exact pow_le_pow_right₀ u.X0 (by norm_num [Param.B]))
lemma proper {K:Amb} (h:∀ i,C.L i≤K) (hg:grid u.D≤Defined E K) (j:Job u) (k) :
    Term.Proper u C.allArgs K k (C.terms j k) where
  ver:=C.ver j h hg k
  used:=C.mem_allArgs j k
  height g:=by
    have:NeZero C.T.period:=⟨C.T.period_pos.ne'⟩
    refine (arg_height _ (C.killed_terms j k) (C.alg_hor j k) (C.alg_ver j k) g).trans ?_
    cases k with
    | none =>
      rw [terms,Param.allowance]
      grw [C.vertical]
      simp only [fekete]
      grw [C.bound]
      rw [targetHeight]
      (have hx:=u.X_pos;have e : √u.X≤u.X:=(Real.sqrt_le_iff.mpr ⟨hx.le,by simpa only [pow_one] using pow_le_pow_right₀ u.X0 (show 1≤2 by decide)⟩);have h:=mul_le_mul_of_nonneg_left e (pow_pos hx 20).le;rw [←pow_succ,show 20+1=21 by decide] at h;linarith only [h,one_le_pow₀ u.X0 (n:=21),u.coefX (a:=21) (b:=22) (c:=4) (by decide) (by norm_num)])
    | some k =>
      simp only [terms,ordinary,Param.allowance]
      rw [height_add_grid ((Algebraic E).zsmul_mem (C.alg_point _) _) (mark_grid _)]
      grw [C.bits _ _ (C.code.row k).bound]
      (have hx:=u.X_pos;rw [u.D_real,←add_div,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul];exact u.coefX (by norm_num [Param.B]) (by norm_num))
end Catalog
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits EC Seed
variable {E:Geo} {u:Param} {p:Nat.Primes} {e:Pad p}
variable {T:Twist E} {P:Pt} {x:u.Γ}
set_option maxRecDepth 16384 in
lemma Stamp.scale (h:Stamp e T P x) (n:ℤ) :
    Stamp e (T.scale n) (n•P) (n•x):=by
  rw [Stamp] at h
  rw [Stamp,Twist.scale_ctr, ← smul_sub,map_zsmul,h,map_zsmul,map_zsmul]
set_option maxRecDepth 16384 in
lemma Stamp.offset (h:Stamp e T P x) (y:u.Γ) :
    Stamp e T (P+mark y) (x+y):=by
  rw [Stamp] at h
  rw [Stamp,add_sub_right_comm,map_add,h,map_add,map_add]
variable {K:Amb} [NumberField K]
set_option maxRecDepth 16384 in
private lemma Stamp.move (h:Stamp e T P x) (hd:T.Defined K P) (hx:mark x∈Defined E K)
    {e':Pad p} (h':VPlace.mk (padRes K e)=VPlace.mk (padRes K e')) :
    Stamp e' T P x:=by
  obtain ⟨g,hg,hi⟩:=Pad.absTransport K e e' fun z hz=>VPlace.mk_eq_mk.mp h' ⟨z,hz⟩
  rw [Stamp,red_eq] at h ⊢
  rwa [← PadIso.rho hi,map_sub,hx g hg, ← T.sub_twist,hd g hg,T.twist_ctr_eq hi] at h
set_option maxRecDepth 16384 in
private lemma place_choice (hd:T.Defined K P) (hg:grid u.D≤Defined E K) (v:VPlace K p) :
    ∃ x:u.Γ, ∀ e:Pad p,v=VPlace.mk (padRes K e) →
      (∃ y:u.Γ,Stamp e T P y)→Stamp e T P x:=by
  by_cases h:∃ (e:Pad p),v=VPlace.mk (padRes K e) ∧ ∃ x:u.Γ,Stamp e T P x
  · obtain ⟨e,rfl,x,hx⟩:=h
    exact ⟨x,fun e' he' _=>hx.move hd (hg (mark_grid _)) he'⟩
  · exact ⟨0,fun e he h'=>(h ⟨e,he,h'⟩).elim⟩
namespace Catalog
variable (C:Catalog E u)
set_option maxRecDepth 16384 in
def Success (e:Pad p) (q:Fin u.d→u.Γ):Prop :=
  ∀ i,Stamp e (C.twist (.inl i)) (C.point (.inl i)) (q i)
set_option maxRecDepth 16384 in
def Flash (j:Job u) (ℓ:Bool) (e:Pad p):Prop :=
  Stamp e (C.twist (.inr j)) (C.point (.inr j)) (j.shift ℓ)
variable {C} {q:Fin u.d→u.Γ}
set_option maxRecDepth 16384 in
lemma Success.ver (h:C.Success e q) (j:Job u) (k) :
    Stamp e (C.terms j k).T (C.terms j k).ver (C.code.ver j q k):=by
  cases k with
  | none =>
    simp only [terms,fekete,twist,Encoding.ver,Stamp,Twist.scale_ctr,scale,
      Sum.elim_inr,Job.weight,Finset.sum_smul,mul_smul,
      ← Finset.sum_sub_distrib, ← smul_sub,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul,map_zsmul,map_zsmul]
    exact congrArg _ (h i)
  | some k=>exact ((h (C.code.row k).i).scale _).offset _
set_option maxRecDepth 16384 in
lemma Success.hor (h:C.Success e q) {j:Job u} {ℓ:Bool} (hf:C.Flash j ℓ e) (k) :
    Stamp e (C.terms j k).T (C.terms j k).hor (C.code.hor j q ℓ k):=by
  cases k with
  | none=>exact hf
  | some k=>exact (h (C.code.row k).i).scale _
set_option maxRecDepth 16384 in
lemma Rated.flash (r:C.Rated p) (h:∀ i,C.L i≤K) (j:Job u) (ℓ:Bool) :
    Often K (u.X^40)⁻¹ (C.Flash j ℓ (p:=p)) :=
  (r (.inr j) ℓ).mono (h _)
set_option maxRecDepth 16384 in
lemma Rated.success (r:C.Rated p) (h:∀ i,C.L i≤K) (hg:grid u.D≤Defined E K) :
    ∃ q:VPlace K p→Fin u.d→u.Γ,
      Often K (1 - (u.P^100)⁻¹) (fun e=>C.Success e (q (VPlace.mk (padRes K e)))):=by
  choose q hq using fun (v:VPlace K p) i =>
    place_choice ((C.defined (.inl i)).mono (h _)) hg v
  have f (i):Often K (1 - (u.P^200)⁻¹)
      (fun e:Pad p=>∃ y:u.Γ,Stamp e (C.twist (.inl i)) (C.point (.inl i)) y) :=
    Often.mono (r (.inl i)) (h _)
  refine ⟨q,(every f).imp (sub_le_sub le_rfl ?_) (fun e he i=>hq _ i e rfl (he i))⟩
  rw [Fintype.card_fin]
  (have hp:=u.P_pos;have h:(u.d:ℝ)=u.P^100:=(by rw [u.d_real,Param.P,←pow_mul]);rw [h];field_simp;exact le_rfl)
end Catalog
end OAI.NumberTheory.RFS.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS.Spec
open OAI.NumberTheory.RankCircuits EC Filter
variable {E:Geo} {u:Param}
private lemma realize {K:Amb} [NumberField K] [IsGalois ℚ K]
    {B:Arena E u K} (c:Centered B) (C:Catalog E u) (rated:C.Rated B.p)
    {pole} (p:Pole B C.allArgs pole) (r:∀ i,Ready B (C.L i)) :
    SeedOutput E u:=by
  have le i:=(r i).le
  obtain ⟨q,hq⟩:=rated.success le B.grid_le
  refine ⟨K,inferInstance,inferInstance,B,q,?_⟩
  intro e he τ M x z b
  let j:Job u:=⟨e,he,τ⟩
  obtain ⟨β,hb,hw,hv⟩:=C.code.keys j x z b
  obtain ⟨S,h⟩:=p.table (fun i=>C.L (j.restrict i))
    (by simp [Nat.card_eq_fintype_card]) (fun i=>r _)
    (C.terms j) (C.proper le B.grid_le j) (C.over_terms j) β hb
  refine ⟨S,fun ℓ=>event S _ _ hq (rated.flash le j ℓ) ?_⟩
  intro pad σ ok flash ok'
  exact h.shift c pad σ _ _ _ _ (ok'.ver j) (ok.hor flash) (hv _) (hw _ _)
end OAI.NumberTheory.RFS.Spec
namespace OAI.NumberTheory.RFS
open Spec Filter
lemma reduceToSeed (approx:Seed.Approx)
    (bad:∀ E, ∀ᶠ u in large, ¬SeedOutput E u) :
    MainStatement:=by
  have:Pads:=pads
  apply reduceToUnbounded
  intro E
  obtain ⟨S,hS⟩:=exists_suitable E
  filter_upwards [timing S (((supplied approx hS).and (wide hS)).and (bad E))]
    with m hm T he k
  subst m
  obtain ⟨u,⟨⟨s,w⟩,hn⟩,p,t⟩:=hm
  obtain ⟨C,rated,f⟩:=s p T t k
  obtain ⟨_,_,_,_,_,rfl,c,pole,r⟩ :=
    w p t.clean t.low t.high C.L f C.allArgs C.finite_allArgs C.alg_allArgs
  exact hn (realize c C rated pole r)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Seed
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module Real Filter
lemma zero_cost [Pads] (E:Geo) (S:Finset Nat.Primes) (good:∀ p∉S,E.Good p) :
    ∀ᶠ u in large, ∀ (p:Nat.Primes) (M:ℕ) (T:Twist E),
      Input E S u p M T →
      ∃ (L:Amb) (_:NumberField L),T.Defined L 0∧grid M≤Defined E L ∧
        adelicCost L≤u.P^210:=by
  filter_upwards [Param.tendsto_P.eventually (eventually_ge_atTop (∑ p∈S,log p.val))]
    with u hu p M T h
  have:NeZero M:=⟨(p.property.pos.trans_le h.ple).ne'⟩
  refine ⟨T.splitting M,inferInstance,T.defined_splitting _,T.grid_splitting _,?_⟩
  have:0≤log (finrank ℚ (T.splitting M)):=log_nonneg
    (Nat.one_le_cast.mpr finrank_pos)
  unfold adelicCost
  grw [h.killed.rdLog_splitting S good,h.killed.log_finrank_splitting,
    hu,h.logM]
  (have h1:=one_le_pow₀ u.P0 (n:=103);have h2:=pow_le_pow_right₀ u.P0 (show 1≤103 by decide);rw [pow_one] at h2;have h3:=u.coefP (a:=206) (b:=210) (c:=10000) (by decide) (by norm_num);rw [show 206=103*2 by decide,pow_mul] at h3;nlinarith only [h1,h2,h3])
end OAI.NumberTheory.RFS.Seed
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter Polynomial Classical
variable {E:Geo} {K:Amb} {p:Nat.Primes} {e:ℂ ≃+* Cp p}
    {P Q:Pt} {f g:FF E}
namespace Disk
variable {D:Disk E (World.fin e)}
structure Clean (D:Disk E (World.fin e)) (K:Amb) (f:FF E):Prop where
  based:f.Based K
  holds:D.Holds f 1
lemma Clean.reg (h:D.Clean K f) (hp:P∈D):f.Reg P:=h.holds.reg hp
lemma Clean.le (h:D.Clean K f) (hp:P∈D):(World.fin e).v (f.eval P)≤1:=h.holds.le hp
lemma Clean.eval (h:D.Clean K f) (hp:P∈D) (hP:P∈Defined E K) :
    f.eval P∈slice K e:=⟨h.based.eval hP,h.le hp⟩
lemma clean_constant {c} (hc:c∈slice K e):D.Clean K (constant c) :=
  ⟨based_constant hc.1,holds_constant hc.2⟩
lemma Clean.sub (h:D.Clean K f) (k:D.Clean K g):D.Clean K (f-g) :=
  ⟨h.based.sub k.based,(h.holds.sub k.holds).mono (by simp)⟩
lemma Clean.mul (h:D.Clean K f) (k:D.Clean K g):D.Clean K (f*g) :=
  ⟨h.based.mul k.based,(h.holds.mul k.holds).mono (by simp)⟩
lemma clean_zero:D.Clean K 0:=by simpa using clean_constant (zero_mem _)
lemma Clean.neg (h:D.Clean K f):D.Clean K (-f):=by simpa using clean_zero.sub h
def algebra (D:Disk E (World.fin e)) (K:Amb):Subring (FF E):={
  carrier:=Set.ofPred (D.Clean K)
  mul_mem':=Clean.mul
  one_mem':=show D.Clean K 1 by simpa using clean_constant (one_mem _)
  , add_mem':=fun h k=>by rw [← sub_neg_eq_add];exact Clean.sub h (Clean.neg k)
  neg_mem':=Clean.neg
  zero_mem':=clean_zero
}
def read {R:Type*} [CommRing R] [Algebra ℂ R] (hp:P∈D)
    (A:Read E P R):D.algebra K →+* R where
  toFun x:=A.get x.val
  map_mul' x y:=A.mul (Clean.reg x.property hp) (Clean.reg y.property hp)
  map_add' x y:=A.add (Clean.reg x.property hp) (Clean.reg y.property hp)
  map_zero':=A.zero
  map_one':=A.one
def residue (E:Geo) (e:ℂ ≃+* Cp p) (P:Pt):Disk E (.fin e) :=
  ⟨P,1,one_pos,by simp⟩
end Disk
structure Dial (E:Geo) (K:Amb) (e:ℂ ≃+* Cp p) where
  good:E.Good p
  center:Pt
  a:Pt
  defined:a∈Defined E K
  far:E.rho (.fin e) ((center+a)+(center+a))=1
namespace Dial
variable (L:Dial E K e)
def disk:=Disk.residue E e L.center
lemma mem:L.center∈L.disk:=L.disk.mem
lemma near (hp:P∈L.disk):E.rho (World.fin e) (P-L.center)<1:=hp
lemma sum_far (hp:P∈L.disk) (hq:Q∈L.disk) :
    E.rho (World.fin e) ((P+L.a)+(Q+L.a))=1:=by
  rw [show (P+L.a)+(Q+L.a) =
    ((L.center+L.a)+(L.center+L.a))+((P-L.center)+(Q-L.center)) by abel]
  have u:=(E.rho_add_rules (.fin e) ((L.center+L.a)+(L.center+L.a)) ((P-L.center)+(Q-L.center))).2.1
  rw [World.loss_fin,one_mul,L.far] at u
  refine le_antisymm (E.rho_le_one ..) ((le_max_iff.mp u).resolve_right ?_)
  exact ((E.rho_ultra _ _ _).trans_lt (max_lt (L.near hp) (L.near hq))).not_ge
lemma rho (hp:P∈L.disk):E.rho (World.fin e) (P+L.a)=1:=by exact le_antisymm (E.rho_le_one ..) ((L.sum_far hp hp).symm.le.trans (by simpa only [max_self] using E.rho_ultra (.fin e) (P+L.a) (P+L.a)))
lemma ne (hp:P∈L.disk):P+L.a≠0:=by exact ((E.rho_eq_one _ _).mp (L.rho hp)).1
def coord:=shift L.a (x E)
lemma eval (P):L.coord.eval P=E.T.x (P+L.a):=by simp [coord]
lemma isometry (hp:P∈L.disk) (hq:Q∈L.disk) :
    (World.fin e).v (L.coord.eval P - L.coord.eval Q)=E.rho (World.fin e) (P-Q):=by
  rw [eval,eval]
  simpa [E.delta_good e L.good,L.rho hp,L.rho hq,L.sum_far hp hq] using
    E.chordal (World.fin e) (L.ne hp) (L.ne hq)
lemma clean:L.disk.Clean K L.coord:=by
  refine ⟨(based_x K).shift L.defined, ?_, ?_⟩
  · exact fun hp=>(reg_shift ..).mpr (reg_x (L.ne hp))
  intro P hp
  rw [eval, ← eval_x]
  simpa only [L.rho hp,E.slack_good e L.good,one_pow,mul_one] using x_upper E (World.fin e) (P+L.a)
def chart (hp:P∈L.disk):Chart E P:=by
  refine ⟨L.coord - constant (L.coord.eval P), ?_⟩
  rw [eval,coord, ← FF.algebraMap_eq, ← (shift L.a).commutes, ← map_sub,jump_shift]
  exact jump_dx E (by exact ((E.rho_eq_one _ _).mp (L.sum_far hp hp)).1)
lemma reg (hp:P∈L.disk) (hq:Q∈L.disk):(L.chart hp).t.Reg Q :=
  (L.clean.reg hq).sub (reg_constant ..)
lemma dist (hp:P∈L.disk) (hq:Q∈L.disk) :
    (World.fin e).v ((L.chart hp).t.eval Q)=E.rho (.fin e) (Q-P):=by
  simp only [chart,eval_sub (L.clean.reg hq) (reg_constant ..),eval_constant]
  exact L.isometry hq hp
lemma based (hp:P∈L.disk) (hP:P∈Defined E K):(L.chart hp).Based K :=
  ⟨hP,L.clean.based.sub (based_constant (L.clean.based.eval hP))⟩
lemma tail (hp:P∈L.disk) (hf:L.disk.Holds f 1) :
    L.disk.Holds ((L.chart hp).tail f) 1:=by
  rw [Chart.tail,show (1:ℝ)=(World.fin e).loss 2*1/1 by simp]
  apply (hf.sub (Disk.holds_constant (hf.le hp))).over _ one_pos
  · intro b hb
    filter_upwards [L.disk.near,L.disk.far hb,L.disk.far (L.near hp)] with Q hq h h'
    rw [L.dist hp hq]
    change b<E.rho (.fin e) (Q-L.center) at h
    change _<E.rho (.fin e) (Q-L.center) at h'
    rw [show Q-L.center=Q-P+(P-L.center) by abel] at h h'
    have t:=E.rho_ultra (.fin e) (Q-P) (P-L.center)
    exact (h.trans_le ((le_max_iff.mp t).resolve_right h'.not_ge)).le
  · intro Q hq
    rcases eq_or_ne Q P with rfl|hne
    · exact (L.chart hp).tail_reg (hf.reg hp)
    · apply ((hf.reg hq).sub (reg_constant ..)).over
      rw [jump_zero_iff, ← (World.fin e).v.pos_iff,L.dist hp hq]
      exact E.rho_pos _ (sub_ne_zero.mpr hne)
lemma lipschitz (hp:P∈L.disk) (hq:Q∈L.disk) (hf:L.disk.Holds f 1) :
    (World.fin e).v (f.eval Q - f.eval P)≤E.rho (.fin e) (Q-P):=by
  have h:=L.tail hp hf
  rw [← eval_constant (E:=E) Q (f.eval P),
    ← eval_sub (hf.reg hq) (reg_constant ..), ← (L.chart hp).tail_eq,
    eval_mul (h.reg hq) (L.reg hp hq),map_mul,L.dist hp hq]
  exact mul_le_of_le_one_left (E.rho_nonneg ..) (h.le hq)
lemma unit {f:L.disk.algebra K} (h:(World.fin e).v (f.val.eval L.center)=1) :
    IsUnit f:=by
  have hf:L.disk.Clean K f.val:=f.property
  have he (Q) (hq:Q∈L.disk):(World.fin e).v (f.val.eval Q)=1:=by
    have u:=(L.lipschitz L.mem hq hf.holds).trans_lt (L.near hq)
    rw [← sub_add_cancel (f.val.eval Q) (f.val.eval L.center)]
    have lt:=u.trans_eq h.symm
    rw [Mist.Ultra.na.add_eq_max_of_ne (World.fin e).v.map_neg lt.ne,max_eq_right lt.le,h]
  have hj (Q) (hq:Q∈L.disk):f.val.Jump Q 0 :=
    jump_zero_iff.mpr ((World.fin e).v.pos_iff.mp (by rw [he Q hq];exact one_pos))
  have hg:L.disk.Clean K f.val⁻¹ :=
    ⟨hf.based.inv,fun hq=>(hj _ hq).inv.reg,fun hq=>by simp [he _ hq]⟩
  exact IsUnit.of_mul_eq_one ⟨_,hg⟩ (Subtype.ext (mul_inv_cancel₀ (hj _ L.mem).ne))
lemma clean_tail (hp:P∈L.disk) (hP:P∈Defined E K) (hf:L.disk.Clean K f) :
    L.disk.Clean K ((L.chart hp).tail f) :=
  ⟨(hf.based.sub (based_constant (hf.based.eval hP))).div (L.based hp hP).t,L.tail hp hf.holds⟩
lemma newton (s:Multiset Pt)
    (hs:∀ P∈s,P∈L.disk∧P∈Defined E K)
    (hf:L.disk.Clean K f) :
    ∃ g∈polys (slice K e), ∀ Q∈L.disk,(f - aeval L.coord g).Van Q (s.count Q):=by
  induction s using Multiset.induction generalizing f with
  | empty =>
    exact ⟨0,zero_mem _,fun Q hq=>by simpa using hf.reg hq⟩
  | cons P s ih =>
    simp only [Multiset.mem_cons,forall_eq_or_imp] at hs
    obtain ⟨⟨hp,hP⟩,hs⟩:=hs
    obtain ⟨g,hg,h⟩:=ih hs (L.clean_tail hp hP hf)
    refine ⟨C (f.eval P)+g*(X-C (L.coord.eval P)),add_mem (polys.c (hf.eval hp hP)) (mul_mem hg (sub_mem polys.x
        (polys.c (L.clean.eval hp hP)))), ?_⟩
    intro Q hq
    rw [map_add,map_mul,map_sub,aeval_X,aeval_C,aeval_C, ← sub_sub,
      FF.algebraMap_eq, ← (L.chart hp).tail_eq]
    change (_ - _*(L.chart hp).t).Van _ _
    rw [← sub_mul,Multiset.count_cons]
    split
    · subst Q
      simpa using (h P hp).mul (L.chart hp).van
    · simpa using (h Q hq).mul_left (L.reg hp hq)
variable {I:Type*} [Finite I] {z:I→Pt}
lemma through (hz:∀ i,z i∈L.disk) (hd:∀ i,z i∈Defined E K)
    (hf:L.disk.Clean K f) (k:ℕ) :
    ∃ g∈polys (slice K e), ∀ i,(f - aeval L.coord g).Van (z i) k:=by
  let s:=(Set.finite_range z).toFinset
  have mem (P):P∈s.val↔P∈Set.range z:=by simp [s]
  obtain ⟨g,hg,h⟩:=L.newton (k•s.val) (by
    intro P hp
    obtain ⟨i,rfl⟩:=(mem P).mp (Multiset.mem_nsmul.mp hp).2
    exact ⟨hz i,hd i⟩) hf
  refine ⟨g,hg,fun i=>(h _ (hz i)).mono ?_⟩
  rw [Multiset.count_nsmul,Int.ofNat_le]
  exact Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr ((mem _).mpr ⟨i,rfl⟩))
lemma through_eval (hz:∀ i,z i∈L.disk) (hd:∀ i,z i∈Defined E K)
    (hf:L.disk.Clean K f) :
    ∃ g∈polys (slice K e), ∀ i,f.eval (z i)=g.eval (L.coord.eval (z i)):=by
  obtain ⟨g,hg,h⟩:=L.through hz hd hf 1
  refine ⟨g,hg,fun i => ?_⟩
  have hc:=L.clean.reg (hz i)
  simpa only [eval_poly hc] using (eval_eq_iff (hf.reg (hz i)) (hc.poly g)).mpr (h i)
lemma through_read (hz:∀ i,z i∈L.disk) (hd:∀ i,z i∈Defined E K)
    (hf:L.disk.Clean K f) (k:ℕ) :
    ∃ g∈polys (slice K e), ∀ i (A:Read E (z i) (Jet k ℂ)),
      A.get f=aeval (A.get L.coord) g:=by
  obtain ⟨g,hg,h⟩:=L.through hz hd hf k
  refine ⟨g,hg,fun i A => ?_⟩
  have hc:=L.clean.reg (hz i)
  rw [← A.poly hc, ← sub_eq_zero, ← A.sub (hf.reg (hz i)) (hc.poly _)]
  exact A.vanish (h i)
end Dial
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial
variable {K:Amb} {E:Geo} {p:Nat.Primes} {e:ℂ ≃+* Cp p}
    {P:Pt} {I:Type*} {z:I→Pt} {Y:I→ℂ[X]}
    {a:I→Option (Arc E K)} {k:ℕ}
def Record (K:Amb) (e:ℂ ≃+* Cp p) (Y:I→ℂ[X]) (x:I→Jet k ℂ):Prop :=
  ∃ g∈polys (slice K e), ∀ i,x i=Jet.trunc k (g.comp (Y i))
lemma Record.eval {x:I→Jet k ℂ} (h:Record K e Y x)
    {i:I} (hy:Y i∈polys (slice K e)):(x i).Based (slice K e):=by
  obtain ⟨g,hg,h⟩:=h
  intro n;rw [h,Jet.cf_trunc]
  exact polys.cf (polys.comp hg hy) _
namespace Dial
variable (L:Dial E K e)
structure Track (z:I→Pt) (Y:I→ℂ[X]) (a:I→Option (Arc E K)):Prop where
  mem (i):z i∈L.disk
  defined (i):z i∈Defined E K
  node (i):Y i∈polys (slice K e)
  run (k:ℕ):Record K e Y (fun i=>(along (z i) (a i) k).get L.coord)
lemma Track.record [Finite I] {L:Dial E K e} (t:L.Track z Y a)
    {f} (hf:L.disk.Clean K f) (k:ℕ) :
    Record K e Y (fun i=>(along (z i) (a i) k).get f):=by
  obtain ⟨g,hg,h⟩:=t.run k
  obtain ⟨r,hr,he⟩:=L.through_read t.mem t.defined hf k
  refine ⟨r.comp g,polys.comp hr hg,fun i => ?_⟩
  dsimp only at h ⊢
  rw [he i,h,comp_assoc]
  exact (aeval_comp ..).symm
lemma still (he:∀ i,z i=P) (hp:P∈L.disk) (hP:P∈Defined E K)
    (hy:∀ i,Y i∈polys (slice K e)) :
    L.Track z Y (fun _=>none) where
  mem i:=he i ▸ hp
  defined i:=he i ▸ hP
  node:=hy
  run k:=⟨_,polys.c (L.clean.eval hp hP),fun i=>by simp [along,he,Jet.algebraMap_eq]⟩
lemma prescribe (hp:P∈L.disk) (hP:P∈Defined E K)
    {g:ℂ[X]} (hg:g∈polys (slice K e))
    (h0:g.eval 0=L.coord.eval P)
    (h1:(derivative g).eval 0≠0) :
    ∃ a:Option (Arc E K), ∀ k,(along P a k).get L.coord=Jet.trunc k g:=by
  have hr:=sub_mem hg (polys.c (L.clean.eval hp hP))
  obtain ⟨a,h⟩:=exists_along (L.chart hp) (L.based hp hP) _
    (by simp [coeff_zero_eq_eval_zero,h0])
    (by simpa [← coeff_zero_eq_eval_zero,coeff_derivative] using h1)
    (fun i=>(polys.cf hr i).1)
  refine ⟨some a,fun k => ?_⟩
  simpa [chart,Read.sub _ (L.clean.reg hp) (FF.reg_constant ..),
    Read.const,Jet.algebraMap_eq] using h k
lemma track [Finite I] (hz:∀ i,z i∈L.disk) (hd:∀ i,z i∈Defined E K)
    (hy:∀ i,Y i∈polys (slice K e))
    (h1:∀ i,(derivative (Y i)).eval 0≠0)
    {f} (hf:f∈polys (ball e))
    (he:∀ i,f.eval ((Y i).eval 0)=L.coord.eval (z i)) :
    ∃ a,L.Track z Y a:=by
  let s:=(Set.finite_range fun i=>(Y i).eval 0).toFinset
  have hs:∀ x∈s,x∈slice K e:=by
    simpa only [s,Set.Finite.mem_toFinset,Set.forall_mem_range] using
      fun i=>polys.eval (hy i) (zero_mem _)
  have mem (i):(Y i).eval 0∈s:=by unfold s;rw [Set.Finite.mem_toFinset];exact ⟨i,rfl⟩
  obtain ⟨r,hr,hr'⟩:=interpolate hs hf (by
    simp only [s,Set.Finite.mem_toFinset,Set.forall_mem_range,he]
    exact fun i=>L.clean.based.eval (hd i))
  obtain ⟨g,hg,h⟩:=perturb_derivative hs hr
  choose a ha using fun i=>L.prescribe (hz i) (hd i) (polys.comp hg (hy i))
    (by rw [eval_comp,(h _ (mem i)).1,hr' _ (mem i),he])
    (by rw [derivative_comp,eval_mul,eval_comp]
        exact mul_ne_zero (h1 i) (h _ (mem i)).2)
  exact ⟨a,hz,hd,hy,fun k=>⟨g,hg,fun i=>ha i k⟩⟩
end Dial
def dial {u:Param} [NumberField K] [IsGalois ℚ K] (A:Arena E u K)
    (e:ℂ ≃+* Cp p) (need:A.Need p) (hP:P∈Defined E K):Dial E K e :=
  ⟨need.good,P,A.b15-P,sub_mem A.b15_mem hP,by
    rw [add_sub_cancel, ← two_smul ℕ]
    exact (A.avoid_fifteen.dyad (Dyad.two 1)).rho need e⟩
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial
def pair {B:Type*} (a b:B):Bool→B
  | false=>a
  | true=>b
def pairNode (p:Nat.Primes):Bool→ℂ[X] :=
  pair X (X+C (p.val:ℂ))
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
lemma pair_track (A:Arena E u K) {e:ℂ ≃+* Cp A.p}
    {P Q} (hp:P∈Defined E K) (hq:Q∈Defined E K)
    (h:E.delta (.fin e) (P-Q)<1) :
    ∃ a,(dial A e A.need hp).Track (pair P Q) (pairNode A.p) a:=by
  let D:=dial A e A.need hp
  have hm:Q∈D.disk:=by
    rw [E.delta_good e A.p_good,E.rho_sub_swap] at h;exact h
  let r:=D.coord.eval Q - D.coord.eval P
  have hr:(World.fin e).v r<1:=(D.isometry hm D.mem).trans_lt hm
  have rk:r∈K :=
    sub_mem (D.clean.based.eval hq) (D.clean.based.eval hp)
  have hn:(A.p.val:ℂ)≠0:=by exact_mod_cast A.p.prop.ne_zero
  have hb:(World.fin e).v (r/A.p.val)≤1:=by
    rw [map_div₀,div_le_one ((World.fin e).v.pos hn)]
    change ‖e _‖ ≤ ‖e _‖
    rw [map_natCast,cp_norm_p]
    exact A.unram.le_inv_p (e.toRingHom.comp K.val.toRingHom) (x:=⟨_,rk⟩) hr
  have hf:C (D.coord.eval P)+X*C (r/A.p.val)∈polys (ball e):=add_mem (polys.c (D.clean.le D.mem)) (mul_mem polys.x (polys.c hb))
  refine D.track (by rintro (_|_);exact D.mem;exact hm)
    (by rintro (_|_);exact hp;exact hq) ?_ ?_ hf ?_
  · rintro (_|_);exact polys.x;exact add_mem polys.x (polys.c (natCast_mem ..))
  · rintro (_|_) <;> simp [pairNode,pair]
  · rintro (_|_) <;> simp [pairNode,pair,r]
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial
variable {E:Geo} {u:Param} {K L:Amb} {p:Nat.Primes} {e:ℂ ≃+* Cp p}
lemma close_integral (good:E.Good p) {g:AutC} {P}
    (hg:∀ x∈L,(World.fin e).v x≤1→(World.fin e).v (g x-x)<1)
    (hd:P∈Defined E L) (hp:E.rho (.fin e) P=1) :
    E.rho (.fin e) (E.auto g P - P)<1:=by
  obtain ⟨x,y⟩:=mem_defined.mp hd
  obtain ⟨ix,iy⟩:=E.xy_int _ hp
  have hx:=hg _ x ix
  have h:E.rho (.fin e) (E.auto g P)=1:=by
    rw [Model.rho_eq_one,E.auto_x]
    exact ⟨(map_ne_zero_iff _ (E.auto g).injective).mpr (by exact ((E.rho_eq_one _ _).mp hp).1),by have h:=(World.fin e).v_add (g (E.T.x P)-E.T.x P) (E.T.x P);rw [sub_add_cancel,World.loss_fin,one_mul] at h;exact h.trans (max_le hx.le ix)⟩
  have b:=E.xy_lower _ h hp
  rw [good.unit,Real.sqrt_one,one_mul,E.auto_x,E.auto_y] at b
  exact b.trans_lt (max_lt hx (hg _ y iy))
lemma inertia_eval {K':Type*} [Field K'] [NumberField K']
    {σ τ:Gal(K'/ℚ)} {v:FinEmb K' p}
    (h:IsInertia v (σ*τ⁻¹)) (x:K') (hx : ‖v (τ x)‖ ≤ 1) :
    ‖v (σ x) - v (τ x)‖ < 1 ∧ ‖v (σ x)‖ ≤ 1:=by
  have he : ‖v (σ x) - v (τ x)‖ < 1:=by simpa using h (τ x) hx
  exact ⟨he,by simpa using
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le he.le hx)⟩
variable [NumberField K] [IsGalois ℚ K]
    {v:FinEmb K p} {τ:Gal(K/ℚ)} (A:Arena E u K)
abbrev Circle (v:FinEmb K p) (τ:Gal(K/ℚ)) :=
  {σ:Gal(K/ℚ) // IsInertia v (σ*τ⁻¹)}
def Circle.base (v:FinEmb K p) (τ:Gal(K/ℚ)):Circle v τ :=
  ⟨τ,by simp [IsInertia]⟩
def rowVar (x:ℂ):ℂ[X]:=C x*(1+X)
def Circle.node (σ:Circle v τ):=rowVar (A.h σ.val:ℂ)
lemma h_norm (e:ℂ ≃+* Cp p) (σ:Gal(K/ℚ)) :
    (World.fin e).v (A.h σ:ℂ)=1 :=
  A.theta_unit _ ((e.toRingHom.comp K.val.toRingHom).comp (σ⁻¹:Gal(K/ℚ)))
lemma node_poly (e:ℂ ≃+* Cp p) (σ:Circle v τ) :
    Circle.node A σ∈polys (slice K e) :=
  mul_mem (polys.c ⟨Subtype.property _,(h_norm A e _).le⟩) (add_mem (one_mem _) polys.x)
lemma h_close (he:∀ x:K,e x=v (τ x)) (σ:Circle v τ) :
    (World.fin e).v ((A.h σ.val:ℂ) - A.h τ)<1:=by
  change ‖e _‖ < 1
  have hn:=inertia_eval σ.property (A.h σ.val)
    (by rw [← he];exact (h_norm A e _).le)
  rw [map_sub,he,he,norm_sub_rev]
  simpa [Arena.h] using hn.1
include A in
private lemma shift_three (good:E.Good p) (e:ℂ ≃+* Cp p) (P:Pt) :
    ∃ U∈Defined E K,E.rho (.fin e) ((P+U)+(P+U))=1 ∧
      ∀ g:AutC,(∀ x∈K,(World.fin e).v x≤1→(World.fin e).v (g x-x)<1) →
        E.auto g U=U:=by
  by_cases h:E.rho (.fin e) (P+P)=1
  · exact ⟨0,zero_mem _,by simpa,by simp⟩
  let U:=(5:ℕ)•A.b15
  have hu:U∈Defined E K:=nsmul_mem A.b15_mem _
  have hv:U∈grid 3:=by
    rw [mem_grid]
    unfold U
    rw [← mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero,A.b15_order];decide
  have h3:=(World.v_nat_unit e 3).mpr (Nat.not_dvd_of_pos_of_lt (by decide)
    (lt_of_lt_of_le (by decide) good.1))
  have h2:=E.rho_grid_unit _ h3 (add_mem hv hv) (by
    rw [← two_smul ℕ]
    unfold U
    rw [← mul_smul,Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero,A.b15_order];decide)
  refine ⟨U,hu,?_,?_⟩
  · rw [show (P+U)+(P+U)=(P+P)+(U+U) by abel]
    have k:=(E.rho_add_rules (.fin e) (P+P) (U+U)).2.2
    rw [World.loss_fin,one_mul,h2] at k
    exact le_antisymm (E.rho_le_one ..) ((le_max_iff.mp k).resolve_left (fun v=>h (le_antisymm (E.rho_le_one ..) v)))
  intro g hg
  rw [← sub_eq_zero]
  by_contra hn
  have h':E.auto g U∈grid 3:=by rw [mem_grid, ← map_nsmul,mem_grid.mp hv,map_zero]
  exact (close_integral good hg hu (by exact le_antisymm (E.rho_le_one ..) (h2.symm.le.trans (by simpa only [max_self] using E.rho_ultra (.fin e) U U)))).ne
    (E.rho_grid_unit _ h3 (sub_mem h' hv) hn)
variable {A} {z:Gal(K/ℚ)→Pt}
def Still (v:FinEmb K p) (τ:Gal(K/ℚ)) (z:Gal(K/ℚ)→Pt):Prop :=
  ∀ σ,IsInertia v (σ*τ⁻¹)→z σ=z τ
lemma ram_track (need:A.Need p) (hd:∀ σ,z σ∈Defined E K)
    (hf:Still v τ z∨A.Follows v τ z) :
    ∃ e:ℂ ≃+* Cp p,(∀ x:K,e x=v (τ x)) ∧
      ∃ a:Circle v τ→Option (Arc E K),
        (Still v τ z → ∀ σ,a σ=none) ∧
        (dial A e need (hd τ)).Track (fun σ=>z σ.val) (Circle.node A) a:=by
  by_cases hs:Still v τ z
  · obtain ⟨e,he⟩:=extendFinite (K:=K) (v.comp τ)
    exact ⟨e,he,_,fun _ _=>rfl,Dial.still _ (fun σ=>hs _ σ.property)
      (dial A e need (hd τ)).mem (hd τ) (node_poly A e)⟩
  obtain ⟨e,he,L,hL,P,hP,g,hg,hz,gen⟩:=hf.resolve_left hs
  have gen' (x) (hx:x∈L) (h:(World.fin e).v x≤1) :
      ∃ f∈polys (ball e), ∀ σ:Circle v τ,Polynomial.eval (A.h σ.val:ℂ) f=g σ.val x:=by
    obtain ⟨f,hf,he⟩:=gen x hx h
    exact ⟨f,polys.mem.mpr hf,fun σ=>he _ σ.property⟩
  have inertia (σ:Circle v τ) (x) (hx:x∈L) (h:(World.fin e).v x≤1) :
      (World.fin e).v (g σ.val x-x)<1:=by
    obtain ⟨f,hf,h⟩:=gen' x hx h
    have eq:f.eval (A.h τ:ℂ)=x:=(h (Circle.base v τ)).trans (hg x hx)
    rw [← h, ← eq]
    exact (eval_close hf (h_norm A e _).le (h_norm A e _).le).trans_lt (h_close A he σ)
  obtain ⟨U,hu,hfar,hfix⟩:=shift_three A need.good e P
  have hW:=add_mem hP (Defined.mono hL hu)
  have diff (σ:Circle v τ) :
      z σ.val - z τ=E.auto (g σ.val) (P+U) - (P+U):=by
    rw [map_add,hfix _ (fun x hx=>inertia σ x (hL hx)),add_sub_add_right_eq_sub]
    exact hz _ σ.property
  let D:=dial A e need (hd τ)
  have hr:E.rho (.fin e) (P+U)=1:=by exact le_antisymm (E.rho_le_one ..) (hfar.symm.le.trans (by simpa only [max_self] using E.rho_ultra (.fin e) (P+U) (P+U)))
  have hm (σ:Circle v τ):z σ.val∈D.disk:=by
    change E.rho (.fin e) (z σ.val - z τ)<1
    rw [diff]
    exact close_integral need.good (inertia σ) hW hr
  let B:Dial E L e :=
    ⟨need.good,z τ,P+U-z τ,sub_mem hW (Defined.mono hL (hd τ)),by simpa⟩
  obtain ⟨f,hf,h⟩:=gen' _ (mem_defined.mp hW).1 (E.xy_int _ hr).1
  have val (σ:Circle v τ):B.coord.eval (z σ.val)=f.eval (A.h σ.val:ℂ):=by
    rw [h, ← E.auto_x,B.eval]
    rw [show z σ.val+B.a=(z σ.val-z τ)+(P+U) by dsimp [B];abel,
      diff,sub_add_cancel]
  have clean:B.disk.Clean L D.coord :=
    ⟨(FF.based_x L).shift (Defined.mono hL D.defined),D.clean.holds⟩
  obtain ⟨r,hR,h⟩:=B.through_eval (z:=fun σ:Circle v τ=>z σ.val)
    hm (fun σ=>Defined.mono hL (hd _)) clean
  have hR':r∈polys (ball e):=polys.mem.mpr fun i=>(polys.cf hR i).2
  have eq (σ:Circle v τ):(r.comp f).eval ((Circle.node A σ).eval 0) =
      D.coord.eval (z σ.val):=by simp [Circle.node,rowVar,h,val]
  have h1 (σ:Circle v τ):(derivative (Circle.node A σ)).eval 0≠0:=by
    have hn:(A.h σ.val:ℂ)≠0:=(World.fin e).v.pos_iff.mp (by rw [h_norm];exact one_pos)
    simpa [Circle.node,rowVar] using hn
  obtain ⟨a,ha⟩:=D.track (z:=fun σ:Circle v τ=>z σ.val) hm (fun σ=>hd _)
    (node_poly A e) h1 (polys.comp hR' hf) eq
  exact ⟨e,he,a,fun h=>(hs h).elim,ha⟩
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open MeasureTheory Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
set_option maxRecDepth 16384 in
structure Track (L:Type*) [Lattice L] [BoundedOrder L] where
  atZ:ℝ→L
  anti:Antitone atZ
  finite:(Set.range atZ).Finite
  low:∀ᶠ z in atBot,atZ z = ⊤
  high:∀ᶠ z in atTop,atZ z = ⊥
namespace Track
variable {L:Type*} [Lattice L] [BoundedOrder L]
set_option maxRecDepth 16384 in
instance:CoeFun (Track L) (fun _=>ℝ→L):=⟨atZ⟩
variable (X:Track L)
set_option maxRecDepth 16384 in
def pair (Y:Track L):Track (L×L) where
  atZ z:=(X z,Y z)
  anti _ _ h:=⟨X.anti h,Y.anti h⟩
  finite:=(X.finite.prod Y.finite).subset (by rintro _ ⟨z,rfl⟩;exact ⟨⟨z,rfl⟩,⟨z,rfl⟩⟩)
  low:=X.low.mp <| Y.low.mono <| fun _ h₂ h₁=>Prod.ext h₁ h₂
  high:=X.high.mp <| Y.high.mono <| fun _ h₂ h₁=>Prod.ext h₁ h₂
set_option maxRecDepth 16384 in
lemma fiber (x):MeasurableSet {z | X z=x}:=by
  apply Set.OrdConnected.measurableSet
  exact ⟨fun _ h₁ _ h₂ _ hz=>((X.anti hz.1).trans_eq h₁).antisymm ((X.anti hz.2).trans' (ge_of_eq h₂))⟩
set_option maxRecDepth 16384 in
lemma locally {F:ℝ→L→ℝ} (cont:∀ x,Continuous (fun z=>F z x)) :
    LocallyIntegrable (fun z=>F z (X z)):=by
  classical
  have eq:(fun z=>F z (X z)) =
      (fun z => ∑ x∈X.finite.toFinset, {w | X w=x}.indicator (fun w=>F w x) z):=by
    ext z;simp [Set.indicator]
  rw [eq]
  exact locallyIntegrable_finsetSum _ fun x _ =>
    (cont x).locallyIntegrable.indicator (X.fiber x)
set_option maxRecDepth 16384 in
lemma integrable {F:ℝ→L→ℝ} (cont:∀ x,Continuous (fun z=>F z x))
    (low:∀ᶠ z in atBot,F z ⊤ = 0) (high:∀ᶠ z in atTop,F z ⊥ = 0) :
    Integrable (fun z=>F z (X z)):=by
  obtain ⟨a,ha⟩:=eventually_atBot.mp (X.low.and low)
  obtain ⟨b,hb⟩:=eventually_atTop.mp (X.high.and high)
  refine ((X.locally cont).integrableOn_isCompact (isCompact_Icc (a:=a) (b:=b)))
    |>.integrable_of_forall_notMem_eq_zero ?_
  intro z hz
  cases not_and_or.mp hz with
  | inl h =>
    obtain ⟨e,v⟩:=ha z (le_of_not_ge h)
    rw [e,v]
  | inr h =>
    obtain ⟨e,v⟩:=hb z (le_of_not_ge h)
    rw [e,v]
set_option maxRecDepth 16384 in
lemma cross (Y:Track L) (f:L→L→ℝ) (low:f ⊤ ⊤ = 0) (high:f ⊥ ⊥ = 0) :
    Integrable (fun z=>f (X z) (Y z)) :=
  (X.pair Y).integrable (F:=fun _ xy=>f xy.1 xy.2) (fun _=>continuous_const)
    (Eventually.of_forall fun _=>low) (Eventually.of_forall fun _=>high)
set_option maxRecDepth 16384 in
def later (t:ℝ):Track L where
  atZ z:=X (z+t)
  anti _ _ h:=X.anti (add_le_add_left h t)
  finite:=X.finite.subset (by rintro _ ⟨z,rfl⟩;exact ⟨z+t,rfl⟩)
  low:=(tendsto_atBot_add_const_right _ _ tendsto_id).eventually X.low
  high:=(tendsto_atTop_add_const_right _ _ tendsto_id).eventually X.high
set_option maxRecDepth 16384 in
private def origin (L:Type*) [Lattice L] [BoundedOrder L]:Track L where
  atZ z:=if z≤0 then ⊤ else ⊥
  anti _ _ h:=by dsimp;split_ifs <;> simp_all;order
  finite:=(Set.toFinite {⊥,⊤}).subset (by rintro _ ⟨z,rfl⟩;dsimp;split <;> simp)
  low:=(eventually_le_atBot 0).mono fun _ h=>ite_eq_left h
  high:=(eventually_gt_atTop 0).mono fun _ h=>ite_eq_right (not_le.mpr h)
set_option maxRecDepth 16384 in
private lemma origin_atZ (L:Type*) [Lattice L] [BoundedOrder L] (z:ℝ) :
    (origin L).atZ z=if z≤0 then ⊤ else ⊥ := rfl
set_option maxRecDepth 16384 in
lemma later_atZ (t z:ℝ):(X.later t).atZ z=X (z+t):=rfl
set_option maxRecDepth 16384 in
private lemma origin_shift (v:Val L) {t:ℝ} (t0:0≤t) :
    (∫ z,v (origin L z) - v (origin L (z+t)))=t*(v ⊤ - v ⊥):=by
  have eq:(fun z=>v (origin L z) - v (origin L (z+t))) =
      (Set.Ioc (-t) 0).indicator fun _=>v ⊤ - v ⊥ := by
    ext z
    simp only [origin_atZ,Set.indicator,Set.mem_Ioc]
    split_ifs <;> grind
  rw [eq,integral_indicator measurableSet_Ioc,setIntegral_const]
  simp [Real.volume_real_Ioc_of_le (neg_nonpos.mpr t0)]
set_option maxRecDepth 16384 in
lemma shift (v:Val L) {t:ℝ} (t0:0≤t) :
    (∫ z,v.gap (X z) (X.later t z))=t*(v ⊤ - v ⊥):=by
  let f:=fun z=>v (X z) - v (origin L z)
  have hi:Integrable f:=X.cross _ (fun x y=>v x - v y) (sub_self _) (sub_self _)
  have ho:Integrable fun z=>v (origin L z) - v (origin L (z+t)) :=
    (origin L).cross ((origin L).later t) (fun x y=>v x - v y) (sub_self _) (sub_self _)
  have eq:(fun z=>v.gap (X z) (X.later t z)) =
      (fun z=>(v (origin L z) - v (origin L (z+t)))+(f z - f (z+t))):=by
    ext z
    rw [later_atZ,v.gap_of_ge (X.anti (le_add_of_nonneg_right t0))]
    unfold f;ring
  rw [eq,integral_add ho (hi.sub' (hi.comp_add_right _)),origin_shift v t0,
    integral_sub hi (hi.comp_add_right _),integral_add_right_eq_self,sub_self,add_zero]
end Track
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open MeasureTheory Filter
set_option maxRecDepth 16384 in
abbrev strip (p:Param):=Set.Icc (-(2*M p)) (2*M p)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
lemma outside {p:Param} {z} (h:z∉strip p) :
    z < -(2*M p)∨2*M p<z:=by
  simpa only [strip,Set.mem_Icc,not_and_or,not_le] using h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
lemma strip_const (p:Param) (c:ℝ) :
    (∫ _ in strip p,c)=4*M p*c:=by
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith [M_pos p]),smul_eq_mul]
  ring
variable {L:Type*} [Lattice L] [BoundedOrder L]
set_option maxRecDepth 16384 in
structure Boxed (p:Param) (X:Track L):Prop where
  lo {z}:z < -(2*M p)→X z = ⊤
  hi {z}:2*M p<z→X z = ⊥
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
lemma Boxed.agree {p:Param} {X Y:Track L} (x:Boxed p X) (y:Boxed p Y)
    {z} (h:z∉strip p):X z=Y z:=by
  rcases outside h with l|u
  · rw [x.lo l,y.lo l]
  · rw [x.hi u,y.hi u]
variable (p:Param)
set_option maxRecDepth 16384 in
def snap (z:ℝ) := ⌊z/δ p⌋
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
lemma snap_mono:Monotone (snap p) :=
  fun _ _ h=>Int.floor_mono (div_le_div_of_nonneg_right h (δ_pos p).le)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
lemma snap_err (z) : |z - snap p z*δ p| ≤ δ p:=by
  unfold snap
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ (δ_pos p)).mp (Int.floor_le _)))]
  linear_combination ((div_lt_iff₀ (δ_pos p)).mp (Int.lt_floor_add_one (z/δ p))).le
variable {f:ℝ→L}
set_option maxRecDepth 16384 in
def train (hf:Antitone f):Track L where
  atZ z:=if z < -(2*M p) then ⊤ else if 2*M p<z then ⊥ else f (snap p z*δ p)
  anti _ _ h:=by
    dsimp
    split_ifs <;> try order
    exact hf (mul_le_mul_of_nonneg_right (Int.cast_le.mpr (snap_mono p h)) (δ_pos p).le)
  finite:=by
    let g:=fun i:ℤ=>f (i*δ p)
    let s:=Set.finite_Icc (snap p (-(2*M p))) (snap p (2*M p))
    apply (((s.image g).insert ⊥).insert ⊤).subset
    rintro _ ⟨z,rfl⟩
    dsimp
    split_ifs with lo hi
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_,⟨snap_mono p (not_lt.mp lo),snap_mono p (not_lt.mp hi)⟩,rfl⟩)
  low:=(eventually_lt_atBot _).mono fun _ h=>ite_eq_left h
  high:=by
    filter_upwards [eventually_gt_atTop (2*M p)] with z hz
    rw [ite_eq_right (by linarith [M_pos p]),ite_eq_left hz]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
lemma train_box (hf:Antitone f):Boxed p (train p hf) where
  lo h:=ite_eq_left h
  hi h:=(ite_eq_right (by linarith [M_pos p])).trans (ite_eq_left h)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
lemma train_in (hf:Antitone f) {z} (hz:z∈strip p) :
    train p hf z=f (snap p z*δ p) :=
  (ite_eq_right (not_lt.mpr hz.1)).trans (ite_eq_right (not_lt.mpr hz.2))
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open MeasureTheory Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L:Type*} [Lattice L] [BoundedOrder L]
  (v:Val L) (X Y:Track L)
def error := ∫ z,v.d1 (X z) (Y z)
private def slip := ∫ z,v.gap (X z) (Y z)
lemma int_error:Integrable (fun z=>v.d1 (X z) (Y z)):=X.cross Y _ (by simp) (by simp)
private lemma int_slip:Integrable (fun z=>v.gap (X z) (Y z)) :=
  X.cross Y _ (by simp) (by simp)
lemma error_symm:error v X Y=error v Y X :=
  integral_congr_ae (Eventually.of_forall fun _=>v.d1_comm ..)
@[simp] lemma error_self:error v X X=0:=by simp [error]
lemma error_triangle (Z):error v X Z≤error v X Y+error v Y Z:=by
  unfold error
  rw [← integral_add (int_error ..) (int_error ..)]
  exact integral_mono (int_error ..) ((int_error ..).add (int_error ..))
    (fun _=>v.d1_triangle ..)
private lemma error_eq:error v X Y=slip v X Y+slip v Y X :=
  integral_add (int_slip ..) (int_slip ..)
private lemma slip_later {t:ℝ} (t0:0≤t) :
    slip v X Y≤t*(v ⊤ - v ⊥)+slip v (X.later t) Y:=by
  rw [← X.shift v t0,slip,slip, ← integral_add (int_slip ..) (int_slip ..)]
  exact integral_mono (int_slip ..) ((int_slip ..).add (int_slip ..))
    (fun _=>v.gap_triangle ..)
private lemma slip_le {t:ℝ} (t0:0≤t) (h:∀ z,X (z+t)≤Y z) :
    slip v X Y≤t*(v ⊤ - v ⊥):=by
  refine (slip_later v X Y t0).trans (add_le_of_nonpos_right ?_)
  exact integral_nonpos fun z=>(v.gap_of_le (h z)).le
lemma error_interleave {t:ℝ} (t0:0≤t)
    (h:∀ z,X (z+t)≤Y z) (g:∀ z,Y (z+t)≤X z) :
    error v X Y≤2*t*(v ⊤ - v ⊥):=by
  rw [error_eq]
  linear_combination slip_le v X Y t0 h+slip_le v Y X t0 g
structure Sorts (F:ℝ→L→ℝ):Prop where
  nn z x:0≤F z x
  cont x:Continuous (fun z=>F z x)
  sub z:Submod (F z)
  slope z t x y:F (z+t) x - F (z+t) y=(F z x - F z y)+t*(v x - v y)
  low:∀ᶠ z in atBot,F z ⊤ = 0
  high:∀ᶠ z in atTop,F z ⊥ = 0
namespace Sorts
variable {v} {F:ℝ→L→ℝ}
lemma integrable (s:Sorts v F):Integrable (fun z=>F z (X z)) :=
  X.integrable s.cont s.low s.high
lemma sort (s:Sorts v F) (z t x y) :
    t*v.gap x y≤F (z+t) x+F z y:=by
  rw [v.gap_eq]
  linear_combination s.sub z x y - s.slope z t x (x⊓y) +
    s.nn (z+t) (x⊓y)+s.nn z (x⊔y)
private lemma part (s:Sorts v F) {t} (ht:0<t) :
    slip v X Y≤t*(v ⊤ - v ⊥)+((∫ z,F z (X z))+(∫ z,F z (Y z)))/t:=by
  refine (slip_later v X Y ht.le).trans (add_le_add_right ((le_div_iff₀' ht).mpr ?_) _)
  rw [slip, ← integral_const_mul, ← integral_add_right_eq_self (fun z=>F z (X z)) t,
    ← integral_add ((s.integrable X).comp_add_right _) (s.integrable Y)]
  exact integral_mono ((int_slip ..).const_mul _)
    (((s.integrable X).comp_add_right _).add (s.integrable Y)) (fun _=>s.sort ..)
lemma bound (s:Sorts v F) {t} (ht:0<t) :
    error v X Y≤2*t*(v ⊤ - v ⊥) +
      (2/t)*((∫ z,F z (X z))+(∫ z,F z (Y z))):=by
  rw [error_eq]
  linear_combination s.part X Y ht+s.part Y X ht
end Sorts
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Filter
namespace Seg
variable {L:Type*} [Lattice L] (I:Seg L) {x:L}
set_option maxRecDepth 16384 in
lemma left_res [IsModularLattice L] (h:x∈I) (a) :
    (I.left h).res a=I.res a⊓x:=by
  rw [res,res,sup_inf_assoc_of_le _ h.1,inf_assoc,inf_eq_right.mpr h.2]
  rfl
set_option maxRecDepth 16384 in
lemma right_res (h:x∈I) (a):(I.right h).res a=I.res a⊔x:=by
  rw [res,res,sup_comm _ x, ← sup_assoc,sup_eq_left.mpr h.1]
  rfl
end Seg
variable {L:Type*} [Lattice L] [BoundedOrder L]
  (v:Val L) (X Y:Track L) (I:Seg L)
set_option maxRecDepth 16384 in
def localErr := ∫ z,v.d1 (I.res (X z)) (I.res (Y z))
set_option maxRecDepth 16384 in
lemma int_localErr:Integrable fun z=>v.d1 (I.res (X z)) (I.res (Y z)) :=
  X.cross Y (fun x y=>v.d1 (I.res x) (I.res y)) (by simp) (by simp)
set_option maxRecDepth 16384 in
lemma localErr_nn:0≤localErr v X Y I:=integral_nonneg fun _=>v.d1_nonneg ..
set_option maxRecDepth 16384 in
@[simp] lemma localErr_top:localErr v X Y ⊤ = error v X Y:=by
  simp [localErr,error,Seg.res,Seg.top_fst,Seg.top_snd]
set_option maxRecDepth 16384 in
lemma localErr_comm:localErr v X Y I=localErr v Y X I :=
  integral_congr_ae (Eventually.of_forall fun _=>v.d1_comm ..)
set_option maxRecDepth 16384 in
lemma localErr_triangle (Z) :
    localErr v X Z I≤localErr v X Y I+localErr v Y Z I:=by
  unfold localErr
  rw [← integral_add (int_localErr ..) (int_localErr ..)]
  exact integral_mono (int_localErr ..) ((int_localErr ..).add (int_localErr ..))
    fun _=>v.d1_triangle ..
set_option maxRecDepth 16384 in
lemma localErr_budget [IsModularLattice L]:Budget (localErr v X Y) where
  nn:=localErr_nn v X Y
  split I x h:=by
    unfold localErr
    rw [← integral_add (int_localErr ..) (int_localErr ..)]
    refine integral_mono ((int_localErr ..).fun_add (int_localErr ..)) (int_localErr ..) ?_
    intro z
    simp only [I.left_res h,I.right_res h]
    simpa using v.d1_sort (I.res (X z)) x (I.res (Y z)) x
set_option maxRecDepth 16384 in
lemma localErr_change {p:Param} {X Y:Track L} (bx:Boxed p X) (by':Boxed p Y)
    (w:Val L) {b c e:ℝ} (h:∀ J≤I,b*J.d v≤J.d w/c+e) :
    b*localErr v X Y I≤localErr w X Y I/c+4*M p*e:=by
  have hi:Integrable ((strip p).indicator fun _=>e) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  rw [localErr,localErr, ← strip_const, ← integral_indicator measurableSet_Icc,
    ← integral_const_mul, ← integral_div, ← integral_add ((int_localErr ..).div_const _) hi]
  refine integral_mono ((int_localErr ..).const_mul _)
    (((int_localErr ..).div_const _).fun_add hi) ?_
  intro z
  dsimp only
  by_cases hz:z∈strip p
  · rw [Set.indicator_of_mem hz,Val.d1_eq_sub,Val.d1_eq_sub]
    exact h (Seg.mk (show I.res (X z)⊓I.res (Y z)≤I.res (X z)⊔I.res (Y z)
      from inf_le_left.trans le_sup_left))
      ⟨le_inf (I.res_mem _).1 (I.res_mem _).1,sup_le (I.res_mem _).2 (I.res_mem _).2⟩
  · simp [hz,bx.agree by' hz]
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace Tower
variable {H:Stage} {M:H.Motion} {T S:Tower M}
lemma Sub.rollWin_mem_cut (U:T.Sub) (L K:T.Lat) (s) (z) :
    L.rollWin K s z∈U.cut (L.down s) (K.down s)↔z∈U.cut L K:=by
  rw [Tower.Sub.mem_cut,Tower.Sub.mem_cut]
  constructor
  · rintro ⟨⟨x,hx⟩,hu,e⟩
    obtain ⟨x,rfl⟩:=(T.roll s).surjective x
    refine ⟨⟨x,Lat.roll_mem_down.mp hx⟩,(U.roll_mem s x).mp hu,
      (L.rollWin K s).injective ?_⟩
    simpa using! e
  · rintro ⟨x,hx,rfl⟩
    rw [Lat.rollWin_cls]
    exact ⟨_,(U.roll_mem _ _).mpr hx,rfl⟩
lemma Lat.len_eq_rollWin {L K:T.Lat} {s} {U:(L.window K).Cut}
    {V:((L.down s).window (K.down s)).Cut}
    (h:∀ z,L.rollWin K s z∈V↔z∈U):len V=len U:=by
  let g:(OAI.NumberTheory.RFS.Stage.Obj.Hom (M.twist s (L.window K)) ((L.down s).window (K.down s))) :=
    ⟨_,Motion.as_src.mp (L.semi_rollWin K s)⟩
  have e:g.map (M.twistCut s U)=V:=by
    apply le_antisymm
    · exact Obj.Hom.map_le.mpr fun z hz=>(h z).mpr hz
    intro y hy
    obtain ⟨z,rfl⟩:=(L.rollWin K s).surjective y
    exact Obj.Hom.mem_map.mpr ⟨z,(h z).mp hy,rfl⟩
  rw [← e,Obj.Hom.len_map_of_injective,Motion.len_twistCut]
  exact (L.rollWin K s).injective
namespace Challenge
variable {f:(OAI.NumberTheory.RFS.Tower.Hom T S)} (C:Challenge f) (a b:Endpt f)
lemma Endpt.map_roll (s z) :
    (a.down s).map (b.down s) (a.src.rollWin b.src s z) =
      a.dst.rollWin b.dst s (a.map b z):=by
  obtain ⟨x,rfl⟩:=a.src.cls_surj b.src z
  simp only [Endpt.map,Endpt.down,Lat.rollWin_cls,Hom.win_cls]
  erw [Hom.win_cls]
  apply congrArg
  exact Subtype.ext (f.map_roll ..)
lemma excess_down (s):C.excess (a.down s) (b.down s)=C.excess a b:=by
  unfold excess
  refine congrArg₂ (· - ·) (Lat.len_eq_rollWin (s:=s) fun z => ?_)
    (Lat.len_eq_rollWin (C.U.rollWin_mem_cut _ _ s))
  erw [stopCut,stopCut,Cut.mem_inf,Cut.mem_inf,
    Obj.Hom.mem_comap,Obj.Hom.mem_comap,Endpt.map_roll]
  exact and_congr (C.X.rollWin_mem_cut ..) (C.Y.rollWin_mem_cut ..)
lemma Endpt.ev_down_le:∀ᶠ s in atTop,a.down s≤b :=
  (a.src.ev_down_le b.src).and (a.dst.ev_down_le b.dst)
lemma Endpt.down_down (s t):(a.down s).down t=a.down (s+t):=by
  simp [Endpt.down,Lat.down_down]
lemma compare (m:M.unit=1) (d) :
    ∃ d',C.loss a (a.down d)+C.charge a b≤C.loss b (b.down d'):=by
  obtain ⟨s,hs⟩:∃ s,a≤b.down s :=
    ((a.src.ev_le_down b.src).and (a.dst.ev_le_down b.dst)).exists
  obtain ⟨t,hst,hta,htd⟩:=((eventually_ge_atTop s).and ((b.ev_down_le a).and
    (b.ev_down_le (a.down d)))).exists
  refine ⟨t-s, ?_⟩
  have k:b.down (t-s)≤b :=
    ⟨b.src.down_le (sub_nonneg.mpr hst),b.dst.down_le (sub_nonneg.mpr hst)⟩
  calc
    _≤C.loss a (b.down t)+C.charge a b:=add_le_add (C.loss_le _ htd) le_rfl
    _=C.excess a (b.down t):=by
      rw [C.excess_eq m hta, ← C.charge_add a b (b.down t),C.charge_down,add_zero]
    _≤C.excess (b.down s) (b.down t):=C.excess_le hta hs
    _=C.excess b (b.down (t-s)):=by
      simpa [Endpt.down_down] using C.excess_down b (b.down (t-s)) s
    _=_:=by rw [C.excess_eq m k,C.charge_down,add_zero]
end Challenge
end Tower
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tower
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj
variable {D:Stage} {M:D.Motion} {T S:Tower M}
lemma Lat.complete (L:T.Lat) (x:ℕ→T)
    (hx:∀ n:ℕ,x (n+1) - x n∈L.down n) :
    ∃ y, ∀ n:ℕ,y - x n∈L.down n:=by
  obtain ⟨d,h⟩:=(L.ev_down_le (T.tail 0)).exists
  obtain ⟨z,hz⟩:=Lat.complete_of_small
    ((L.down d).down_anti.comp_monotone (show Monotone ((↑):ℕ→ℝ) by
      intro a b;exact_mod_cast fun h=>h))
    (fun n=>by simpa [Lat.tail_down] using Lat.down_mono (n:ℝ) h)
    (fun n=>T.roll d (x n)) (fun n=>by
      rw [Function.comp_apply,← map_sub,Lat.down_down,add_comm,← Lat.down_down,Lat.roll_mem_down]
      exact hx n)
  obtain ⟨y,rfl⟩:=(T.roll d).surjective z
  exact ⟨y,fun n=>by
    rw [← Lat.roll_mem_down (s:=d),map_sub,Lat.down_down,add_comm,← Lat.down_down];exact hz n⟩
namespace Hom
structure Onto (f:(OAI.NumberTheory.RFS.Tower.Hom T S)) (L:T.Lat) (K:S.Lat):Prop where
  sends:f.Sends L K
  lift:∀ y∈K, ∃ x∈L,f x=y
variable {f:(OAI.NumberTheory.RFS.Tower.Hom T S)} {L:T.Lat} {K:S.Lat}
lemma Onto.image (h:f.Onto L K):L.sg.map f.toAdd=K.sg :=
  le_antisymm (AddSubgroup.map_le_iff_le_comap.mpr h.sends) fun _=>h.lift _
lemma Onto.down (h:f.Onto L K) (d):f.Onto (L.down d) (K.down d):=by
  refine ⟨h.sends.down d,?_⟩
  intro y hy
  obtain ⟨_,h',rfl⟩:=Lat.mem_down.mp hy
  obtain ⟨x,hx,rfl⟩:=h.lift _ h'
  exact ⟨_,Lat.roll_mem_down.mpr hx,f.map_roll ..⟩
lemma Onto.surjective (h:f.Onto L K):Function.Surjective f:=by
  intro y
  obtain ⟨d,hy⟩:=(K.ev_mem_down y).exists
  obtain ⟨x,_,hx⟩:=(h.down d).lift y hy
  exact ⟨x,hx⟩
lemma Sends.onto (hf:f.Sends L K)
    (h:∀ y∈K, ∃ x∈L,y - f x∈K.down 1) :
    f.Onto L K:=by
  refine ⟨hf, ?_⟩
  intro y hy
  let Q (n:ℕ):={x:T // x∈L∧y - f x∈K.down n}
  have step (n) (x:Q n):∃ z:Q (n+1),z.val - x.val∈L.down n:=by
    obtain ⟨u,hu,e⟩:=Lat.mem_down.mp x.property.2
    obtain ⟨a,ha,k⟩:=h u hu
    have a':T.roll n a∈L.down n:=Lat.roll_mem_down.mpr ha
    refine ⟨⟨x.val+T.roll n a,L.add_mem x.property.1
      (L.down_le (Nat.cast_nonneg n) a'), ?_⟩,by simpa using a'⟩
    rw [map_add, ← sub_sub,← e,f.map_roll,← map_sub,
      Nat.cast_add,Nat.cast_one,add_comm,← Lat.down_down,Lat.roll_mem_down]
    exact k
  choose g hg using step
  let x (n):Q n:=Nat.rec (motive:=Q) ⟨0,L.zero_mem,by simpa⟩ g n
  obtain ⟨z,hz⟩:=L.complete (fun n=>(x n).val) (fun n=>hg n (x n))
  have z₀:z - (x 0).val∈L:=by simpa using hz 0
  refine ⟨z,by simpa using L.add_mem z₀ (x 0).property.1, ?_⟩
  apply sub_eq_zero.mp
  apply K.sep_down
  intro a
  obtain ⟨n,hn⟩:=exists_nat_gt a
  apply K.down_anti hn.le
  simpa using (K.down n).sub_mem (hf.down _ (hz n)) (x n).property.2
lemma Onto.iso [D.Strict] (h:f.Onto L K) (rank:T.rank=S.rank) :
    ∃ e:(OAI.NumberTheory.RFS.Tower.Iso T S),e.hom=f∧e.lat L=K:=by
  let w (a b:ℝ):=f.win (h.sends.down a) (h.sends.down b)
  have win (a b:ℝ):Function.Bijective (w a b):=by
    have surj:Function.Surjective (w a b):=by
      intro y
      obtain ⟨⟨y,hy⟩,rfl⟩:=(K.down a).cls_surj _ y
      obtain ⟨x,hx,rfl⟩:=(h.down a).lift y hy
      exact ⟨_,f.win_cls _ _ ⟨x,hx⟩⟩
    refine ⟨Obj.Hom.ker_eq_bot.mp ?_,surj⟩
    have t:=(w a b).rank ⊤
    rw [Obj.Hom.map_top,Obj.Hom.range_eq_top.mpr surj,top_inf_eq,Obj.len_top,Obj.len_top] at t
    have aeq:((L.down a).window (L.down b)).vol=((K.down a).window (K.down b)).vol:=by
      rw [Lat.vol_window,Lat.vol_window,gap,gap]
      rcases le_total a b with ab|ab
      · rw [inf_eq_right.mpr (L.down_anti ab),inf_eq_right.mpr (K.down_anti ab)]
        simp only [Lat.len_down,rank];ring
      · rw [inf_eq_left.mpr (L.down_anti ab),inf_eq_left.mpr (K.down_anti ab),sub_self,sub_self]
    rw [aeq] at t
    exact (eq_of_len_eq bot_le (by rw [Cut.len_bot];linarith)).symm
  have inj:Function.Injective f:=by
    intro x y e
    obtain ⟨a,hx,hy⟩:=((L.ev_mem_down x).and (L.ev_mem_down y)).exists
    apply sub_eq_zero.mp
    refine L.sep_down fun b=>((L.down a).cls_eq_cls _ ⟨x,hx⟩ ⟨y,hy⟩).mp ?_
    apply (win a b).1
    dsimp [w]
    rw [win_cls,win_cls];congr 1;exact Subtype.ext e
  let g:S →+ T :=
    (AddEquiv.ofBijective f.toAdd ⟨inj,h.surjective⟩).symm.toAddMonoidHom
  have left (x):g (f x)=x :=
    (AddEquiv.ofBijective f.toAdd ⟨inj,h.surjective⟩).symm_apply_apply _
  have right (y):f (g y)=y :=
    (AddEquiv.ofBijective f.toAdd ⟨inj,h.surjective⟩).apply_symm_apply _
  have safe:Safe S T g:=by
    refine K.frame.safe_of_panes L.frame g (fun a b => ?_)
    let d:(OAI.NumberTheory.RFS.Stage.Obj.Iso (((L.down a).window (L.down b))) (((K.down a).window (K.down b)))) :=
      ⟨w a b,win a b⟩
    refine ⟨d.symm.hom,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,rfl⟩:=(h.down a).lift y hy
    dsimp only
    rw [left]
    refine ⟨hx,d.injective ?_⟩
    exact (d.apply_symm_apply _).trans (f.win_cls (h.sends.down a) (h.sends.down b) ⟨x,hx⟩).symm
  let e:(OAI.NumberTheory.RFS.Tower.Iso T S) :=
    ⟨f,⟨g,fun s y=>inj (by rw [right,map_roll,right]),safe⟩,left,right⟩
  refine ⟨e,rfl,e.lat_eq h.sends (fun y hy => ?_)⟩
  obtain ⟨x,hx,rfl⟩:=h.lift y hy
  change g (f x)∈L
  rwa [left]
end OAI.NumberTheory.RFS.Tower.Hom
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.WC
open Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ}
namespace Bundle
variable {W:WC wt}
namespace Spec
variable {A B:W.Bundle} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {v} {g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
def bar (h:A.Spec B f v g) (d):(OAI.NumberTheory.RFS.Stage.Obj.Hom (A.bar v d) (B.bar v d)) :=
  g.win h.sends (h.sends.down d)
def defect (h:A.Spec B f v g) (X:A.obj.Cut) (Y:B.obj.Cut) (d:ℝ):ℝ :=
  len (B.trace v d (f.map X⊔Y)) -
  len ((h.bar d).map (A.trace v d X)⊔B.trace v d Y)
end Spec
structure BasisChange (A B:W.Bundle) (e:A.face.Iso B.face):Prop where
  integral:A.Integral B e.cold.hom
  inv:B.Integral A e.cold.symm.hom
  spec (v):A.Spec B e.cold.hom v (e.hot v).hom
end Bundle
open Bundle
class Sound (W:WC wt):Prop where
  rank_red (A:W.Bundle) (v) (X):(A.red v X).rank=len X
  red_top (A:W.Bundle) (v):A.red v ⊤ = ⊤
  red_bot (A:W.Bundle) (v):A.red v ⊥ = ⊥
  deg_bot (A:W.Bundle):A.deg ⊥ = 0
  good_top (A:W.Bundle):A.Good ⊤
  deg_bdd (A:W.Bundle):∃ r:ℝ, ∀ X,A.deg X ≤ ↑r
  usc (A:W.Bundle) (r:ℝ):IsClosed {X | ↑r≤A.deg X}
  deg_sub (A:W.Bundle) (U h) (X:U.sub.Cut) :
    (A.sub U h).deg X=A.deg (U.incl.map X)
  deg_quot (A:W.Bundle) (U h) (X:U.quot.Cut) :
    (A.quot U h).deg X=A.deg (U.proj.comap X) + ↑(-A.price U)
  deg_prod (A B:W.Bundle) (X Y) :
    (A.prod B).deg (X.prod Y)=A.deg X+B.deg Y
  red_prod (A B:W.Bundle) (v) (X Y) :
    (A.prod B).red v (X.prod Y)=(A.red v X).prod (B.red v Y)
  rebate {A B:W.Bundle} {f k} (h:A.Fee B f k) (X Y) (s:Finset V) (z:V→ℝ)
    (hz:∀ v∈s, ∃ g d, ∃ q:A.Spec B f v g,z v≤q.defect X Y d) :
      A.deg X+B.deg Y + ↑(∑ v∈s,wt v*z v) ≤
        A.deg (X⊓f.comap Y)+B.deg (f.map X⊔Y) + ↑k
  specialize {A B:W.Bundle} {f} (h:A.Integral B f) (v) :
    A.Spec B f v (A.hot B f v)
  carries {A B:W.Bundle} {f v g} (h:A.Sync B f v g)
    {X Y} (hl:f.map X≤Y):g.Carries (A.red v X) (B.red v Y)
  compFee {A B C:W.Bundle} {f f' k k'}
    (h:B.Fee C f k) (h':A.Fee B f' k') :
    A.Fee C (f.comp f') (k+k')
  addFee {A B:W.Bundle} {f f' k k'}
    (h:A.Fee B f k) (h':A.Fee B f' k') :
    A.Fee B (f+f') (k+k')
  negFee {A B:W.Bundle} {f k} (h:A.Fee B f k):A.Fee B (-f) k
  compSync {A B C:W.Bundle} {f f' v g g'}
    (h:B.Sync C f v g) (h':A.Sync B f' v g') :
    A.Sync C (f.comp f') v (g.comp g')
  addSync {A B:W.Bundle} {f f' v g g'}
    (h:A.Sync B f v g) (h':A.Sync B f' v g') :
    A.Sync B (f+f') v (g+g')
  negSync {A B:W.Bundle} {f v g} (h:A.Sync B f v g) :
    A.Sync B (-f) v (-g)
  transport_ex (A:W.Bundle) {G} (e:A.face.Iso G) :
    ∃ c:W.Coat G,A.BasisChange c.bundle e
  integral_id (A:W.Bundle) :
    A.Integral A A.obj.id
  spec_id (A:W.Bundle) (v) :
    A.Spec A A.obj.id v (A.loc v).id
  integral_zero (A B:W.Bundle) :
    A.Integral B 0
  spec_zero (A B:W.Bundle) (v) :
    A.Spec B 0 v 0
  integral_fst (A B:W.Bundle) :
    (A.prod B).Integral A (A.obj.fst B.obj)
  spec_fst (A B:W.Bundle) (v) :
    (A.prod B).Spec A (A.obj.fst B.obj) v ((A.loc v).fst (B.loc v))
  integral_snd (A B:W.Bundle) :
    (A.prod B).Integral B (A.obj.snd B.obj)
  spec_snd (A B:W.Bundle) (v) :
    (A.prod B).Spec B (A.obj.snd B.obj) v ((A.loc v).snd (B.loc v))
  integral_inl (A B:W.Bundle) :
    A.Integral (A.prod B) (A.obj.inl B.obj)
  spec_inl (A B:W.Bundle) (v) :
    A.Spec (A.prod B) (A.obj.inl B.obj) v ((A.loc v).inl (B.loc v))
  integral_inr (A B:W.Bundle) :
    B.Integral (A.prod B) (A.obj.inr B.obj)
  spec_inr (A B:W.Bundle) (v) :
    B.Spec (A.prod B) (A.obj.inr B.obj) v ((A.loc v).inr (B.loc v))
  integral_incl (A:W.Bundle) (U h) :
    (A.sub U h).Integral A U.incl
  spec_incl (A:W.Bundle) (U h) (v) :
    (A.sub U h).Spec A U.incl v (A.red v U).incl
  integral_proj (A:W.Bundle) (U h) :
    A.Integral (A.quot U h) U.proj
  spec_proj (A:W.Bundle) (U h) (v) :
    A.Spec (A.quot U h) U.proj v (A.red v U).proj
  integral_eval {ι:Type} [Finite ι] (A:ι→W.Bundle) (i:ι) :
    (Bundle.pi A).Integral (A i) (Obj.eval (fun i=>(A i).obj) i)
  spec_eval {ι:Type} [Finite ι] (A:ι→W.Bundle) (i:ι) (v) :
    (Bundle.pi A).Spec (A i) (Obj.eval (fun i=>(A i).obj) i) v (Tower.eval (fun i=>(A i).loc v) i)
  integral_single {ι:Type} [Finite ι] [DecidableEq ι] (A:ι→W.Bundle) (i:ι) :
    (A i).Integral (Bundle.pi A) (Obj.single (fun i=>(A i).obj) i)
  spec_single {ι:Type} [Finite ι] [DecidableEq ι] (A:ι→W.Bundle) (i:ι) (v) :
    (A i).Spec (Bundle.pi A) (Obj.single (fun i=>(A i).obj) i) v (Tower.single (fun i=>(A i).loc v) i)
namespace Bundle
export Sound
  (rank_red red_top red_bot deg_bot good_top deg_bdd usc
   deg_sub deg_quot deg_prod red_prod
   integral_id spec_id integral_zero spec_zero integral_fst spec_fst
   integral_snd spec_snd integral_inl spec_inl integral_inr spec_inr
   integral_incl spec_incl integral_proj spec_proj
   integral_eval spec_eval integral_single spec_single)
namespace Fee
export Sound (rebate specialize)
alias comp:=Sound.compFee
alias add:=Sound.addFee
alias neg:=Sound.negFee
end Fee
namespace Integral
export Sound (specialize)
end Integral
namespace Sync
export Sound (carries)
alias comp:=Sound.compSync
alias add:=Sound.addSync
alias neg:=Sound.negSync
end Sync
end Bundle
end OAI.NumberTheory.RFS.WC
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Sector
variable (s:V.Sector)
def downMap:CutMap V s.obj:=⟨s.down,s.down_mono,s.down_bot,s.down_top,by exact (fun w0=>(Plot.app (Plot.app (legal_down w0) (legal_auto V w0)) (legal_auto s w0)))⟩
def see:=s.downMap.map
lemma legal_downMap:Legal (@downMap G κ C):=by unfold downMap;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (CutMap.legal_mk w5) (w4.reindex w6)) (Plot.app (Plot.app (legal_obj w5) (w4.reindex w6)) w8)) (Plot.app (Plot.app (legal_down w5) (w4.reindex w6)) w8)) (plot_proof _)) (plot_proof _)) (plot_proof _)) (plot_proof _)))))))
lemma legal_see:Legal (@see G κ C):=by unfold see;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Plot.app (CutMap.legal_map w5) (w4.reindex w6)) (Plot.app (Plot.app (legal_obj w5) (w4.reindex w6)) w8)) (Plot.app (Plot.app (legal_downMap w5) (w4.reindex w6)) w8)))))))
lemma see_mono:Monotone s.see:=s.downMap.map_mono
variable (X Y:V.Flag)
@[simp] theorem see_const (a ma):s.see (V.const a ma)=s.obj.const a ma :=
  s.downMap.map_const ..
@[simp] theorem see_zero:s.see 0=0:=s.downMap.map_zero
@[simp] theorem cut_see (t):(s.see X).cut t=s.down (X.cut t):=rfl
@[simp] theorem see_shift (a ma):s.see (X.shift a ma)=(s.see X).shift a ma :=
  s.downMap.map_shift ..
@[simp] theorem see_scale (a ma):s.see (X.scale a ma)=(s.see X).scale a ma :=
  s.downMap.map_scale ..
lemma see_sub (t:s.obj.Sector):(s.sub t).see X=t.see (s.see X):=by
  apply Flag.ext;intro t;exact s.sub_down ..
lemma tr_see:(s.see X).tr=X.moment s.hi - X.moment s.lo:=by
  unfold Flag.moment
  have ld (a:V.Sub):Legal (fun b:V.Sub=>(a⊓b).dim) :=
    legal_fun fun P _ hb=>Plot.app (Plot.app (Sub.legal_dim P) (legal_auto V P))
      (Plot.app (Plot.app (Plot.app (Sub.legal_inf P) (legal_auto V P)) (legal_auto a P)) hb)
  rw [Flag.tr_layer,Flag.lift_layer _ _ (ld _),Flag.lift_layer _ _ (ld _), ← Piece.integral_sub]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [Piece.sub_val,Flag.density_val]
  rw [cut_see,← see_zero s,cut_see,s.dim_down,s.dim_down]
  simp only [inf_comm _ s.hi,inf_comm _ s.lo]
  ring
lemma mid_of_subobject (h:s.lo = ⊥) :
    (s.see X).mid (s.see Y) ≤ s.see (X.mid Y):=by
  unfold Flag.mid;rw [see_scale];apply Flag.scale_mono
  intro t;rw [Flag.cut_add_le]
  intro x y e
  rw [← s.up_le_up,up_inf,cut_see,cut_see,cut_see]
  simp only [up_down,h,sup_bot_eq]
  exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
    (Flag.le_cut_add e)) (inf_le_left.trans inf_le_right)
lemma mid_of_quotient (h:s.hi = ⊤) :
    s.see (X.mid Y)≤(s.see X).mid (s.see Y):=by
  unfold Flag.mid;rw [see_scale];apply Flag.scale_mono
  intro t
  rw [← s.up_le_up,cut_see,up_down,h,inf_top_eq]
  refine sup_le ?_ (s.lo_le _)
  rw [Flag.cut_add_le]
  intro x y e
  apply le_trans _ ((s.up_le_up).mpr (Flag.le_cut_add e))
  simp only [up_inf,cut_see,up_down,h,inf_top_eq]
  exact inf_le_inf le_sup_left le_sup_left
lemma leak_down (A B:V.Sub):(s.down A).leak (s.down B)≤A.leak B:=by
  rw [← s.leak_up,up_down,up_down]
  apply (Sub.leak_sup_le ..).trans
  simp only [Sub.leak_self,add_zero]
  apply (Sub.leak_inf_le ..).trans
  simp
lemma over_see:(s.see X).over (s.see Y)≤X.over Y:=by
  rw [Flag.over_layer,Flag.over_layer]
  apply Piece.integral_le
  intro t
  rw [Flag.overDensity_val,Flag.overDensity_val,cut_see,cut_see]
  exact s.leak_down ..
end Sector
namespace Flag
variable (X Y:V.Flag)
@[simp] theorem tr_mid:(X.mid Y).tr=(X.tr+Y.tr)/2:=by
  rw [mid,tr_scale,tr_add,resHalf G,
    max_eq_left (by norm_num)]
  ring
def fat (A:V.Sub):=(X.mid Y).moment A - (X.moment A+Y.moment A)/2
lemma legal_fat:Legal (@fat G κ C):=by unfold fat;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Scale.legal_sub w13) (Plot.app (Plot.app (Plot.app (legal_moment w13) (((w4.reindex w6).reindex w10).reindex w14)) (Plot.app (Plot.app (Plot.app (legal_mid w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) w16)) (Plot.app (Scale.legal_div_const _ w13) (Plot.app (Plot.app (Scale.legal_add w13) (Plot.app (Plot.app (Plot.app (legal_moment w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) w16)) (Plot.app (Plot.app (Plot.app (legal_moment w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) w16)))))))))))))
@[simp] theorem fat_bot:X.fat Y ⊥ = 0:=by simp [fat]
@[simp] theorem fat_top:X.fat Y ⊤ = 0:=by simp [fat]
lemma fat_nonneg (A):0≤X.fat Y A:=by
  let s:V.Sector:=⟨⊥,A,bot_le⟩
  unfold fat
  rw [sub_nonneg]
  simpa [Sector.tr_see,s] using tr_mono (s.mid_of_subobject X Y rfl)
end Flag
namespace Sector
variable (s:V.Sector) (X Y:V.Flag)
private lemma over_mid:(s.see (X.mid Y)).over ((s.see X).mid (s.see Y))≤X.fat Y s.hi:=by
  let d:V.Sector:=⟨⊥,s.hi,bot_le⟩
  let j:d.obj.Sector:=⟨d.down s.lo,⊤,le_top⟩
  conv_lhs =>
    rw [show s=d.sub j from Sector.ext (d.up_down_of_between bot_le s.le).symm rfl,
      see_sub,see_sub,see_sub]
  apply le_trans (Flag.over_anti_right _ (j.mid_of_quotient _ _ rfl))
  apply le_trans (j.over_see ..)
  rw [Flag.over_eq,sup_eq_left.mpr (d.mid_of_subobject X Y rfl)]
  simp [tr_see,d,Flag.fat]
lemma tr_mid_see :
    (s.see (X.mid Y)).tr - ((s.see X).mid (s.see Y)).tr =
      X.fat Y s.hi - X.fat Y s.lo:=by
  rw [Flag.tr_mid,tr_see,tr_see,tr_see,Flag.fat,Flag.fat]
  ring
lemma d₁_see_mid:((s.see X).mid (s.see Y)).d₁ (s.see (X.mid Y)) ≤
    X.fat Y s.hi+X.fat Y s.lo:=by
  have h:=s.over_mid X Y
  rw [Flag.over_eq] at h
  rw [Flag.d₁,Flag.over_eq,Flag.over_eq,sup_comm]
  linarith only [h,s.tr_mid_see X Y]
end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
lemma Stage.Eval.excess {X Y Z L:V.Flag} {s:Stage X Y} {f g:Stage.Fn}
    (u:s.Eval Z f) (v:s.Eval L g) (r:G.R) :
    s.Val (Z.excess L r) (fun x y=>max (f x y + -r.val - g x y) 0^2 +
      max (g x y + -r.val - f x y) 0^2) :=
  (u.tail v ((Stage.scalar_default r).neg)).add (v.tail u ((Stage.scalar_default r).neg))
namespace Flag
variable (X Y:V.Flag)
lemma excess_nonneg (r:G.R):0≤X.excess Y r:=add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma mid_norm :
    (X.mid Y).norm^2=(X.norm^2+Y.norm^2)/2 - X.d Y^2/4:=by
  let s:=stageOf X Y
  have u:=Stage.Eval.x s
  have v:=Stage.Eval.y s
  refine s.finish (Stage.eq ((u.add v).scale _ (modHalf G)).norm
    (((u.norm.add v.norm).div).sub ((u.d v).div))) ?_
  intros
  norm_num;ring
lemma sq_huber (c:(fixed ℝ)) (m:G.Mod c) (r:G.R) :
    X.norm^2 - Y.norm^2 ≤
      2*G.res' c m*(X.tr-Y.tr)+2*r*X.d₁ Y+X.excess (V.const c m) r:=by
  let s:=stageOf X Y
  have u:=Stage.Eval.x s
  have v:=Stage.Eval.y s
  refine s.finish (Stage.le (u.norm.sub v.norm)
    ((((u.tr.sub v.tr).mul_l ((Stage.scalar_default 2).mul (Stage.scalar_rep c m))).add
      ((u.d₁ v).mul_l ((Stage.scalar_default 2).mul (Stage.scalar_default r)))).add
        (u.excess (Stage.Eval.const s c m) r))) ?_
  intro x y _ _
  simp only [Scale.R.val_ofNat]
  let p:=max (x + -r.val - c) 0
  let q:=max (c + -r.val - x) 0
  rcases le_total y x with g|g
  · rw [abs_of_nonneg (sub_nonneg.mpr g)]
    linarith only [sq_nonneg (x - y - p),
      mul_le_mul_of_nonneg_right (show x + -r.val - c≤p from le_max_left ..)
        (sub_nonneg.mpr g),sq_nonneg q]
  · rw [abs_of_nonpos (sub_nonpos.mpr g)]
    linarith only [sq_nonneg (y - x - q),
      mul_le_mul_of_nonneg_right (show c + -r.val - x≤q from le_max_left ..)
        (sub_nonneg.mpr g),sq_nonneg p]
private lemma jens (a b c:(fixed ℝ)) (e:c=(a+b)/2) :
    max c 0^2≤(max a 0^2+max b 0^2)/2:=by
  have h:max c 0≤(max a 0+max b 0)/2:=by
    apply max_le <;> linarith only [e,le_max_left a 0,le_max_left b 0,le_max_right a 0,le_max_right b 0]
  linarith only [sq_nonneg (max a 0 - max b 0),pow_le_pow_left₀ (le_max_right ..) h 2]
lemma excess_mid (c:(fixed ℝ)) (m:G.Mod c) (r:G.R) :
    (X.mid Y).excess (V.const c m) r ≤
      (X.excess (V.const c m) r+Y.excess (V.const c m) r)/2:=by
  let s:=stageOf X Y
  have u:=Stage.Eval.x s
  have v:=Stage.Eval.y s
  have w:=Stage.Eval.const s c m
  refine s.finish (Stage.le (((u.add v).scale _ (modHalf G)).excess w r)
    (((u.excess w r).add (v.excess w r)).div)) ?_
  intro x y _ _
  rw [add_add_add_comm,add_div]
  apply add_le_add <;> apply jens <;> norm_num <;> ring
end Flag
namespace Sector
variable (s:V.Sector) (X Y:V.Flag)
def gain:=((s.see X).mid (s.see Y)).norm^2 - (s.see (X.mid Y)).norm^2
lemma legal_gain:Legal (@gain G κ C):=by unfold gain;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Scale.legal_sub w13) (Plot.app (Scale.legal_pow _ w13) (Plot.app (Plot.app (Flag.legal_norm w13) (Plot.app (Plot.app (legal_obj w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (Plot.app (Plot.app (Plot.app (Flag.legal_mid w13) (Plot.app (Plot.app (legal_obj w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (Plot.app (Plot.app (Plot.app (legal_see w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) (Plot.app (Plot.app (Plot.app (legal_see w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) w16))))) (Plot.app (Scale.legal_pow _ w13) (Plot.app (Plot.app (Flag.legal_norm w13) (Plot.app (Plot.app (legal_obj w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14))) (Plot.app (Plot.app (Plot.app (legal_see w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (Plot.app (Plot.app (Plot.app (Flag.legal_mid w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) w16))))))))))))))
def charge (c:(fixed ℝ)) (m:G.Mod c) (r:G.R):=(s.see X).excess (s.obj.const c m) r
lemma legal_charge:Legal (@charge G κ C):=by unfold charge;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun w21 w22 _ w24=>(Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess w21) (Plot.app (Plot.app (legal_obj w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22))) (Plot.app (Plot.app (Plot.app (legal_see w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22)) (((w12.reindex w14).reindex w18).reindex w22))) (Plot.app (Plot.app (Plot.app (legal_const w21) (Plot.app (Plot.app (legal_obj w21) (((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22)) ((((w8.reindex w10).reindex w14).reindex w18).reindex w22))) ((w16.reindex w18).reindex w22)) (plot_proof _))) w24))))))))))))))
lemma gain_bound (c:(fixed ℝ)) (m:G.Mod c) {r:G.R} (h:0≤r) :
    s.gain X Y ≤
      2*G.res' c m*(X.fat Y s.lo - X.fat Y s.hi) +
      2*r*(X.fat Y s.hi+X.fat Y s.lo) +
      (s.charge X c m r+s.charge Y c m r)/2:=by
  refine (Flag.sq_huber _ _ c m r).trans ?_
  rw [← neg_sub _ ((s.see X).mid _).tr,tr_mid_see,neg_sub]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (d₁_see_mid ..) (by positivity))) (Flag.excess_mid ..)
end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Filter NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
namespace NSA.Grain
open Classical
variable {G:Scale} {I:Obj.{0}}
def gatherCore (w:HFinset I) (r:Arr I (HFinset (fixed ℝ))):HFinset (fixed ℝ) :=
  Prog.read ((ρ:((ρ:((_:PUnit.{1})×Type))×(Finset ρ.2)))×(ρ.1.2→Finset ℝ))
    (fun _=>Finset ℝ) (fun ρ=>ρ.1.2.biUnion ρ.2)
    (push _ _ (Arr I (HFinset (fixed ℝ))) (push _ _ (HFinset I)
      (push _ _ (fixed (Type 0)) Prog.empty I) w) r)
    (HFinset (fixed ℝ)) (by
      obtain ⟨j,A,a⟩:=exists_rep_hy I
      obtain ⟨p,U,u⟩:=(rep_hFinset a).exists_rep w
      obtain ⟨q,F,t⟩:=(rep_arr (a.reidx p) (rep_hFinset (rep_std _ ℝ))).exists_rep r
      exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
        (models_push _ _ _ _ _ _ _ (models_empty (j:=q.stage)) ((a.reidx p).reidx q))
        (u.reidx q)) t) (rep_hFinset (rep_std _ ℝ)))
lemma rep_gatherCore {j:Stage} {A:Sample→Type} (a:Rep j I A)
    {w:HFinset I} {U:∀ n,Finset (A n)} (u:Rep j w U)
    {r:Arr I (HFinset (fixed ℝ))} {F:∀ n,A n→Finset ℝ} (t:Rep j r F) :
    Rep j (gatherCore w r) (fun n=>(U n).biUnion (F n)) :=
  Prog.rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_empty (j:=j)) a) u) t)
lemma mem_gatherCore [HFinite I] (f:Arr I (HFinset (fixed ℝ))) (x:Hy ℝ) :
    x∈gatherCore (HFinset.univ I) f ↔ ∃ i,x∈f i:=by
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨r,F,t⟩:=(rep_arr a (rep_hFinset (rep_std _ ℝ))).exists_rep f
  obtain ⟨s,X,hx⟩:=(rep_std r.stage ℝ).exists_rep x
  have a:=(a.reidx r).reidx s
  have t:=t.reidx s
  obtain ⟨z,_,e⟩:=reindex_of_eventually ((rep_finite a).mp (inferInstance:HFinite I).out)
  have a:=a.reidx z
  have t:=t.reidx z
  have hx:=hx.reidx z
  have h:=HFinset.rep_allS a (inferInstance:HFinite I).out e
  refine (HFinset.rep_mem (rep_std _ ℝ) (rep_gatherCore a h t) hx).trans ?_
  have k:=tr_ex I _ (fun i=>x∈f i) (fun n i=>X (z n)∈F (s (z n)) i) a
    (fun _ v _ hv=>HFinset.rep_mem (rep_std _ ℝ)
      (rep_ieval (a.reidx v) (rep_hFinset (rep_std _ ℝ)) (t.reidx v) hv) (hx.reidx v))
  refine Iff.trans (eventually_congr (Eventually.of_forall fun n => ?_)) k.symm
  letI:=e n
  letI:=Fintype.ofFinite (A (r (s (z n))))
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
lemma card_gatherCore [HFinite I] (f:Arr I (HFinset (fixed ℝ))) :
    (HFinset.card (gatherCore (HFinset.univ I) f):Hy ℝ) ≤
      hsum (fun i=>HFinset.card (f i)):=by
  obtain ⟨j,A,a⟩:=exists_rep_hy I
  obtain ⟨r,F,t⟩:=(rep_arr a (rep_hFinset (rep_std _ ℝ))).exists_rep f
  have a:=a.reidx r
  obtain ⟨z,_,e⟩:=reindex_of_eventually ((rep_finite a).mp (inferInstance:HFinite I).out)
  have a:=a.reidx z
  have t:=t.reidx z
  have h:=HFinset.rep_allS a (inferInstance:HFinite I).out e
  have u:=HFinset.rep_card (rep_std _ ℝ) (rep_gatherCore a h t)
  have w:=rep_heval a (HMeasure.rep_count a h)
    (fun i=>(HFinset.card (f i):Hy ℝ))
    (fun n i=>((F (z n) i).card:ℝ))
    (fun _ v _ hv=>phnat (α:=ℝ) (HFinset.rep_card (rep_std _ ℝ)
      (rep_ieval (a.reidx v) (rep_hFinset (rep_std _ ℝ)) (t.reidx v) hv)))
  apply (ple (phnat (α:=ℝ) u) w).mpr
  refine Eventually.of_forall fun n => ?_
  letI:=e n
  letI:=Fintype.ofFinite (A (r (z n)))
  rw [FMeasure.eval_count]
  exact_mod_cast Finset.card_biUnion_le
variable [G.Small I]
def gatherPoints (s:I→Grain G):HFinset (fixed ℝ) :=
  letI:=G.small_hFinite I
  gatherCore (HFinset.univ I) (opack (fun i=>(s i).points))
lemma mem_gatherPoints {s:I→Grain G} (l:Legal s) {x:Hy ℝ} :
    x∈gatherPoints s ↔ ∃ i,x∈s i:=by
  letI:=G.small_hFinite I
  letI:=Scale.Small.testable G I
  have lp:Legal (fun i=>(s i).points):=legal_fun fun _ _ hi=>legal_points.map (l.map hi)
  rw [gatherPoints,mem_gatherCore]
  exact exists_congr fun i=>by rw [opack_apply lp];rfl
lemma gatherLight {s:I→Grain G} (l:Legal s):G.Light (gatherPoints s):=by
  letI:=G.small_hFinite I
  letI:=Scale.Small.testable G I
  let f:=opack fun i=>(s i).points
  have lp:Legal (fun i=>(s i).points):=legal_fun fun _ _ hi=>legal_points.map (l.map hi)
  have m:G.Mod (hsum fun i=>HFinset.card (f i)):=by
    refine heval_mod.{0} _ (legal_fun fun P _ hi=>Lift.plot_map (fun n:ℕ=>(n:ℝ))
      (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty P)
        (legal_auto (fixed ℝ) P)) ((legal_ieval_const f).map hi)))) ?_
    intro i _
    rw [show f i=(s i).points from opack_apply lp i]
    exact (s i).light.1
  exact ⟨Scale.Mod.of_between m (trop_hnatCast _) (card_gatherCore f)⟩
def gather (s:I→Grain G) (l:Legal s:=by assumption):Grain G :=
  have:=gatherLight l
  ⟨gatherPoints s ∪ {0},inferInstance,
    ⟨0,HFinset.mem_union.mpr (.inr (by simp))⟩,
    fun {x} h=>by
      rcases HFinset.mem_union.mp h with h|h
      · obtain ⟨i,k⟩:=(mem_gatherPoints l).mp h
        exact (s i).mod k
      · rw [HFinset.mem_singleton.mp h];exact G.mod_zero⟩
lemma plot_gatherPoints {P:Probe} {A:P→Obj.{0}} [∀ i,G.Small (A i)]
    {s:∀ i,A i→Grain G} (h:Plot A) (l:Plot s) :
    Plot (fun i=>gatherPoints (s i)):=by
  have:∀ i,HFinite (A i):=fun _=>G.small_hFinite _
  have:∀ i,Testable (A i):=fun _=>Scale.Small.testable G _
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Prog.empty P) h)
    (Scale.plot_univ h)) (plot_opack h (legal_auto (HFinset (fixed ℝ)) P)
      (plot_fun fun _ r _ hi=>legal_points.map ((l.reindex r).app hi))))
lemma legal_gather:Legal (@gather G):=by
  refine legal_fun fun _ A ha=>plot_fun fun _ r d _=>plot_fun fun _ q s hs =>
    plot_fun fun P v _ _ => ?_
  have:∀ i,G.Small (A (r (q (v i)))):=fun i=>d (q (v i))
  change Plot (fun i=>gatherPoints (s (v i)) ∪ ({0}:HFinset (fixed ℝ)))
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto Prog.empty P) (legal_auto (fixed ℝ) P))
      (plot_gatherPoints (((ha.reindex r).reindex q).reindex v) (hs.reindex v)))
      (legal_auto ({0}:HFinset (fixed ℝ)) P))
lemma subset_gather (s:I→Grain G) (i:I) (l:Legal s:=by assumption) :
    s i ⊆ gather s l :=
  fun _ h=>HFinset.mem_union.mpr (.inl ((mem_gatherPoints l).mpr ⟨i,h⟩))
end NSA.Grain
namespace HX.Obj.Flag
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {I:NSA.Obj.{0}} [G.Small I] {A:I→C.Obj}
lemma shared {x:∀ i,(A i).Flag} (l:Legal x) :
    ∃ s, ∀ i,(x i).On s :=
  letI:Testable I:=Scale.Small.testable G _
  let ⟨s,ls,h⟩:=grains l
  ⟨_,fun i=>(h i).mono (Grain.subset_gather s i ls)⟩
lemma legal_cut_pi {x:∀ i,(A i).Flag} (l:Legal A) (lx:Legal x) (t:Hy ℝ) :
    Legal (fun i=>(x i).cut t) :=
  legal_fun fun P _ h=>((legal_cut.map (l.map h)).app (lx.map h)).app (legal_auto t P)
lemma grained_pi {x:∀ i,(A i).Flag} {s:Grain G} (h:∀ i,(x i).On s)
    (l:Legal A) (lx:Legal x) :
    Grained (fun t=>Sub.pi (fun i=>(x i).cut t)) s where
  le k:=Sub.pi_mono (fun i=>(h i).le k) l (legal_cut_pi l lx _)
  full k:=by rw [funext fun i=>(h i).full k,Sub.pi_top l]
  empty k:=by rw [funext fun i=>(h i).empty k,Sub.pi_bot]
def pi (x:∀ i,(A i).Flag) (l:Legal A:=by assumption) (lx:Legal x:=by assumption) :
    (Obj.pi A).Flag where
  cut t:=Sub.pi fun i=>(x i).cut t
  legal:=by
    refine legal_fun fun P _ ht=>(((Sub.legal_pi.map (legal_auto I P)).app
      (plot_proof (fun _=>(inferInstance:G.Small I)))).app (l P)).app ?_
    exact plot_fun fun _ r _ hi =>
      ((legal_cut.map (l.map hi)).app (lx.map hi)).app (ht.reindex r)
  support:=let ⟨_,h⟩:=shared lx;⟨_,grained_pi h l lx⟩
variable {x y:∀ i,(A i).Flag} {l:Legal A} {lx:Legal x} {ly:Legal y}
@[simp] theorem cut_pi (t):(pi x l lx).cut t=Sub.pi fun i=>(x i).cut t:=rfl
lemma on_pi {s} (h:∀ i,(x i).On s):(pi x l lx).On s:=grained_pi h l lx
lemma within_pi {a b} (h:∀ i,(x i).Within a b):(pi x l lx).Within a b where
  low k:=by rw [cut_pi,funext fun i=>(h i).low k,Sub.pi_top l]
  high k:=by rw [cut_pi,funext fun i=>(h i).high k,Sub.pi_bot]
lemma plot_pi {P:Probe} {J:P→NSA.Obj.{0}} [d:∀ i,G.Small (J i)]
    {Y:∀ i,J i→C.Obj} {z:∀ i j,(Y i j).Flag}
    (hJ:Plot J) (hY:Plot Y) (hz:Plot z)
    (l:∀ i,Legal (Y i)) (k:∀ i,Legal (z i)) :
    Plot (fun i=>pi (z i) (l i) (k i)):=by
  have:∀ i,Testable (J i):=fun i=>Scale.Small.testable G (J i)
  obtain ⟨s,ls,r⟩:=select2 hJ.asLegal (fun t i s=>(z t i).On s)
    (fun K _ t ht i hi=>grains (x:=fun j=>z (t j) (i j))
      (legal_fun fun _ _ h=>(hz.asLegal.map (ht.map h)).app (hi.map h)))
  have ps:=plot_iff_legal.mpr ls
  refine plot_of (fun t=>Grain.gather (s t) (ps.legal t)) (fun t => ?_) ?_ ?_
  · exact on_pi fun i=>(r t i).mono (Grain.subset_gather _ i (ps.legal t))
  · refine plot_fun fun _ u _ ht=>(((Sub.legal_pi.map (hJ.reindex u)).app
      (plot_proof (fun i=>d (u i)))).app (hY.reindex u)).app ?_
    exact plot_fun fun _ v _ hi=>((legal_cut.map (((hY.reindex u).reindex v).app hi)).app
      (((hz.reindex u).reindex v).app hi)).app (ht.reindex v)
  · exact ((((Grain.legal_gather.map hJ).app (plot_proof d)).app ps).app (plot_proof _)).asLegal
lemma legal_pi:Legal (@pi G κ C):=by
  refine legal_fun fun _ _ hJ=>plot_fun fun _ r d _=>plot_fun fun _ u _ hY =>
    plot_fun fun _ v _ hz=>plot_fun fun _ w l _=>plot_fun fun P t k _ => ?_
  exact plot_pi (d:=fun i=>d (u (v (w (t i)))))
    (((((hJ.reindex r).reindex u).reindex v).reindex w).reindex t)
    ((((hY.reindex v).reindex w).reindex t)) ((hz.reindex w).reindex t)
    (fun i=>l (t i)) k
lemma lift_pi (h:(Obj.pi A).Sub→G.R) (f:∀ i,(A i).Sub→G.R)
    (e:∀ u:∀ i,(A i).Sub,Legal u→h (Sub.pi u)=Scale.sum (fun i=>f i (u i)))
    (lh:Legal h:=by assumption) (lf:Legal f:=by assumption) :
    (pi x l lx).lift h=Scale.sum fun i=>(x i).lift (f i):=by
  have k (i:I):=lf.app (legal_auto i)
  have d:Legal (fun i=>(x i).density (f i) (k i)) :=
    legal_fun fun _ _ a=>(((legal_density.map (l.map a)).app
      (lx.map a)).app (lf.map a)).app (plot_proof _)
  have z:Legal (fun i=>(0:(A i).Flag)):=legal_fun fun _ _ a=>legal_zero.map (l.map a)
  have e0:pi (A:=A) (fun _=>0) l z=0:=by
    apply Flag.ext
    intro t
    simp only [cut_pi,cut_zero]
    split
    · exact Sub.pi_top l
    · exact Sub.pi_bot
  have lu (a:∀ i,(A i).Flag) (la:Legal a) (t:Hy ℝ) :
      Legal (fun i=>f i ((a i).cut t)) :=
    legal_fun fun _ _ hi=>(lf.map hi).app ((legal_cut_pi l la t).map hi)
  letI:=G.small_hFinite I
  letI:=Scale.Small.testable G I
  rw [lift_layer _ _ lh,funext (fun i=>lift_layer (x i) (f i) (k i))]
  change _=reval (HMeasure.count (HFinset.univ I))
    (fun i=>((x i).density (f i) (k i)).integral)
  rw [← Piece.integral_mix _ _ d]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [density_val,Piece.Layer.mix_val]
  rw [← e0,cut_pi,cut_pi,e _ (legal_cut_pi l lx t),e _ (legal_cut_pi l z t)]
  exact (Scale.sum_sub (lu x lx t) (lu _ z t)).symm
lemma moment_pi (u:∀ i,(A i).Sub) (lu:Legal u:=by assumption) :
    (pi x l lx).moment (Sub.pi u)=Scale.sum fun i=>(x i).moment (u i):=by
  unfold moment
  refine lift_pi _ _ (fun w hw => ?_) ?_ ?_
  · rw [← Sub.pi_inf (U:=u) (V:=w) l lu hw]
    exact Sub.dim_pi _ l (legal_fun fun _ _ hi =>
      ((Sub.legal_inf.map (l.map hi)).app (lu.map hi)).app (hw.map hi))
  · exact legal_fun fun P _ hb=>(Sub.legal_dim.map (legal_auto (Obj.pi A) P)).app
      (((Sub.legal_inf.map (legal_auto (Obj.pi A) P)).app (legal_auto (Sub.pi u) P)).app hb)
  · exact legal_fun fun _ _ hi=>plot_fun fun _ r _ hb =>
      (Sub.legal_dim.map ((l.map hi).reindex r)).app
        (((Sub.legal_inf.map ((l.map hi).reindex r)).app ((lu.map hi).reindex r)).app hb)
lemma pair_pi:(pi x l lx).pair (pi y l ly)=Scale.sum fun i=>(x i).pair (y i):=by
  unfold pair
  exact lift_pi _ _ (fun u h=>moment_pi u h)
    ((legal_moment.app (legal_auto _)).app (legal_auto _))
    (legal_fun fun _ _ i=>(legal_moment.map (l.map i)).app (ly.map i))
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {I:NSA.Obj.{0}} [G.Small I] {A:I→C.Obj}
variable {x y z w:∀ i,(A i).Flag} {l:Legal A}
variable {lx:Legal x} {ly:Legal y} {lz:Legal z} {lw:Legal w}
lemma d_sq_pi:(pi x l lx).d (pi y l ly)^2=Scale.sum fun i=>(x i).d (y i)^2:=by
  have lp {u v:∀ i,(A i).Flag} (a:Legal u) (b:Legal v) :
      Legal (fun i=>(u i).pair (v i)) :=
    legal_fun fun _ _ hi=>((legal_pair.map (l.map hi)).app (a.map hi)).app (b.map hi)
  rw [d_sq_pair,pair_pi,pair_pi,pair_pi,← Scale.sum_add (lp lx lx) (lp ly ly),
    ← Scale.sum_mul 2 (lp lx ly),← Scale.sum_sub (legal_bin Scale.legal_add (lp lx lx) (lp ly ly))
      (legal_bin Scale.legal_mul (legalK _) (lp lx ly))]
  exact congrArg Scale.sum (funext fun i=>(d_sq_pair (x i) (y i)).symm)
lemma legal_pi_const (l:Legal A) (a:Hy ℝ) (ma:G.Mod a) :
    Legal (fun i=>(A i).const a ma) :=
  legal_fun fun P _ hi=>((Obj.legal_const.map (l.map hi)).app (legal_auto a P)).app (plot_proof _)
lemma pi_const (a ma) :
    pi (fun i=>(A i).const a ma) l (legal_pi_const l a ma)=(Obj.pi A).const a ma:=by
  apply Flag.ext
  intro t
  simp only [cut_pi,cut_const]
  by_cases h:t≤a
  · simp only [if_pos h,Sub.pi_top l]
  · simp only [if_neg h,Sub.pi_bot]
lemma pi_zero:pi (A:=A) (fun _=>0) l (legal_fun fun _ _ h=>legal_zero.map (l.map h))=0 :=
  pi_const 0 G.mod_zero
lemma legal_pi_shift (l:Legal A) (lx:Legal x) (a:Hy ℝ) (ma:G.Mod a) :
    Legal (fun i=>(x i).shift a ma) :=
  legal_fun fun P _ h =>
    (((legal_shift.map (l.map h)).app (lx.map h)).app (legal_auto a P)).app (plot_proof _)
lemma shift_pi (a ma) :
    (pi x l lx).shift a ma=pi (fun i=>(x i).shift a ma) l (legal_pi_shift l lx a ma):=by
  apply Flag.ext
  intro t
  simp only [cut_shift,cut_pi]
lemma legal_pi_sup (l:Legal A) (lx:Legal x) (ly:Legal y) :
    Legal (fun i=>x i⊔y i) :=
  legal_fun fun _ _ h=>((legal_sup.map (l.map h)).app (lx.map h)).app (ly.map h)
lemma sup_pi:pi x l lx⊔pi y l ly=pi (fun i=>x i⊔y i) l (legal_pi_sup l lx ly):=by
  apply Flag.ext
  intro t
  simp only [cut_pi,cut_sup]
  exact (Sub.pi_sup l (legal_cut_pi l lx t) (legal_cut_pi l ly t)).symm
lemma tail_sq_pi (r) :
    (pi x l lx).tail (pi y l ly) r^2=Scale.sum fun i=>(x i).tail (y i) r^2:=by
  simp only [tail_eq_val,shift_pi,sup_pi,d_sq_pi]
lemma excess_pi (r) :
    (pi x l lx).excess (pi y l ly) r=Scale.sum fun i=>(x i).excess (y i) r:=by
  have lt {u v:∀ i,(A i).Flag} (a:Legal u) (b:Legal v) :
      Legal (fun i=>(u i).tail (v i) (-r)^2) :=
    legal_fun fun P _ h=>(Scale.legal_pow 2).map
      ((((legal_tail.map (l.map h)).app (a.map h)).app (b.map h)).app (legal_auto (-r) P))
  unfold excess
  rw [tail_sq_pi,tail_sq_pi,Scale.sum_add (lt lx ly) (lt ly lx)]
lemma quadGap_pi :
    (pi x l lx).quadGap (pi y l ly) (pi z l lz) (pi w l lw) =
      Scale.sum fun i=>(x i).quadGap (y i) (z i) (w i):=by
  have ld {u v:∀ i,(A i).Flag} (a:Legal u) (b:Legal v) :
      Legal (fun i=>(u i).d (v i)^2) :=
    legal_fun fun _ _ h=>(Scale.legal_pow 2).map
      (((legal_d.map (l.map h)).app (a.map h)).app (b.map h))
  have e:=legal_bin Scale.legal_add (ld lx ly) (ld ly lz)
  have f:=legal_bin Scale.legal_add e (ld lz lw)
  have g:=legal_bin Scale.legal_add f (ld lw lx)
  simp only [quadGap,d_sq_pi]
  rw [Scale.sum_sub (legal_bin Scale.legal_sub g (ld lx lz)) (ld ly lw),
    Scale.sum_sub g (ld lx lz),Scale.sum_add f (ld lw lx),
    Scale.sum_add e (ld lz lw),Scale.sum_add (ld lx ly) (ld ly lz)]
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {j:Shift J} {m:ℕ} {L:P.Lattice}
lemma pi_box {a b:ℕ} (h:P.e j*m+b≤P.e j*a) :
    P.pi^a∈box (P.X j^m) (P.U^b):=by
  have l:m≤a:=le_of_mul_le_mul_left (by omega) (P.e_pos j)
  have e:P.e j*(a-m)+P.e j*m=P.e j*a:=by
    rw [← mul_add,Nat.sub_add_cancel l]
  apply box_mono dvd_rfl (pow_dvd_pow P.U (show b≤P.e j*(a-m) by omega))
  rw [pow_mul]
  exact box_pow (P.pi_in j) (by omega)
lemma U_box {a b:ℕ} (h:P.e j*(m+a)≤b) :
    P.U^b∈box (P.X j^m) (P.pi^a):=by
  apply Ideal.mem_of_dvd _ (pow_dvd_pow P.U h)
  rw [pow_mul]
  exact box_pow (P.U_in j) (by omega)
lemma pp_uu {a b:ℤ} (onL:P.On (P.X j^m) L)
    (h:(P.e j:ℤ)*m≤(P.e j:ℤ)*a+b) :
    (OAI.NumberTheory.RankCircuits.WPrism.move ((P.pp^a*P.uu^b)) L)≤L:=by
  have e:(0:ℤ)≤P.e j:=by positivity
  rcases a with a | a
  · rcases b with b|b
    · change (OAI.NumberTheory.RankCircuits.WPrism.move ((P.pp^(a:ℤ)*P.uu^(b:ℤ))) L)≤L
      rw [zpow_natCast,zpow_natCast,shift_mul]
      exact le_trans (shift_mono _ (P.uu_le _ _)) (P.pp_le _ _)
    · change (OAI.NumberTheory.RankCircuits.WPrism.move ((P.pp^(a:ℤ)*P.uu^(-((b+1:ℕ):ℤ)))) L)≤L
      rw [zpow_neg,zpow_natCast,zpow_natCast, ← shift_le_shift (P.uu^(b+1)),
        ← shift_mul,mul_comm (P.pp^a), ← mul_assoc,mul_inv_cancel,one_mul]
      rw [← unit_scale (P.pp^a),P.pp_pow]
      exact onL.scale_box (P.pi_box (by
        change _≤(P.e j:ℤ)*a+(-((b+1:ℕ):ℤ)) at h
        rw [← sub_eq_add_neg] at h
        exact_mod_cast (le_sub_iff_add_le.mp h)))
          (P.uu_pow _)
  · change _≤(P.e j:ℤ)*(-((a+1:ℕ):ℤ))+b at h
    have b0:0≤b:=by
      rw [mul_neg] at h
      have:(0:ℤ)≤P.e j*(m:ℤ):=by positivity
      have:(0:ℤ)≤P.e j*((a+1:ℕ):ℤ):=by positivity
      omega
    lift b to ℕ using b0
    rw [zpow_negSucc,zpow_natCast, ← shift_le_shift (P.pp^(a+1)),
      ← shift_mul, ← mul_assoc,mul_inv_cancel,one_mul]
    rw [← unit_scale (P.uu^b),P.uu_pow]
    refine onL.scale_box (P.U_box ?_) (P.pp_pow _)
    rw [mul_neg] at h
    rw [mul_add, ← Int.ofNat_le,Int.natCast_add,Int.natCast_mul,Int.natCast_mul]
    omega
end OAI.NumberTheory.RankCircuits.WPrism
end
