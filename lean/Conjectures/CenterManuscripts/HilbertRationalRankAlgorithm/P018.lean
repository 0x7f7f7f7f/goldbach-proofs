import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Alphabet
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_PNT
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_Rectangle_Local_Coat
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P016
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P017
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.SetTheory.Cardinal.Arithmetic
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
namespace OAI.NumberTheory.RankCircuits.EC
open Filter Function Module
namespace Theta
variable (T:Theta) {d:ℤ}
def sample (d:ℤ) (z:Z) {ι:Type*} (u:ι→Z) :
    T.space d z →ₗ[ℂ] (ι→ℂ) where
  toFun f i:=f.val (u i)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
lemma sample_apply {z} {ι:Type*} {u:ι→Z} (f:T.space d z) (i) :
    T.sample d z u f i=f.val (u i):=rfl
instance (d z):FiniteDimensional ℂ (T.space d z):=by
  obtain ⟨s,hs⟩:=Infinite.exists_subset_card_eq Pt (d.toNat+1)
  refine FiniteDimensional.of_injective (T.sample d z (fun p:s↦p.val.up)) ?_
  intro f g h
  exact Subtype.ext ((space_sec f).ext_finset (space_sec g) s (by omega)
    (fun p hp↦⟨p.up,pr_up p,congrFun h ⟨p,hp⟩⟩))
lemma exists_sample (n:ℕ) (z:Z) (hz:n=0→pr z≠0)
    (P:Z→Prop) (hP:∀ᶠ x in generic,P x) :
    ∃ u:Fin n→Z,Bijective (T.sample n z u) ∧ ∀ i,P (u i):=by
  induction n generalizing z P with
  | zero =>
    rw [Nat.cast_zero]
    refine ⟨Fin.elim0,⟨?_,fun _↦⟨0,Subsingleton.elim ..⟩⟩,fun i↦i.elim0⟩
    intro f g _
    exact Subtype.ext (funext fun x ↦
      ((space_sec f).zero_of_nonperiod (hz rfl) x).trans
        ((space_sec g).zero_of_nonperiod (hz rfl) x).symm)
  | succ n ih =>
    obtain ⟨a,ha,haz,ha0⟩:=(hP.and ((generic_psi_ne T z).and (generic_psi_ne T 0))).exists
    have nw:pr (z - -a)≠0:=by
      rw [sub_neg_eq_add,add_comm,map_add]
      exact (T.psi_eq_zero z a).not.mp haz
    obtain ⟨u,⟨inj,surj⟩,hu⟩:=ih (z - -a) (fun _↦nw)
      (fun x↦P x∧T.psi (-a) x≠0) (hP.and (generic_psi_ne T (-a)))
    refine ⟨Fin.cons a u,⟨?_,?_⟩,Fin.cases (by simpa) (fun i↦by simpa using (hu i).1)⟩
    · rw [injective_iff_map_eq_zero]
      intro f hf
      obtain ⟨v,hv,eq⟩:=(space_sec f).divide_psi (a := -a)
        (by simpa only [sample_apply,Fin.cons_zero,Pi.zero_apply,neg_neg] using congrFun hf 0)
      rw [Nat.cast_succ,add_sub_cancel_right] at hv
      have e:(⟨v,hv⟩:T.space n (z - -a))=0:=by
        apply inj;rw [map_zero];funext i
        exact (mul_eq_zero_iff_left (hu i).2).mp (by
          simpa only [sample_apply,Fin.cons_succ,eq,Pi.zero_apply] using congrFun hf i.succ)
      exact Subtype.ext (funext fun x↦by
        rw [eq,show v x=0 from congrFun (congrArg Subtype.val e) x,mul_zero];rfl)
    · intro c
      let h:=fun x↦T.psi 0 x^n*T.psi z x
      let g:=fun x↦c 0/h a*h x
      have hg:T.Sec (n+1:ℕ) z g :=
        ((((T.sec_psi 0).pow n).mul (T.sec_psi z)).const_mul _).adjust (by simp) (by simp)
      have g0:g a=c 0:=div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero n ha0) haz)
      obtain ⟨v,hv⟩:=surj fun i↦(c i.succ - g (u i))/T.psi (-a) (u i)
      refine ⟨⟨fun x↦v.val x*T.psi (-a) x+g x,
        ((((space_sec v).mul (T.sec_psi _)).adjust (by simp) (by abel)).add hg)⟩, ?_⟩
      funext i;rw [sample_apply]
      dsimp only
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,g0,show T.psi (-a) a=0 by simp,mul_zero,zero_add]
      | succ i =>
        rw [Fin.cons_succ, ←sample_apply T v i,hv]
        dsimp only
        rw [div_mul_cancel₀ _ (hu i).2,sub_add_cancel]
lemma exists_sample' (z:Z) (hd:0≤d) (hz:d=0→pr z≠0) :
    ∃ u:Fin d.toNat→Z,Bijective (T.sample d z u):=by
  obtain ⟨u,hu,_⟩:=T.exists_sample d.toNat z (fun _↦hz (by omega)) (fun _↦True)
    (Eventually.of_forall fun _↦trivial)
  rw [Int.toNat_of_nonneg hd] at hu
  exact ⟨_,hu⟩
lemma finrank_space (z:Z) (hd:0≤d) (hz:d=0→pr z≠0) :
    (finrank ℂ (T.space d z):ℤ)=d:=by
  obtain ⟨u,hu⟩:=T.exists_sample' z hd hz
  rw [(LinearEquiv.ofBijective _ hu).finrank_eq]
  simp [hd]
lemma rr (z:Z) (hd:0<d):(finrank ℂ (T.space d z):ℤ)=d :=
  T.finrank_space z hd.le (by omega)
lemma interpolation (z:Z) (hd:0<d) :
    ∃ (u:Fin d.toNat→Z) (b:Fin d.toNat→Z→ℂ),
      (∀ i,T.Sec d z (b i)) ∧ ∀ f,T.Sec d z f → ∀ x,f x = ∑ i,f (u i)*b i x:=by
  obtain ⟨u,hu⟩:=T.exists_sample' z hd.le (by omega)
  let e:=LinearEquiv.ofBijective _ hu
  let b:=fun i↦e.symm (Pi.single i 1)
  refine ⟨u,fun i↦(b i).val,fun i↦space_sec _,fun f hf x ↦ ?_⟩
  have h:(⟨f,hf⟩:T.space d z) = ∑ i,f (u i)•b i:=by
    apply e.injective
    simp only [b,map_sum,map_smul,e.apply_symm_apply, ←Pi.single_smul,
      smul_eq_mul,mul_one,Finset.univ_sum_single]
    rfl
  simpa [Submodule.coe_sum,Finset.sum_apply] using congrArg (fun a↦a.val x) h
variable {T} {e:ℤ} {z w:Z} {s t f:Z→ℂ}
def multiply (hs:T.Sec d z s) {j:ℤ} {u:Z} (hd:d+e=j) (hz:z+w=u) :
    T.space e w →ₗ[ℂ] T.space j u where
  toFun a:=⟨_,(hs.mul (space_sec a)).adjust hd hz⟩
  map_add' _ _:=Subtype.ext <| funext fun x↦mul_add (s x) _ _
  map_smul' c _:=Subtype.ext <| funext fun x↦mul_left_comm (s x) c _
lemma pencil_trick (hs:T.Sec d z s) (ht:T.Sec d z t)
    (cover:∀ x,s x≠0∨t x≠0) (hd:0<d)
    (he:d≤e) (hne:e=d→pr w≠pr z)
    (hf:T.Sec (d+e) (z+w) f) :
    ∃ a b,T.Sec e w a∧T.Sec e w b ∧ ∀ x,f x=s x*a x+t x*b x:=by
  let row:(T.space e w×T.space e w) →ₗ[ℂ] T.space (d+e) (z+w) :=
    (multiply hs rfl rfl).coprod (multiply ht rfl rfl)
  let col:T.space (e-d) (w-z) →ₗ[ℂ] (T.space e w×T.space e w) :=
    (multiply ht (add_sub_cancel ..) (add_sub_cancel ..)).prod
      (-multiply hs (add_sub_cancel ..) (add_sub_cancel ..))
  have le:LinearMap.ker row≤LinearMap.range col:=by
    rintro ⟨a,b⟩ hab
    rw [LinearMap.mem_ker] at hab
    have eq (x):s x*a.val x+t x*b.val x=0 :=
      congrArg (fun y↦y.val x) hab
    let g:Bool→Z→ℂ:=fun i↦if i then s else t
    let h:Bool→Z→ℂ:=fun i↦if i then (fun x ↦ -b.val x) else a.val
    have hg:∀ i,T.Sec d z (g i):=by rintro (_|_);exact ht;exact hs
    have hh:∀ i,T.Sec (e-d+d) (w-z+z) (h i):=by
      rw [sub_add_cancel,sub_add_cancel]
      rintro (_|_)
      · exact space_sec a
      · exact (space_sec b).neg
    have compat:∀ i j x,h i x*g j x=h j x*g i x:=by
      rintro (_|_) (_|_) x <;> simp [h,g]
      · linear_combination eq x
      · linear_combination -eq x
    obtain ⟨v,hv,ev⟩:=sec_glue hg hh compat fun x ↦
      (cover x).elim (fun hx↦⟨true,hx⟩) (fun hx↦⟨false,hx⟩)
    refine ⟨⟨v,hv⟩,Prod.ext (Subtype.ext (funext fun x ↦ ?_)) (Subtype.ext (funext fun x ↦ ?_))⟩
    · exact (mul_comm (t x) (v x)).trans (ev false x).symm
    · change -(s x*v x)=b.val x
      rw [neg_eq_iff_eq_neg,mul_comm]
      exact (ev true x).symm
  have surj:Surjective row:=by
    rw [←LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq (row.range.finrank_le.antisymm ?_)
    have h0:=(Submodule.finrank_mono le).trans col.finrank_range_le
    have h1:=row.finrank_range_add_finrank_ker
    rw [finrank_prod] at h1
    have h2:=T.finrank_space (w-z) (sub_nonneg.mpr he) fun h↦by
      rw [map_sub]
      exact sub_ne_zero.mpr (hne (by omega))
    have h3:=T.rr w (hd.trans_le he)
    have h4:=T.rr (z+w) (show 0<d+e by omega)
    omega
  obtain ⟨⟨a,b⟩,e⟩:=surj ⟨f,hf⟩
  exact ⟨_,_,space_sec a,space_sec b,fun x↦congrArg (fun y↦y.val x) e.symm⟩
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Filter Function Module
def weights (d:ℕ):Finset ℕ:=(Finset.range (d+1)).erase 1
lemma mem_weights {d i}:i∈weights d↔i≤d∧i≠1:=by
  simp [weights,and_comm]
lemma card_weights {d} (hd:0<d):(weights d).card=d:=by
  rw [weights,Finset.card_erase_of_mem (by simpa),Finset.card_range];omega
abbrev Weight (d:ℕ) := ↥(weights d)
def xpow (i:ℕ):=(i - 3*(i % 2))/2
def ypow (i:ℕ):=i % 2
lemma weight_eq {i} (hi:i≠1):2*xpow i+3*ypow i=i:=by
  unfold xpow ypow;omega
namespace Theta
variable (T:Theta) {d:ℕ}
def mono (i:ℕ) (P:Pt):ℂ:=T.x P^xpow i*T.y P^ypow i
def mon (d i:ℕ) (u:Z):ℂ :=
  T.sigma u^(d-i)*T.X u^xpow i*T.Y u^ypow i
lemma sec_mon {i} (hi:i∈weights d):T.Sec d 0 (T.mon d i):=by
  obtain ⟨le,h⟩:=mem_weights.mp hi
  have:=weight_eq h
  exact (((T.sec_sigma.pow _).mul (T.sec_X.pow _)).mul (T.sec_Y.pow _)).adjust
    (by omega) (by simp)
lemma mon_of_ne {i} (hi:i∈weights d) {u} (hu:pr u≠0) :
    T.mon d i u=T.sigma u^d*T.mono i (pr u):=by
  obtain ⟨le,h⟩:=mem_weights.mp hi
  rw [mon,T.X_of_ne hu,T.Y_of_ne hu,mono,mul_pow,mul_pow,
      ←pow_mul,←pow_mul]
  trans T.sigma u^(d-i+(2*xpow i+3*ypow i)) *
    (T.x (pr u)^xpow i*T.y (pr u)^ypow i)
  · rw [pow_add,pow_add];ring
  · rw [weight_eq h,Nat.sub_add_cancel le]
lemma mon_top (d):T.mon d d 0=(-1)^ypow d:=by simp [mon]
lemma mon_lower {d i} (h:i<d):T.mon d i 0=0:=by
  simp [mon,show d-i≠0 by omega]
section Leading
variable {ι:Type*} (s:Finset ι) (i:ι→ℕ) (c:ι→ℂ)
lemma leading (hi:Set.InjOn i s) (h:∀ j∈s,i j≠1) (hn:∃ j∈s,c j≠0) :
    ∃ j∈s,c j≠0 ∧ ∃ f,T.Sec (i j) 0 f ∧
      f 0=c j*(-1)^ypow (i j) ∧
      ∀ u,pr u≠0→f u=T.sigma u^(i j) *
        ∑ l∈s,c l*T.mono (i l) (pr u):=by
  classical
  let t:=s.filter fun j↦c j≠0
  have nt:t.Nonempty:=by simpa [t,Finset.Nonempty]
  obtain ⟨j,hj,max⟩:=t.exists_max_image i nt
  obtain ⟨js,nj⟩:=Finset.mem_filter.mp hj
  have w (l) (hl:l∈t):i l∈weights (i j) :=
    mem_weights.mpr ⟨max _ hl,h _ (Finset.mem_filter.mp hl).1⟩
  refine ⟨j,js,nj,_,Sec.sum (s:=t) (fun l hl↦(T.sec_mon (w l hl)).const_mul (c l)),
    ?_,fun u hu ↦ ?_⟩
  · rw [Finset.sum_eq_single_of_mem j hj,mon_top]
    intro l hl ne
    rw [mon_lower _ ((max _ hl).lt_of_ne (mt (hi (Finset.mem_filter.mp hl).1 js) ne)),mul_zero]
  · rw [←Finset.sum_subset (s₁:=t) (Finset.filter_subset _ s),Finset.mul_sum]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [T.mon_of_ne (w l hl) hu,mul_left_comm]
    · intro l hl not
      have:c l=0:=by by_contra e;exact not (Finset.mem_filter.mpr ⟨hl,e⟩)
      rw [this,zero_mul]
lemma mono_indep (hi:Set.InjOn i s) (h:∀ j∈s,i j≠1)
    (eq:∀ᶠ u in generic, ∑ l∈s,c l*T.mono (i l) (pr u)=0) :
    ∀ j∈s,c j=0:=by
  by_contra! ne
  obtain ⟨j,_,nj,f,hf,f0,e⟩:=T.leading s i c hi h ne
  have fne:f 0≠0:=by simp [f0,nj]
  refine fne (congrFun (hf.ext_generic (T.sec_zero _ _) ?_) 0)
  filter_upwards [generic_ne 0,eq] with u hu he
  rw [e u hu,he,mul_zero]
end Leading
def monMap (d:ℕ):(Weight d→ℂ) →ₗ[ℂ] T.space d 0 where
  toFun c:=⟨_,Sec.sum (s:=Finset.univ) (fun i _↦(T.sec_mon i.property).const_mul (c i))⟩
  map_add' a b:=Subtype.ext (funext fun u↦by simp [add_mul,Finset.sum_add_distrib])
  map_smul' c a:=Subtype.ext (funext fun u↦by simp [Finset.mul_sum,mul_assoc])
lemma monMap_apply (c:Weight d→ℂ) (u) :
    (T.monMap d c).val u = ∑ i,c i*T.mon d i u:=rfl
lemma sum_mon_of_ne (c:Weight d→ℂ) {u} (hu:pr u≠0) :
    (∑ i,c i*T.mon d i u)=T.sigma u^d * ∑ i,c i*T.mono i (pr u):=by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _↦by rw [T.mon_of_ne i.property hu,mul_left_comm]
lemma monMap_bijective (d):Bijective (T.monMap d):=by
  have inj:Injective (T.monMap d):=by
    rw [injective_iff_map_eq_zero]
    intro c e
    funext j
    refine T.mono_indep Finset.univ Subtype.val c Subtype.val_injective.injOn
      (fun i _↦(mem_weights.mp i.property).2) ?_ j (Finset.mem_univ _)
    filter_upwards [generic_ne 0] with u hu
    have h:(T.monMap d c).val u=0:=by rw [e];rfl
    rw [monMap_apply,T.sum_mon_of_ne _ hu] at h
    exact (mul_eq_zero.mp h).resolve_left (by simp [hu])
  refine ⟨inj,?_⟩
  rcases Nat.eq_zero_or_pos d with rfl|pos
  · intro f
    let i:Weight 0:=⟨0,by simp [mem_weights]⟩
    refine ⟨Pi.single i (f.val 0),Subtype.ext (funext fun u ↦ ?_)⟩
    rw [monMap_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have h:T.Sec 0 0 f.val:=f.property
      rw [Pi.single_eq_same,h.constant 0 u]
      simp [i,mon,xpow,ypow]
    · intro j _ ne
      simp [ne]
  · refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj
    have h:=T.rr 0 (show (0:ℤ)<d by omega)
    simp [Weight,card_weights pos]
    omega
def coeff (d:ℕ):T.space d 0 ≃ₗ[ℂ] (Weight d→ℂ) :=
  (LinearEquiv.ofBijective _ (T.monMap_bijective d)).symm
lemma coeff_expansion (f:T.space d 0) (u) :
    f.val u = ∑ i,T.coeff d f i*T.mon d i u :=
  congrArg (fun x↦x.val u) ((T.coeff d).symm_apply_apply f).symm
lemma Sec.expansion {T:Theta} {f} (hf:T.Sec d 0 f) :
    ∃ c:Weight d→ℂ, ∀ u,f u = ∑ i,c i*T.mon d i u:=⟨_,T.coeff_expansion ⟨f,hf⟩⟩
end Theta
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
namespace World
end World
namespace Geo
variable (E:Geo) (w:World) {d:ℕ}
section
end
variable (c:Weight d→ℂ)
def probeSum (P) := ∑ i,c i*E.T.mono i P
def partSet (d k:ℕ):Finset (Weight d) :=
  Finset.univ.filter (fun i↦ypow i=k)
def part (k:ℕ) (x:ℂ) := ∑ i∈partSet d k,c i*x^xpow i
open Filter Topology
lemma mon_bound {i} (hi:i∈weights d) (x) :
    w.v (E.T.mon d i x)≤E.slack w^(2*d)*E.weight w d 0 x:=by
  let B:=E.slack w^2*Real.exp (E.logN w (pr x))
  have a:w.v (E.T.sigma x)≤B:=by
    rw [E.metric]
    exact mul_le_mul_of_nonneg_right ((E.delta_le ..).trans (le_self_pow₀ (E.one_le_slack w) (by decide:2≠0))) (Real.exp_pos _).le
  have b:w.v (E.T.X x)≤B^2:=by
    have h:=E.X_bounds w x
    dsimp only at h
    unfold B
    rw [mul_pow,←pow_mul,←Real.exp_nat_mul]
    norm_num
    exact (le_max_right _ _).trans (h.2.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (E.one_le_slack w) (by decide:4≠0)) (Real.exp_pos _).le))
  have c:w.v (E.T.Y x)≤B^3:=by
    unfold B
    rw [mul_pow,←pow_mul,←Real.exp_nat_mul]
    norm_num
    exact (E.Y_bound w x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (E.one_le_slack w) (by decide:5≤6)) (Real.exp_pos _).le)
  rw [weight_zero,Int.cast_natCast,Real.exp_nat_mul,pow_mul,←mul_pow,
    Theta.mon,map_mul,map_mul,map_pow,map_pow,map_pow]
  change _≤B^d
  have hB:0≤B:=by unfold B;positivity
  calc
    _≤B^(d-i)*(B^2)^xpow i*(B^3)^ypow i:=by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (w.v.nonneg _) a _)
        (pow_le_pow_left₀ (w.v.nonneg _) b _) (pow_nonneg (w.v.nonneg _) _) (pow_nonneg hB _))
        (pow_le_pow_left₀ (w.v.nonneg _) c _) (pow_nonneg (w.v.nonneg _) _) (by positivity)
    _=B^d:=by
      rw [mul_assoc,←pow_mul,←pow_mul,←pow_add,weight_eq (mem_weights.mp hi).2,
        ←pow_add,Nat.sub_add_cancel (mem_weights.mp hi).1]
end Geo
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Model
variable (E:Model) {p:Nat.Primes}
lemma disc_ne:discriminant E.a E.b≠0:=mul_ne_zero (by decide:(-16:ℤ)≠0) E.disc
namespace Good
variable {E}
lemma not_dvd (h:E.Good p):¬(p.val:ℤ) ∣ discriminant E.a E.b:=by
  have pr:Prime (p.val:ℤ):=Nat.prime_iff_prime_int.mp p.prop
  intro d
  have e:(p.val:ℤ) ∣ (2:ℤ)^4:=dvd_neg.mp ((pr.dvd_or_dvd d).resolve_right h.2)
  have n:=Int.le_of_dvd (by decide:(0:ℤ)<2) (pr.dvd_of_dvd_pow e)
  have:=h.1
  omega
lemma unit (h:E.Good p) (e:ℂ ≃+* Cp p) :
    (World.fin e).v (discriminant E.a E.b)=1:=(World.v_int_unit ..).mpr h.not_dvd
lemma smooth (h:E.Good p) (F:Type*) [Field F] [CharP F p.val] :
    Smooth E.a E.b F :=
  mt (CharP.intCast_eq_zero_iff F p.val _).mp h.not_dvd
end Good
end OAI.NumberTheory.RankCircuits.EC.Model
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Model
variable (E:Model) (w:World)
section
variable [Mist.Ultra (World.v w)]
private lemma fm_add_le (x y:ℂ):w.v (x+y) ≤ max (w.v x) (w.v y):=by
  simpa only [World.loss_ultra w 2,one_mul] using w.v_add x y
private lemma fm_sub_le (x y:ℂ):w.v (x-y) ≤ max (w.v x) (w.v y):=by
  simpa only [World.loss_ultra w 2,one_mul] using w.v_sub x y
private lemma fm_scale (r:ℝ) (hr:0<r) (k:ℕ) (a:ℝ)
    (e:r^k*max 1 a=1):max 1 a=r⁻¹^k:=by
  rw [inv_pow,inv_eq_one_div]
  exact (eq_div_iff (pow_ne_zero k hr.ne')).mpr (by simpa only [mul_comm] using e)
private lemma fm_xmax {P} (hp:P≠0) :
    max 1 (w.v (E.T.x P))=(E.rho w P)⁻¹^2 :=
  fm_scale (E.rho w P) (E.rho_pos w hp) 2 _ (E.rho_x w hp)
private lemma fm_ymax {P} (hp:P≠0) :
    max 1 (w.v (E.T.y P))=(E.rho w P)⁻¹^3 :=
  fm_scale (E.rho w P) (E.rho_pos w hp) 3 _ (E.rho_y w hp)
private lemma fm_mul_max_le (a b c e:ℝ) (hab:a*b≤e) (hac:a*c≤e) :
    a*max b c≤e:=by
  rcases le_total b c with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]
private lemma fm_inv_cancel_le (a r e:ℝ) (hr:0<r)
    (h:a*r⁻¹≤e):a≤e*r :=
  (div_le_iff₀ hr).mp (by simpa only [div_eq_mul_inv] using h)
private lemma fm_pow_cancel (r:ℝ) (hr:r≠0) (k:ℕ) :
    r^k*r⁻¹^k=1:=by
  rw [←mul_pow,mul_inv_cancel₀ hr,one_pow]
lemma slope_norm {P Q} (hp:P≠0) (hq:Q≠0) (hn:P+Q≠0) (eq:E.rho w P=E.rho w Q) :
    (E.rho w (P+Q))⁻¹=max (E.rho w P)⁻¹ (w.v (E.T.slope P Q)):=by
  have r:=E.rho_pos w hp
  have s:=E.rho_pos w hn
  have hsr:E.rho w (P+Q)≤E.rho w P:=by simpa only [←eq,max_self] using E.rho_ultra w P Q
  have hri:(E.rho w P)⁻¹≤(E.rho w (P+Q))⁻¹:=inv_anti₀ s hsr
  have hri2:=pow_le_pow_left₀ (inv_nonneg.mpr r.le) hri 2
  have xp:w.v (E.T.x P)≤(E.rho w P)⁻¹^2:=(le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have xq:w.v (E.T.x Q)≤(E.rho w P)⁻¹^2:=(le_max_right _ _).trans_eq ((E.fm_xmax w hq).trans (by rw [eq]))
  have xs:w.v (E.T.x (P+Q))≤(E.rho w (P+Q))⁻¹^2:=(le_max_right _ _).trans_eq (E.fm_xmax w hn)
  have one:1≤(E.rho w P)⁻¹^2:=(le_max_left _ _).trans_eq (E.fm_xmax w hp)
  have em:E.T.slope P Q ^2=E.T.x (P+Q)+E.T.x P+E.T.x Q:=by
    linear_combination -(E.chord hp hq hn).sum
  have hm:w.v (E.T.slope P Q)^2≤(E.rho w (P+Q))⁻¹^2:=by
    rw [←map_pow,em]
    exact (fm_add_le w _ _).trans (max_le
      ((fm_add_le w _ _).trans (max_le xs (xp.trans hri2))) (xq.trans hri2))
  have hslope:w.v (E.T.slope P Q)≤(E.rho w (P+Q))⁻¹:=by
    by_contra! h
    exact (not_lt_of_ge hm) (pow_lt_pow_left₀ h (inv_nonneg.mpr s.le) (by decide:2≠0))
  have hh:w.v (E.T.x (P+Q)) ≤ max ((E.rho w P)⁻¹^2) (w.v (E.T.slope P Q)^2):=by
    rw [(E.chord hp hq hn).sum]
    exact (fm_sub_le w _ _).trans (max_le
      ((fm_sub_le w _ _).trans (max_le
        (by rw [map_pow];exact le_max_right _ _) (xp.trans (le_max_left _ _))))
      (xq.trans (le_max_left _ _)))
  have H:(E.rho w (P+Q))⁻¹^2 ≤ max ((E.rho w P)⁻¹^2) (w.v (E.T.slope P Q)^2):=by
    rw [←E.fm_xmax w hn]
    exact max_le (one.trans (le_max_left _ _)) hh
  apply le_antisymm ?_ (max_le hri hslope)
  by_contra! h
  have h1:(E.rho w P)⁻¹<(E.rho w (P+Q))⁻¹:=(le_max_left _ _).trans_lt h
  have h2:w.v (E.T.slope P Q)<(E.rho w (P+Q))⁻¹:=(le_max_right _ _).trans_lt h
  exact (not_lt_of_ge H) (max_lt
    (pow_lt_pow_left₀ h1 (inv_nonneg.mpr r.le) (by decide:2≠0))
    (pow_lt_pow_left₀ h2 (w.v.nonneg _) (by decide:2≠0)))
lemma dx_mul {P Q} (hp:P≠0) (hq:Q≠0) (hn:P+Q≠0) (eq:E.rho w P=E.rho w Q) :
    w.v (E.T.x P - E.T.x Q)*E.rho w P^3≤E.rho w (P+Q) ∧
    w.v (E.T.y P+E.T.y Q)*E.rho w P^4≤E.rho w (P+Q):=by
  let r:=E.rho w P
  let m:=w.v (E.T.slope P Q)
  have hr:0<r:=E.rho_pos w hp
  have hs:=E.rho_pos w hn
  have xp:w.v (E.T.x P)≤r⁻¹^2:=(le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have xq:w.v (E.T.x Q)≤r⁻¹^2:=(le_max_right _ _).trans_eq ((E.fm_xmax w hq).trans (by rw [← eq]))
  have yp:w.v (E.T.y P)≤r⁻¹^3:=(le_max_right _ _).trans_eq (E.fm_ymax w hp)
  have yq:w.v (E.T.y Q)≤r⁻¹^3:=(le_max_right _ _).trans_eq ((E.fm_ymax w hq).trans (by rw [← eq]))
  have rone:1≤r⁻¹:=by
    exact (one_le_inv₀ hr).mpr (E.rho_le_one w P)
  have one4:1≤r⁻¹^4:=by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one rone 4
  have hx:w.v (E.T.x P - E.T.x Q)≤r⁻¹^2:=(fm_sub_le w _ _).trans (max_le xp xq)
  have hy:w.v (E.T.y P+E.T.y Q)≤r⁻¹^3:=(fm_add_le w _ _).trans (max_le yp yq)
  have c:=E.chord hp hq hn
  have es:m*w.v (E.T.x P - E.T.x Q)=w.v (E.T.y P - E.T.y Q):=by
    simpa only [m,map_mul] using congrArg w.v c.slope
  have ed:m*w.v (E.T.y P+E.T.y Q)=w.v (E.T.x P^2+E.T.x P*E.T.x Q+E.T.x Q^2+E.a):=by
    simpa only [m,map_mul] using congrArg w.v c.dual
  have hys:m*w.v (E.T.x P - E.T.x Q)≤r⁻¹^3:=es.le.trans
    ((fm_sub_le w _ _).trans (max_le yp yq))
  have h4 (a b:ℝ) (ha:0≤a) (hb:0≤b)
      (ha':a≤r⁻¹^2) (hb':b≤r⁻¹^2):a*b≤r⁻¹^4:=by
    calc
      a*b≤r⁻¹^2*r⁻¹^2:=mul_le_mul ha' hb' hb (by positivity)
      _=_:=by ring
  have ha:w.v (E.a:ℂ)≤1:=Mist.Ultra.int w.v _
  have hxd:m*w.v (E.T.y P+E.T.y Q)≤r⁻¹^4:=by
    rw [ed]
    exact (fm_add_le w _ _).trans (max_le
      ((fm_add_le w _ _).trans (max_le
        ((fm_add_le w _ _).trans (max_le
          (by rw [map_pow,sq];exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xp xp)
          (by rw [map_mul];exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xp xq)))
        (by rw [map_pow,sq];exact h4 _ _ (w.v.nonneg _) (w.v.nonneg _) xq xq)))
      (ha.trans one4))
  have mx:(E.rho w (P+Q))⁻¹=max r⁻¹ m:=E.slope_norm w hp hq hn eq
  have pair (a:ℝ) (k:ℕ) (h:a≤r⁻¹^k) (hm:m*a≤r⁻¹^(k+1)) :
      a*r^(k+1)≤E.rho w (P+Q):=by
    rw [← one_mul (E.rho w (P+Q))];apply fm_inv_cancel_le _ _ _ hs
    rw [mx]
    apply fm_mul_max_le
    · calc
        a*r^(k+1)*r⁻¹=a*r^k:=by rw [pow_succ];field_simp [hr.ne']
        _≤r⁻¹^k*r^k:=mul_le_mul_of_nonneg_right h (by positivity)
        _=1:=by rw [mul_comm,fm_pow_cancel r hr.ne' k]
    · calc
        a*r^(k+1)*m=(m*a)*r^(k+1):=by ring
        _≤r⁻¹^(k+1)*r^(k+1):=mul_le_mul_of_nonneg_right hm (by positivity)
        _=1:=by rw [mul_comm,fm_pow_cancel r hr.ne' (k+1)]
  exact ⟨pair _ 2 hx hys,pair _ 3 hy hxd⟩
private lemma fm_rho_add_right {P Q:Pt} (h:E.rho w P<E.rho w Q):E.rho w (P+Q)=E.rho w Q:=by
  have upper:=E.rho_ultra w P Q
  rw [max_eq_right h.le] at upper
  have lower:=E.rho_ultra w (-P) (P+Q)
  rw [neg_add_cancel_left,rho_neg] at lower
  exact le_antisymm upper (by
    rcases le_total (E.rho w P) (E.rho w (P+Q)) with hh|hh
    · simpa only [max_eq_right hh] using lower
    · rw [max_eq_left hh] at lower
      exact (not_lt_of_ge lower h).elim)
lemma chordal_upper {P Q} (hp:P≠0) (hq:Q≠0) (h1:P+Q≠0) (h2:P-Q≠0) :
    w.v (E.T.x P - E.T.x Q)*E.rho w P^2*E.rho w Q^2≤E.rho w (P+Q)*E.rho w (P-Q):=by
  have ltcase (P Q:Pt) (hp:P≠0) (hq:Q≠0) (h:E.rho w P<E.rho w Q) :
      w.v (E.T.x P - E.T.x Q)*E.rho w P^2*E.rho w Q^2≤E.rho w (P+Q)*E.rho w (P-Q):=by
    have hn:E.rho w (P-Q)=E.rho w Q:=by
      simpa [←sub_eq_add_neg] using E.fm_rho_add_right w (P:=P) (Q := -Q)
        (by simpa using h)
    rw [E.fm_rho_add_right w h,hn]
    have hi:=inv_anti₀ (E.rho_pos w hp) h.le
    have hi2:=pow_le_pow_left₀ (inv_nonneg.mpr (E.rho_nonneg w Q)) hi 2
    have hx:w.v (E.T.x P - E.T.x Q)≤(E.rho w P)⁻¹^2:=(fm_sub_le w _ _).trans
      (max_le ((le_max_right _ _).trans_eq (E.fm_xmax w hp))
        (((le_max_right _ _).trans_eq (E.fm_xmax w hq)).trans hi2))
    calc
      _≤((E.rho w P)⁻¹^2*E.rho w P^2)*E.rho w Q^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)
      _=_:=by rw [mul_comm ((E.rho w P)⁻¹^2),fm_pow_cancel (E.rho w P) (E.rho_pos w hp).ne' 2,one_mul];ring
  rcases lt_trichotomy (E.rho w P) (E.rho w Q) with h|eq|h
  · exact ltcase P Q hp hq h
  · let r:=E.rho w P
    have hr:0<r:=E.rho_pos w hp
    have hs:=E.rho_pos w h1
    have h2':P + -Q≠0:=by rwa [←sub_eq_add_neg]
    obtain ⟨dx,dy⟩:=E.dx_mul w hp (neg_ne_zero.mpr hq) h2' (by simpa)
    rw [Theta.x_neg,←sub_eq_add_neg] at dx
    rw [Theta.y_neg,←sub_eq_add_neg,←sub_eq_add_neg] at dy
    have es:w.v (E.T.slope P Q)*w.v (E.T.x P-E.T.x Q)=w.v (E.T.y P-E.T.y Q):=by
      simpa only [map_mul] using congrArg w.v (E.chord hp hq h1).slope
    have hA:(w.v (E.T.x P-E.T.x Q)*r^4)*(E.rho w (P+Q))⁻¹≤E.rho w (P-Q):=by
      rw [E.slope_norm w hp hq h1 eq]
      apply fm_mul_max_le
      · calc
          _=w.v (E.T.x P-E.T.x Q)*r^3:=by change _*r⁻¹=_;field_simp [hr.ne']
          _≤_:=dx
      · calc
          _=(w.v (E.T.slope P Q)*w.v (E.T.x P-E.T.x Q))*r^4:=by ring
          _≤_:=by rw [es];exact dy
    calc
      _=w.v (E.T.x P-E.T.x Q)*r^4:=by
        change w.v (E.T.x P-E.T.x Q)*E.rho w P^2*E.rho w Q^2=w.v (E.T.x P-E.T.x Q)*E.rho w P^4
        rw [←eq];ring
      _≤_:=by simpa only [mul_comm] using fm_inv_cancel_le _ _ _ hs hA
  · have hh:=ltcase Q P hq hp h
    rw [←neg_sub (E.T.x P),w.v.map_neg,add_comm Q P,E.rho_sub_swap w Q P] at hh
    calc
      _=w.v (E.T.x P-E.T.x Q)*E.rho w Q^2*E.rho w P^2:=by ring
      _≤_:=hh
def correction (P) :=
  max (w.v (3*E.T.x P^2+E.a)*E.rho w P^4) (w.v (2*E.T.y P)*E.rho w P^3)
private lemma fm_v_three (P:Pt) (hp:P≠0) :
    w.v (3*E.T.x P^2+E.a)≤(E.rho w P)⁻¹^4:=by
  let r:=E.rho w P
  have hr:0<r:=E.rho_pos w hp
  have xp:w.v (E.T.x P)≤r⁻¹^2:=(le_max_right _ _).trans_eq (E.fm_xmax w hp)
  have rone:1≤r⁻¹:=(one_le_inv₀ hr).mpr (E.rho_le_one w P)
  have one4:1≤r⁻¹^4:=by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one rone 4
  have h3:w.v (3:ℂ)≤1:=Mist.Ultra.num w.v 3
  have ha:w.v (E.a:ℂ)≤1:=Mist.Ultra.int w.v _
  have hx:w.v (3*E.T.x P^2)≤r⁻¹^4:=by
    rw [map_mul,map_pow]
    calc
      _≤1*(r⁻¹^2)^2:=mul_le_mul h3
        (pow_le_pow_left₀ (w.v.nonneg _) xp 2) (by positivity) zero_le_one
      _=_:=by ring
  exact (fm_add_le w _ _).trans (max_le hx (ha.trans one4))
private lemma fm_v_two (P:Pt) (hp:P≠0) :
    w.v (2*E.T.y P)≤(E.rho w P)⁻¹^3:=by
  have h2:w.v (2:ℂ)≤1:=Mist.Ultra.num w.v 2
  rw [map_mul]
  calc
    _≤1*((E.rho w P)⁻¹^3):=mul_le_mul h2
      ((le_max_right _ _).trans_eq (E.fm_ymax w hp)) (w.v.nonneg _) zero_le_one
    _=_:=one_mul _
lemma correction_upper {P} (hp:P≠0):E.correction w P≤1:=by
  unfold correction
  refine max_le ?_ ?_
  · calc
      _≤(E.rho w P)⁻¹^4*E.rho w P^4:=mul_le_mul_of_nonneg_right (E.fm_v_three w P hp) (by positivity)
      _=1:=by rw [mul_comm,fm_pow_cancel _ (E.rho_pos w hp).ne' 4]
  · calc
      _≤(E.rho w P)⁻¹^3*E.rho w P^3:=mul_le_mul_of_nonneg_right (E.fm_v_two w P hp) (pow_nonneg (E.rho_nonneg w P) 3)
      _=1:=by rw [mul_comm,fm_pow_cancel _ (E.rho_pos w hp).ne' 3]
private lemma fm_add_eq_left {x y:ℂ} (h:w.v y<w.v x) :
    w.v (x+y)=w.v x:=by
  have u:=fm_add_le w x y
  rw [max_eq_left h.le] at u
  have l:=fm_sub_le w (x+y) y
  rw [add_sub_cancel_right] at l
  exact le_antisymm u (by
    rcases le_total (w.v y) (w.v (x+y)) with hh|hh
    · simpa only [max_eq_left hh] using l
    · rw [max_eq_right hh] at l
      exact (not_lt_of_ge l h).elim)
lemma correction_exact {P} (hp:P≠0) (small:E.rho w P<1):E.correction w P=1:=by
  have hr:=E.rho_pos w hp
  have ri:1<(E.rho w P)⁻¹:=(one_lt_inv₀ hr).mpr small
  have one2:1<(E.rho w P)⁻¹^2:=by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide:2≠0)
  have one3:1<(E.rho w P)⁻¹^3:=by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide:3≠0)
  have one4:1<(E.rho w P)⁻¹^4:=by
    simpa only [one_pow] using pow_lt_pow_left₀ ri zero_le_one (by decide:4≠0)
  have hx:w.v (E.T.x P)=(E.rho w P)⁻¹^2:=by
    have e:=E.fm_xmax w hp
    rcases le_total 1 (w.v (E.T.x P)) with h|h
    · rwa [max_eq_right h] at e
    · rw [max_eq_left h] at e
      exact (ne_of_lt one2 e).elim
  have hy:w.v (E.T.y P)=(E.rho w P)⁻¹^3:=by
    have e:=E.fm_ymax w hp
    rcases le_total 1 (w.v (E.T.y P)) with h|h
    · rwa [max_eq_right h] at e
    · rw [max_eq_left h] at e
      exact (ne_of_lt one3 e).elim
  have h2:w.v (2:ℂ)≤1:=Mist.Ultra.num w.v 2
  have h3:w.v (3:ℂ)≤1:=Mist.Ultra.num w.v 3
  apply le_antisymm (E.correction_upper w hp)
  unfold correction
  rcases eq_or_lt_of_le h2 with h2|h2
  · have hh:w.v (2*E.T.y P)*E.rho w P^3=1:=by
      rw [map_mul,h2,one_mul,hy,mul_comm,fm_pow_cancel _ hr.ne' 3]
    exact hh.ge.trans (le_max_right _ _)
  · have he:=fm_sub_le w (3:ℂ) 2
    rw [show (3:ℂ)-2=1 by norm_num,map_one] at he
    have h3':w.v (3:ℂ)=1:=le_antisymm h3 (by
      rcases le_total (w.v (2:ℂ)) (w.v (3:ℂ)) with h|h
      · simpa only [max_eq_left h] using he
      · rw [max_eq_right h] at he
        exact (not_lt_of_ge he h2).elim)
    have hvx:w.v (3*E.T.x P^2)=(E.rho w P)⁻¹^4:=by rw [map_mul,map_pow,h3',one_mul,hx];ring
    have ha:w.v (E.a:ℂ)≤1:=Mist.Ultra.int w.v _
    have hv:w.v (E.a:ℂ)<w.v (3*E.T.x P^2):=by rw [hvx];exact ha.trans_lt one4
    have h:=fm_add_eq_left w hv
    have hh:w.v (3*E.T.x P^2+E.a)*E.rho w P^4=1:=by
      rw [h,hvx,mul_comm,fm_pow_cancel _ hr.ne' 4]
    exact hh.ge.trans (le_max_left _ _)
lemma correction_lower {P} (hp:P≠0):w.v ((discriminant E.a E.b):ℂ)≤E.correction w P:=by
  rcases lt_or_eq_of_le (E.rho_le_one w P) with small|big
  · rw [E.correction_exact w hp small]
    exact Mist.Ultra.int w.v _
  · have hc:=E.correction_upper w hp
    have hnon:0≤E.correction w P:=by
      unfold correction
      exact (mul_nonneg (w.v.nonneg _) (pow_nonneg (E.rho_nonneg w P) 4)).trans (le_max_left _ _)
    have hj:=E.jac w big
    have he:E.correction w P =
        max (w.v (3*E.T.x P^2+E.a)) (w.v (2*E.T.y P)):=by simp only [correction,big,one_pow,mul_one]
    rw [←he] at hj
    exact hj.trans (by nlinarith [mul_nonneg hnon (sub_nonneg.mpr hc)])
lemma correction_of_ne {P} (hp:P≠0) (hn:P+P≠0) :
    E.correction w P*E.rho w (P+P)=w.v (2*E.T.y P)*E.rho w P^4:=by
  have dual:E.T.slope P P*(2*E.T.y P)=3*E.T.x P^2+E.a:=by
    linear_combination (E.chord hp hp hn).dual
  have ed:=congrArg w.v dual
  rw [map_mul] at ed
  let a:=w.v (2*E.T.y P)*E.rho w P^4
  let r:=E.rho w P
  have hr:0<r:=E.rho_pos w hp
  have ha:0≤a:=mul_nonneg (w.v.nonneg _) (pow_nonneg hr.le 4)
  have hs:=E.rho_pos w hn
  have eq:E.correction w P=a*max r⁻¹ (w.v (E.T.slope P P)):=by
    unfold correction
    rw [←ed]
    have ex:w.v (E.T.slope P P)*w.v (2*E.T.y P)*E.rho w P^4=a*w.v (E.T.slope P P):=by unfold a;ring
    have ey:w.v (2*E.T.y P)*E.rho w P^3=a*r⁻¹:=by unfold a r;field_simp [hr.ne']
    rw [ex,ey,←mul_max_of_nonneg _ _ ha,max_comm]
  rw [eq,←E.slope_norm w hp hp hn rfl,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]
end
def raw (P:Pt):=Real.log (w.v (E.T.sigma P.up)/E.rho w P)
@[simp] lemma raw_zero:E.raw w 0=0:=by simp [raw]
@[simp] lemma raw_neg (P):E.raw w (-P)=E.raw w P:=by
  rw [raw,E.v_sigma_congr w (show pr (-P).up=pr (-P.up) by simp),Theta.sigma_neg]
  simp [raw]
lemma sigma_raw {P:Pt} {z} (hz:pr z=P) :
    w.v (E.T.sigma z)=E.rho w P*Real.exp (E.raw w P):=by
  rw [raw,E.v_sigma_congr w ((pr_up P).trans hz.symm)]
  rcases eq_or_ne P 0 with rfl|hp
  · rw [(E.T.sigma_eq_zero _).mpr hz,map_zero,rho_zero,zero_mul]
  · have hn:E.T.sigma z≠0:=by rw [Ne,Theta.sigma_eq_zero,hz];exact hp
    have hpos:0<w.v (E.T.sigma z) :=
      lt_of_le_of_ne (w.v.nonneg _) (Ne.symm (fun h↦hn ((w.v.eq_zero).mp h)))
    rw [Real.exp_log (div_pos hpos (E.rho_pos w hp))]
    field_simp [(E.rho_pos w hp).ne']
section
variable [Mist.Ultra (World.v w)]
lemma raw_double {P} (hp:P≠0) :
    Real.exp (E.raw w (P+P) - 4*E.raw w P)=E.correction w P:=by
  have s:=E.sigma_raw w (pr_up P)
  have hz:pr (P.up+P.up)=P+P:=by simp
  rw [Real.exp_sub,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  apply (div_eq_iff (pow_ne_zero 4 (Real.exp_pos _).ne')).mpr
  rcases ne_or_eq (P+P) 0 with hn|h
  · have q:=E.sigma_raw w hz
    rw [Theta.sigma_double,pr_up,map_mul,show (-2:ℂ)*E.T.y P = -(2*E.T.y P) by ring,
      w.v.map_neg,map_pow,s] at q
    have hc:=E.correction_of_ne w hp hn
    apply mul_left_cancel₀ (E.rho_pos w hn).ne'
    calc
      _=w.v (2*E.T.y P)*(E.rho w P*Real.exp (E.raw w P))^4:=q.symm
      _=(w.v (2*E.T.y P)*E.rho w P^4)*Real.exp (E.raw w P)^4:=by ring
      _=_:=by rw [←hc];ring
  · have q:=w.v_eps (hz.trans h)
    rw [E.T.eps_double (by simpa) (by simpa),pr_up,E.fits.A,map_mul,w.v.map_neg,map_pow,s] at q
    rw [h,raw_zero,Real.exp_zero,correction,(E.T.y_eq_zero _).mpr h,mul_zero,map_zero,zero_mul]
    have hc:0≤w.v (3*E.T.x P^2+E.a)*E.rho w P^4 :=
      mul_nonneg (w.v.nonneg _) (pow_nonneg (E.rho_nonneg w P) 4)
    rw [max_eq_left hc]
    calc
      _=w.v (3*E.T.x P^2+E.a)*(E.rho w P*Real.exp (E.raw w P))^4:=q.symm
      _=_:=by ring
lemma raw_le_double (P):E.raw w (P+P)≤4*E.raw w P:=by
  rcases eq_or_ne P 0 with rfl|ne
  · simp
  have h:Real.exp (E.raw w (P+P)-4*E.raw w P)≤Real.exp 0:=by
    rw [E.raw_double w ne,Real.exp_zero]
    exact E.correction_upper w ne
  have hh:=Real.exp_le_exp.mp h
  linarith
lemma raw_add (P Q):E.raw w (P+Q)+E.raw w (P-Q)≤2*(E.raw w P+E.raw w Q):=by
  rcases eq_or_ne P 0 with rfl|hp
  · simp;linarith
  rcases eq_or_ne Q 0 with rfl|hq
  · simp;linarith
  rcases eq_or_ne (P+Q) 0 with h|h1
  · rw [h,eq_neg_of_add_eq_zero_right h,sub_neg_eq_add,raw_zero,raw_neg]
    linarith [E.raw_le_double w P]
  rcases eq_or_ne (P-Q) 0 with h|h2
  · rw [h,sub_eq_zero.mp h,raw_zero]
    linarith [E.raw_le_double w Q]
  have a:=congrArg w.v (E.T.add_sigma' (u:=P.up) (v:=Q.up) (by simpa) (by simpa))
  rw [map_mul,map_mul w.v _ (_-_),map_mul w.v (_^_),map_pow,map_pow,
    E.sigma_raw w (pr_up P),E.sigma_raw w (pr_up Q),
    E.sigma_raw w (show pr (P.up+Q.up)=P+Q by simp),
    E.sigma_raw w (show pr (P.up-Q.up)=P-Q by simp),
    pr_up,pr_up,←neg_sub (E.T.x P),AbsoluteValue.map_neg] at a
  have ch:=E.chordal_upper w hp hq h1 h2
  have hh:E.rho w (P+Q)*E.rho w (P-Q)*(Real.exp (E.raw w (P+Q))*Real.exp (E.raw w (P-Q))) ≤
      E.rho w (P+Q)*E.rho w (P-Q)*(Real.exp (E.raw w P)^2*Real.exp (E.raw w Q)^2):=by
    calc
      _=(E.rho w (P+Q)*Real.exp (E.raw w (P+Q)))*(E.rho w (P-Q)*Real.exp (E.raw w (P-Q))):=by ring
      _=(E.rho w P*Real.exp (E.raw w P))^2*(E.rho w Q*Real.exp (E.raw w Q))^2*w.v (E.T.x P-E.T.x Q):=a
      _=(w.v (E.T.x P-E.T.x Q)*E.rho w P^2*E.rho w Q^2) *
          (Real.exp (E.raw w P)^2*Real.exp (E.raw w Q)^2):=by ring
      _≤_:=mul_le_mul_of_nonneg_right ch (by positivity)
  have he:=le_of_mul_le_mul_left hh (mul_pos (E.rho_pos w h1) (E.rho_pos w h2))
  have e:Real.exp (E.raw w (P+Q)+E.raw w (P-Q))≤Real.exp (2*(E.raw w P+E.raw w Q)):=by
    rw [Real.exp_add,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,mul_pow]
    exact he
  exact Real.exp_le_exp.mp e
omit [Mist.Ultra w.v] in
lemma exact_or (P) (hex:E.ExactAt w P):E.rho w P<1∨w.v ((discriminant E.a E.b):ℂ)=1:=by
  cases w with
  | inf=>exact hex.elim
  | fin=>exact hex.elim (fun h ↦ .inr (Good.unit h _)) Or.inl
lemma finite_metric:∃ q D,E.MetricAt w (|((discriminant E.a E.b):ℝ)|^2) q D:=by
  let safe (P):=E.rho w P<1∨w.v ((discriminant E.a E.b):ℂ)=1
  obtain ⟨one,low,-⟩:=w.v_int_both _ E.disc_ne
  have stable (P):safe P→safe (P+P):=by
    intro h
    rcases h with h|h
    · left
      have e:=E.rho_ultra w P P
      rw [max_self] at e
      exact e.trans_lt h
    · exact Or.inr h
  have sharp (P) (hs:safe P):E.raw w (P+P)=4*E.raw w P:=by
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have corr:E.correction w P=1:=hs.elim (E.correction_exact w hp)
      (fun h↦le_antisymm (E.correction_upper w hp) (h.ge.trans (E.correction_lower w hp)))
    have he:=E.raw_double w hp
    rw [corr,←Real.exp_zero] at he
    have e:=Real.exp_injective he
    linarith
  have blog:0≤Real.log |((discriminant E.a E.b):ℝ)| := Real.log_nonneg one
  have lo (P):4*E.raw w P - Real.log |((discriminant E.a E.b):ℝ)| ≤ E.raw w (P+P):=by
    rcases eq_or_ne P 0 with rfl|hp
    · simp only [zero_add,raw_zero,mul_zero];linarith
    have ha:0 < |((discriminant E.a E.b):ℝ)| := zero_lt_one.trans_le one
    have h:Real.exp (- Real.log |((discriminant E.a E.b):ℝ)|)≤Real.exp (E.raw w (P+P)-4*E.raw w P):=by
      rw [Real.exp_neg,Real.exp_log ha,E.raw_double w hp]
      exact low.trans (E.correction_lower w hp)
    have he:=Real.exp_le_exp.mp h
    linarith
  obtain ⟨q,quad,b,ex⟩:=Quadratic.exists_of_upper (E.raw_zero w) (E.raw_add w)
    safe stable sharp _ lo
  have ha:0 < |((discriminant E.a E.b):ℝ)| := zero_lt_one.trans_le one
  have hs:1 ≤ |((discriminant E.a E.b):ℝ)|^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr one) (abs_nonneg ((discriminant E.a E.b):ℝ))]
  have loexp (P:Pt):1≤Real.exp (E.raw w P-q P):=by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonneg.mpr (b P).2)
  have hiexp (P:Pt):Real.exp (E.raw w P-q P) ≤ |((discriminant E.a E.b):ℝ)| := by
    rw [←Real.exp_log ha]
    exact Real.exp_le_exp.mpr (by linarith [(b P).1])
  refine ⟨q,fun P↦E.rho w P*Real.exp (E.raw w P-q P),hs,quad,?_,?_,?_,?_,?_⟩
  · intro z
    rw [E.sigma_raw w (z:=z) rfl,mul_assoc,←Real.exp_add,sub_add_cancel]
  · intro P
    have hd:=E.rho_nonneg w P
    calc
      _=1*E.rho w P:=by ring
      _ ≤ |((discriminant E.a E.b):ℝ)|^2*(E.rho w P*Real.exp (E.raw w P-q P)):=by
        apply mul_le_mul hs _ hd (zero_le_one.trans hs)
        rw [mul_comm]
        exact le_mul_of_one_le_left hd (loexp P)
  · intro P
    calc
      _≤E.rho w P * |((discriminant E.a E.b):ℝ)| := mul_le_mul_of_nonneg_left (hiexp P) (E.rho_nonneg w P)
      _≤_:=by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr one) (abs_nonneg ((discriminant E.a E.b):ℝ))])
          (E.rho_nonneg w P)
  · intro P hp
    rw [Set.mem_Icc]
    have e:(E.rho w P*Real.exp (E.raw w P-q P))^2*max 1 (w.v (E.T.x P)) =
        Real.exp (E.raw w P-q P)^2:=by
      rw [mul_pow,mul_right_comm,E.rho_x w hp,one_mul]
    rw [e]
    constructor
    · exact ((div_le_one (show 0 < |((discriminant E.a E.b):ℝ)|^2 by positivity)).mpr hs).trans
        (by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (loexp P) 2)
    · exact pow_le_pow_left₀ (Real.exp_pos _).le (hiexp P) 2
  · intro P hex
    rw [ex P (E.exact_or w P hex),sub_self,Real.exp_zero,mul_one]
end
end OAI.NumberTheory.RankCircuits.EC.Model
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {R:Type} [CommRing R] {M N:Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {X Y Z:Submodule R M}
def Linked (X Y:Submodule R M):Prop:=rix X Y≠0∧rix Y X≠0
lemma Linked.refl (X:Submodule R M):Linked X X:=by
  simp [Linked,rix_of_le]
lemma Linked.symm (h:Linked X Y):Linked Y X:=⟨h.2,h.1⟩
lemma Linked.trans (h:Linked X Y) (k:Linked Y Z):Linked X Z :=
  ⟨rix_ne_zero_trans h.1 k.1,rix_ne_zero_trans k.2 h.2⟩
lemma linked_of_le (h:X≤Y) (k:rix X Y≠0):Linked X Y :=
  ⟨k,rix_of_le h ▸ one_ne_zero⟩
lemma Linked.sub {A B:Submodule R M} (h:Linked X Y) (xa:X≤A) (ay:A≤Y)
    (xb:X≤B) (by':B≤Y):Linked A B :=
  ⟨rix_ne_zero h.1 xa by',rix_ne_zero h.1 xb ay⟩
lemma Linked.map (h:Linked X Y) (f:M →ₗ[R] N) (hf:Function.Injective f) :
    Linked (X.map f) (Y.map f):=by
  simpa only [Linked,rix_map f hf]
lemma Linked.sup (h:Linked X Y):Linked X (X⊔Y):=by
  apply linked_of_le le_sup_left
  rw [rix_sup]
  exact h.1
def factor:ℝ:=P.μ/Real.log P.q
lemma log_q_pos:0<Real.log P.q:=Real.log_pos (by exact_mod_cast P.q_gt)
lemma factor_pos:0<P.factor:=div_pos P.μ_pos P.log_q_pos
def len (X Y:Submodule R M):=Real.log (rix X Y)*P.factor
lemma len_nonneg (X Y:Submodule R M):0≤P.len X Y:=by
  refine mul_nonneg ?_ P.factor_pos.le
  rcases Nat.eq_zero_or_pos (rix X Y) with h|h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)
lemma len_zero (h:Y≤X):P.len X Y=0:=by simp [len,rix_of_le h]
lemma len_pow {n:ℕ} (h:rix X Y=P.q^n):P.len X Y=n*P.μ:=by
  rw [len,h,Nat.cast_pow,Real.log_pow,factor,mul_assoc,mul_div_cancel₀ _ P.log_q_pos.ne']
lemma len_add (k:rix X Z≠0) (h:X≤Y) (i:Y≤Z) :
    P.len X Y+P.len Y Z=P.len X Z:=by
  rw [← rix_mul h i,mul_ne_zero_iff] at k
  unfold len
  rw [← rix_mul h i,Nat.cast_mul,Real.log_mul (by exact_mod_cast k.1)
    (by exact_mod_cast k.2),add_mul]
lemma len_le {A B:Submodule R M} (k:rix X Y≠0) (a:X≤A) (b:B≤Y) :
    P.len A B≤P.len X Y :=
  mul_le_mul_of_nonneg_right (Real.log_le_log
    (by exact_mod_cast Nat.pos_of_ne_zero (rix_ne_zero k a b))
    (by exact_mod_cast rix_le k a b)) P.factor_pos.le
lemma len_lanes (ι:Type) [Finite ι] (X Y:Submodule R M) :
    P.len (lanes ι X) (lanes ι Y)=Nat.card ι*P.len X Y:=by
  rw [len,rix_lanes,Nat.cast_pow,Real.log_pow,mul_assoc,len]
def gap (X Y:Submodule R M):=P.len X Y - P.len Y X
lemma gap_eq (h:X≤Y):P.gap X Y=P.len X Y:=by
  simp [gap,P.len_zero h]
lemma gap_symm (X Y:Submodule R M):P.gap X Y = -P.gap Y X:=by simp [gap]
lemma gap_self (X:Submodule R M):P.gap X X=0:=sub_self _
lemma gap_map (f:M →ₗ[R] N) (hf:Function.Injective f) (X Y:Submodule R M) :
    P.gap (X.map f) (Y.map f)=P.gap X Y:=by simp [gap,len,rix_map f hf]
lemma gap_common (h:rix X Z≠0) (k:rix Y Z≠0) (xz:X≤Z) (yz:Y≤Z) :
    P.gap X Y=P.len X Z - P.len Y Z:=by
  have e:X⊔Y≤Z:=sup_le xz yz
  rw [gap, ← P.len_add h le_sup_left e, ← P.len_add k le_sup_right e,add_sub_add_right_eq_sub]
  simp only [len,rix_sup]
  rw [sup_comm,rix_sup]
lemma gap_add (h:Linked X Y) (k:Linked Y Z) :
    P.gap X Y+P.gap Y Z=P.gap X Z:=by
  let U:=X⊔Y⊔Z
  have x:X≤U:=le_sup_of_le_left le_sup_left
  have y:Y≤U:=le_sup_of_le_left le_sup_right
  have z:Z≤U:=le_sup_right
  have l:Linked X U:=h.sup.trans ((h.sup.symm.trans h).trans k).sup
  have m:Linked Y U:=h.symm.trans l
  have n:Linked Z U:=k.symm.trans m
  rw [P.gap_common l.1 m.1 x y,P.gap_common m.1 n.1 y z,P.gap_common l.1 n.1 x z]
  ring
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
abbrev pi:P.T:=p.val
lemma q_ne:P.q≠0:=(lt_trans zero_lt_one P.q_gt).ne'
lemma baseBi:Bi (p.val:P.R) P.u :=
  bi_prime P.p_prime (.of_ne_zero P.p_prime.ne_zero) (.of_ne_zero P.u_prime.ne_zero)
    P.p_ndvd
lemma baseMult:mult (p.val:P.R) P.u=P.q:=by
  rw [mult,rix_top,box, ← P.maximal]
  rfl
lemma ofL_regular {x:P.R} (h:IsRegular x):IsRegular (Over.ofL K x):=by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro a b e
  dsimp only at e
  refine Over.ext (RingOfIntegers.basis K) fun i=>h.left ?_
  dsimp only
  rw [← Over.coord_ofL_mul, ← Over.coord_ofL_mul,e]
lemma ofL_bi {x y:P.R} (h:Bi x y):Bi (Over.ofL K x) (Over.ofL K y):=by
  refine ⟨P.ofL_regular h.left,P.ofL_regular h.right, ?_⟩
  intro z
  simp only [Over.ofL_dvd (RingOfIntegers.basis K),Over.coord_ofL_mul]
  exact fun H i=>h.cancel (H i)
lemma axes:Bi P.pi P.U:=by
  simpa only [map_natCast] using P.ofL_bi P.baseBi
lemma beta_pi (i):Bi (P.β i) P.pi :=
  bi_prime (P.beta_prime i) (P.beta_reg i) P.axes.left (P.p_not i)
lemma beta_U (i):Bi (P.β i) P.U :=
  bi_prime (P.beta_prime i) (P.beta_reg i) P.axes.right (P.U_not i)
lemma beta_beta {i k} (ne:i≠k):Bi (P.β i) (P.β k) :=
  bi_prime (P.beta_prime i) (P.beta_reg i) (P.beta_reg k) (P.beta_ndvd ne)
abbrev X (j:Shift J):=Over.ofL K (P.Xi j)
lemma X_prod (j:Shift J):P.X j = ∏ σ,P.β (j,σ):=(P.prod_beta j).symm
lemma X_eq (j:Shift J):∃ a b:P.T,IsUnit a∧IsUnit b ∧
    P.X j=P.pi*a - P.U^(P.e j)*b:=by
  obtain ⟨a,b,ua,ub,h⟩:=P.Xi_eq j
  exact ⟨_,_,ua.map (Over.ofL K),ub.map (Over.ofL K),by
    rw [X,h,map_sub,map_mul,map_mul,map_pow,map_natCast]⟩
lemma beta_dvd_X (i):P.β i ∣ P.X i.1:=by
  rw [P.X_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.2)
lemma box_switch {j x} (h:x ∣ P.X j) :
    box x P.pi=box x (P.U^(P.e j)):=by
  obtain ⟨a,b,ua,ub,e⟩:=P.X_eq j
  exact box_eq ua ub (e ▸ h)
lemma box_beta {i k} (ne:i≠k) :
    box (P.β i) (P.β k)=box (P.β i) (P.U^(P.c i k)):=by
  obtain ⟨a,ua,h⟩:=P.c_eq ne
  exact box_eq isUnit_one (ua.map (Over.ofL K)) (by rwa [mul_one])
lemma mult_beta_U (i):mult (P.β i) P.U=P.q:=by
  rw [mult,rix_top]
  exact P.beta_card i
lemma mult_beta_beta {i k} (ne:i≠k) :
    mult (P.β i) (P.β k)=P.q^(P.c i k):=by
  rw [mult,P.box_beta ne, ← mult,(P.beta_U i).mult_pow,P.mult_beta_U]
lemma X_reg (j):IsRegular (P.X j):=by
  rw [P.X_prod];exact IsRegular.prod (fun _ _=>P.beta_reg _)
lemma X_pi (j):Bi (P.X j) P.pi:=by
  rw [P.X_prod];exact (bi_prod P.axes.left (fun _ _=>(P.beta_pi _).symm)).symm
lemma X_U (j):Bi (P.X j) P.U:=by
  rw [P.X_prod];exact (bi_prod P.axes.right (fun _ _=>(P.beta_U _).symm)).symm
lemma beta_X {i j} (ne:i.1≠j):Bi (P.β i) (P.X j):=by
  rw [P.X_prod]
  exact bi_prod (P.beta_reg _) (fun _ _=>P.beta_beta (fun h=>ne (congrArg Prod.fst h)))
lemma X_X {j k} (ne:j≠k):Bi (P.X j) (P.X k):=by
  rw [P.X_prod];exact (bi_prod (P.X_reg k) (fun _ _=>(P.beta_X ne).symm)).symm
variable [IsGalois ℚ K]
lemma mult_X_U (j):mult (P.X j) P.U=P.q^Module.finrank ℚ K:=by
  rw [mult_comm,P.X_prod,mult_prod (fun _ _=>(P.beta_U _).symm)]
  simp_rw [mult_comm P.U,P.mult_beta_U]
  rw [Finset.prod_const,Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]
lemma mult_X_pi (j):mult (P.X j) P.pi=P.q^(Module.finrank ℚ K*P.e j):=by
  rw [mult,P.box_switch (dvd_refl (P.X j)), ← mult,(P.X_U j).mult_pow,P.mult_X_U,pow_mul]
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
structure Pane (P:WPrism v J) where
  k:ℕ
  d:ℕ
namespace Pane
variable {P} {ι:Type} (D:P.Pane)
abbrev Subspace (P:WPrism v J) (ι:Type):=Submodule P.R (ι→P.R)
variable {X Y:Subspace P ι}
def ideal (D:P.Pane):Ideal P.R:=box ((p.val:P.R)^D.k) (P.u^D.d)
lemma p_mem:(p.val:P.R)^D.k∈D.ideal:=box_left _ _
lemma u_mem:P.u^D.d∈D.ideal:=box_right _ _
def floor (ι:Type):Subspace P ι:=lanes ι D.ideal
lemma into_floor {c:P.R} (h:c∈D.ideal) (x:ι→P.R):c•x∈D.floor ι :=
  mem_lanes.mpr fun _=>D.ideal.mul_mem_right _ h
lemma rix_floor (ι:Type) [Finite ι] :
    rix (D.floor ι) ⊤ = P.q^(D.k*D.d*Nat.card ι):=by
  have e:lanes ι (⊤ : Ideal P.R) = ⊤ := Submodule.pi_top _
  rw [floor, ← e,rix_lanes,ideal, ← mult,P.baseBi.mult_powers,P.baseMult,
    ← pow_mul]
lemma finite [Finite ι] (h:D.floor ι≤X) (Y:Subspace P ι):rix X Y≠0 :=
  rix_ne_zero (by rw [D.rix_floor];exact pow_ne_zero _ P.q_ne) h le_top
section
variable {M:Type} [AddCommGroup M] [Module P.R M] {A:Submodule P.R M} {x:M}
structure Step (A:Submodule P.R M) (x:M):Prop where
  new:x∉A
  p:(p.val:P.R)•x∈A
  u:P.u•x∈A
def annex (A:Submodule P.R M) (x:M):=A⊔P.R ∙ x
lemma annex_le {B:Submodule P.R M}:annex A x≤B↔A≤B∧x∈B :=
  sup_le_iff.trans (and_congr_right' (Submodule.span_singleton_le_iff_mem ..))
lemma Step.rix_annex (h:Step A x):rix A (annex A x)=P.q:=by
  have e:IsLocalRing.maximalIdeal P.R=A.comap (LinearMap.toSpanSingleton _ _ x):=by
    apply Ideal.IsMaximal.eq_of_le (by infer_instance)
    · rw [Ideal.ne_top_iff_one]
      change (1:P.R)•x∉A
      simpa using h.new
    · rw [P.maximal]
      exact box_le h.p h.u
  rw [annex,rix_sup, ← LinearMap.range_toSpanSingleton,LinearMap.range_eq_map,
    ← rix_comap, ← e,rix_top]
  rfl
lemma Step.len_annex (h:Step A x):P.len A (annex A x)=P.μ:=by
  simpa using P.len_pow (n:=1) (by rw [h.rix_annex,pow_one])
lemma rix_annex_le (hp:(p.val:P.R)•x∈A) (hu:P.u•x∈A) :
    rix A (annex A x)≠0∧rix A (annex A x)≤P.q:=by
  by_cases hx:x∈A
  · rw [rix_of_le (annex_le.mpr ⟨le_rfl,hx⟩)]
    exact ⟨one_ne_zero,P.q_gt.le⟩
  · rw [(Step.mk hx hp hu).rix_annex]
    exact ⟨P.q_ne,le_rfl⟩
private lemma last {r:P.R} (hx:x∉A) {k:ℕ} (h:r^k•x∈A) :
    ∃ i:ℕ,r^i•x∉A∧r•(r^i•x)∈A:=by
  induction k with
  | zero=>simp [hx] at h
  | succ=>rw [pow_succ',mul_smul] at h;grind
end
lemma exists_step (h:D.floor ι≤X) (hne:¬Y≤X) :
    ∃ x∈Y,Step X x:=by
  obtain ⟨x,y,n⟩:=Set.not_subset.mp hne
  obtain ⟨i,q,r⟩:=last n (h (D.into_floor D.p_mem _))
  obtain ⟨j,t,u⟩:=last q (h (D.into_floor D.u_mem _))
  exact ⟨_,Y.smul_mem _ (Y.smul_mem _ y),t,
    by rw [smul_comm];exact X.smul_mem _ r,u⟩
lemma induct [Finite ι] (R:Subspace P ι→Subspace P ι→Prop)
    (base:∀ X,D.floor ι≤X→R X X)
    (via:∀ X x Y,D.floor ι≤X→Step X x→annex X x≤Y →
      R (annex X x) Y→R X Y)
    (h:D.floor ι≤X) (k:X≤Y):R X Y:=by
  induction e:rix X Y using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases f:Y≤X
    · rw [← k.antisymm f];exact base _ h
    obtain ⟨x,y,s⟩:=D.exists_step h f
    have a:X≤annex X x:=le_sup_left
    have b:=annex_le.mpr ⟨k,y⟩
    apply via X x Y h s b (ih _ ?_ (h.trans a) b rfl)
    rw [← e, ← rix_mul a b,s.rix_annex]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (D.finite (h.trans a) Y)) P.q_gt
end Pane
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def pivot:=P.pi*P.U
structure FractionRing where
  Obj:Type
  [ring:CommRing Obj]
  [algebra:Algebra P.T Obj]
  [away:IsLocalization.Away P.pivot Obj]
instance rinst46a48c53:rankInstanceType (@FractionRing.ring) := @FractionRing.ring
instance rinst4f8e3059:rankInstanceType (@FractionRing.algebra) := @FractionRing.algebra
instance rinst72d48484:rankInstanceType (@FractionRing.away) := @FractionRing.away
def localization:FractionRing P where
  Obj:=Localization.Away P.pivot
abbrev F:=P.localization.Obj
abbrev ι:=algebraMap P.T P.F
lemma pivot_reg:IsRegular P.pivot:=P.axes.left.mul P.axes.right
lemma inject:Function.Injective P.ι :=
  IsLocalization.injective P.F <| Submonoid.powers_le.mpr P.pivot_reg.mem_nonZeroDivisors
lemma pivot_unit:IsUnit (P.ι P.pivot) :=
  IsLocalization.Away.algebraMap_isUnit _
lemma pi_unit:IsUnit (P.ι P.pi) :=
  isUnit_of_dvd_unit (map_dvd P.ι (dvd_mul_right _ P.U)) P.pivot_unit
lemma U_unit:IsUnit (P.ι P.U) :=
  isUnit_of_dvd_unit (map_dvd P.ι (dvd_mul_left _ P.pi)) P.pivot_unit
lemma nat_unit_F (n:ℕ) (hne:n≠0):IsUnit (n:P.F):=by
  induction n using Nat.recOnPrimeCoprime with
  | zero=>contradiction
  | prime_pow q m hq =>
    rw [Nat.cast_pow]
    apply IsUnit.pow
    obtain rfl|h:=eq_or_ne p.val q
    · simpa [pi] using P.pi_unit
    · have h':=(Nat.prime_dvd_prime_iff_eq p.property hq).not.mpr h
      simpa using ((P.nat_unit q h').map (Over.ofL K)).map P.ι
  | coprime a b ha hb _ i j =>
    rw [Nat.cast_mul]
    exact (i (by omega)).mul (j (by omega))
lemma int_unit_F (n:ℤ) (hne:n≠0):IsUnit (n:P.F):=by
  cases n with
  | ofNat n=>exact P.nat_unit_F n (fun e=>hne (e ▸ rfl))
  | negSucc n =>
    simpa using (P.nat_unit_F (n+1) (by omega)).neg
private lemma ints (y:Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) :
    IsUnit ((P.ι.comp (Over.ofR _)) y):=by
  obtain ⟨_,d,hd,rfl⟩:=y
  simpa using P.int_unit_F d (nonZeroDivisors.ne_zero hd)
def κ:K →+* P.F :=
  IsLocalization.lift P.ints
lemma κ_of (x:𝓞 K):P.κ x=P.ι (Over.ofR _ x) :=
  IsLocalization.lift_eq P.ints x
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
def atX (x:P.T):P.F →+* P.F ⧸ Ideal.span {P.ι x} :=
  Ideal.Quotient.mk _
variable {x y:P.T} {a b:P.F}
lemma atX_zero:P.atX x a=0↔P.ι x ∣ a:=by
  rw [atX,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
lemma atX_self (x:P.T):P.atX x (P.ι x)=0:=P.atX_zero.mpr dvd_rfl
lemma atX_eq:P.atX x a=P.atX x b↔P.ι x ∣ a-b:=by
  rw [← sub_eq_zero, ← map_sub,atX_zero]
lemma atX_mono (d:x ∣ y) (h:P.atX y a=P.atX y b) :
    P.atX x a=P.atX x b :=
  P.atX_eq.mpr ((map_dvd P.ι d).trans (P.atX_eq.mp h))
lemma atX_mono_zero (d:x ∣ y) (h:P.atX y a=0) :
    P.atX x a=0 :=
  P.atX_zero.mpr ((map_dvd P.ι d).trans (P.atX_zero.mp h))
lemma atX_one (a:P.F):P.atX 1 a=0:=by simp [atX_zero]
def Clean (x:P.T):=Bi P.pivot x
lemma clean_one:P.Clean 1:=bi_one P.pivot_reg
lemma Clean.mul {P:WPrism v J} {x y:P.T} (h:P.Clean x) (k:P.Clean y) :
    P.Clean (x*y):=Bi.mul h k
lemma Clean.pow {P:WPrism v J} {x:P.T} (h:P.Clean x) (n:ℕ) :
    P.Clean (x^n):=Bi.pow h n
lemma clean_prod {A:Type} {s:Finset A} {f:A→P.T} (h:∀ i∈s,P.Clean (f i)) :
    P.Clean (∏ i∈s,f i):=bi_prod P.pivot_reg h
lemma clean_beta (i):P.Clean (P.β i) :=
  ((P.beta_pi i).mul (P.beta_U i)).symm
lemma clean_X (j):P.Clean (P.X j) :=
  ((P.X_pi j).mul (P.X_U j)).symm
lemma atX_ι_zero (h:P.Clean x):P.atX x (P.ι y)=0↔x ∣ y:=by
  rw [atX_zero]
  refine ⟨?_,map_dvd P.ι⟩
  rintro ⟨z,e⟩
  obtain ⟨n,a,k⟩:=IsLocalization.Away.surj P.pivot z
  exact (Bi.pow (Bi.symm h) n).cancel ⟨a,P.inject (by
    rw [map_mul,map_pow,e,mul_comm,mul_assoc,k,map_mul])⟩
lemma atX_ι (h:P.Clean x) (z:P.T) :
    P.atX x (P.ι y)=P.atX x (P.ι z)↔x ∣ y-z:=by
  rw [← P.atX_ι_zero h,map_sub,map_sub,sub_eq_zero]
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
structure Fork (x y:P.T):Prop where
  left:P.Clean x
  right:P.Clean y
  cop:IsCoprime (P.ι x) (P.ι y)
variable {P} {x y z:P.T} {a b:P.F}
namespace Fork
lemma symm (h:P.Fork x y):P.Fork y x :=
  ⟨h.right,h.left,h.cop.symm⟩
lemma clean (h:P.Fork x y):P.Clean (x*y):=h.left.mul h.right
lemma mul (h:P.Fork x y) (k:P.Fork x z):P.Fork x (y*z) :=
  ⟨h.left,h.right.mul k.right,by rw [map_mul];exact h.cop.mul_right k.cop⟩
lemma powers (h:P.Fork x y) (m n:ℕ):P.Fork (x^m) (y^n) :=
  ⟨h.left.pow _,h.right.pow _,by rw [map_pow,map_pow];exact h.cop.pow⟩
lemma combine (h:P.Fork x y) (ex:P.atX x a=P.atX x b) (ey:P.atX y a=P.atX y b) :
    P.atX (x*y) a=P.atX (x*y) b:=by
  rw [P.atX_eq,map_mul]
  exact h.cop.mul_dvd (P.atX_eq.mp ex) (P.atX_eq.mp ey)
lemma combine_zero (h:P.Fork x y) (ex:P.atX x a=0) (ey:P.atX y a=0) :
    P.atX (x*y) a=0:=by
  rw [P.atX_zero,map_mul]
  exact h.cop.mul_dvd (P.atX_zero.mp ex) (P.atX_zero.mp ey)
end Fork
variable (P) in
def focusOn (x y:P.T):P.F :=
  Classical.epsilon fun a=>P.atX x a=1∧P.atX y a=0
lemma Fork.focus (h:P.Fork x y) :
    P.atX x (P.focusOn x y)=1∧P.atX y (P.focusOn x y)=0:=by
  unfold focusOn
  apply Classical.epsilon_spec (p:=fun a=>P.atX x a=1∧P.atX y a=0)
  obtain ⟨a,b,e⟩:=h.cop
  exact ⟨b*P.ι y,by simpa [P.atX_self] using congrArg (P.atX x) e,
    by rw [map_mul,P.atX_self,mul_zero]⟩
lemma Fork.glue (h:P.Fork x y) (a b:P.F) :
    ∃ c,P.atX x c=P.atX x a∧P.atX y c=P.atX y b :=
  ⟨P.focusOn x y*(a-b)+b,by simp [h.focus],by simp [h.focus]⟩
lemma fork_prod {I:Type} {s:Finset I} {f:I→P.T} (hx:P.Clean x)
    (h:∀ i∈s,P.Fork x (f i)):P.Fork x (∏ i∈s,f i) :=
  ⟨hx,P.clean_prod (fun i hi=>(h i hi).right),by
    rw [map_prod];exact IsCoprime.prod_right (fun i hi=>(h i hi).cop)⟩
variable (P)
lemma fork_beta {i k} (ne:i≠k):P.Fork (P.β i) (P.β k):=by
  refine ⟨P.clean_beta _,P.clean_beta _,?_⟩
  have h:P.U^(P.c i k)∈box (P.β i) (P.β k):=by
    rw [P.box_beta ne];exact box_right _ _
  obtain ⟨a,b,e⟩:=mem_box.mp h
  obtain ⟨z,hz⟩:=(P.U_unit.pow (P.c i k)).exists_right_inv
  rw [← map_pow,e,map_add,map_mul,map_mul] at hz
  exact ⟨z*P.ι a,z*P.ι b,hz ▸ (by ring)⟩
lemma fork_X {j k} (ne:j≠k):P.Fork (P.X j) (P.X k):=by
  rw [P.X_prod]
  refine (fork_prod (P.clean_X _) (fun σ _ => ?_)).symm
  rw [P.X_prod]
  exact (fork_prod (P.clean_beta _) (fun τ _ =>
    P.fork_beta (fun h=>ne (congrArg Prod.fst h)))).symm
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
lemma cop_beta {i k} (ne:i≠k) (h:P.c i k=0) :
    IsCoprime (P.β i) (P.β k):=by
  have m:(1:P.T)∈box (P.β i) (P.β k):=by
    rw [P.box_beta ne,h,pow_zero]
    exact box_right _ _
  exact Ideal.mem_span_pair.mp m
lemma cop_beta_unit {i x} (h : ‖P.eval i x‖ = 1) :
    IsCoprime (P.β i) x:=by
  obtain ⟨y,z,e⟩:=P.beta_unit _ _ h
  exact ⟨-z,y,by linear_combination e⟩
abbrev IntegralNode (v:FinEmb K p) (i:Node K J) (x:K) :=
  ‖v (i.2 x)‖ ≤ 1
lemma node_den [PrismAPI] {i:Node K J} {x:K} (h:IntegralNode v i x) :
    ∃ a b:P.T,IsCoprime (P.β i) a∧P.ι a*P.κ x=P.ι b:=by
  obtain ⟨a,b,h,e⟩:=PrismAPI.local_frac (PrismRaw.changeColor v i.2) _ h
  exact ⟨Over.ofR _ a,Over.ofR _ b,
    P.cop_beta_unit (by rw [PrismRaw.eval_ofR];exact h),
    by rw [← P.κ_of, ← map_mul,e,P.κ_of]⟩
variable {D:Type}
lemma interpolate [PrismAPI] {s:Finset D} {g:D→Node K J} {y:D→K}
    (hg:Set.InjOn g ↑s)
    (hy:∀ i∈s,IntegralNode v (g i) (y i))
    (co:∀ i∈s, ∀ k∈s,0<P.c (g i) (g k)→y i=y k)
    (m:D→ℕ) :
    ∃ r:P.T, ∀ i∈s,
      P.atX (P.β (g i)^m i) (P.ι r)=P.atX (P.β (g i)^m i) (P.κ (y i)):=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨0,by simp⟩
  | insert i s _ ih =>
    have hi:=Finset.mem_insert_self i s
    have mono:=Finset.subset_insert i s
    obtain ⟨r,hr⟩:=ih (hg.mono mono) (fun k h=>hy k (mono h))
      (fun j hj k hk=>co j (mono hj) k (mono hk))
    obtain ⟨a,b,cop,ab⟩:=P.node_den (hy i hi)
    let f k:=P.β (g k)^m k
    let d := ∏ k∈s with y i≠y k,f k
    have c:IsCoprime (f i) (d*a):=by
      refine (IsCoprime.prod_right ?_).mul_right cop.pow_left
      intro k hk
      obtain ⟨hk,ne⟩:=Finset.mem_filter.mp hk
      exact (P.cop_beta (fun e=>ne (congrArg y (hg hi (mono hk) e)))
        (Nat.eq_zero_of_not_pos (fun p=>ne (co i hi k (mono hk) p)))).pow
    obtain ⟨u,w,e⟩:=c
    refine ⟨r+w*d*(b - a*r),fun k hk => ?_⟩
    change P.atX (f k) _=_
    rw [map_add,map_add,map_mul,map_mul,map_sub,map_sub,← ab]
    simp only [map_mul]
    rcases Finset.mem_insert.mp hk with rfl|hk
    · replace e:=congrArg (fun t=>P.atX (f k) (P.ι t)) e
      simp [P.atX_self] at e
      linear_combination
        (P.atX (f k) (P.κ (y k)) - P.atX (f k) (P.ι r))*e
    · rw [hr k hk]
      by_cases eq:y i=y k
      · rw [eq,sub_self,mul_zero,add_zero]
      · have dv:f k ∣ d:=Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hk,eq⟩)
        rw [P.atX_zero.mpr (map_dvd _ dv),mul_zero,zero_mul,add_zero]
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
lemma X_in (j):P.X j∈box P.pi (P.U^(P.e j)):=by
  obtain ⟨a,b,_,_,e⟩:=P.X_eq j
  exact mem_box.mpr ⟨a,-b,by rw [e];ring⟩
lemma pi_in (j):P.pi∈box (P.X j) (P.U^(P.e j)):=by
  rw [← P.box_switch (dvd_refl (P.X j))]
  exact box_right _ _
lemma U_in (j):P.U^(P.e j)∈box (P.X j) P.pi:=by
  rw [P.box_switch (dvd_refl (P.X j))]
  exact box_right _ _
variable {j k:Shift J}
lemma e_scale (i:ℕ) (e:k.val=j.val+i) :
    P.e j=P.e k*p.val^i:=by
  have hp:(p.val:ℝ)≠0:=by exact_mod_cast p.property.ne_zero
  apply_fun (fun n:ℕ=>(n:ℝ))
  · push_cast
    apply mul_right_cancel₀ P.μ_pos.ne'
    rw [P.e_mul,mul_right_comm (P.e k:ℝ),P.e_mul,
      show -j.val = -k.val+i by omega,zpow_add₀ hp,zpow_natCast]
    ring
  · exact_mod_cast Nat.cast_injective
lemma e_anti:Antitone P.e:=by
  intro j k h
  change j.val≤k.val at h
  rw [P.e_scale (j:=j) (k.val-j.val).toNat (show k.val=_ from by omega)]
  exact Nat.le_mul_of_pos_right _ (pow_pos p.property.pos _)
lemma mult_beta_X {i} (h:i.1≠k) :
    mult (P.β i) (P.X k)=P.q^(P.e (max i.1 k)):=by
  have ne (σ):i≠(k,σ):=fun e=>h (congrArg Prod.fst e)
  rw [P.X_prod,mult_prod (fun σ _=>P.beta_beta (ne σ)),
      ← P.c_sum_ne i.1 i.2 k h, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl (fun σ _=>P.mult_beta_beta (ne σ))
variable [IsGalois ℚ K]
lemma mult_X_X (h:j<k) :
    mult (P.X j) (P.X k)=P.q^(Module.finrank ℚ K*P.e k):=by
  rw [P.X_prod,mult_comm,mult_prod (fun _ _=>(P.beta_X h.ne).symm)]
  calc
    _ = ∏ _:Gal(K/ℚ),P.q^(P.e k):=Finset.prod_congr rfl (fun σ _=>by
      rw [mult_comm,P.mult_beta_X h.ne]
      simp [max_eq_right h.le])
    _=_:=by rw [Finset.prod_const,Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, ← pow_mul,mul_comm]
lemma box_ext {R:Type} [CommRing R] {x y z:R} (h:y∈box x z)
    (e:mult x y=mult x z) (ne:mult x z≠0):box x y=box x z:=by
  have le:=box_le (box_left x z) h
  exact le_antisymm le (rix_one.mp (mul_right_cancel₀ ne (by
    rw [one_mul];exact (rix_mul le le_top).trans e)))
lemma box_lo (h:j<k) :
    box (P.X j) (P.X k)=box (P.X j) (P.U^(P.e k)):=by
  apply box_ext
  · exact box_le (box_mono dvd_rfl (pow_dvd_pow P.U (P.e_anti h.le)) (P.pi_in j))
      (box_right _ _) (P.X_in k)
  · rw [P.mult_X_X h,(P.X_U j).mult_pow,P.mult_X_U,pow_mul]
  · rw [(P.X_U j).mult_pow,P.mult_X_U]
    exact pow_ne_zero _ (pow_ne_zero _ P.q_ne)
lemma box_hi (h:j<k) (N:ℕ) (hn:P.e k*N≤P.e j) :
    box (P.X k^N) (P.X j)=box (P.X k^N) P.pi:=by
  have v:=box_pow (P.U_in k) (show N+1≤N+1 from le_rfl)
  rw [← pow_mul,pow_one] at v
  apply box_ext
  · exact box_le (box_right _ _) (Ideal.mem_of_dvd _ (pow_dvd_pow P.U hn) v) (P.X_in j)
  · rw [mult_comm,(P.X_X h.ne).mult_pow,P.mult_X_X h,mult_comm,
      (P.X_pi k).symm.mult_pow,mult_comm,P.mult_X_pi]
  · rw [mult_comm,(P.X_pi k).symm.mult_pow,mult_comm,P.mult_X_pi]
    exact pow_ne_zero _ (pow_ne_zero _ P.q_ne)
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open Classical
structure Alphabet where
  Tag:Type 1
  Target:Type 1
  Coef:Tag→Target→Type
  [group (k:Tag) (a:Target):AddCommGroup (Coef k a)]
  Sensor:Target→Type 1
instance rinste5a043f4:rankInstanceType (@Alphabet.group) := @Alphabet.group
namespace Alphabet
variable (s:Alphabet)
def Fund:Type 1 :=
  ℕ ⊕ ℝ ⊕ s.Tag ⊕ s.Target ⊕ (Σ k a,s.Coef k a) ⊕ (Σ a,s.Sensor a)
structure Owner where
  time:ℝ
  level:ℕ
  nonce:ℕ
  handle:s.Fund
structure Store where
  owner:s.Owner
  localId:s.Fund
abbrev Socket:=s.Store ↪ s.Store
structure Key where
  tag:s.Tag
  time:ℝ
  store:s.Store
abbrev Expr (a:s.Target) :=
  Π₀ k:s.Key,s.Coef k.tag a
structure Claim where
  target:s.Target
  sensor:s.Sensor target
  offset:ℝ
  expr:s.Expr target
abbrev Guard:=Finset s.Claim
abbrev Board:=Finset s.Owner
abbrev WireMap (a b:s.Target) :=
  ∀ k,s.Coef k a →+ s.Coef k b
variable {s} {a b:s.Target}
abbrev Key.rename (f:s.Socket) (d:ℝ) (k:s.Key):s.Key :=
  ⟨k.tag,k.time+d,f k.store⟩
lemma Key.rename_inj (f:s.Socket) (d:ℝ):Function.Injective (rename f d):=by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩;simp [rename]
lemma Key.mem_range (f:s.Socket) (d:ℝ) (k:s.Key)
    (h:k.store∈Set.range f):∃ j,Key.rename f d j=k:=by
  obtain ⟨j,e⟩:=h
  exact ⟨⟨k.tag,k.time-d,j⟩,by simp [Key.rename,e]⟩
namespace Expr
def map (f:s.WireMap a b):s.Expr a →+ s.Expr b :=
  DFinsupp.mapRange.addMonoidHom fun k=>f k.tag
@[simp] theorem map_apply (f:s.WireMap a b) (x) (k) :
    map f x k=f k.tag (x k):=rfl
def cut (U:Set s.Store):s.Expr a →+ s.Expr a :=
  DFinsupp.filterAddMonoidHom _ fun k=>k.store∈U
@[simp] theorem cut_apply (U:Set s.Store) (x:s.Expr a) (k) :
    cut U x k=if k.store∈U then x k else 0:=rfl
def peek (f:s.Socket):s.Expr a →+ s.Expr a where
  toFun x:=DFinsupp.comapDomain _ (Key.rename_inj f 0) x
  map_zero':=DFinsupp.ext fun _=>rfl
  map_add' _ _:=DFinsupp.ext fun _=>rfl
@[simp] theorem peek_apply (f:s.Socket) (x:s.Expr a) (k) :
    peek f x k=x (Key.rename f 0 k):=rfl
def post (f:s.Socket) (d:ℝ):s.Expr a →+ s.Expr a :=
  DFinsupp.sumAddHom fun k=>DFinsupp.singleAddHom (fun i:s.Key=>s.Coef i.tag a) (Key.rename f d k)
@[simp] theorem post_single (f:s.Socket) (d:ℝ) (k) (x) :
    post f d (DFinsupp.single k x:s.Expr a)=DFinsupp.single (Key.rename f d k) x :=
  by unfold post;rw [DFinsupp.sumAddHom_single];rfl
@[simp] theorem post_apply (f:s.Socket) (d:ℝ) (x:s.Expr a) (k) :
    post f d x (Key.rename f d k)=x k:=by
  induction x using DFinsupp.induction with
  | h0=>simp
  | ha i b x _ _ ih =>
    by_cases h:k=i
    · subst i;simp [ih]
    · simp [ih,DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne ((Key.rename_inj f d).ne h)]
lemma post_off (f:s.Socket) (d:ℝ) (x:s.Expr a) (k)
    (h:k.store∉Set.range f):post f d x k=0:=by
  induction x using DFinsupp.induction with
  | h0=>simp
  | ha i b x _ _ ih =>
    have:k≠Key.rename f d i:=fun e=>h ⟨i.store,by rw [e]⟩
    simp [ih,DFinsupp.single_eq_of_ne this]
end Expr
abbrev Op (s:Alphabet):=∀ a,s.Expr a →+ s.Expr a
def post (f:s.Socket) (d:ℝ):s.Op:=fun _=>Expr.post f d
def peek (f:s.Socket):s.Op:=fun _=>Expr.peek f
def cut (U:Set s.Store):s.Op:=fun _=>Expr.cut U
def Op.claim (u:s.Op) (c:s.Claim):s.Claim:={ c with expr:=u _ c.expr }
def Op.load (u:s.Op) (g:s.Guard):s.Guard:=g.image (Op.claim u)
def Claim.shift (d:ℝ) (c:s.Claim):s.Claim:={ c with offset:=c.offset+d }
def Guard.shift (d:ℝ) (g:s.Guard):s.Guard:=g.image (Claim.shift d)
def Guard.move (f:s.Socket) (d:ℝ) (g:s.Guard):s.Guard :=
  Guard.shift d (Op.load (post f d) g)
structure Message (s:Alphabet) where
  parents:s.Board
  guard:s.Guard
  tie:Option (Σ (a:s.Target),s.Sensor a×s.Expr a×s.Expr a):=none
def Message.job (m:Message s) (f:s.Socket):s.Guard :=
  let g:=Op.load (post f 0) m.guard
  match m.tie with
  | none=>g
  | some ⟨a,sen,x,y⟩ =>
    g ∪ {⟨a,sen,0,post f 0 a x - y⟩}
instance:Inhabited (Message s):=⟨⟨∅,∅,none⟩⟩
end Alphabet
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine.Alphabet
open Cardinal Function Classical
universe u v
variable {s:Alphabet}
instance:Infinite s.Fund :=
  Infinite.of_injective _ (Sum.inl_injective (α:=ℕ))
instance:Infinite s.Store :=
  Infinite.of_injective (fun x:s.Fund=>Store.mk ⟨0,0,0,x⟩ x) (by intro _ _ e;cases e;rfl)
def Fits (s:Alphabet) (α:Type*):Prop:=Nonempty (α ↪ s.Fund)
namespace Fits
variable {α:Type u} {β:Type v}
lemma fund:s.Fits s.Fund:=⟨.refl _⟩
lemma direct (f:α→s.Fund) (i:Injective f):s.Fits α:=⟨⟨f,i⟩⟩
lemma inj (f:α→β) (h:s.Fits β) (i:Injective f):s.Fits α :=
  direct _ ((Classical.choice h).injective.comp i)
lemma surj (f:α→β) (h:s.Fits α) (i:Surjective f):s.Fits β :=
  inj _ h (injective_surjInv i)
lemma prod (h:s.Fits α) (k:s.Fits β):s.Fits (α×β):=by
  apply inj _ ?_ ((Classical.choice h).prodMap (Classical.choice k)).injective
  show #(s.Fund×s.Fund) ≤ #s.Fund
  rw [mk_prod,lift_id,mul_eq_self (aleph0_le_mk _)]
lemma sigma {γ:α→Type*} (h:s.Fits α) (k:∀ x,s.Fits (γ x)) :
    s.Fits (Σ x,γ x) :=
  inj (fun p=>(p.1,Classical.choice (k p.1) p.2)) (h.prod fund)
    (by
      rintro ⟨x,y⟩ ⟨x',y'⟩ e
      obtain rfl:x=x':=congrArg Prod.fst e
      obtain rfl:y=y':=(Classical.choice (k x)).injective (congrArg Prod.snd e)
      rfl)
lemma list (h:s.Fits α):s.Fits (List α):=by
  apply inj _ ?_ (List.map_injective_iff.mpr (Classical.choice h).injective)
  show #(List s.Fund) ≤ #s.Fund
  exact (mk_list_le_max _).trans (max_le (aleph0_le_mk _) le_rfl)
lemma option (h:s.Fits α):s.Fits (Option α) :=
  surj List.head? h.list (by rintro (_|x);exact ⟨[],rfl⟩;exact ⟨[x],rfl⟩)
lemma finset (h:s.Fits α):s.Fits (Finset α) :=
  surj List.toFinset h.list (fun x=>⟨x.toList,by simp⟩)
lemma nat:s.Fits ℕ :=
  direct (fun x=>(Sum.inl x)) (by intro _ _ e;cases e;rfl)
lemma real:s.Fits ℝ :=
  direct (fun x=>(Sum.inr (Sum.inl x))) (by intro _ _ e;cases e;rfl)
lemma tag:s.Fits s.Tag :=
  direct (fun x=>(Sum.inr (Sum.inr (Sum.inl x)))) (by intro _ _ e;cases e;rfl)
lemma target:s.Fits s.Target :=
  direct (fun x=>(Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) (by intro _ _ e;cases e;rfl)
lemma coef {k} {a}:s.Fits (s.Coef k a) :=
  direct (fun x=>(Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k,a,x⟩)))))) (by intro _ _ e;cases e;rfl)
lemma sensor {a}:s.Fits (s.Sensor a) :=
  direct (fun x=>(Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a,x⟩)))))) (by intro _ _ e;cases e;rfl)
lemma owner:s.Fits s.Owner :=
  inj (fun x=>(x.time,x.level,x.nonce,x.handle))
    (real.prod (nat.prod (nat.prod fund))) (by rintro ⟨⟩ ⟨⟩;simp)
lemma store:s.Fits s.Store :=
  inj (fun x=>(x.owner,x.localId)) (owner.prod fund) (by rintro ⟨⟩ ⟨⟩;simp)
lemma key:s.Fits s.Key :=
  inj (fun x=>(x.tag,x.time,x.store)) (tag.prod (real.prod store)) (by rintro ⟨⟩ ⟨⟩;simp)
lemma expr {a}:s.Fits (s.Expr a):=by
  let spell (k:Σ i:s.Key,s.Coef i.tag a):s.Expr a:=DFinsupp.single k.1 k.2
  apply surj (fun l=>(l.map spell).sum) ((key.sigma fun _=>coef).list)
  intro x
  induction x using DFinsupp.induction with
  | h0=>exact ⟨[],rfl⟩
  | ha i b _ _ _ ih =>
    obtain ⟨l,rfl⟩:=ih
    exact ⟨⟨i,b⟩::l,by simp [spell]⟩
lemma claim:s.Fits s.Claim :=
  surj (fun p:Σ a:s.Target,s.Sensor a×ℝ×s.Expr a =>
    ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩)
    (target.sigma fun _=>sensor.prod (real.prod expr))
    fun c=>⟨⟨c.target,c.sensor,c.offset,c.expr⟩,rfl⟩
lemma message:s.Fits s.Message :=
  inj (fun x=>(x.parents,x.guard,x.tie))
    (owner.finset.prod (claim.finset.prod
      (target.sigma fun _=>sensor.prod (expr.prod expr)).option))
    (by rintro ⟨⟩ ⟨⟩;simp)
end Fits
instance:Inhabited s.Owner :=
  ⟨⟨0,0,0,Sum.inl 0⟩⟩
def Owner.socket (o:s.Owner):s.Socket :=
  let f:s.Store ↪ s.Fund:=Classical.choice Fits.store
  ⟨fun x=>⟨o,f x⟩,fun _ _ h=>f.injective (congrArg Store.localId h)⟩
@[simp] theorem Owner.socket_owner (o:s.Owner) (x:s.Store) :
    (o.socket x).owner=o:=rfl
def messageCode (s:Alphabet):s.Message ↪ s.Fund :=
  Classical.choice Fits.message
lemma partition_exists (I:Type) [Finite I] [Nonempty I] :
    Nonempty (I×s.Store ≃ s.Store):=by
  rw [← Cardinal.eq,mk_prod,lift_id'.{0,1}]
  apply Cardinal.mul_eq_right (aleph0_le_mk _)
  · refine le_trans ?_ (aleph0_le_mk _)
    simp
  · simp
def channel (s:Alphabet) (I:Type) (i:I):s.Socket :=
  if h:Finite I then by
    letI:=h;haveI:Nonempty I:=⟨i⟩
    let e:I×s.Store ≃ s.Store:=Classical.choice (partition_exists I)
    exact ⟨fun x=>e (i,x),fun _ _ he=>congrArg Prod.snd (e.injective he)⟩
  else Embedding.refl _
variable {I:Type} [Finite I]
lemma channel_joint:Injective (Function.uncurry fun i:I => ⇑(s.channel I i)):=by
  rcases isEmpty_or_nonempty I with h | h
  · rintro ⟨i,_⟩;exact isEmptyElim i
  simp only [channel,dite_eq_left (inferInstance:Finite I)]
  exact (Classical.choice (partition_exists (s:=s) I)).injective
lemma channel_surj [Nonempty I] (x:s.Store):∃ i y,s.channel I i y=x:=by
  obtain ⟨⟨i,y⟩,e⟩:=(Classical.choice (partition_exists (s:=s) I)).surjective x
  simp only [channel,dite_eq_left (inferInstance:Finite I)]
  exact ⟨i,y,e⟩
end Alphabet
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
namespace OAI.NumberTheory.RankCircuits.Tropic.X.D
open Growth Cash.Proof
variable (k:Kit) (signed:Bool) (t:k.K)
local instance:Setup k.K:=NF.setup k
def Cone (minus:Bool) (x:k.K):=Good k signed minus x∨Much 2 x t
lemma zc:Cone k signed t false 0 :=
  .inl (by cases signed <;> simp [Good])
private lemma mixedLeft (a b:k.K) (ha:Good k signed false a) (hb:Much 2 b t) :
    Cone k signed t false (a+b):=by
  cases signed with
  | false =>
    change a=0 at ha
    rw [ha,zero_add]
    exact .inr hb
  | true =>
    change 0≤a at ha
    rcases le_total 0 (a+b) with p | p
    · exact .inl p
    · have bound : |a+b| ≤ |b| := by
        rw [abs_of_nonpos p]
        exact (neg_le_neg (le_add_of_nonneg_left ha)).trans (neg_le_abs _)
      exact .inr ((Grow.of_abs_le bound).trans_much hb)
lemma plus (a b c:k.K) (ha:Cone k signed t false a)
    (hb:Cone k signed t false b) (h:AddOK a b c):Cone k signed t false c:=by
  change a+b=c at h
  subst c
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · left
    cases signed
    · change a=0 at ha
      rw [ha,zero_add]
      exact hb
    · exact add_nonneg ha hb
  · exact mixedLeft k signed t a b ha hb
  · rw [add_comm];exact mixedLeft k signed t b a hb ha
  · exact .inr (ha.add hb)
lemma good (m:Bool) (x a:k.K) (e:x=a) (h:Good k signed m x) :
    Cone k signed t m a := .inl (e ▸ h)
lemma small (m:Bool) (x a:k.K) (e:x=a) (h:¬ Cmp k 2 t x) :
    Cone k signed t m a := .inr (e ▸ h)
lemma lack (m:Bool) (x a:k.K) (e:x=a) (h:¬ Promo k m t x) :
    Cone k true t m a:=by
  subst a
  by_cases g:Good k true m x
  · exact .inl g
  · exact .inr (fun l=>h ⟨l,g⟩)
lemma negate (x y:k.K) (hx:Cone k signed t true x) (h:AddOK x y z) :
    Cone k signed t false y:=by
  change x+y=0 at h
  rw [eq_neg_of_add_eq_zero_right h]
  rcases hx with hx | hx
  · left
    cases signed <;> simpa [Good] using hx
  · exact .inr hx.negLeft
private lemma nCast (n:Nat):Grow 2 (n:k.K) 1:=by
  induction n with
  | zero=>rw [Nat.cast_zero];exact Grow.zero _
  | succ n ih=>rw [Nat.cast_succ];exact ih.add Grow.rfl
private lemma coef (i j:Nat) :
    0≤(i:k.K)/((j:k.K)+1)∧Grow 2 ((i:k.K)/((j:k.K)+1)) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one),
    Grow.divOne (nCast k i) (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
lemma scale (m:Bool) (i j:Nat) (x y:k.K)
    (hx:Cone k signed t m x)
    (h:MulOK (leaf (cond m ⟨0,i,j⟩ ⟨i,0,j⟩) eps) x y) :
    Cone k signed t false y:=by
  let a:=(i:k.K)/((j:k.K)+1)
  have hh:a*cond m (-x) x=y:=by
    cases m <;> simpa [a,MulOK,leaf,val,eps,neg_div] using h
  rw [← hh]
  have cone:Cone k signed t false (cond m (-x) x):=by
    cases m
    · exact hx
    · exact negate k signed t x (-x) hx (add_neg_cancel _)
  obtain ⟨pa,ba⟩:=coef k i j
  rcases cone with h₁ | h₁
  · left
    cases signed
    · change cond m (-x) x=0 at h₁
      rw [h₁,mul_zero]
      rfl
    · exact mul_nonneg pa h₁
  · right
    rw [mul_comm]
    exact h₁.mul_bounded ba
lemma donePos (x:k.K) (hx:Cone k signed t false x) (eq:t=x) :
    Good k signed false t:=by
  subst x
  exact hx.resolve_right (fun h=>h Grow.rfl)
lemma doneNeg (x a:k.K) (hx:Cone k signed t false x)
    (eq:t=a) (h:AddOK x a z):Good k signed true t:=by
  subst a
  change x+t=0 at h
  rw [eq_neg_of_add_eq_zero_left h] at hx
  rcases hx with hx|hx
  · cases signed <;> simpa [Good] using hx
  · exact False.elim (hx (Grow.of_abs_le (by rw [abs_neg])))
end OAI.NumberTheory.RankCircuits.Tropic.X.D
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
namespace Shadow
open Real WPrism
variable {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
variable {A:Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
omit [NumberField K] in
lemma eval_le_one (v:FinEmb K p) (j:ℤ) (x:Over K (W p A)) :
    ‖W.branchEval v j x‖ ≤ 1:=by
  induction x using TensorProduct.inductionWithZero with
  | zero=>simp
  | tmul x y =>
    rw [W.branchEval_tmul,Algebra.algebraMap_eq_smul_one]
    exact (norm_mul_le ..).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (W.norm_ghost_le _ _) (norm_nonneg _)
      ((norm_smul_le ..).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (finEmb_norm_le_one _ _) (norm_nonneg _)
        WBase.one_le)))
  | add x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
lemma beta_norm {i k:Node K J} (ne:i≠k) :
    ‖P.eval i (P.β k)‖ ≤ exp (-(P.c i k*((p.val:ℝ)^i.1.val*P.μ))):=by
  obtain ⟨a,-,h⟩:=P.c_eq ne
  rw [P.beta_dvd,map_sub,sub_eq_zero,map_mul,map_pow] at h
  rw [h,norm_mul,norm_pow,PrismRaw.U,P.eval_ofL,P.eval_ofL,P.ζ_u,← exp_nat_mul,mul_neg]
  exact mul_le_of_le_one_right (exp_pos _).le (W.norm_ghost_le _ _)
variable [IsGalois ℚ K]
lemma branch_norm {i k:Node K J} (ne:i≠k) {m:ℕ} {x:Over K (W p A)}
    (hx:x∈W.branch (color v k) k.1.val^m) :
    ‖W.branchEval (color v i) i.1.val x‖ ≤
      exp (-(m*(P.c i k*((p.val:ℝ)^i.1.val*P.μ)))):=by
  obtain ⟨y,rfl⟩:=(P.mem_branch_pow k m x).mp hx
  rw [map_mul,map_pow,P.color_eval, ← map_pow, ← Algebra.smul_def, ← mul_neg,
    exp_nat_mul]
  apply (norm_smul_le ..).trans
  rw [norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (eval_le_one _ _ _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (beta_norm P ne) m)
def toll (p:Nat.Primes) (j:ℤ):=(p.val:ℝ)^(-max j 0)*log p.val
lemma toll_pos (p:Nat.Primes) (j:ℤ):0<toll p j :=
  mul_pos (zpow_pos (by exact_mod_cast p.property.pos) _)
    (log_pos (by exact_mod_cast p.property.one_lt))
omit [IsGalois ℚ K] in
lemma c_toll (u:Unram K p) (i k:Shift J) (hi:i.val=0) (hk:k.val≠0)
    (σ:Gal(K/ℚ)) :
    (P.c (i,σ) (k,frobeniusAt v^k.val*σ):ℝ)*P.μ=toll p k.val:=by
  rcases hk.lt_or_gt with h|h
  · let m:=(-k.val).toNat
    have em:(m:ℤ) = -k.val:=by omega
    have g:=P.c_unram_lt u (j:=k) (j':=i) (by exact h.trans_eq hi.symm) m (by omega)
      (frobeniusAt v^k.val*σ)
    rw [show frobeniusAt v^m*(frobeniusAt v^k.val*σ)=σ by
          rw [← mul_assoc, ← zpow_natCast,em,zpow_neg,inv_mul_cancel,one_mul]] at g
    rw [P.c_symm,g,P.e_mul,toll,max_eq_right h.le,hi]
  · have e:(k.val.toNat:ℤ)=k.val:=by omega
    have g:=P.c_unram_lt u (j:=i) (j':=k) (by exact hi.trans_lt h)
      k.val.toNat (by omega) σ
    rw [← zpow_natCast,e] at g
    rw [g,P.e_mul,toll,max_eq_left h.le]
variable [PrismAPI]
lemma norm_shift (u:Unram K p) (j:ℤ) (σ:Gal(K/ℚ)) (m:ℕ) (x:Over K (W p A))
    (hx:x∈W.branch (PrismRaw.changeColor v (frobeniusAt v^j*σ)) j^m) :
    ‖W.branchEval (PrismRaw.changeColor v σ) 0 x‖ ≤ exp (-(m*toll p j)):=by
  by_cases hj:j=0
  · subst j
    rw [zpow_zero,one_mul] at hx
    by_cases hm:m=0
    · simpa [hm] using eval_le_one (PrismRaw.changeColor v σ) 0 x
    · rw [(W.mem_branch ..).mp (Ideal.pow_le_self hm hx),norm_zero]
      exact (exp_pos _).le
  obtain ⟨P,_⟩:=PrismAPI.fine v (max j 0) 1 zero_lt_one
  let y:Shift (max j 0):=⟨0,le_max_right _ _⟩
  let z:Shift (max j 0):=⟨j,le_max_left _ _⟩
  have h:=branch_norm P (i:=(y,σ)) (k:=(z,frobeniusAt v^j*σ))
    (fun e=>hj (congrArg (fun t=>t.1.val) e.symm)) hx
  rw [show y.val=0 by rfl,zpow_zero,one_mul,c_toll P u y z rfl hj σ] at h
  exact h
open scoped Pointwise in
lemma norm_tag (u:Unram K p) (w:World S p α)
    (F:Frame S) {U:Set F.M} (hU:IsCell U) (j:ℤ) (σ:Gal(K/ℚ))
    (m:ℕ) (f:α→𝓞 K)
    (tag:w.Tag F (((p.val:ℝ)^j)•U)
      (PrismRaw.changeColor v (frobeniusAt v^j*σ)) m f) :
    ‖w.M.act.e F U (w.x.val (fun i=>v (σ (f i))))‖ ≤ exp (-(m*toll p j)):=by
  have h:=norm_shift (v:=v) u j σ m _ ((w.tag_iff_shift F hU _ m j f).mp tag)
  rw [w.M.branchEval_oe _ _ hU,w.branchEval_signal] at h
  exact h
end Shadow
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
variable {d:ℕ} {S:Stock d} {G:S.Table} {u v:S.Scalar}
variable {z x i:S.slot} {y:S.Y}
namespace Stock
private lemma exists_edge {I:Type} (a b:I→ℤ)
    (h : ∑ᶠ i,a i*b i≠0):∃ i,a i≠0∧b i≠0:=by
  by_contra k
  have:∀ i,a i*b i=0:=fun i =>
    by_contra fun hi=>k ⟨i,mul_ne_zero_iff.mp hi⟩
  exact h (by simp [this])
lemma edge_mul (h:S.mul u v z x≠0) :
    ∃ i,u z i≠0∧v i x≠0:=exists_edge (u z) (v · x) h
lemma edge_post (h:S.post u G z x y≠0) :
    ∃ i,u z i≠0∧G i x y≠0:=exists_edge (u z) (G · x y) h
lemma edge_pre (h:S.pre G u z x y≠0) :
    ∃ i,G z i y≠0∧u i x≠0:=exists_edge (G z · y) (u · x) h
end Stock
namespace Scalar
variable (a:Scalar S u)
include a
lemma place (h:u z x≠0):S.place z=S.place x :=
  congrArg S.cell (a.color h)
lemma row_zero (h:u z i≠0) (ne:x≠i):u z x=0 :=
  not_ne_iff.mp fun k=>ne (a.row k h)
lemma col_zero (h:u i x≠0) (ne:z≠i):u z x=0 :=
  not_ne_iff.mp fun k=>ne (a.col k h)
lemma mul_left (h:u z i≠0):S.mul u v z x=u z i*v i x :=
  finsum_eq_single (fun j=>u z j*v j x) i fun _ ne=>by rw [a.row_zero h ne,zero_mul]
lemma mul_right (h:u i x≠0):S.mul v u z x=v z i*u i x :=
  finsum_eq_single (fun j=>v z j*u j x) i fun _ ne=>by rw [a.col_zero h ne,mul_zero]
lemma post_apply (h:u z i≠0):S.post u G z x y=u z i*G i x y :=
  finsum_eq_single (fun j=>u z j*G j x y) i fun _ ne=>by rw [a.row_zero h ne,zero_mul]
lemma pre_apply (h:u i x≠0):S.pre G u z x y=G z i y*u i x :=
  finsum_eq_single (fun j=>G z j y*u j x) i fun _ ne=>by rw [a.col_zero h ne,mul_zero]
lemma mul (b:Scalar S v):Scalar S (S.mul u v) where
  trit z x:=by
    by_cases h:S.mul u v z x=0
    · simp [h]
    obtain ⟨i,ai,bi⟩:=Stock.edge_mul h
    rw [a.mul_left ai,abs_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (a.trit ..) (abs_nonneg _) (b.trit ..)
  row h k:=by
    obtain ⟨i,ai,bi⟩:=Stock.edge_mul h
    obtain ⟨j,aj,bj⟩:=Stock.edge_mul k
    obtain rfl:=a.row ai aj
    exact b.row bi bj
  col h k:=by
    obtain ⟨i,ai,bi⟩:=Stock.edge_mul h
    obtain ⟨j,aj,bj⟩:=Stock.edge_mul k
    obtain rfl:=b.col bi bj
    exact a.col ai aj
  color h:=by
    obtain ⟨i,ai,bi⟩:=Stock.edge_mul h
    exact (a.color ai).trans (b.color bi)
lemma neg:Scalar S (-u) where
  trit z x:=by simpa using a.trit z x
  row h k:=a.row (by simpa using h) (by simpa using k)
  col h k:=a.col (by simpa using h) (by simpa using k)
  color h:=a.color (by simpa using h)
omit a
lemma zero:Scalar S 0:=by constructor <;> simp
lemma identity:Scalar S S.identity where
  trit z x:=by by_cases h:z=x <;> simp [Stock.identity,h]
  row h k:=by simp [Stock.identity] at h k;exact h.symm.trans k
  col h k:=by simp [Stock.identity] at h k;exact h.trans k.symm
  color h:=by simp [Stock.identity] at h;rw [h]
end Scalar
namespace Gate
lemma zero:Gate S 0:=by constructor <;> simp
lemma neg (g:Gate S G):Gate S (-G) where
  trit z x y:=by simpa using g.trit z x y
  tags h:=g.tags (by simpa using h)
lemma post (g:Gate S G) (a:Scalar S u):Gate S (S.post u G) where
  trit z x y:=by
    by_cases h:S.post u G z x y=0
    · simp [h]
    obtain ⟨i,ai,gi⟩:=Stock.edge_post h
    rw [a.post_apply ai,abs_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (a.trit ..) (abs_nonneg _) (g.trit ..)
  tags h:=by
    obtain ⟨i,ai,gi⟩:=Stock.edge_post h
    rw [a.place ai]
    exact g.tags gi
lemma pre (g:Gate S G) (a:Scalar S u):Gate S (S.pre G u) where
  trit z x y:=by
    by_cases h:S.pre G u z x y=0
    · simp [h]
    obtain ⟨i,gi,ai⟩:=Stock.edge_pre h
    rw [a.pre_apply ai,abs_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (g.trit ..) (abs_nonneg _) (a.trit ..)
  tags h:=by
    obtain ⟨i,gi,ai⟩:=Stock.edge_pre h
    rw [← a.place ai]
    exact g.tags gi
end Gate
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems
private lemma reindex_ent {M:Type*} {α:M→Type} {K:Gems.Clock}
    {p:Db α K} (h:Db.Invariant p)
    {c d:Ctx α} (r:c.Reindex d) {A:Type} (f:d.Ω→A) :
    p.ent c (f ∘ r.b)=p.ent d f:=by
  have w:=h.reindex r none 0 (.exact 1 f)
  rw [OAI.NumberTheory.RankCircuits.Flow.Test.exact_pull] at w
  exact w
namespace Arrow.Lyric
variable {g:Grid} {S:Shape g}
abbrev Six (S:Shape g):=(Duo (Duo S)).prod (Duo (Duo (Duo S)))
abbrev braid:(Six S).Iso (Read S) where
  toFun z:=Col.tuple z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2
  invFun f:=((f .x,f .y),((f .a,f .b),(f .c,f .d)))
  left_inv _:=rfl
  right_inv _:=by funext i;cases i <;> rfl
  map_add' _ _:=by funext i;cases i <;> rfl
  map_smul' _ _:=by funext i;cases i <;> rfl
def chord (L:Lyric S):=L.matrix.comp braid.toLinearMap
end Arrow.Lyric
namespace Gate.Script
open Arrow Arrow.Lyric
variable (t:Script) (r:Shard)
abbrev first (p:t.Price r):Db (t.cat r).Sym t.clock :=
  p ∘ (t.cat r).offer.query
abbrev note (x:t.Mark):Bundle (t.cat r) (t.Pair r) := .single (t.cat r) (.mark x)
abbrev chorus (x y a b c d:t.Mark):Bundle (t.cat r) (Six (t.S r)) :=
  let n:=t.note r
  ((n x).prod (n y)).prod (((n a).prod (n b)).prod ((n c).prod (n d)))
private abbrev idx:((Unit ⊕ Unit) ⊕ ((Unit ⊕ Unit) ⊕ Unit ⊕ Unit)) ≃ Col where
  toFun:=let h i j:=Sum.elim (fun _=>i) (fun _=>j);
           Sum.elim (h .x .y) (Sum.elim (h .a .b) (h .c .d))
  invFun:=Col.tuple (.inl (.inl ())) (.inl (.inr ()))
    (.inr (.inl (.inl ()))) (.inr (.inl (.inr ())))
    (.inr (.inr (.inl ()))) (.inr (.inr (.inr ())))
  left_inv:=by rintro ((_|_)|((_|_)|(_|_))) <;> rfl
  right_inv z:=by cases z <;> rfl
private abbrev crew (x y a b c d:t.Mark) :
    ((t.cat r).offer.ctx (t.chorus r x y a b c d).ctx).Reindex
      ((t.read r).ctx (ctx (t.S r) (Col.tuple x y a b c d))) where
  a:=idx
  b:=Equiv.arrowCongr (.refl _) braid.toEquiv
  ha:=by rintro ((_|_)|((_|_)|(_|_))) <;> rfl
  hb:=by rintro ((_|_)|((_|_)|(_|_))) z <;> rfl
lemma chorus_ent {p:t.Price r} (hp:Db.Invariant p) (L:Lyric (t.S r))
    (x y a b c d:t.Mark) :
    (t.first r p).ent (t.chorus r x y a b c d).ctx (L.chord.compLeft _) =
    L.ent (t.lyr r p) (Col.tuple x y a b c d) :=
  reindex_ent hp (crew t r x y a b c d) (L.matrix.compLeft _)
abbrev gong (s:t.stock.Scalar):(Duo (t.Pair r)).Hom (t.Pair r) :=
  let f:=t.slotMul r s
  let u:=f.comp (fst (S:=t.S r))
  let v:=f.comp (snd (S:=t.S r))
  snd (S:=t.Pair r)+(u.prod v).comp (fst (S:=t.Pair r))
private abbrev duoCast (x:t.Mark) :
    let c:=Ctx.single (aln (t.S r) t.Mark) x
    let n:=t.note r x
    ((t.cat r).offer.ctx (n.prod n).ctx).Reindex ((t.read r).ctx (c.prod c)) where
  a := .refl _
  b:={
    toFun z:=(fun i=>(z i).1,fun i=>(z i).2)
    invFun y i:=(y.1 i,y.2 i)
    left_inv _:=rfl
    right_inv _:=rfl
  }
  ha i:=by cases i <;> rfl
  hb i:=by cases i <;> intros <;> rfl
lemma gong_ent {p:t.Price r} (hp:Db.Invariant p) (u:t.U) (s) :
    let n:=t.note r (.mask (some u))
    (t.first r p).ent (n.prod n).ctx ((t.gong r s).compLeft _) =
    t.PlainSum r p u s :=
  reindex_ent hp (duoCast t r (.mask (some u)))
    (fun z i=>z.2 i+(t.slotMul r s (z.1 i).1,t.slotMul r s (z.1 i).2))
end Gate.Script
end OAI.NumberTheory.EllipticRank
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open WeierstrassCurve Affine
def standard (a b:ℤ) (F:Type*) [Field F] :=
  ((shortCurve a b).map (Int.castRingHom F)).toAffine
abbrev Points (a b:ℤ) (F:Type*) [Field F]:=(standard a b F).Point
lemma shortCurve_delta (a b):(shortCurve a b).Δ=discriminant a b:=by
  simp [shortCurve,discriminant,Δ,b₂,b₄,b₆,b₈]
  ring
namespace standard
variable {a b:ℤ} {F:Type*} [Field F]
lemma nonsingular (s:Smooth a b F) (x y) :
    (standard a b F).Nonsingular x y↔On a b x y:=by
  have h:(standard a b F).Δ≠0:=by
    simp only [standard,toAffine,map_Δ,shortCurve_delta]
    exact s
  rw [←equation_iff_nonsingular_of_Δ_ne_zero h,equation_iff]
  simp [standard,toAffine,shortCurve,On]
lemma neg_y (x y):(standard a b F).negY x y = -y:=by
  simp [negY,standard,toAffine,shortCurve]
def x:Points a b F→F
  | .zero=>0
  | .some u _ _=>u
def y:Points a b F→F
  | .zero=>0
  | .some _ v _=>v
lemma some_ne (x y) (h:(standard a b F).Nonsingular x y) :
    Point.some x y h≠0:=nofun
variable [DecidableEq F]
lemma slope {x y u v:F} (h:On a b x y) (h':On a b u v)
    (ne:¬ (x=u∧y=(standard a b F).negY u v)) :
    Slope a x y u v ((standard a b F).slope x u y v):=by
  rcases ne_or_eq x u with hx|rfl
  · rw [slope_of_X_ne hx]
    exact .of_ne h h' hx (div_mul_cancel₀ _ (sub_ne_zero.mpr hx))
  have ny:=mt (And.intro rfl) ne
  have eq:y=v:=(sq_eq_sq_iff_eq_or_eq_neg.mp
    ((show y^2=_ from h).trans (show v^2=_ from h').symm)).resolve_right
      (by rwa [neg_y] at ny)
  subst v
  rw [slope_of_Y_ne rfl ny]
  apply Slope.self
  rw [show 2*y=y - (standard a b F).negY x y by rw [neg_y];ring,
    div_mul_cancel₀ _ (sub_ne_zero.mpr ny)]
  simp [standard,toAffine,shortCurve]
def curve (s:Smooth a b F):Curve a b F (Points a b F) where
  smooth:=s
  x:=x
  y:=y
  x0:=rfl
  y0:=rfl
  on:=by
    rintro (_|⟨u,v,h⟩) hp
    · exact (hp rfl).elim
    exact (nonsingular s u v).mp h
  exists_pt:=by
    intro u v h
    have ns:=(nonsingular s u v).mpr h
    exact ⟨_,some_ne u v ns,rfl,rfl⟩
  inj:=by
    rintro (_|⟨x,y,h⟩) (_|⟨u,v,h'⟩) hp hq e e'
    all_goals first | exact (hp rfl).elim | exact (hq rfl).elim | skip
    change x=u at e
    change y=v at e'
    subst u v;rfl
  x_neg:=by
    rintro (_|_)
    · rfl
    rw [Point.neg_some];rfl
  y_neg:=by
    rintro (_|_)
    · exact (neg_zero).symm
    rw [Point.neg_some]
    exact neg_y ..
  add:=by
    rintro (_|⟨x,y,h⟩) (_|⟨u,v,h'⟩) hp hq ne
    all_goals first | exact (hp rfl).elim | exact (hq rfl).elim | skip
    have nv:¬ (x=u∧y=(standard a b F).negY u v):=by
      rintro ⟨rfl,rfl⟩
      exact ne (eq_neg_iff_add_eq_zero.mp (by rw [Point.neg_some]))
    rw [Point.add_some nv]
    simp only [standard.x,standard.y]
    refine ⟨_,slope ((nonsingular s ..).mp h) ((nonsingular s ..).mp h') nv, ?_, ?_⟩
    · simp [addX,standard,toAffine,shortCurve]
    · rw [addY,neg_y,negAddY];ring
end standard
lemma Curve.finite {a b:ℤ} {F G:Type*} [Field F] [AddCommGroup G]
    (E:Curve a b F G) [Finite F]:Finite G:=by
  classical
  refine Finite.of_injective (fun p↦(decide (p=0),E.x p,E.y p)) ?_
  intro p q e
  simp only [Prod.mk.injEq,decide_eq_decide] at e
  exact E.ext e.1 e.2.1 e.2.2
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems.Ctx
open Reindex
variable {W:Type*} {α:W→Type}
def Project (c d:Ctx α) (f:c.Ω→d.Ω) :=
  ∃ i:d.I ↪ c.I,(∀ j,d.slot j=c.slot (i j)) ∧
    ∀ x j,cell d j (f x)=cell c (i j) x
namespace Project
variable {c d e p:Ctx α}
lemma refl (c:Ctx α):Project c c id :=
  ⟨.refl _,fun _=>rfl,fun _ _=>rfl⟩
lemma comp {f g} (k:Project d e g) (h:Project c d f):Project c e (g ∘ f) :=
  let ⟨i,a,b⟩:=h;let ⟨j,a',b'⟩:=k
  ⟨j.trans i,fun l=>(a' l).trans (a _),fun _ _=>(b' ..).trans (b ..)⟩
lemma fst (c d:Ctx α):Project (c.prod d) c Prod.fst :=
  ⟨.inl,fun _=>rfl,fun _ _=>rfl⟩
lemma snd (c d:Ctx α):Project (c.prod d) d Prod.snd :=
  ⟨.inr,fun _=>rfl,fun _ _=>rfl⟩
lemma proj {I:Type} [Fintype I] (c:I→Ctx α) (j) :
    Project (pi c) (c j) (fun x=>x j) :=
  ⟨⟨fun i=>⟨j,i⟩,by intro _ _ h;exact eq_of_heq (Sigma.mk.inj h).2⟩,fun _=>rfl,fun _ _=>rfl⟩
lemma prod {f g} (h:Project c d f) (k:Project e p g) :
    Project (c.prod e) (d.prod p) (fun x=>(f x.1,g x.2)):=by
  obtain ⟨i,a,b⟩:=h;obtain ⟨j,u,v⟩:=k
  exact ⟨i.sumMap j,by rintro (_|_);exact a _;exact u _,
    by rintro x (_|_);exact b _ _;exact v _ _⟩
lemma of_reindex (r:Reindex c d):Project c d r.b :=
  ⟨r.a.symm.toEmbedding,r.symm.ha,by
    intro x j
    change _=cell c (r.a.symm j) x
    rw [r.cell_eq,Equiv.apply_symm_apply]⟩
private lemma iso (i:d.I ≃ c.I) (a:∀ j,d.slot j=c.slot (i j)) :
    ∃ r:Reindex c d,r.a.symm=i:=by
  let g:∀ j,α (d.slot j) ≃ α (c.slot (i j)):=fun j => .cast <| congrArg α (a j)
  let f:=d.symbols.trans ((i.piCongr g).trans c.symbols.symm)
  refine ⟨Reindex.symm ⟨i,f,a,?_⟩,rfl⟩
  intro j x
  change g j (d.symbols x j)=c.symbols (f x) (i j)
  simp [f]
lemma split {f} (h:Project c d f) :
    ∃ e:Ctx α, ∃ r:Reindex c (d.prod e), ∀ x,f x=(r.b x).1:=by
  classical
  obtain ⟨i,a,b⟩:=h
  let e:=ofFamily α (fun j:{j // j∉Set.range i}=>c.slot j.1)
  let k:(d.prod e).I ≃ c.I :=
    (Equiv.sumCongr (Equiv.ofInjective _ i.injective) (.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range i))
  obtain ⟨r,w⟩:=iso k (by rintro (_|_);exact a _;rfl)
  refine ⟨e,r,fun x=>d.symbols.injective (funext fun j => ?_)⟩
  have:cell d j (f x)=cell d j (r.b x).1:=by
    rw [b]
    change cell c (k (.inl j)) x=cell (d.prod e) (.inl j) (r.b x)
    rw [← w,r.cell_eq,Equiv.apply_symm_apply]
  exact eq_of_heq (Sigma.mk.inj this).2
end Project
end Ctx
end Gems
end EllipticRank
end NumberTheory
end OAI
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
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
variable {T:Config S K α} {b:Band} {f:α→𝓞 K} {t:ℝ}
def Shutter (b:Band) (t:ℝ) (e:Band):Prop :=
  -1<t∧t<1∧e.a=b.a/(1+t)∧e.b=b.b/(1-t)
lemma shutter_zero (b:Band):Shutter b 0 b:=by simp [Shutter]
lemma planted {A:Spectrum.Arena C v.2} {w:World S v.1 α} (h:(x.attach T).Watches A w)
    (mem:⟨b,f,t,1⟩∈T.sensors)
    {e:Band} (he:Shutter b t e) (F:Frame S) (j:Band) (hj:j.Inside e) :
    w.Tag F (F.slab j) v.2 1 f:=by
  apply (w.tag_one F (F.slab_cell j) _ _).mpr
  rw [← norm_eq_zero]
  let word:=(Word.leaf (fun i=>v.2 (f i))).cut F _ (F.slab_cell j)
  suffices w.N word≤0 by
    simpa [World.N,word,Model.Symbol.eval] using this
  rcases he with ⟨ht,ht',ea,eb⟩
  have hp:=neg_lt_iff_pos_add'.mp ht
  have hm:=sub_pos.mpr ht'
  let δ:=min (j.a*(1+t) - b.a) (b.b - j.b*(1-t))
  have pos:0<δ :=
    lt_min (sub_pos.mpr ((div_lt_iff₀ hp).mp (ea ▸ hj.1)))
      (sub_pos.mpr ((lt_div_iff₀ hm).mp (eb ▸ hj.2)))
  have tn:Tendsto Clock.now horizon atTop :=
    tendsto_atTop.2 Clock.eventually_now
  apply le_of_tendsto_of_tendsto (h.atWord word)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tn.atTop_mul_const pos))
  filter_upwards [h.exposed,tn.eventually (eventually_gt_atTop 0)] with s hs hn
  let z:Sensor K Ω:=⟨b,f ∘ x.port,s.now*t,s.now⟩
  dsimp [Session.signal,word]
  rw [Word.map,Word.map]
  refine A.sensor hs.valid (z:=z) ?_ ?_ (hs.held.comp f) F j (s.now*δ) ?_
  · dsimp only [Reel.bare]
    rw [Reel.attach_cfg,sensors_add]
    apply Multiset.mem_add.mpr
    right
    rw [pull,sensors_map,scale,sensors_map]
    refine Multiset.mem_map.mpr ⟨_,Multiset.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    simp [z]
  · exact ⟨sub_neg.mpr (mul_lt_of_lt_one_right hn ht'),by
      simpa [add_comm,z,Sensor.plus,mul_add] using mul_pos hn hp⟩
  · intro r hr
    dsimp [z,Sensor.tent,Sensor.plus,Sensor.minus]
    have d₁:δ≤r*(1+t) - b.a :=
      (min_le_left _ _).trans (by gcongr;exact hr.1.le)
    have d₂:δ≤b.b - r*(1-t) :=
      (min_le_right _ _).trans (by gcongr;exact hr.2.le)
    exact le_min (by linarith [mul_le_mul_of_nonneg_left d₁ hn.le])
      (by linarith [mul_le_mul_of_nonneg_left d₂ hn.le])
lemma Estate.plant [WAPI] [IsGalois ℚ K] {k:Kit C} (E:Estate k) (hx:x.Stock)
    (hT:T.Good) (mem:⟨b,f,t,1⟩∈T.sensors)
    {e:Band} (he:Shutter b t e) :
    (k.desk (hx.upgrade hT)).Tag e f:=by
  intro v F j hj
  exact World.TagRules.carries_tag ((E.intermediate hx hT v).comp f) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (planted ((hx.attach hT).watches _) mem he F j hj)
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
variable {n m:ℕ} {P:Pt}
lemma Model.auto_grid (E:Model) (g) :
    E.auto g P∈grid n↔P∈grid n:=by simp [mem_grid,←map_nsmul]
end OAI.NumberTheory.RankCircuits.EC
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
namespace Gems
open OAI.NumberTheory.RankCircuits.Flow
def Admits {P:Ports} (book:P.Label→Prop):Band P→Prop
  | .exact _=>True
  | .probe e=>book e
def Qualified {P:Ports} {Ω:Type} (book:P.Label→Prop) (t:Test P Ω) :=
  ∀ r∈t,Admits book r.band
end Gems
namespace FQ
abbrev Book (K:Clock):=(v:K.V)→(K.hot v).Label→Prop
abbrev admits {K:Clock} (book:Book K):(v:Option K.V)→(K.ports v).Label→Prop
  | none=>fun _=>True
  | some v=>book v
def Requested {P:Inv.Palette} (book:Book P.K):P.Ticket→Prop
  | .add j=>∀ i,Qualified (admits book j.v) (j.list.slot i).t
  | _=>True
structure Reader (P:Inv.Palette) (E:P.Extra) (book:Book P.K) where
  table:Oracle.World→P.Table
  fee:Oracle.World→P.C.Tok→ℝ
  blanket (w):Inv.Palette.Blanket (table w)
  cap (w):Inv.Palette.Cap (fee w)
  honors (t:P.Ticket) (q:Requested book t) :
    ∃ x:Oracle.Ticket, ∀ w:Oracle.World,w.card≤P.s.M→x∈w →
      Inv.Palette.Holds E (table w) (fee w) t
namespace Reader
variable {P:Inv.Palette} {E:P.Extra} {b:Book P.K} (r:Reader P E b)
def quote (u:Query P.C.tokens.Sym P.K):Oracle.Reader :=
  fun w=>r.table w u
def spend (t:P.C.Tok):Oracle.Reader :=
  fun w=>r.fee w t
def fresh (u:Query P.C.Sym P.K):Oracle.Reader :=
  r.quote (P.C.offer.query u)
def ask (v) (d:Block P.C.Sym (P.K.ports v)):Oracle.Reader :=
  r.fresh ⟨d.c,v,d.s,d.t⟩
end Reader
structure Frame extends Inv.Palette where
  extra:toPalette.Extra
  key_small:Countable C.Key
  book:Book K
  reader:Reader toPalette extra book
  depth:ℝ
  depth_nn:0≤depth
  depth_le:depth ≤ s.B
  Label:Type
  labels:Finset Label
  group:Label→Finset K.V
  grouped (p) (hp:p∈labels):(∑ v∈group p,K.wt v)=1
  disjoint (p q) (hp:p∈labels) (hq:q∈labels) (h:p≠q) :
    Disjoint (group p) (group q)
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum
open scoped TensorProduct Pointwise
namespace Widen
variable {S:Scene} {C A:Type*} [CommRing C] [CommRing A] [Algebra C A]
  (K:Type*) [CommRing K] (p:Action S C A) (F:Frame S)
def op (U:Set F.M):K ⊗[ℤ] A →ₗ[K] K ⊗[ℤ] A :=
  ((p.e F U).restrictScalars ℤ).baseChange K
@[simp]
lemma op_tmul (U:Set F.M) (k:K) (a:A) :
    op K p F U (k ⊗ₜ a)=k ⊗ₜ p.e F U a :=
  LinearMap.baseChange_tmul ..
lemma times {U V W:Set F.M} (hu:IsCell U) (hv:IsCell V)
    (hw:IsCell W) (h:U+V ⊆ W) (a b) :
    op K p F W (op K p F U a*op K p F V b) =
      op K p F U a*op K p F V b:=by
  induction a using TensorProduct.inductionWithZero with
  | zero=>simp
  | add _ _ ha hb=>rw [map_add,add_mul,map_add,ha,hb]
  | tmul =>
    induction b using TensorProduct.inductionWithZero with
    | zero=>simp
    | add _ _ ha hb=>rw [map_add,mul_add,map_add,ha,hb]
    | tmul =>
      rw [op_tmul,op_tmul,Algebra.TensorProduct.tmul_mul_tmul,op_tmul,
        p.mul F hu hv hw h (p.idempotent F hu _) (p.idempotent F hv _)]
lemma crossing {G:Frame S} {U V}
    (h:Tandem false F G U V) (a) :
    op K p G V (op K p F U a)=op K p F U a:=by
  induction a using TensorProduct.inductionWithZero with
  | zero=>simp
  | add _ _ ha hb=>rw [map_add,map_add,ha,hb]
  | tmul=>rw [op_tmul,op_tmul,p.cross h (p.idempotent F h.cell _)]
def action:Action S K (K ⊗[ℤ] A) where
  e:=op K p
  univ F a:=by
    induction a using TensorProduct.inductionWithZero <;> simp_all [p.univ]
  empty F a:=by
    induction a using TensorProduct.inductionWithZero <;> simp_all [p.empty]
  cut F _ _ _ h a:=by
    induction a using TensorProduct.inductionWithZero with
    | zero=>simp
    | tmul=>simp only [op_tmul, ← TensorProduct.tmul_add,p.cut F h]
    | add _ _ ha hb =>
      simp only [map_add]
      rw [add_add_add_comm,ha,hb]
  inter F _ _ hU hV a:=by
    induction a using TensorProduct.inductionWithZero <;> simp_all [p.inter F hU hV]
  one F _ h h0:=by rw [Algebra.TensorProduct.one_def,op_tmul,p.one F h h0]
  one_zero F _ h h0:=by
    rw [Algebra.TensorProduct.one_def,op_tmul,p.one_zero F h h0,TensorProduct.tmul_zero]
  mul F _ _ _ hu hv hw h _ _ ha hb:=by
    rw [← ha, ← hb]
    exact times K p F hu hv hw h _ _
  cross h _ ha:=by
    rw [← ha]
    exact crossing K p _ h _
lemma tmul (U:Set F.M) (k:K) (a:A) :
    (action K p).e F U (k ⊗ₜ a)=k ⊗ₜ p.e F U a :=
  op_tmul ..
end Widen
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y:C.Obj}
namespace Obj.Sub
variable (U:X.Sub) (V:Y.Sub)
lemma zone_inc_image (W:U.obj.Sub):(U.inc.image W).zone=W.zone:=by
  erw [inc,U.desc_inc.zone_image W]
  have e:W.zone.image (Knobs.id _)=W.zone:=by apply Zone.ext;intro a;simp [Zone.mem_image]
  erw [e]
  exact sup_eq_left.mpr W.lo
lemma inc_prod:U.inc.prod V.inc=(U.prod V).inc:=by
  apply Hom.ext;intro x
  induction x using El.ind
  rename_i p h
  refine Eq.trans ?_ ((U.prod V).inc_view p h).symm
  apply El.ext
  · simp;erw [El.view_fst];rfl
  · simp;erw [El.view_snd];rfl
end Obj.Sub
namespace Hom
variable {U:X.Sub} {V:Y.Sub} (g:(HX.Hom U.obj V.obj))
def billboard:((HX.Obj.prod X Y)).Sub:=(U.inc.prod V.inc).image g.graph
lemma zone_billboard:g.billboard.zone=g.graph.zone:=by
  rw [billboard,Sub.inc_prod]
  exact (U.prod V).zone_inc_image g.graph
lemma mem_billboard {s} (x:X.El s) (y:Y.El s) :
    ((g.billboard).contains (x.pair y)) ↔ ∃ a,U.inc a=x∧V.inc (g a)=y:=by
  simp [billboard,mem_image,El.exists_pair,El.ext_iff]
@[simp] theorem inc_mem_billboard {s} (a:U.obj.El s) (b:V.obj.El s) :
    ((g.billboard).contains ((U.inc a).pair (V.inc b)))↔g a=b:=by simp [mem_billboard]
lemma billboard_graph (f:(HX.Hom X Y)) (h:V.inc.comp g=f.comp U.inc) :
    g.billboard=f.graph⊓U.prod V:=by
  apply Sub.ext;intro z
  obtain ⟨x,y,rfl⟩:∃ x y,x.pair y=z:=⟨z.fst,z.snd,by apply El.ext <;> simp⟩
  simp [mem_billboard]
  constructor
  · rintro ⟨a,rfl,rfl⟩
    simpa using (congr h a).symm
  · rintro ⟨rfl,hx,-⟩
    obtain ⟨a,rfl⟩:∃ a,U.inc a=x:=mem_range.mp (by rwa [Sub.inc_range])
    exact ⟨a,rfl,by simpa using congr h a⟩
lemma zone_graph_restrict (f:(HX.Hom X Y)) (h:V.inc.comp g=f.comp U.inc) :
    g.graph.zone=f.graph.zone⊓U.zone.prod V.zone:=by
  rw [← g.zone_billboard,g.billboard_graph f h];rfl
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.SaleRow
open NSA HX HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {w:κ.Wire}
  {n:ℕ} {X Y Z:C.Obj}
def cord (w:κ.Wire):ℕ→κ.Wire
  | 0=>w
  | n+1=>Knobs.prod w (cord w n)
def zips (U:C.Zone w):∀ n,C.Zone (cord w n)
  | 0=>U
  | n+1=>U.prod (zips U n)
lemma zips_mono {U V:C.Zone w} (h:U≤V) :
    ∀ n,zips U n≤zips V n
  | 0=>h
  | n+1=>by
    intro _ _ hmem
    obtain ⟨a,b⟩:=Zone.mem_prod.mp hmem
    exact Zone.mem_prod.mpr ⟨h a,zips_mono h n b⟩
def tuple (n:ℕ) (X:C.Obj):C.Obj where
  wire:=cord X.wire n
  num:=zips X.num n
  den:=zips X.den n
  le:=zips_mono X.le n
def cut (n:ℕ) (U:X.Sub):(tuple n X).Sub where
  zone:=zips U.zone n
  lo:=zips_mono U.lo n
  hi:=zips_mono U.hi n
def stripe:{n:ℕ}→(Fin (n+1)→((HX.Hom X Y)))→((HX.Hom (tuple n X) Y))
  | 0,f=>f 0
  | _+1,f=>(f 0).copair (stripe (fun i=>f i.succ))
def block:(n:ℕ)→((HX.Hom X Y))→((HX.Hom (tuple n X) (tuple n Y)))
  | 0,f=>f
  | n+1,f=>f.prod (block n f)
lemma comp_stripe (g:(HX.Hom Y Z)) (f:Fin (n+1)→((HX.Hom X Y))) :
    g.comp (stripe f)=stripe (fun i=>g.comp (f i)):=by
  induction n with
  | zero=>rfl
  | succ n ih =>
    change g.comp ((f 0).copair (stripe (fun i=>f i.succ))) =
      (g.comp (f 0)).copair (stripe (fun i=>g.comp (f i.succ)))
    rw [← ih]
    apply Hom.ext;intro z;simp
lemma stripe_block (g:Fin (n+1)→((HX.Hom Y Z))) (f:(HX.Hom X Y)) :
    (stripe g).comp (block n f)=stripe (fun i=>(g i).comp f):=by
  induction n with
  | zero=>rfl
  | succ n ih =>
    change ((g 0).copair (stripe (fun i=>g i.succ))).comp (f.prod (block n f)) =
      ((g 0).comp f).copair (stripe (fun i=>(g i.succ).comp f))
    rw [← ih]
    apply Hom.ext;intro z;simp
end OAI.NumberTheory.RankCircuits.Square.SaleRow
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open Catalog
variable {g:Grid} {C:Catalog.{0,0} g}
lemma Shape.finite_iso (α β:Shape g):Finite (α.Iso β) :=
  Finite.of_injective (fun e:α.Iso β=>(⇑e:α.Sig→β.Sig)) DFunLike.coe_injective
local instance (R M N:Type) [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Finite M] [Finite N] :
    Finite (M ≃ₗ[R] N) :=
  Finite.of_injective (fun e:M ≃ₗ[R] N=>(⇑e:M→N)) DFunLike.coe_injective
instance (g:Grid):Countable (Shape.Code g):=by
  apply Function.Surjective.countable
    (f:=fun t:Σ n,Fin n → g.C=>⟨t.1,t.2⟩)
  intro t
  exact ⟨⟨t.n,t.cell⟩,rfl⟩
namespace Catalog
variable [Countable C.Key]
private lemma tok_layer (n:ℕ):{ t:C.Tok | t.depth<n }.Countable:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    let T:={ t:C.Tok | t.depth<n }
    have:Countable T:=ih
    let make:(Σ (m:ℕ) (x:Fin m→T) (K I:Shape.Code g),
        ((SlotList.ofFamily fun i=>(x i).val).bundle C.tokens).Iso (K.shape.prod I.shape) ×
        Bool)→C.Tok :=
      fun ⟨m,x,K,I,e,b⟩=>Fork.child ⟨m,fun i=>(x i).val,K,I,e⟩ b
    apply ((Set.countable_range (Tok.seed (C:=C))).union (Set.countable_range make)).mono
    intro t
    induction t using Tok.induction with
    | seed x=>exact fun _ => .inl ⟨x,rfl⟩
    | child f b =>
      intro h
      right
      exact ⟨⟨f.n,fun i=>⟨f.arg i,(f.arg_lt i).trans_le (Nat.le_of_lt_succ h)⟩,
        f.K,f.I,f.e,b⟩,rfl⟩
instance:Countable C.Tok:=by
  rw [← Set.countable_univ_iff]
  apply (Set.countable_iUnion tok_layer).mono
  exact fun t _=>Set.mem_iUnion.mpr ⟨_,Nat.lt_succ_self t.depth⟩
end Catalog
end Gems
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {X Y Z:C.Obj}
lemma sold_out {R T:((HX.Obj.prod X Y)).Sub} {sample:X.El ⊤ → Prop}
    (zero:sample 0)
    (gen:∀ U:X.Sub,(∀ a,sample a→((U).contains a))→U = ⊤)
    (agree:∀ {a:X.El ⊤} {b},sample a→((R).contains (a.pair b))→((T).contains (a.pair b)))
    (fee:T.vert.dim+X.dim≤R.dim) :
    R=T:=by
  have v:R.vert≤T.vert:=by
    rw [Sub.le_iff]
    exact fun _ h=>Sub.mem_vert.mpr (agree zero (Sub.mem_vert.mp h))
  have dom:R.dom = ⊤ :=
    Sub.eq_of_le_of_dim_ge le_top (by
      rw [Sub.dim_top]
      linarith only [fee,R.dim_vert_add_dom,Sub.dim_mono v])
  let S:=R⊓T
  have sd:S.dom = ⊤ := by
    refine gen _ fun a h => ?_
    have:((R.dom).contains a):=by rw [dom];simp
    obtain ⟨b,m⟩:=Sub.mem_dom.mp this
    exact Sub.mem_dom.mpr ⟨b,Sub.mem_inf.mpr ⟨m,agree h m⟩⟩
  have sv:R.vert≤S.vert:=by
    rw [Sub.le_iff]
    exact fun _ h=>Sub.mem_vert.mpr (Sub.mem_inf.mpr
      ⟨Sub.mem_vert.mp h,Sub.mem_vert.mp (v h)⟩)
  have rs:S=R:=Sub.eq_of_le_of_dim_ge inf_le_left (by
    rw [←S.dim_vert_add_dom,←R.dim_vert_add_dom,sd,dom]
    exact add_le_add (Sub.dim_mono sv) le_rfl)
  apply Sub.eq_of_le_of_dim_ge (rs.symm.le.trans inf_le_right)
  rw [←T.dim_vert_add_dom]
  exact (add_le_add le_rfl T.dom.dim_le).trans fee
lemma mask_fee {R T:((HX.Obj.prod X Y)).Sub} (f:(HX.Hom Y Z)) (epi:f.Surjective)
    (vert:T.vert=f.ker) (dim:X.dim+Y.dim - Z.dim≤R.dim) :
    T.vert.dim+X.dim≤R.dim:=by
  rw [vert]
  have d:=f.dim_ker_add_range
  rw [epi.range,Sub.dim_top] at d
  linarith only [d,dim]
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls] {s:Obs G}
variable {A B:kx.Wire} {X Y:C.Obj} {t u:G.R}
variable {I:NSA.Obj.{0}} {F:I→C.Obj}
namespace Obj.El
@[simp] theorem eval_roll [G.Small I] (x:(Obj.pi F).El s) (t:G.R) (i:I) :
    (x.roll t).eval i=(x.eval i).roll t :=
  Hom.apply_roll _ x t
end Obj.El
namespace Obj.Sub
variable [G.Small I] {U:I→X.Sub}
lemma roll_join (hU:Legal U) :
    (join U).roll t=join (fun i=>(U i).roll t):=by
  have l:Legal (fun i=>(U i).roll t):=legal_fun fun J _ h =>
    ((legal_roll.map (legal_auto X J)).app (hU.map h)).app (legal_auto t J)
  apply eq_of_forall_ge_iff
  intro W
  rw [roll_le,join_le_iff hU,join_le_iff l]
  simp only [roll_le]
variable {V:∀ i,(F i).Sub}
lemma roll_pi (hF:Legal F) (hV:Legal V) :
    (pi V).roll t=pi (fun i=>(V i).roll t):=by
  have l:Legal (fun i=>(V i).roll t):=legal_fun fun J _ h =>
    ((legal_roll.map (hF.map h)).app (hV.map h)).app (legal_auto t J)
  have m:Legal (fun i=>(Hom.single F i).image (V i)):=legal_fun fun J _ h =>
    (((Hom.legal_image.map (hF.map h)).app (legal_auto (Obj.pi F) J)).app
      ((((Hom.legal_single.map (legal_auto I J)).app (plot_proof fun _ => ‹G.Small I›)).app (hF J)).app h)).app
      (hV.map h)
  rw [pi_eq_join hF hV,roll_join m,pi_eq_join hF l]
  simp only [Hom.image_roll]
lemma back_pi (hF:Legal F) (hV:Legal V) :
    (pi V).back t=pi (fun i=>(V i).back t):=by
  have l:Legal (fun i=>(V i).back t):=legal_fun fun J _ h =>
    ((legal_back.map (hF.map h)).app (hV.map h)).app (legal_auto t J)
  apply Obj.Sub.ext
  intro x
  rw [mem_back,mem_pi hF hV,mem_pi hF l]
  simp only [mem_back,El.eval_roll]
end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} [C.Rolls]
variable {X Y:C.Obj} {U V:X.Sub} {B m n k:G.R}
namespace Obj
namespace Sub
lemma roll_prod (U:X.Sub) (V:Y.Sub) (t:G.R) :
    (U.prod V).roll t=(U.roll t).prod (V.roll t):=by
  apply ext;rw [El.forall_pair]
  simp [mem_roll,El.exists_pair,El.pair_roll]
  intro x y
  exact ⟨by rintro ⟨_,_,⟨a,b⟩,c,d⟩;exact ⟨⟨_,a,c⟩,⟨_,b,d⟩⟩,
    by rintro ⟨⟨_,a,c⟩,⟨_,b,d⟩⟩;exact ⟨_,_,⟨a,b⟩,c,d⟩⟩
lemma Free.prod (u:U.Free B m) {V:Y.Sub} (v:V.Free B n) :
    (U.prod V).Free B (m+n) where
  nonneg:=u.nonneg
  dim_roll t:=by
    rw [roll_prod,dim_prod,u.dim_roll,v.dim_roll,mul_add]
end Sub
lemma rollIm_prod (X Y:C.Obj) (t:G.R) :
    (Obj.prod X Y).rollIm t=(X.rollIm t).prod (Y.rollIm t) :=
  Sub.roll_prod ⊤ ⊤ t
lemma Free.prod (x:X.Free B m) (y:Y.Free B n) :
    (Obj.prod X Y).Free B (m+n):=Sub.Free.prod x y
variable {I:NSA.Obj.{0}} [G.Small I] {A:I→C.Obj}
  {W:∀ i,(A i).Sub} {r:I→G.R}
lemma Sub.free_pi (b:0≤B) (h:∀ i,(W i).Free B (r i))
    (ha:Legal A) (hw:Legal W) (hr:Legal r) :
    (Sub.pi W).Free B (Scale.sum r) where
  nonneg:=b
  dim_roll t:=by
    have l:Legal (fun i=>(W i).roll t):=legal_fun fun J _ h =>
      ((Sub.legal_roll.map (ha.map h)).app (hw.map h)).app (legal_auto t J)
    rw [Sub.roll_pi ha hw,Sub.dim_pi (fun i=>(W i).roll t) ha l, ← Scale.sum_mul _ hr]
    congr 1
    exact funext fun i=>(h i).dim_roll t
lemma free_pi (b:0≤B) (h:∀ i,(A i).Free B (r i))
    (ha:Legal A) (hr:Legal r) :
    (Obj.pi A).Free B (Scale.sum r):=by
  rw [Free, ← Sub.pi_top ha]
  exact Sub.free_pi b h ha (legal_fun fun _ _ h=>Sub.legal_top.map (ha.map h)) hr
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {κ:HX.Sig G}
class Wealth (C:HX G κ):Prop where
  pull {I J:NSA.Obj.{3}} {a:I→κ.Wire} {x:∀ i,C.Zone (a i)} (f:J→I) :
    Petit a→C.rplot x→IsInternal f→C.rplot (fun j=>x (f j))
  split {I:NSA.Obj.{3}} {a:I→κ.Wire} {x:∀ i,C.Zone (a i)} (p:IPred I) :
    Petit a →
    C.rplot (fun j:ISub p=>x (ival j)) →
    C.rplot (fun j:ISub (otherSide p)=>x (ival j))→C.rplot x
  probe {P:Probe} {a:P→κ.Wire} {x:∀ i,C.Zone (a i)} :
    Legal a→(C.rplot x↔Legal x)
  length {I:NSA.Obj.{3}} {P:Probe} {a:P→κ.Wire}
      (g:I→P) {x:∀ i,C.Zone (a (g i))} :
    IsInternal g→Legal a→C.rplot x→TwoWay (fun i=>(x i).dim)
  prod {I:NSA.Obj.{3}} {P:Probe} {a b:P→κ.Wire} (g:I→P)
      {x:∀ i,C.Zone (a (g i))} {y:∀ i,C.Zone (b (g i))} :
    IsInternal g→Legal a→Legal b→C.rplot x→C.rplot y →
    C.rplot (fun i=>(x i).prod (y i))
  imageKer {I:NSA.Obj.{3}} {P:Probe} {a b:P→κ.Wire} (g:I→P)
      (f:∀ p,κ.Arr (a p) (b p)) {x:∀ i,C.Zone (a (g i))} :
    IsInternal g→Legal a→Legal b→Legal f→C.rplot x →
    C.rplot (fun i=>(x i).image (f (g i))) ∧
    C.rplot (fun i=>(x i).ker (f (g i)))
  pi {I:NSA.Obj.{3}} {P:Probe}
      {D:P→NSA.Obj.{0}} [∀ p,G.Small (D p)] {a:∀ p,D p→κ.Wire}
      (g:I→P) (x:∀ i k,C.Zone (a (g i) k)) :
    IsInternal g→Legal D→Legal a →
    (∀ {J:NSA.Obj.{3}} (u:J→I) (_:IsInternal u)
       (k:∀ j,D (g (u j))),Boxed k →
       C.rplot (fun j=>x (u j) (k j))) →
    C.rplot (fun i=>C.piZone (x i))
variable {C:HX G κ}
section
variable {I:NSA.Obj.{3}}
def rzoneSpace (C:HX G κ):RSpace where
  carrier:=Σ a,C.Zone a
  live x:=Petit (fun i=>(x i).1)∧(C.Wealth→C.rplot (fun i=>(x i).2))
  pull f h hf:=⟨h.1.pull f hf,fun w=>Wealth.pull f h.1 (h.2 w) hf⟩
  split p x h k :=
    have l:=Petit.split (x:=fun i=>(x i).1) p h.1 k.1
    ⟨l,fun w=>Wealth.split p l (h.2 w) (k.2 w)⟩
instance {a}:RLaw (C.Zone a) C.rzoneSpace:=⟨fun x=>⟨_,x⟩⟩
lemma rich_zone_iff [w:C.Wealth] {a:I→κ.Wire} {x:∀ i,C.Zone (a i)} :
    Richly x↔Petit a∧C.rplot x:=by
  refine ⟨fun h=>⟨h.live.1,h.live.2 w⟩,fun h=>⟨legal_fun fun P f hf => ?_,h.1,fun _=>h.2⟩⟩
  have:=h.1.pull f hf.internal
  exact plot_iff_legal.mpr ((Wealth.probe this.legal).mp
    (Wealth.pull _ h.1 h.2 hf.internal))
instance {X:C.Obj}:RLaw X.Sub C.rzoneSpace:=RLaw.pull Obj.Sub.zone
lemma rich_sub_iff {X:I→C.Obj} {x:∀ i,(X i).Sub} :
    Richly x↔Richly (fun i=>(x i).zone) :=
  ⟨fun h=>⟨h.legal,h.live⟩,fun h=>⟨h.legal,h.live⟩⟩
end
class FullStock (C:HX G κ):Prop extends C.Wealth where
  minted {P:Probe} (X:P→C.Obj):Legal X→Minted (fun i=>(X i).Sub)
lemma minted_sub [C.FullStock] {I:NSA.Obj} [Testable I] (X:I→C.Obj)
    (h:Legal X):Minted (fun i=>(X i).Sub) :=
  Minted.of_probe fun P r=>FullStock.minted _
    (legal_fun fun _ _ t=>h.map ((legal_ieval_const r).map t))
lemma stocked_sub [C.FullStock] {I:NSA.Obj} [Testable I] (X:I→C.Obj)
    (h:Legal X):Stocked (fun i=>(X i).Sub) :=
  (minted_sub X h).stocked
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Encoder
open Spectrum NumberField
abbrev two:Nat.Primes:=⟨2,Nat.prime_two⟩
variable {K:Type} [Field K] [NumberField K]
         {S:Scene} {α:Type}
structure Layers (ϖ:𝓞 K) (r:ℕ) (w:World S two α) where
  layer:ℕ→Ideal (Over K (W two w.M.A))
  top:layer 0 = ⊤
  anti:Antitone layer
  mul m n:layer m*layer n≤layer (m+n)
  stable n F U:IsCell U → ∀ x∈layer n,w.M.oe F U x∈layer n
  step n x :
    Over.ofR _ ϖ*x∈layer (n+1)↔x∈layer n
  two_mem:(2:Over K (W two w.M.A))∈layer r
  strict n x :
    x∈layer n→x^2∈layer (2*n+1)→x∈layer (n+1)
  saturated x (n:ℕ) (hn:0<n) :
    (∀ i,(n:Over K (W two w.M.A))*x∈layer i) → ∀ i,x∈layer i
  silence (f:α→𝓞 K) :
    (∀ n F U,IsCell U→PosBand U→w.M.oe F U (w.signal f)∈layer n)↔w.Quiet f
  decode (k:ℕ) (f:α→𝓞 K) :
    (∀ F U,IsCell U→PosBand U→w.M.oe F U (w.signal f)∈layer (k*r)) →
      (∀ a b,(2:𝓞 K)^k ∣ f a - f b→f a=f b)→w.Quiet f
  pad (f bit:α→𝓞 K) (h:∀ a,ϖ ∣ f a∨(2:𝓞 K) ∣ f a)
      (binary:∀ a,bit a=0∨bit a=1)
      (v:FinEmb K two) (b:Band) (hb:2*b.a<b.b) :
    (∀ (F:Frame S),w.Tag F (F.slab b) v 1 (f+bit))→w.Quiet bit
  quiet_const (σ:Type) (x:σ):w.Quiet (fun _↦x)
  quiet_pi {I:Type} {σ:I→Type} (f:α → ∀ i,σ i) :
    (∀ i,w.Quiet (fun a↦f a i))→w.Quiet f
def Local:Prop :=
  ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∃ (ϖ:𝓞 K) (r:ℕ),0<r ∧
      ∀ {S:Scene} {α:Type} [Finite α] (w:World S two α),
        w.Forward→Nonempty (Layers ϖ r w)
end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
structure Tune (G L:Scale) where
  le:L≤G
  unit:G.R
  pos:0<unit
  total:G.R
  total_pos:0<total
  idx:NSA.Obj.{0}
  [small:G.Small idx]
variable {G L:Scale}
namespace Tune
variable (t:Tune G L)
abbrev obs:Obs G:=⟨L,t.le,t.total,t.total_pos⟩
def Span (x:G.R) (y:L.R):Prop :=
  AlmostEq L.v (x/t.unit).val y.val
def Fix (_t:Tune G L) (x:G.R) (y:L.R):Prop :=
  AlmostEq L.v x.val y.val
lemma zero:t.Span 0 0:=by unfold Span;rw [zero_div,Scale.R.val_zero,Scale.R.val_zero];exact AlmostEq.refl _
variable {t} {x x':G.R} {y y':L.R}
lemma Span.add (h:t.Span x y) (k:t.Span x' y') :
    t.Span (x+x') (y+y'):=by
  unfold Span at *
  rw [add_div]
  exact h.add k
lemma Span.sub (h:t.Span x y) (k:t.Span x' y') :
    t.Span (x-x') (y-y'):=by
  unfold Span at *
  rw [sub_div]
  exact h.sub k
end Tune
end OAI.NumberTheory.EllipticRank.Low
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Growth
namespace NSA.Piece
variable {G:Scale}
lemma pulseGap {s d:G.R} (p:0<d) (t:Much s d 1) :
    Much s 1 d.sqrt⁻¹∧0≤d.sqrt⁻¹∧Much s (d.sqrt⁻¹*d) 1:=by
  have m:=d.sqrt_props
  have j:d.sqrt^2=d:=m.2.trans (max_eq_left p.le)
  have z:d.sqrt≠0:=by
    intro e
    rw [e,zero_pow (by decide)] at j
    exact p.ne j
  have u:Much s d.sqrt 1:=by
    intro h
    apply t
    simpa only [one_pow,j] using h.pow 2
  have e:d.sqrt⁻¹*d=d.sqrt:=by
    calc
      _=d.sqrt⁻¹*d.sqrt^2:=congrArg (d.sqrt⁻¹ * ·) j.symm
      _=d.sqrt:=by rw [sq,inv_mul_cancel_left₀ z]
  refine ⟨?_,inv_nonneg.mpr m.1,e.symm ▸ u⟩
  intro h
  apply u
  simpa only [one_mul,inv_mul_cancel₀ z] using h.mul (Grow.refl d.sqrt)
lemma pulseFar {s B:G.R} {b y:Hy ℝ} (hy : -b<y∧y≤b)
    (z:¬ (-min b B.val<y∧y ≤ min b B.val))
    (g:Much s 1 B) (n:0≤B) (j:Grow s.val y 1):False:=by
  have l:B.val ≤ |y| := by
    by_contra! k
    obtain ⟨a,c⟩:=abs_lt.mp k
    apply z
    have h : -y < min b B.val:=lt_min (by linarith only [hy.1]) (by linarith only [a])
    exact ⟨by linarith only [h],le_min hy.2 c.le⟩
  have m:Grow s.val B.val 1 :=
    (Grow.of_abs_le (by rw [abs_of_nonneg (show (0:Hy ℝ)≤B.val from n)];exact l)).trans j
  exact g m
lemma pulseArea {s B d:G.R} {c:Hy ℝ} (mc:G.Mod c)
    (k:c≤B.val) (p:0<d) (n:0≤B) (v:Much s (B*d) 1) :
    Much s (max (G.res c - G.res (-c)) 0*d) 1:=by
  have a:G.res c≤B:=by
    have q:=(G.res_le_iff mc B.mod).mpr (AlmostLE.of_le k)
    rwa [G.res_val] at q
  rw [G.res_neg,sub_neg_eq_add]
  apply Grow.trans_much _ (v.add v)
  apply Grow.of_abs_le
  rw [abs_of_nonneg (mul_nonneg (le_max_right ..) p.le),← add_mul,
    abs_of_nonneg (mul_nonneg (add_nonneg n n) p.le)]
  exact mul_le_mul_of_nonneg_right (max_le (add_le_add a a) (add_nonneg n n)) p.le
lemma pulseFinish {s x y z:G.R} (e:Much s z 1) (h:x≤y+z) :
    AlmostLE s x y:=by
  have a:max (x-y) 0 ≤ |z| := max_le
    ((sub_le_iff_le_add'.mpr h).trans (le_abs_self _)) (abs_nonneg _)
  exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg (le_max_right ..)];exact a)) e
lemma resMonoSand {a b: fixed ℝ} (ma: G.Mod a) (mb: G.Mod b) (h: a≤b): G.res a≤G.res b :=
  (Scale.res_le_iff ma mb).mpr (.of_le h)
lemma bandPlot {P: Probe} {a b t: P→fixed ℝ} (x: Plot a) (y: Plot b) (z: Plot t):
    Plot (fun i=>a i<t i∧t i≤b i) :=
  (legal_and.map (legal_truth.map (Lift.plot_map₂ (· < ·: ℝ→ℝ→Prop) x z))).app
    (legal_truth.map (Lift.plot_map₂ (· ≤ ·: ℝ→ℝ→Prop) z y))
lemma plot_pulse_eval {P:Probe} {a b t:P→Hy ℝ} {y:P→G.R}
    (u:Plot a) (v:Plot b) (w:Plot y) (h:Plot t) :
    Plot (fun i=>if a i<t i∧t i≤b i then y i else 0) :=
  plot_ite ((legal_and.map (legal_truth.map
    (Lift.plot_map₂ (fun x z:ℝ=>x<z) u h))).app
    (legal_truth.map (Lift.plot_map₂ (fun x z:ℝ=>x≤z) h v))) w (legal_auto _ _)
def pulse (a b:(fixed Real)) (ma:G.Mod a) (mb:G.Mod b) (y:G.R) :=
  make (fun t=>if a<t∧t≤b then y else 0)
    (legal_fun fun W _ h=>plot_pulse_eval (legal_auto a W) (legal_auto b W) (legal_auto y W) h)
    a b ma mb
    (fun _ h=>ite_eq_right h)
lemma legal_pulse:Legal (@pulse G):=by
  refine legal_fun fun _ _ u=>plot_fun fun _ r _ v=>plot_fun fun _ q _ m =>
    plot_fun fun _ z _ n=>plot_fun fun W s _ w => ?_
  have a':=(((u.reindex r).reindex q).reindex z).reindex s
  have b':=((v.reindex q).reindex z).reindex s
  unfold pulse
  exact ((((((legal_make.map (plot_fun fun _ o _ h =>
    plot_pulse_eval (a'.reindex o) (b'.reindex o) (w.reindex o) h)).app
      (plot_proof _)).app a').app b').app ((m.reindex z).reindex s)).app (n.reindex s)).app
        (plot_proof _)
lemma pulse_val (a b ma mb) (y:G.R) (t) :
    pulse a b ma mb y t=if a<t∧t≤b then y else 0:=rfl
open Tally in
lemma integral_pulse (a b ma mb) (y:G.R) :
    (pulse a b ma mb y).integral=max (G.res b - G.res a) 0*y:=by
  rw [integral_eq ma mb (show (pulse a b ma mb y).On a b from fun _ h=>ite_eq_right h),
    ← Scale.reval_line_const ma mb y]
  apply reval_congr _ (pulse a b ma mb y).lv (legalK _)
  intro t ht;exact ite_eq_left (Scale.line_supp ht)
lemma eq_zero_of_not_mod (F:Piece G) (t) (h:¬ G.Mod t):F t=0 :=
  let ⟨b,m,s⟩:=F.support
  s _ fun u=>h (Grow.trans (Grow.of_abs_le
    ((abs_le.mpr ⟨u.1.le,u.2⟩).trans (le_abs_self b))) m)
variable {F H:Piece G}
open HMeasure Tally in
set_option maxHeartbeats 1800000 in
lemma integral_ale {s:G.R}
    (h:∀ t,F t≤H t∨(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (s) (F t) (H t)∧OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (t) (1))) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (s) (F.integral) (H.integral):=by
  obtain ⟨b,mb,sF,sH⟩:=common F H
  let μ:=G.line (-b) b mb.neg mb
  rcases em (∀ t∈supp μ,F t≤H t) with z|z
  · have:F.integral≤H.integral:=by
      rw [integral_eq mb.neg mb sF,integral_eq mb.neg mb sH]
      exact reval_mono_on μ F.lv H.lv z
    exact AlmostLE.of_le this
  push Not at z
  obtain ⟨x,hx,px⟩:=z
  have:Testable (SupportObj μ):=SlimSupport.test
  have:Nonempty (SupportObj μ):=⟨isub x (HFinset.mem_pred.mpr hx)⟩
  obtain ⟨i,mx⟩:=Legal.exists_max (f:=fun i:SupportObj μ=>F (ival i) - H (ival i))
    (legal_bin Scale.legal_sub (legal_subfun F.lv) (legal_subfun H.lv))
  let w:=ival i
  let d:=F w - H w
  have m (t) (ht:t∈supp μ):F t - H t≤d:=by
    simpa only [ival_isub] using mx (isub t (HFinset.mem_pred.mpr ht))
  have p:0<d:=(sub_pos.mpr px).trans_le (m x hx)
  have t:Much s d 1:=by
    have z:AlmostLE s (F w) (H w) :=
      ((h w).resolve_left (not_le.mpr (sub_pos.mp p))).1
    unfold AlmostLE at z
    rw [max_eq_left p.le] at z
    exact z
  let B:=d.sqrt⁻¹
  obtain ⟨g,n,v⟩:=pulseGap p t
  let c:=min b B.val
  have mc:G.Mod c:=mb.min B.mod
  let K:=pulse (-c) c mc.neg mc d
  have cb:c≤b:=min_le_left ..
  have sK:K.On (-b) b:=fun x hx =>
    ite_eq_right (fun r=>hx ⟨(neg_le_neg cb).trans_lt r.1,r.2.trans cb⟩)
  have e:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (s) (K.integral) (1):=by
    unfold K
    rw [integral_pulse]
    exact pulseArea mc (min_le_right ..) p n v
  have l:F.integral≤H.integral+K.integral:=by
    rw [integral_eq mb.neg mb sF,integral_eq mb.neg mb sH,integral_eq mb.neg mb sK]
    rw [← reval_add μ H.lv K.lv]
    apply reval_mono_on μ F.lv (legal_bin Scale.legal_add H.lv K.lv)
    intro y hy
    change F y≤H y+pulse (-c) c mc.neg mc d y
    rw [pulse_val]
    split
    · exact (sub_le_iff_le_add'.mp (m y hy))
    · rename_i z
      unfold c at z
      rw [add_zero]
      exact (h y).resolve_right fun j=>pulseFar (Scale.line_supp hy) z g n j.2
  exact pulseFinish e l
namespace Layer
class Rule (R:G.R→G.R→Prop) where
  Goal:(fixed Real)→G.R→G.R→Prop
  at_zero (t):Goal t 0 0
  up {F H:Piece G} :
    (∀ t,Goal t (F t) (H t))→R F.integral H.integral
instance:Rule (G:=G) (· ≤ ·):=⟨fun _=>(· ≤ ·),fun _=>le_rfl,integral_le⟩
instance:Rule (G:=G) Eq :=
  ⟨fun _=>Eq,fun _=>rfl,fun h=>congrArg integral (ext h)⟩
instance (s:G.R):Rule (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE s) :=
  ⟨fun t x y=>x≤y∨(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (s) (x) (y)∧OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (t) (1)),
   fun _=>Or.inl le_rfl,integral_ale⟩
instance (s:G.R):Rule (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq s) where
  Goal t x y:=x=y∨(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (s) (x) (y)∧OAI.NumberTheory.RankCircuits.Growth.Grow (s.val) (t) (1))
  at_zero _:=Or.inl rfl
  up h:=AlmostLE.antisymm
    (integral_ale fun t=>(h t).imp Eq.le (fun j=>⟨AlmostEq.le j.1,j.2⟩))
    (integral_ale fun t=>(h t).imp (fun e=>e.ge) (fun j=>⟨AlmostEq.le (AlmostEq.symm j.1),j.2⟩))
def Check (R:G.R→G.R→Prop) [q:Rule R] (F H:Piece G):Prop :=
  ∀ t,q.Goal t (F t) (H t)
variable {R:G.R→G.R→Prop} [q:Rule R]
lemma withMod (h:∀ t,G.Mod t→q.Goal t (F t) (H t)):Check R F H:=by
  intro t
  by_cases m:G.Mod t
  · exact h t m
  rw [eq_zero_of_not_mod _ _ m,eq_zero_of_not_mod _ _ m]
  exact q.at_zero t
lemma both (h:Check R F H):R F.integral H.integral:=q.up h
lemma right (h:Check R 0 H):R 0 H.integral:=integral_zero ▸ q.up h
lemma left (h:Check R F 0):R F.integral 0:=integral_zero ▸ q.up h
universe u
variable {I:Obj.{u}}
lemma mix_val (μ:HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (x:I→Piece G) (lx:Legal x) (t) :
    mix μ x lx t=reval μ (fun i=>x i t):=rfl
end Layer
end NSA.Piece
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.RankCircuits.NSA.Piece
variable {G:Scale}
def stair (b:(fixed Real)) (mb:G.Mod b) (y:G.R) :=
  pulse 0 b G.mod_zero mb y - pulse b 0 mb G.mod_zero y
lemma legal_stair:Legal (@stair G):=by
  refine legal_fun fun _ _ u=>plot_fun fun _ r _ m=>plot_fun fun P q _ w => ?_
  have x:=(u.reindex r).reindex q
  have z:=legal_auto (0:fixed ℝ) P
  have y:=m.reindex q
  exact (legal_sub.map (((((legal_pulse.map z).app x).app (plot_proof _)).app y).app w)).app
    (((((legal_pulse.map x).app z).app y).app (plot_proof _)).app w)
lemma stair_val (b mb) (y:G.R) (t) :
    stair b mb y t=(if t≤b then y else 0) - (if t≤0 then y else 0):=by
  rw [stair,sub_val,pulse_val,pulse_val]
  by_cases h:t≤b <;> by_cases k:t≤0 <;> simp [h,k,← not_le]
lemma integral_stair (b mb) (y:G.R) :
    (stair b mb y).integral=G.res b*y:=by
  rw [stair,integral_sub,integral_pulse,integral_pulse,Scale.res_zero,← sub_mul]
  congr 1
  rw [sub_zero,zero_sub]
  rcases le_total 0 (G.res b) with e|e
  · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),sub_zero]
  · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e),zero_sub,neg_neg]
lemma make_val (f:(fixed Real)→G.R) (l a b ma mb s t) :
    make f l a b ma mb s t=f t:=rfl
end OAI.NumberTheory.RankCircuits.NSA.Piece
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Analytic
def RebateStep:Prop :=
  ∀ (F:Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (S:Scene) (P:Setup F S),
    Laws P→Harvest P→Rebates P
def AnalyticStep:Prop :=
  ∀ (F:Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (S:Scene) (P:Setup F S),
    Laws P→Harvest P→Rebates P→Gaussian P∧Destruction P
def GateStep:Prop :=
  ∃ C:ℝ,1≤C ∧
    ∀ (F:Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (S:Scene),Tripods S →
        ∀ P:Setup F S,Laws P→Encoder.Engines P C
def Propagate:Prop :=
  ∀ C:ℝ,1≤C → ∃ D:ℝ,1≤D ∧
    ∀ (F:Type) [Field F] [NumberField F] [IsGalois ℚ F],
      (∃ i:F,i^2 = -1) →
      ∀ (S:Scene) (P:Setup F S),
        Laws P→Harvest P→Gaussian P→Destruction P →
          Encoder.Engines P C→Packets P D∧PNT.Effective
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Filter
def transport {A:Sort u} (B:A→Sort v) {a b} (h:a=b) (x:B a):B b :=
  h ▸ x
@[simp] theorem transport_rfl {A:Sort u} {B:A→Sort v} (a:A) (x:B a) :
    transport B (rfl (a:=a)) x=x:=rfl
lemma plot_transport {I:Probe} {A:I→Sort u}
    (B:∀ i,A i→Sort v) {S:Space} [∀ i t,Law (B i t) S]
    {a b:∀ i,A i} (h:∀ i,a i=b i) (x:∀ i,B i (a i)) (hx:Plot x) :
    Plot (fun i=>transport (B i) (h i) (x i)):=by
  obtain rfl:a=b:=funext h
  exact hx
end OAI.NumberTheory.RankCircuits.NSA
end
