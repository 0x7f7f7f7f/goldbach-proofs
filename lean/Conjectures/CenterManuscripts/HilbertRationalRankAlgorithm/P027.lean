import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Box
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Zeta_FreeEuler
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_DeskTheory_InverseSum
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P019
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P021
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P023
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P024
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P025
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P026
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.DependsOn
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Real Filter
namespace Eddy
def stop (b:Band):=(b.a - b.b)/(b.a+b.b)
def L (b:Band) (t:ℝ):=(1+t)/(1+stop b)
def R (b:Band) (t:ℝ):=(1-t)/(1 - stop b)
def energy (b:Band) (t:ℝ):=(1+t)*log (L b t)+(1-t)*log (R b t)
def pot (b:Band) (t:ℝ):=energy b (max (stop b) t)
variable (b:Band)
lemma stop_mem:stop b∈Set.Ioo (-1) 0:=by
  have h:=add_pos b.pos b.pos'
  exact ⟨(lt_div_iff₀ h).mpr (by linarith [b.pos]),
    div_neg_of_neg_of_pos (sub_neg.mpr b.lt) h⟩
lemma posL:0<1+stop b:=neg_lt_iff_pos_add'.mp (stop_mem b).1
lemma posR:0<1 - stop b:=sub_pos.mpr ((stop_mem b).2.trans zero_lt_one)
lemma pot_bot:pot b (-1)=0:=by
  rw [pot,max_eq_left (stop_mem b).1.le]
  simp [energy,L,R,(posL b).ne',(posR b).ne']
lemma L_eq (t:ℝ):L b t=(1+t)*(b.a+b.b)/(2*b.a):=by
  have h:1+stop b=2*b.a/(b.a+b.b):=by
    unfold stop
    field_simp [(add_pos b.pos b.pos').ne']
    ring
  rw [L,h,div_div_eq_mul_div]
lemma R_eq (t:ℝ):R b t=(1-t)*(b.a+b.b)/(2*b.b):=by
  have h:1 - stop b=2*b.b/(b.a+b.b):=by
    unfold stop
    field_simp [(add_pos b.pos b.pos').ne']
    ring
  rw [R,h,div_div_eq_mul_div]
lemma pot_top:pot b 0=b.rate:=by
  rw [pot,max_eq_right (stop_mem b).2.le,energy,L_eq,R_eq]
  simp only [add_zero,sub_zero,one_mul]
  have:=b.pos
  have:=b.pos'
  rw [← log_mul (by positivity) (by positivity),div_mul_div_comm,Band.rate]
  ring_nf
lemma slope {t:ℝ} (tp:0<1+t) (tm:0<1-t) :
    log (L b t) - log (R b t) ≤ span b t:=by
  have pl:0<L b t:=div_pos tp (posL b)
  have pr:0<R b t:=div_pos tm (posR b)
  have e:L b t/R b t=b.b/(1-t)/(b.a/(1+t)):=by
    rw [L_eq,R_eq]
    have:=b.pos
    have:=b.pos'
    field_simp
  rw [← log_div pl.ne' pr.ne',e]
  exact le_max_right _ _
lemma bregman {x y c:ℝ} (hx:0<x) (hy:0<y) (hc:0<c) :
    x*(log (y/c) - log (x/c))≤y - x:=by
  rw [← log_div (by positivity) (by positivity),div_div_div_cancel_right₀ hc.ne']
  exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le).trans
    (by rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one])
lemma energy_le {s t:ℝ} (hs : -1<s) (st:s≤t) (ht:t<1) :
    energy b t≤energy b s+(t-s)*span b t:=by
  have sl:=neg_lt_iff_pos_add'.mp hs
  have tl:=neg_lt_iff_pos_add'.mp (hs.trans_le st)
  have tr:=sub_pos.mpr ht
  have sr:=sub_pos.mpr (st.trans_lt ht)
  have e:=mul_le_mul_of_nonneg_left (slope b tl tr) (sub_nonneg.mpr st)
  unfold energy
  unfold L R at *
  linarith [bregman sl tl (posL b),bregman sr tr (posR b)]
lemma pot_le {s t:ℝ} (st:s≤t) (ht:t<1) :
    pot b t≤pot b s+(t-s)*span b t:=by
  have p:0 ≤ span b t:=le_max_left _ _
  unfold pot
  rcases le_total t (stop b) with h|h
  · rw [max_eq_left h,max_eq_left (st.trans h)]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr st) p)
  · rw [max_eq_right h]
    exact (energy_le b ((stop_mem b).1.trans_le (le_max_left _ _))
      (max_le h st) ht).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right
          (by gcongr;exact le_max_right _ _) p) _)
lemma integrate {I:Type} [Fintype I] (b:I→Band) (p:ℝ→ℝ)
    (nonneg:∀ t,0≤p t)
    (support:∀ s t, -1<s→s≤t→t≤0 →
      p s+(t-s)*(∑ i,span (b i) s)≤p t) :
    ∑ i,(b i).rate≤p 0:=by
  have tend:Tendsto (fun n:ℕ=>p 0+(n:ℝ)⁻¹*(∑ i,span (b i) 0)) atTop
      (nhds (p 0)):=by
    simpa using (((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.mul_const
      (∑ i,span (b i) 0)).const_add (p 0))
  apply ge_of_tendsto tend
  filter_upwards [eventually_gt_atTop 0] with n hn
  let h:=(n:ℝ)⁻¹
  have hp:0<h:=by unfold h;positivity
  let t (i:ℕ) := -1+i*h
  have mono:StrictMono t:=fun i j hij=>add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hp) _
  have bot:t 0 = -1:=by simp [t]
  have top:t n=0:=by
    have:(n:ℝ)≠0:=by positivity
    simp [t,h,this]
  have step:∀ m,0 < m→m≤n →
      ∑ i,pot (b i) (t m)≤p (t m)+h * ∑ i,span (b i) (t m):=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih =>
      intro _ le
      have st:=(mono (Nat.lt_succ_self m)).le
      have tm:=(mono.monotone le).trans top.le
      have gap:t (m+1)-t m=h:=by simp only [t,Nat.cast_add,Nat.cast_one];ring
      refine (Finset.sum_le_sum (fun i _=>pot_le (b i) st (tm.trans_lt zero_lt_one))).trans ?_
      rw [Finset.sum_add_distrib,gap,← Finset.mul_sum]
      apply add_le_add_left
      rcases Nat.eq_zero_or_pos m with rfl|hm
      · simpa [bot,pot_bot] using nonneg (t (0+1))
      · exact (ih hm (by omega)).trans
          (by rw [← gap];exact support _ _ (bot.ge.trans_lt (mono hm)) st tm)
  simpa only [top,pot_top] using step n hn le_rfl
end Eddy
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open NumberField Module Real
open scoped nonZeroDivisors
variable (K:Type*) [Field K] [NumberField K]
abbrev FI:=(FractionalIdeal (𝓞 K)⁰ K)ˣ
variable {K}
def mass (J:FI K):=log (FractionalIdeal.absNorm J.val)
lemma absNorm_pos (J:FI K):0<(FractionalIdeal.absNorm J.val:ℝ) :=
  Rat.cast_pos.mpr (lt_of_le_of_ne' (FractionalIdeal.absNorm_nonneg _)
    (fun h↦J.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h)))
lemma mass_mul (J I:FI K):mass (J*I)=mass J+mass I:=by
  rw [mass,Units.val_mul,map_mul,Rat.cast_mul,
    log_mul (absNorm_pos J).ne' (absNorm_pos I).ne']
  rfl
lemma mass_inv (J:FI K):mass J⁻¹ = -mass J:=by
  apply eq_neg_of_add_eq_zero_left
  rw [← mass_mul,inv_mul_cancel,mass,Units.val_one,map_one,Rat.cast_one,log_one]
def dual (J:FI K):FI K :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ J.val)
    (FractionalIdeal.dual_ne_zero _ _ J.ne_zero)
lemma dual_dual (J:FI K):dual (dual J)=J :=
  Units.ext (FractionalIdeal.dual_dual ..)
lemma dual_mul (J I:FI K):dual (J*I)=dual J*I⁻¹:=by
  apply Units.ext
  simp only [dual,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_mk0]
  rw [FractionalIdeal.dual_eq_mul_inv _ _ (J.val*I.val),
    FractionalIdeal.dual_eq_mul_inv _ _ J.val,mul_inv, ← mul_assoc]
lemma mass_dual (J:FI K) :
    mass (dual J) = -(finrank ℚ K*rdLog K) - mass J:=by
  have hd:(dual (1:FI K))⁻¹.val = ↑(differentIdeal ℤ (𝓞 K)) :=
    (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)).symm
  have h:mass ((dual (1:FI K))⁻¹)=finrank ℚ K*rdLog K:=by
    rw [mass,hd,FractionalIdeal.coeIdeal_absNorm,absNorm_differentIdeal K]
    push_cast
    rw [Nat.cast_natAbs,Int.cast_abs, ← exp_rdLog,log_exp]
  rw [mass_inv] at h
  have d:=dual_mul 1 J
  rw [one_mul] at d
  rw [d,mass_mul,mass_inv, ← h]
  ring
def prin:Kˣ →* FI K where
  toFun x:=Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x:K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
  map_one':=Units.ext FractionalIdeal.spanSingleton_one
  map_mul' _ _:=Units.ext (FractionalIdeal.spanSingleton_mul_spanSingleton ..).symm
def archLog (x:Kˣ) (w:InfinitePlace K):=log (w x)
omit [NumberField K] in
lemma norm_place_pos (w:InfinitePlace K) (x:Kˣ):0<w x :=
  w.val.pos x.ne_zero
lemma mass_prin (x:Kˣ) :
    mass (prin x) = ∑ w,w.mult*archLog x w:=by
  change log ↑(FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x:K)))=_
  rw [FractionalIdeal.absNorm_span_singleton, ← InfinitePlace.prod_eq_abs_norm,
    log_prod (fun w _↦(pow_pos (norm_place_pos w x) _).ne')]
  simp_rw [log_pow]
  rfl
lemma prin_le (x:Kˣ) (J:FI K):prin x≤J↔(x:K)∈J.val :=
  FractionalIdeal.spanSingleton_le_iff_mem
lemma one_le_div (J I:FI K):1≤J/I↔I≤J:=by
  change (1:FractionalIdeal (𝓞 K)⁰ K)≤(J/I).val↔I.val≤J.val
  rw [Units.val_div_eq_div_val,FractionalIdeal.le_div_iff_mul_le I.ne_zero,one_mul]
lemma one_le_inv (J:FI K):1≤J⁻¹↔J≤1:=by rw [← one_div,one_le_div]
abbrev II (K:Type*) [Field K]:=(Ideal (𝓞 K))⁰
def fromII (I:II K):FI K :=
  Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero I.property))
def entire:II K ≃ {J:FI K // 1≤J} :=
  Equiv.ofBijective (fun I↦⟨(fromII I)⁻¹,(one_le_inv _).mpr FractionalIdeal.coeIdeal_le_one⟩)
    (by
      constructor
      · intro I J h
        exact Subtype.ext (FractionalIdeal.coeIdeal_injective (K:=K)
          (congrArg Units.val (inv_inj.mp (congrArg Subtype.val h))))
      · rintro ⟨J,hJ⟩
        have h:J⁻¹≤1:=(one_le_inv _).mp (by rwa [inv_inv])
        obtain ⟨I,hI⟩:=FractionalIdeal.le_one_iff_exists_coeIdeal.mp h
        have hn:I≠0:=FractionalIdeal.coeIdeal_ne_zero.mp (hI.symm ▸ J⁻¹.ne_zero)
        exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hn⟩,
          Subtype.ext (inv_eq_iff_eq_inv.mpr (Units.ext hI))⟩)
lemma entire_mass (I:II K):mass (entire I).val = -log (Ideal.absNorm I.val):=by
  change mass (fromII I)⁻¹=_
  rw [mass_inv]
  change -log ↑(FractionalIdeal.absNorm (I.val:FractionalIdeal (𝓞 K)⁰ K))=_
  rw [FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast]
abbrev Node (J:FI K) := ↥(J.val:Submodule (𝓞 K) K)
def latBasis (J:FI K):Basis (Arch K) ℤ (Node J) :=
  (fractionalIdealBasis K J.val).reindex (HR.archIdx (basisOfFractionalIdeal K J))
lemma countable_field (K:Type*) [Field K] [NumberField K]:Countable K :=
  (integralBasis K).equivFun.injective.countable
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open NumberField
variable (K:Type*) [Field K] [NumberField K]
def bp (p:Nat.Primes):Ideal ℤ:=Ideal.span {(p.val:ℤ)}
def efac (p:Nat.Primes):=(bp p).ramificationIdxIn (𝓞 K)
def ffac (p:Nat.Primes):=(bp p).inertiaDegIn (𝓞 K)
def gfac (p:Nat.Primes):=((bp p).primesOver (𝓞 K)).ncard
instance bp_prime (p:Nat.Primes):(bp p).IsPrime:=by
  have h:=Nat.prime_iff_prime_int.mp p.property
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h
lemma bp_nonzero (p:Nat.Primes):bp p ≠ ⊥ := by
  rw [bp,Ne,Ideal.span_singleton_eq_bot]
  exact (Nat.prime_iff_prime_int.mp p.property).ne_zero
variable [IsGalois ℚ K] (p:Nat.Primes)
lemma factor_count:efac K p*(ffac K p*gfac K p)=Module.finrank ℚ K:=by
  rw [← mul_assoc,mul_comm]
  exact (Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (bp p) (𝓞 K) Gal(K/ℚ)).trans (IsGalois.card_aut_eq_finrank ℚ K)
private lemma pos:0<efac K p∧0<ffac K p∧0<gfac K p:=by
  simp only [Nat.pos_iff_ne_zero, ← mul_ne_zero_iff,factor_count]
  exact Module.finrank_pos.ne'
lemma efac_pos:0<efac K p:=(pos K p).1
lemma ffac_pos:0<ffac K p:=(pos K p).2.1
lemma gfac_pos:0<gfac K p:=(pos K p).2.2
abbrev Over:=(bp p).primesOver (𝓞 K)
lemma finite_over:Finite (Over K p):=by
  exact (Set.finite_of_ncard_ne_zero (gfac_pos K p).ne').to_subtype
lemma norm_over (P:Over K p):Ideal.absNorm P.1=p.val^ffac K p:=by
  rw [ffac,Ideal.inertiaDegIn_eq_inertiaDeg (bp p) P.1 Gal(K/ℚ)]
  have:P.1.LiesOver (Ideal.span {(p.val:ℤ)}):=P.property.2
  exact (Ideal.pow_inertiaDeg p.val P.1).symm
lemma ratGal : @IsGalois ℚ _ ℚ _ (DivisionRing.toRatAlgebra):=by
  exact IsGalois.self ℚ
local instance rinst90181ae9:rankInstanceType (@ratGal) := @ratGal
private lemma fac_rat:efac ℚ p=1∧ffac ℚ p=1∧gfac ℚ p=1:=by
  simpa using factor_count ℚ p
lemma ffac_rat:ffac ℚ p=1:=(fac_rat p).2.1
lemma gfac_rat:gfac ℚ p=1:=(fac_rat p).2.2
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open NumberField
variable (K:Type*) [Field K] [NumberField K]
abbrev Pr:=Σ p:Nat.Primes,Over K p
variable {K}
namespace Pr
variable (i:Pr K)
abbrev prime:Ideal (𝓞 K):=i.2.val
omit [NumberField K] in lemma isp:i.prime.IsPrime:=inferInstance
lemma nz:i.prime ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (bp_nonzero i.1) _
lemma max:i.prime.IsMaximal:=i.isp.isMaximal i.nz
def atom:II K :=
  ⟨i.prime,mem_nonZeroDivisors_of_ne_zero i.nz⟩
omit [NumberField K] in
lemma ext {i j:Pr K} (h:i.prime=j.prime):i=j:=by
  have hb:bp i.1=bp j.1:=by
    rw [Ideal.over_def i.prime (bp i.1),h, ← Ideal.over_def _ (bp j.1)]
  apply_fun Ideal.absNorm at hb
  have hp:i.1=j.1:=Subtype.ext (by simpa [bp,Ideal.absNorm_span_natCast] using hb)
  obtain ⟨p,i⟩:=i
  obtain ⟨q,j⟩:=j
  obtain rfl:p=q:=hp
  congr 1
  exact Subtype.ext h
omit [NumberField K] in
lemma of_max (P:Ideal (𝓞 K)) (hP:P.IsMaximal) :
    ∃ i:Pr K,i.prime=P:=by
  let I:=P.under ℤ
  have h:I.IsMaximal:=inferInstance
  have hp:Prime I:=(Ideal.prime_iff_isPrime h.ne_bot_of_isIntegral_int).mpr h.isPrime
  let p:Nat.Primes:=⟨_,(Int.prime_absNorm I).mpr hp⟩
  exact ⟨⟨p,⟨P,hP.isPrime,⟨Int.ideal_span_absNorm_eq_self I⟩⟩⟩,rfl⟩
end Pr
abbrev iiCancel:CancelCommMonoid (II K) where
  mul_left_cancel _ _ _:=mul_left_cancel
local instance rinst1b5113ce:rankInstanceType (@iiCancel) := @iiCancel
variable (K)
def factorization:FreeEuler.Atoms (Pr K) (II K) where
  g:=Pr.atom
  clean i a:=¬ a.val ≤ i.prime
  base i h:=i.isp.ne_top (top_le_iff.mp ((Ideal.one_eq_top.ge).trans h))
  avoid i j hn a ha h:=by
    have hle:=(i.isp.mul_le.mp h).resolve_right ha
    exact hn (Pr.ext (j.max.eq_of_le i.isp.ne_top hle).symm)
  dirty i a h:=h Ideal.mul_le_left
  gen p hp step:=by
    have wf:WellFounded (fun a b:II K=>a.val>b.val) :=
      InvImage.wf _ wellFounded_gt
    intro a
    induction a using wf.induction with
    | h a ih =>
      by_cases ha:a.val = ⊤
      · exact (show a=1 from Subtype.ext (ha.trans Ideal.one_eq_top.symm)) ▸ hp
      obtain ⟨P,hP,h⟩:=Ideal.exists_le_maximal _ ha
      obtain ⟨i,rfl⟩:=Pr.of_max P hP
      obtain ⟨b,hb⟩:=Ideal.dvd_iff_le.mpr h
      have ha0:=mem_nonZeroDivisors_iff_ne_zero.mp a.property
      rw [hb] at ha0
      let j:II K:=⟨b,mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul ha0)⟩
      obtain rfl:a=i.atom*j:=Subtype.ext hb
      apply step _ _ (ih _ ?_)
      refine lt_of_le_of_ne Ideal.mul_le_right ?_
      intro he
      have h1:i.atom*j=1*j:=by rw [one_mul];exact Subtype.ext he
      exact hP.ne_top ((congrArg Subtype.val (mul_right_cancel h1)).trans Ideal.one_eq_top)
end OAI.NumberTheory.RankCircuits.Zeta
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open Polynomial
def Jet (n:ℕ) (R:Type*) [CommRing R]:=AdjoinRoot (X^n:R[X])
namespace Jet
variable {n m:ℕ} {R S T:Type*} [CommRing R] [CommRing S] [CommRing T]
instance:CommRing (Jet n R):=inferInstanceAs (CommRing (AdjoinRoot _))
instance [Algebra S R]:Algebra S (Jet n R) :=
  inferInstanceAs (Algebra S (AdjoinRoot _))
variable [Algebra S R] [Algebra T R] [Algebra T S] [IsScalarTower T S R] in
instance:IsScalarTower T S (Jet n R) :=
  inferInstanceAs (IsScalarTower T S (AdjoinRoot _))
def con (n:ℕ):R →+* Jet n R:=algebraMap _ _
lemma smul_def (r:R) (p:Jet n R):r•p=con n r*p:=Algebra.smul_def ..
lemma algebraMap_eq:algebraMap R (Jet n R)=con n:=rfl
lemma algebraMap_apply [Algebra S R] (s:S) :
    algebraMap S (Jet n R) s=con n (algebraMap S R s):=rfl
def ind:Jet n R:=AdjoinRoot.root _
def trunc (n:ℕ):R[X] →ₐ[R] Jet n R:=aeval ind
@[simp] lemma trunc_C (r:R):trunc n (C r)=con n r:=aeval_C ..
@[simp] lemma trunc_X:trunc n (X:R[X])=ind:=aeval_X _
private lemma trunc_def (p:R[X]):trunc n p=AdjoinRoot.mk _ p :=
  AdjoinRoot.aeval_eq ..
lemma trunc_eq_zero {p:R[X]}:trunc n p=0↔X^n ∣ p:=by
  rw [trunc_def]
  exact AdjoinRoot.mk_eq_zero
lemma trunc_eq {p q:R[X]}:trunc n p=trunc n q↔X^n ∣ p - q:=by
  rw [← trunc_eq_zero,map_sub,sub_eq_zero]
lemma trunc_eq_iff {p q:R[X]} :
    trunc n p=trunc n q ↔ ∀ i:Fin n,p.coeff i=q.coeff i:=by
  rw [trunc_eq,X_pow_dvd_iff]
  simp [sub_eq_zero,Fin.forall_iff]
@[simp] lemma ind_pow:(ind:Jet n R)^n=0:=by
  rw [← trunc_X, ← map_pow,trunc_eq_zero]
def rem:Jet n R →ₗ[R] R[X]:=AdjoinRoot.modByMonicHom (monic_X_pow n)
@[simp] lemma trunc_rem (p:Jet n R):trunc n (rem p)=p:=by
  rw [trunc_def]
  exact AdjoinRoot.mk_leftInverse (monic_X_pow n) p
lemma trunc_surj:Function.Surjective (trunc n (R:=R)) :=
  fun p=>⟨_,trunc_rem p⟩
def cf (i:Fin n):Jet n R →ₗ[R] R:=(lcoeff R i).comp rem
@[simp] lemma cf_trunc (p:R[X]) (i:Fin n):cf i (trunc n p)=p.coeff i :=
  trunc_eq_iff.mp (trunc_rem _) i
lemma ext {p q:Jet n R} (h:∀ i,cf i p=cf i q):p=q:=by
  rw [← trunc_rem p, ← trunc_rem q]
  exact trunc_eq_iff.mpr h
@[simp] lemma cf_con (r:R) (i:Fin n) :
    cf i (con n r)=if i.val=0 then r else 0:=by
  rw [← trunc_C,cf_trunc,coeff_C]
@[simp] lemma cf_one (i:Fin n) :
    cf i (1:Jet n R)=if i.val=0 then 1 else 0:=by simpa using cf_con (1:R) i
@[simp] lemma cf_ind_pow (i:Fin n) (j:ℕ) :
    cf i ((ind:Jet n R)^j)=if i.val=j then 1 else 0:=by
  rw [← trunc_X, ← map_pow,cf_trunc,coeff_X_pow]
@[simp] lemma cf_ind (i:Fin n):cf i (ind:Jet n R)=if i.val=1 then 1 else 0:=by
  simpa only [pow_one] using cf_ind_pow (R:=R) i 1
@[simp] lemma cf_con_mul (r:R) (p:Jet n R) (i:Fin n) :
    cf i (con n r*p)=r*cf i p:=by rw [← smul_def,map_smul,smul_eq_mul]
@[simp] lemma cf_mul_con (r:R) (p:Jet n R) (i:Fin n) :
    cf i (p*con n r)=cf i p*r:=by rw [mul_comm,cf_con_mul,mul_comm]
@[simp] lemma cf_smul [Algebra S R] (s:S) (p:Jet n R) (i:Fin n) :
    cf i (s•p)=s•cf i p:=LinearMap.map_smul_of_tower ..
def pack (a:Fin n→R):Jet n R :=
  ∑ i,con n (a i)*ind^i.val
@[simp] lemma cf_pack (a:Fin n→R) (i:Fin n) :
    cf i (pack a)=a i:=by simp [pack,Fin.val_inj]
@[simp] lemma pack_cf (p:Jet n R):pack (cf · p)=p:=by apply Jet.ext;intro i;simp
lemma expand (p:Jet n R) :
    p = ∑ i,con n (cf i p)*ind^i.val :=
  (pack_cf p).symm
def coordinates:Jet n R ≃ₗ[R] (Fin n→R) where
  toFun p i:=cf i p
  map_add':=by intros;ext;simp
  map_smul':=by intros;ext;simp
  invFun:=pack
  left_inv:=pack_cf
  right_inv a:=by ext;simp
@[simp] lemma coordinates_apply (p:Jet n R) (i:Fin n) :
    coordinates p i=cf i p:=rfl
@[simp] lemma coordinates_symm_apply (a:Fin n→R) :
    coordinates.symm a=pack a:=rfl
lemma cf_mul (p q:Jet n R) (i:Fin n) :
    cf i (p*q) = ∑ j:Fin n,cf i (p*ind^j.val)*cf j q:=by
  conv_lhs=>rw [expand q,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (con n (cf j q)), ← mul_assoc,cf_mul_con]
def diff (i:Fin n) (j:ℕ):Fin n:=⟨i.val-j,by omega⟩
@[simp] lemma diff_val (i:Fin n) (j:ℕ):(diff i j).val=i.val - j:=rfl
lemma cf_mul_ind_pow (p:Jet n R) (i:Fin n) (j:ℕ) :
    cf i (p*ind^j)=if j ≤ i.val then cf (diff i j) p else 0:=by
  obtain ⟨p,rfl⟩:=trunc_surj p
  rw [← trunc_X, ← map_pow, ← map_mul,cf_trunc,cf_trunc,coeff_mul_X_pow',diff_val]
lemma convolution (p q:Jet n R) (i:Fin n) :
    cf i (p*q) = ∑ j:Fin n,if j.val ≤ i.val then cf (diff i j) p*cf j q else 0:=by
  simp [cf_mul p q,cf_mul_ind_pow,ite_mul]
lemma pow_nil {p:Jet n R} (h:ind ∣ p):p^n=0 :=
  zero_dvd_iff.mp (by simpa only [ind_pow] using pow_dvd_pow_of_dvd h n)
section lift
variable (f:R →+* S) {y:S} (hy:y^n=0)
def lift (hy:y^n=0):Jet n R →+* S :=
  AdjoinRoot.lift f y (by simpa)
@[simp] lemma lift_con (r:R):lift f hy (con n r)=f r :=
  AdjoinRoot.lift_of _
@[simp] lemma lift_ind:lift f hy ind=y:=AdjoinRoot.lift_root _
lemma lift_trunc (p:R[X]):lift f hy (trunc n p)=p.eval₂ f y:=by
  rw [trunc_def]
  exact AdjoinRoot.lift_mk ..
end lift
lemma ring_ext {F G:Type*} [FunLike F (Jet n R) S] [RingHomClass F (Jet n R) S]
    [FunLike G (Jet n R) S] [RingHomClass G (Jet n R) S] (f:F) (g:G)
    (hc:∀ r,f (con n r)=g (con n r))
    (hi:f ind=g ind) (p:Jet n R):f p=g p:=by
  rw [expand p];simp only [map_sum,map_mul,hc,map_pow,hi]
lemma lift_apply (f:R →+* S) {y:S} (hy:y^n=0) (p:Jet n R) :
    lift f hy p = ∑ i:Fin n,f (cf i p)*y^i.val:=by
  conv_lhs=>rw [expand p]
  simp
section
variable (n) [NeZero n]
def augmentation:Jet n R →+* R :=
  lift (RingHom.id _) (zero_pow (NeZero.ne n))
@[simp] lemma augmentation_con (r:R):augmentation n (con n r)=r :=
  lift_con ..
@[simp] lemma augmentation_ind:augmentation n (R:=R) ind=0 :=
  lift_ind ..
variable {n}
lemma augmentation_eq (p:Jet n R):augmentation n p=cf 0 p:=by
  rw [augmentation,lift_apply]
  simp [zero_pow_eq]
lemma cf_zero_mul (p q:Jet n R) :
    cf 0 (p*q)=cf 0 p*cf 0 q:=by simp only [← augmentation_eq,map_mul]
lemma ind_dvd {p:Jet n R}:ind ∣ p↔cf 0 p=0:=by
  constructor
  · rintro ⟨p,rfl⟩;simp [← augmentation_eq]
  obtain ⟨p,rfl⟩:=trunc_surj p
  rw [cf_trunc,Fin.val_zero, ← X_dvd_iff, ← trunc_X]
  exact map_dvd _
lemma unit {p:Jet n R}:IsUnit p↔IsUnit (cf 0 p):=by
  refine ⟨fun h=>augmentation_eq p ▸ h.map (augmentation n),fun h => ?_⟩
  have nil:IsNilpotent (p - con n (cf 0 p)) :=
    ⟨_,pow_nil (ind_dvd.mpr (by simp))⟩
  simpa using nil.isUnit_add_left_of_commute (h.map (con n)) (Commute.all ..)
end
section
variable [Algebra R S] {y:S} (hy:y^n=0)
def subst (hy:y^n=0):Jet n R →ₐ[R] S where
  __:=lift (algebraMap R S) hy
  commutes' r:=lift_con _ hy r
@[simp] lemma subst_con (r:R):subst hy (con n r)=algebraMap R S r :=
  lift_con _ hy ..
@[simp] lemma subst_ind:subst (R:=R) hy ind=y:=lift_ind _ hy ..
lemma subst_trunc (p:R[X]):subst hy (trunc n p)=aeval y p :=
  lift_trunc _ hy ..
lemma subst_apply (p:Jet n R) :
    subst hy p = ∑ i:Fin n,algebraMap R S (cf i p)*y^i.val :=
  lift_apply _ hy ..
end
@[simp] lemma subst_id (p:Jet n R):subst (ind_pow (n:=n) (R:=R)) p=p :=
  ring_ext _ (RingHom.id _) (by simp [algebraMap_eq]) (by simp) p
section lower
variable (h:m≤n)
lemma ind_pow_of_le (h:m≤n):(ind:Jet m R)^n=0 :=
  pow_eq_zero_of_le h ind_pow
def lower (h:m≤n):Jet n R →ₐ[R] Jet m R:=subst (ind_pow_of_le h)
@[simp] lemma lower_con (r:R):lower h (con n r)=con m r :=
  subst_con (ind_pow_of_le h) r
@[simp] lemma lower_ind:lower (R:=R) h ind=ind :=
  subst_ind (ind_pow_of_le h)
@[simp] lemma lower_trunc (p:R[X]):lower h (trunc n p)=trunc m p :=
  subst_trunc (ind_pow_of_le h) p
@[simp] lemma cf_lower (p:Jet n R) (i:Fin m) :
    cf i (lower h p)=cf (Fin.castLE h i) p:=by
  obtain ⟨p,rfl⟩:=trunc_surj p
  simp
end lower
section
variable (f:R →+* S)
def extend:Jet n R →+* Jet n S :=
  lift ((con n).comp f) ind_pow
@[simp] lemma extend_con (r:R) :
    extend f (con n r)=con n (f r):=lift_con ((con n).comp f) ind_pow _
@[simp] lemma extend_ind:extend (n:=n) f ind=ind :=
  lift_ind ((con n).comp f) ind_pow
@[simp] lemma cf_extend (p:Jet n R) (i:Fin n) :
    cf i (extend f p)=f (cf i p):=by
  rw [extend,lift_apply]
  simp [Fin.val_inj]
lemma extend_inj (h:Function.Injective f) :
    Function.Injective (extend (n:=n) f):=by
  intro p q hpq
  apply Jet.ext;intro i
  apply h
  rw [← cf_extend, ← cf_extend,hpq]
@[simp] lemma extend_trunc (p:R[X]):extend f (trunc n p)=trunc n (p.map f):=by
  apply Jet.ext;intro i;simp
lemma extend_eq (p:Jet n R) (q:Jet n S) :
    extend f p=q ↔ ∀ i,f (cf i p)=cf i q:=by
  exact ⟨fun h i=>by rw [← cf_extend,h],fun h=>Jet.ext fun i=>by rw [cf_extend,h]⟩
end
def swap:Jet n (Jet m R) →+* Jet m (Jet n R) :=
  lift (extend (con n)) (show con m (ind:Jet n R)^n=0 by rw [← map_pow];simp)
@[simp] lemma swap_con (p:Jet m R):swap (con n p)=extend (con n) p:=by
  rw [swap,lift_con]
@[simp] lemma swap_ind:swap (ind:Jet n (Jet m R))=con m ind:=by
  rw [swap,lift_ind]
@[simp] lemma cf_swap (p:Jet n (Jet m R)) (i:Fin n) (j:Fin m) :
    cf i (cf j (swap p))=cf j (cf i p):=by
  rw [swap,lift_apply]
  simp [← map_pow,Fin.val_inj]
@[simp] lemma swap_swap (p:Jet n (Jet m R)):swap (swap p)=p:=by
  apply Jet.ext;intro i;apply Jet.ext;intro j;simp
end OAI.NumberTheory.RFS.Jets.Jet
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Flow (Test)
variable {F:Flow}
def Cap (c:Flow.Ctx F) (v) (s) (t x) (b:ℝ) :=
  ∀ u,c.Q v s (t+u+x)≤c.Q v s (t+u)+b
namespace Cap
variable {c:Flow.Ctx F} {v:Option F.V} {s:c.I→ℝ}
variable {t x y:Test (F.ports v) c.Ω} {a b:ℝ}
variable {α ι:Type}
lemma add_base (h:Cap c v s t x a) (z):Cap c v s (t+z) x a:=by
  intro u
  rw [add_assoc t z u]
  exact h _
lemma chain (h:Cap c v s t x a) (g:Cap c v s (t+x) y b) :
    Cap c v s t (x+y) (a+b):=by
  intro u
  have e:=g u
  rw [add_right_comm t x u] at e
  rw [← add_assoc, ← add_assoc]
  exact e.trans (add_le_add (h u) le_rfl)
lemma add (h:Cap c v s t x a) (g:Cap c v s t y b) :
    Cap c v s t (x+y) (a+b) :=
  h.chain (g.add_base _)
lemma zero:Cap c v s t 0 0:=by intro u;simp
lemma sum (I:Finset ι) {x:ι→_} {b:ι→_} (h:∀ i∈I,Cap c v s t (x i) (b i)) :
    Cap c v s t (∑ i∈I,x i) (∑ i∈I,b i):=by
  classical
  induction I using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using (zero (t:=t))
  | @insert _ _ ne ih =>
    rw [Finset.sum_insert ne,Finset.sum_insert ne]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ i=>h _ (Finset.mem_insert_of_mem i))
lemma enlarge (h:Cap c v s t x a) (le:a≤b):Cap c v s t x b :=
  fun u=>(h u).trans (add_le_add le_rfl le)
variable [F.Laws]
lemma down (h:Cap c v s t x a) (le:y≤x):Cap c v s t y a :=
  fun u=>(c.Q_mono v s (add_le_add le_rfl le)).trans (h u)
lemma via (h:Cap c v s t x a) (g:Cap c v s (t+x) y b):Cap c v s t y (a+b) :=
  (h.chain g).down Test.snd_le
lemma eval (h:Cap c v s 0 x a):c.Q v s x≤a:=by simpa using h 0
lemma of_sep [Fintype ι] {d:ℝ} {β:ι→Type}
    (z:∀ i,c.Ω→β i) (b:ι→ℝ)
    (h:∀ i,Cap c v s t (Test.exact d (z i)) (b i))
    {f:c.Ω→α} (sep:∀ j k,(∀ i,z i j=z i k)→f j=f k) :
    Cap c v s t (Test.exact d f) (∑ i,b i):=by
  refine (sum Finset.univ (fun i _=>h i)).down (Test.exact_le.mpr ?_)
  intro j k e
  exact sep j k fun i=>e.eq (Test.le_total (fun r=>Test.exact d (z r)) i)
lemma via_bits {f:c.Ω→α} {d:ℝ}
    (bit:∀ g:α→Bool,Cap c v s t (Test.exact d (g ∘ f)) 0) :
    Cap c v s t (Test.exact d f) 0:=by
  classical
  let:=Fintype.ofFinite c.Ω
  let g (j:c.Ω) (b:α):=decide (f j=b)
  have sep:∀ j k,(∀ i,(g i ∘ f) j=(g i ∘ f) k)→f j=f k:=by
    intro j k e
    simpa [g] using (e j).symm
  simpa using of_sep (fun i=>g i ∘ f) (fun _=>0) (fun _=>bit _) sep
end Cap
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Spectrum Filter
open scoped Topology NumberField
open Flow (Test Read Ctx)
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {v:FinPlace K} {α β:Type}
lemma hit_join {p:Nat.Primes} {w:World S p α} {F:Frame S}
    {b l r:Band} (hl:l.a=b.a) (hm:l.b=r.a) (hr:r.b=b.b)
    {k:ℕ} {h d:ℝ} {f:α→Ainf p}
    (L:w.Hit (bandLabel F l k) h d f)
    (R:w.Hit (bandLabel F r k) h d f) :
    w.Hit (bandLabel F b k) h d f:=by
  change w.M.Clears F (F.slab b) k h d (w.x.wval f)
  intro U c sub t low
  have cut:IsCut U F.H l.b :=
    ⟨c,fun hh=>one_ne_zero (α:=ℝ) (congrArg (fun x:F.M=>x.fst) hh),fun _=>l.pos'.ne'⟩
  rw [← w.M.wact.cut F cut]
  apply W.Deep.add
  · exact L _ cut.left (fun q h=>⟨hl ▸ (sub h.1).1,F.inner_H q ▸ h.2⟩)
      t (fun _ h=>low _ h.1)
  · exact R _ cut.flip.left (fun q h=>by
      refine ⟨?_,hr ▸ (sub h.1).2⟩
      simpa [hm,F.inner_H] using (show inner ℝ (-F.H) q < -l.b from h.2))
      t (fun _ h=>low _ h.1)
variable {c:Ctx P.flow}
variable {d:ℝ} {k:ℕ} {F:Frame S} {w:World S v.1 c.Ω}
lemma probefree (s:Sound c v 0 0 0 w) {l:WLabel S} {f:c.Ω→Ainf v.1}
    (h:w.Hit l 0 d f):Cap c (some v) 0 0 (.probe d l f) 0:=by
  intro u
  simpa only [tsub_self,Nat.cast_zero,zero_mul] using
    (s.add_probe u d l f 0 0 l.k le_rfl (by simp)
      (by rw [sub_zero];exact h) (by simpa using h))
lemma probefull (s:Sound c v 0 0 0 w) (hd:0≤d)
    (F:Frame S) (b:Band) (k:ℕ) (f:c.Ω→Ainf v.1) :
    Cap c (some v) 0 0 (.probe d (bandLabel F b k) f) (k*(b.ell*d)):=by
  intro u
  have h:w.Hit (bandLabel F b k) 0 0 f :=
    World.hit_of_deep (W.deep_nonpos le_rfl) (by simp)
  simpa [bandLabel,F.moment_slab] using
    (s.add_probe u d (bandLabel F b k) f 0 d 0 (Nat.zero_le _)
      (fun _ h=>add_nonneg le_rfl (mul_nonneg (b.pos.trans h.1).le hd))
      (fun _ _ _ _ _=>W.deep_empty) (by simpa using h))
variable [Probing P] [Flow.Laws P.flow]
lemma digit_via {t} {r:ℝ} (hd:0≤d) {f:c.Ω→ℤ}
    {b:Band} (hb:b.a*(v.1.val:ℝ)=b.b)
    (u:Cap c (some v) 0 0 t r)
    (hit:∀ w,Sound c v 0 t 0 w →
      w.Hit (bandLabel F b k) 0 d (fun a=>f a)) :
    Cap c (some v) 0 0 (.exact d (fun a=>(f a:ZMod (v.1.val^k)))) r:=by
  obtain ⟨w,s⟩:=Probing.sound c v 0 t 0 (fun _=>le_rfl)
  rw [← add_zero r]
  refine u.via ?_
  rw [zero_add]
  intro t'
  rw [add_zero]
  exact s.add_digit t' d F b k f hb hd (by rw [sub_zero];exact hit w s)
def shell (p:Nat.Primes) (a:ℝ) (ha:0<a):Band :=
  ⟨a,a*p.val,ha,
    lt_mul_of_one_lt_right ha (by exact_mod_cast p.prop.one_lt)⟩
lemma shell_ell (p:Nat.Primes) (a:ℝ) (ha:0<a) :
    (shell p a ha).ell=Real.log p.val:=by
  simp [Band.ell,shell,ha.ne']
lemma digit_full (s:Sound c v 0 0 0 w) (hd:0≤d) (f:c.Ω→ℤ) :
    Cap c (some v) 0 0 (.exact d (fun a=>(f a:ZMod (v.1.val^k))))
      (k*(Real.log v.1.val*d)):=by
  let F:Frame S:=Classical.ofNonempty
  rw [← shell_ell v.1 1 one_pos]
  refine digit_via (F:=F) (b:=shell v.1 1 one_pos) hd rfl
    (probefull s hd F _ k (fun a=>f a)) ?_
  intro w s
  rw [← sub_zero d]
  exact s.probe (by simp)
lemma digit_save (s:Sound c v 0 0 0 w) (hd:0≤d) {b:Band}
    (hb:b.b<b.a*(v.1.val:ℝ)) {f:c.Ω→ℤ}
    (h:w.Hit (bandLabel F b k) 0 d (fun a=>f a)) :
    Cap c (some v) 0 0 (.exact d (fun a=>(f a:ZMod (v.1.val^k))))
      (k*((Real.log v.1.val - b.ell)*d)):=by
  let b':=shell v.1 b.a b.pos
  let r:Band:=⟨b.b,b'.b,b.pos',hb⟩
  rw [← shell_ell v.1 b.a b.pos,
    show b'.ell - b.ell=r.ell by simp [Band.ell_eq,r,b',shell], ← zero_add ((k:ℝ)*_)]
  refine digit_via (F:=F) (b:=b') hd rfl
    ((probefree s h).add (probefull s hd F r k (fun a=>f a))) ?_
  intro w s
  rw [← sub_zero d]
  apply hit_join (b:=b') (l:=b) (r:=r) rfl rfl rfl <;> exact s.probe (by simp)
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G:Scale} {K:Sig G}
def Readout {I:Obj} (f:I→G.R) (W:I→G.R→Prop) :=
  ∃ r:(Arr I Oracle.Read),(∀ i,(AlmostEq G.v (Oracle.master.eval (r i)) ((f i).val))) ∧
    Oracle.master.around.Eventually (fun t=>∀ i,
      G.Mod (t.eval (r i))∧W i (G.res (t.eval (r i))))
structure Compiler (C:HX G K) where
  Fast:∀ {I:Obj.{3}},(I→(fixed ℝ)) → ∀ {a:I→K.Wire},(∀ i,C.Zone (a i))→Prop
  mono {I:Obj.{3}} {d e} {a:I→K.Wire} {Z:∀ i,C.Zone (a i)} :
    Fast d Z→(∀ i,d i≤e i)→Fast e Z
  pull {I J:Obj.{3}} {d} {a:I→K.Wire} {Z:∀ i,C.Zone (a i)} (g:J→I) :
    IsInternal g→Fast d Z→Fast (fun j=>d (g j)) (fun j=>Z (g j))
  piece {I:Obj.{3}} {d dU dV:I→(fixed ℝ)} {a:I→K.Wire} {Z U V:∀ i,C.Zone (a i)}
      (p:I→Prop) :
    IsPredicate p →
    (∀ i,p i→Z i=U i∧dU i≤d i) →
    (∀ i, ¬ p i→Z i=V i∧dV i≤d i) →
    Fast dU U→Fast dV V→Fast d Z
  split {I:Obj.{3}} {d:I→(fixed ℝ)} {a:I→K.Wire} {Z:∀ i,C.Zone (a i)} (p q:IPred I) :
    (∀ i,i∈q↔i∉p) →
    Fast (fun j:ISub p=>d (ival j)) (fun j=>Z (ival j)) →
    Fast (fun j:ISub q=>d (ival j)) (fun j=>Z (ival j)) →
    Fast d Z
  sparse {P:Probe} {d} {a:P→K.Wire} {Z:∀ i,C.Zone (a i)} :
    Legal a→Fast d Z→Legal Z
  bot {P:Probe} {a:P→K.Wire} :
    Legal a→Fast (fun _=>0) (fun p=>(⊥ : C.Zone (a p)))
  prod {I:Obj.{3}} {P:Probe} {d} {a b:P→K.Wire} (g:I→P)
      {U:∀ i,C.Zone (a (g i))} {V:∀ i,C.Zone (b (g i))} :
    IsInternal g→Legal a→Legal b→Fast d U→Fast d V →
    Fast (fun i=>d i+4) (fun i=>(U i).prod (V i))
  imageKer {I:Obj.{3}} {P:Probe} {d} {a b:P→K.Wire} (g:I→P)
      (f:∀ p,K.Arr (a p) (b p)) {U:∀ i,C.Zone (a (g i))} :
    IsInternal g→Legal a→Legal b→Legal f→Fast d U →
    Fast (fun i=>d i+4) (fun i=>(U i).image (f (g i))) ∧
    Fast (fun i=>d i+4) (fun i=>(U i).ker (f (g i)))
  pi {I:Obj.{3}} {P:Probe} {d:I→(fixed ℝ)}
      {D:P→Obj.{0}} [∀ p,G.Small (D p)] {a:∀ p,D p→K.Wire}
      (g:I→P) (U:∀ i k,C.Zone (a (g i) k)) :
    IsInternal g→Legal D→Legal a→(∀ i,0≤d i) →
    (∀ {J:Obj.{3}} (u:J→I) (_:IsInternal u)
       (k:∀ j,D (g (u j))),Boxed k →
       Fast (fun j=>d (u j)) (fun j=>U (u j) (k j))) →
    Fast (fun i=>d i+4) (fun i=>C.piZone (U i))
  window {I:Obj.{3}} {P:Probe} {d} {a:P→K.Wire} (g:I→P)
      {U:∀ i,C.Zone (a (g i))}
      (V W:∀ p,C.Zone (a p)) :
    IsInternal g→Legal a→Fast d U→Legal V→Legal W →
    (∀ p,V p≤W p)→(∀ i,V (g i)≤U i∧U i≤W (g i)) →
    Readout (fun i=>(U i).dim) (fun i x=>(V (g i)).dim≤x∧x≤(W (g i)).dim)
variable {C H:HX G K}
structure Catalog (q:Compiler C) {P:Probe} (d:P→(fixed ℝ)) (a:P→K.Wire) where
  code:P→Obj.{0}
  intern:IsInternal code
  zone:∀ p,code p→C.Zone (a p)
  fast {I:Obj.{3}} (g:I→P) (k:∀ i,code (g i)) :
    IsInternal g→Boxed k→q.Fast (fun i=>d (g i)) (fun i=>zone (g i) (k i))
  cover {I:Obj.{3}} (g:I→P) (Z:∀ i,C.Zone (a (g i))) :
    IsInternal g→q.Fast (fun i=>d (g i)) Z →
    ∃ k:∀ i,code (g i),Boxed k ∧ ∀ i,zone (g i) (k i)=Z i
structure Cold (C:HX G K) extends Compiler C where
  A:(fixed ℝ)
  pos:0<A
  supply {P:Probe} {a:P→K.Wire} {Z:∀ p,C.Zone (a p)} :
    Legal a→Legal Z → ∃ n:ℕ,Fast (fun _=>A*(n:(fixed ℝ))) Z
  catalog {P:Probe} {d:P→(fixed ℝ)} {a:P→K.Wire} :
    IsInternal d→Legal a→(∀ p,0≤d p∧(Grow 2 (d p) A)) →
    Nonempty (Catalog toCompiler d a)
structure Hot (H:HX G K) [H.Rolls] extends Compiler H where
  supply {P:Probe} {a:P→K.Wire} {Z:∀ p,H.Zone (a p)} :
    Legal a→Legal Z→Fast (fun _=>0) Z
  reset {I:Obj.{3}} {d} {a:I→K.Wire} {Z:∀ i,H.Zone (a i)} :
    Fast d Z→Fast (fun _=>0) Z
  roll {I:Obj.{3}} {P:Probe} {a:P→K.Wire} (g:I→P) (t:P→G.R)
      {U V:∀ i,H.Zone (a (g i))} :
    IsInternal g→Legal a→Legal t→Fast (fun _=>0) U→Fast (fun _=>0) V →
    Fast (fun _=>0) (fun i=>(U i).roll (t (g i))) ∧
    Fast (fun _=>0) (fun i=>(U i).rollPre (t (g i)) (V i))
structure Pairing (C H:HX G K) [H.Rolls] {L:Obj.{0}}
    (red:L → ∀ {w},C.Zone w→H.Zone w)
    (ht:∀ {w},C.Zone w→G.R)
    where
  cold:Cold C
  hot:Hot H
  reduce {I:Obj.{3}} {P:Probe} {d} {a:P→K.Wire} (g:I→P) (l:P→L)
      {U:∀ i,C.Zone (a (g i))} :
    IsInternal g→Legal a→Legal l→cold.Fast d U →
    hot.Fast (fun _=>0) (fun i=>red (l (g i)) (U i))
  price {I:Obj.{3}} {P:Probe} {d} {a:P→K.Wire} (g:I→P)
      {U:∀ i,C.Zone (a (g i))} :
    IsInternal g→Legal a→cold.Fast d U →
    Readout (fun i=>ht (U i)) (fun _ x=>0≤x)
end OAI.NumberTheory.EllipticRank.Low
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spindle
variable {p:Nat.Primes}
open W
lemma teich_pow {t:Ainf p} (ht:IsTeich t) (i:ℤ) (n:ℕ) :
    ghost i t^p.val^n=ghost (i+n) t:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,pow_mul,ih,Nat.cast_succ, ← add_assoc,ht.ghost]
lemma residue_pow (t:Ainf p) (n:ℕ) :
    (p.val:Ainf p) ∣ t^p.val^n - phi n t:=by
  rw [← sub_add_sub_cancel _ (head t^p.val^n)]
  refine dvd_add ((head_dvd t).trans (sub_dvd_pow_sub_pow ..)) ?_
  have:head t^p.val^n=phi n (head t):=by
    apply W.ext;intro i;rw [map_pow,ghost_phi,teich_pow (head_teich _)]
  rw [this, ← head_phi]
  exact dvd_sub_comm.mpr (head_dvd _)
private def sub (p:Nat.Primes) (f:ℕ+):Subring (Ainf p) :=
  (phi f.val).toRingHom.eqLocus (RingHom.id _)
def Base (p:Nat.Primes) (f:ℕ+) := ↥(sub p f)
namespace Base
variable {f:ℕ+}
instance:CommRing (Base p f):=inferInstanceAs (CommRing ↥(sub p f))
def inc:Base p f →+* Ainf p:=(sub p f).subtype
lemma inj:Function.Injective (inc (p:=p) (f:=f)):=Subtype.val_injective
lemma fixed (x:Base p f):phi f.val (inc x)=inc x :=
  (show ↥(sub p f) from x).property
lemma mem (t:Ainf p) (h:phi f.val t=t):∃ x:Base p f,inc x=t :=
  ⟨(⟨t,h⟩:sub p f),rfl⟩
def age (i:ℤ):Base p f →+* Cp p:=(ghost i).comp inc
instance:Nontrivial (Base p f):=(age 0).domain_nontrivial
lemma bound (x:Base p f) (i) : ‖age i x‖ ≤ 1:=norm_ghost_le ..
lemma dvd_of_inc {x y:Base p f} (hr:IsRegular (inc x)) (h:inc x ∣ inc y):x ∣ y:=by
  obtain ⟨t,e⟩:=h
  have ht:phi f.val t=t:=by
    apply hr.left
    beta_reduce
    conv=>lhs;lhs;rw [← fixed x]
    rw [← map_mul, ← e,fixed]
  obtain ⟨z,rfl⟩:=mem t ht
  exact ⟨z,inj (by rw [map_mul,e])⟩
lemma unit (x:Base p f) (i):IsUnit x ↔ ‖age i x‖ = 1:=by
  rw [age,RingHom.comp_apply, ← unit_ghost]
  exact ⟨fun h=>h.map _,fun h =>
    isUnit_of_dvd_one (dvd_of_inc h.isRegular h.dvd)⟩
lemma p_not_unit:¬ IsUnit (p.val:Base p f):=by
  rw [unit _ 0,map_natCast,cp_norm_p]
  exact (inv_lt_one_of_one_lt₀ (q_gt p)).ne
lemma p_dvd (x:Base p f):(p.val:Base p f) ∣ x ↔ ¬ IsUnit x:=by
  refine ⟨fun h u=>p_not_unit (isUnit_of_dvd_unit h u),fun h => ?_⟩
  apply dvd_of_inc
  · rw [map_natCast];exact regular
  rw [map_natCast,← head_eq_zero]
  rw [unit x 0,age,RingHom.comp_apply,ghost_head_unit] at h
  apply (head_teich _).eq_zero_of_ghost 0
  rw [← norm_eq_zero]
  have e:=teich_pow (head_teich (inc x)) 0 f.val
  rw [← ghost_phi, ← head_phi,fixed] at e
  by_contra hn
  have hlt:=pow_lt_pow_right_of_lt_one₀ ((norm_nonneg _).lt_of_ne (Ne.symm hn))
    ((norm_ghost_le ..).lt_of_ne h) (one_lt_pow₀ p.prop.one_lt f.pos.ne')
  rw [pow_one, ← norm_pow,e] at hlt
  exact lt_irrefl _ hlt
instance:IsLocalRing (Base p f):=by
  constructor
  intro a b e
  by_contra! h
  exact p_not_unit (isUnit_of_dvd_one (e ▸ dvd_add ((p_dvd a).mpr h.1) ((p_dvd b).mpr h.2)))
lemma mod_p (x:Base p f):(p.val:Base p f) ∣ x^p.val^f.val - x:=by
  apply dvd_of_inc
  · rw [map_natCast];exact regular
  simpa [fixed] using residue_pow (inc x) f.val
end Base
lemma factor {S:Type*} [CommRing S] (u:S) (x:S) (hex:¬ ∀ n:ℕ,u^n ∣ x)
    (hd:∀ y:S, ¬ IsUnit y→u ∣ y) :
    ∃ (n:ℕ) (a:S),IsUnit a∧x=u^n*a:=by
  by_contra! h
  apply hex
  intro n
  induction n with
  | zero=>simp
  | succ n ih =>
    obtain ⟨a,e⟩:=ih
    rw [pow_succ,e]
    exact mul_dvd_mul_left _ (hd a fun hu=>h n a hu e)
namespace Base
variable {f:ℕ+}
lemma form (x:Base p f) (hx:x≠0) :
    ∃ (n:ℕ) (a:Base p f),IsUnit a∧x=(p.val:Base p f)^n*a:=by
  apply factor _ _ _ (fun y=>(p_dvd y).mpr)
  intro h
  apply hx
  apply inj
  rw [map_zero]
  exact W.separated _ (fun n=>by simpa using map_dvd inc (h n))
instance:IsDomain (Base p f):=by
  apply Function.Injective.isDomain (age 0)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨n,a,u,rfl⟩:=form x hn
  rw [map_mul,map_pow,map_natCast] at hx
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)) (u.map _).ne_zero hx
instance:IsPrincipalIdealRing (Base p f) where
  principal I:=by
    classical
    by_cases hz:I = ⊥
    · subst I;infer_instance
    let u:=(p.val:Base p f)
    have take {n:ℕ} {a:Base p f} (ha:IsUnit a) (h:u^n*a∈I):u^n∈I:=by
      obtain ⟨b,e⟩:=ha.exists_right_inv
      simpa [mul_assoc,e] using I.mul_mem_right b h
    have ex:∃ n:ℕ,u^n∈I:=by
      obtain ⟨x,hm,hx⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hz
      obtain ⟨n,a,h,rfl⟩:=form x hx
      exact ⟨n,take h hm⟩
    refine ⟨u^Nat.find ex,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (Nat.find_spec ex))⟩
    intro x hm
    apply Ideal.mem_span_singleton.mpr
    by_cases h:x=0
    · simp [h]
    obtain ⟨n,a,hu,rfl⟩:=form x h
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.find_min' ex (take hu hm))) _
lemma p_prime:Prime (p.val:Base p f):=by
  refine ⟨?_,p_not_unit, ?_⟩
  · intro h
    have:=congrArg (age 0) h
    rw [map_natCast,map_zero] at this
    exact (W.p_unit p).ne_zero this
  · intro a b
    rw [p_dvd,p_dvd,p_dvd]
    exact fun h=>not_and_or.mp (fun hh=>h (hh.1.mul hh.2))
end Base
end OAI.NumberTheory.RankCircuits.Spindle
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
variable [Finite Ω] [Nonempty Ω]
variable {x:Clock→Session S v Ω} {R:Spectrum.Arena C v.2}
variable {h:ℝ} {a:Ω→α} {w:World S v.1 α}
namespace Sees
lemma stable (hx:Sees R x h a w) {z:Word S (Cp v.1) α} {F:Frame S} {U g}
    (window:F.Window U) (cont:Continuous g)
    (m:Meets w.N z F U g) {ε:ℝ} (he:0<ε) :
    ∀ᶠ s in horizon,Meets ((x s).signal R h a) z F U (fun r=>g r - ε):=by
  filter_upwards [hx.exposed,hx.lim.eventually (R.stable window cont m ε he)] with s o t
  exact t (o.realizable R)
variable {l:WLabel S} {f:α→Ainf v.1} {j:ℤ} {e d ε:ℝ}
lemma accepts (hx:Sees R x h a w) {n:ℕ} (m:l.Accepts w.N f j e d n) (he:0<ε) :
    ∀ᶠ s in horizon,l.Accepts ((x s).signal R h a) f j (e-ε) d n:=by
  let z:=(v.1.val:ℝ)^j
  let t:=l.test f j 0 e d n
  have zm:Meets w.N t.word t.F t.U (fun r=>z*e+d*r):=m
  have hp:0<z*ε:=mul_pos (Model.scale_pos _ _) he
  filter_upwards [hx.stable t.window (by fun_prop) zm hp] with s g
  change Meets _ t.word t.F t.U (fun r=>z*(e-ε)+d*r)
  simpa only [mul_sub,sub_add_eq_add_sub] using g
section
variable [World.Rules S v.1]
lemma to_hit (hx:Sees R x h a w)
    (ev:∀ᶠ s in horizon,(x s).Has R h l e d (f ∘ a)) :
    w.Hit l e d f :=
  (pass_world w).mp (pass_lim hx.lim (ev.mono fun _ t=>Session.has_comp.mp t))
lemma exact (hx:Sees R x h a w)
    (ev:∀ᶠ s in horizon,(x s).c.Holds (S.core d) (f ∘ a)) :
    w.Hit l 0 (d-h) f:=by
  apply hx.to_hit
  filter_upwards [hx.exposed,ev] with s o t
  exact (o.comp f).has_exact ⟨o.valid,t⟩
lemma of_hit (hx:Sees R x h a w) (hit:w.Hit l e d f) (he:0<ε) :
    ∀ᶠ s in horizon,(x s).Has R h l (e-ε) d (f ∘ a):=by
  obtain ⟨j,j₀,j₁⟩ :=
    ((l.eventually_ready v.1 e d).and (l.eventually_ready v.1 (e-ε) d)).exists
  have ev:∀ᶠ s in horizon, ∀ n∈Set.Iio l.k,
      l.Accepts ((x s).signal R h a) f j (e-ε) d n :=
    (eventually_all_finite (Set.finite_Iio _)).mpr
      (fun n hn=>hx.accepts ((pass_world w).mpr hit j j₀ n hn) he)
  filter_upwards [hx.exposed,ev] with s o t
  rw [(o.comp f).has_iff j₁]
  exact fun n hn=>(accepts_map ..).mp (t n hn)
end
variable {y:Clock→Session S v Ω}
def Spectator (x y:Clock→Session S v Ω) :=
  ∀ᶠ s in horizon,(x s).Sub (y s)∧(y s).valid
lemma scan_le [World.Rules S v.1] (hx:Sees R x h a w) (hy:Spectator x y)
    (r:l.Ready v.1 j 0 d) {b c:ℝ} (sl:Slack l b c) {m:ℕ} (hm:m≤l.k)
    (low:w.Hit {l with k:=m} 0 d f)
    (full:w.Hit l (-b) (d-c) f)
    {z:ℝ} (lim:Tendsto (fun s =>
      ((y s).ask (l.compile (f ∘ a) j h 0 d)).cost R - (y s).cost R) horizon (𝓝 z)) :
    z≤((l.k-m:ℕ):ℝ)*scanFee l b c:=by
  let fee (ε:ℝ) :=
    m*scanFee l ε 0+((l.k-m:ℕ):ℝ)*scanFee l (b+ε) c
  have cont:Continuous fee:=by unfold fee scanFee;fun_prop
  suffices z≤fee 0 by simpa [fee,scanFee] using this
  apply ge_of_tendsto (cont.continuousWithinAt (s:=Set.Ioi 0) (x:=0))
  filter_upwards [self_mem_nhdsWithin] with ε he
  change 0<ε at he
  apply le_of_tendsto lim
  filter_upwards [hy,hx.exposed,hx.of_hit low he,hx.of_hit full he] with s sy o vl vf
  unfold fee
  rw [sub_le_iff_le_add', ← add_assoc]
  refine ((o.comp f).sub sy.1 sy.2).partial_scan r ?_ ?_ hm ?_ ?_
  · intro q hq
    linarith only [sl q hq,he]
  · rw [show 0-(b+ε) = -b-ε by ring]
    exact vf.subsession (o.comp f) sy.1 sy.2
  · intro q hq
    simpa using he.le
  · rw [sub_zero]
    exact vl.subsession (o.comp f) sy.1 sy.2
lemma bit_le (hx:Sees R x h a w) (hy:Spectator x y)
    (F:Frame S) (hd:h≤d) (g:α→Bool)
    (bit:∀ b:Band,w.N ((Word.leaf (fun j=>if g j then 1 else 0)).cut F
      (F.slab b) (F.slab_cell b))≤Real.exp (-((d-h)*b.a)))
    {z:ℝ} (lim:Tendsto (fun s =>
      ((y s).put (send d (g ∘ a))).cost R - (y s).cost R) horizon (𝓝 z)) :
    z≤0:=by
  rcases hd.eq_or_lt with rfl|lt
  · apply le_of_tendsto lim
    filter_upwards [hy,hx.exposed] with s sy o
    exact sub_nonpos.mpr (R.free sy.2 (((o.sub sy.1 sy.2).comp g).held)).le
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro ε he
  obtain ⟨bs,copy⟩:=R.copy_bit F (d-h) ε (by linarith) he
  let t (b:Band):Word S (Cp v.1) α :=
    (Word.leaf (fun j=>if g j then 1 else 0)).cut F (F.slab b) (F.slab_cell b)
  have ev:∀ᶠ s in horizon, ∀ b∈(↑bs:Set Band),
      (x s).signal R h a (t b)≤Real.exp (ε-(d-h)*b.a):=by
    refine (eventually_all_finite bs.finite_toSet).mpr fun b _ =>
      (hx.atWord (t b)).eventually (ge_mem_nhds ((bit b).trans_lt ?_))
    exact Real.exp_lt_exp.mpr (by linarith)
  apply le_of_tendsto lim
  filter_upwards [hy,hx.exposed,ev] with s sy o r
  rw [sub_le_iff_le_add',show d=h+(d-h) by ring]
  refine copy sy.2 ((o.sub sy.1 sy.2).comp g).held ?_
  exact fun i hi=>(o.sub_signal R sy.1 sy.2 (t i)).trans (r i hi)
end Sees
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FW
open Geo Hue
abbrev Glyph:=Fin 16×Fin 16×Fin 16
def Glyph.cross (a b:Glyph):ℕ :=
  (if a.1=b.1 then 1 else 0) +
  (if a.2.1=b.2.1 then 1 else 0) +
  (if a.2.2=b.2.2 then 1 else 0)
lemma Glyph.cross_comm (a b:Glyph):a.cross b=b.cross a:=by simp [cross,eq_comm]
lemma Glyph.cross_self (a:Glyph):a.cross a=3:=by simp [cross]
lemma Glyph.cross_away {a b:Glyph} (ne:a≠b):a.cross b≤2:=by
  rcases a with ⟨x,y,z⟩;rcases b with ⟨r,s,t⟩
  simp only [cross];split_ifs <;> first | decide | grind
def Glyph.Orthogonal (a b:Glyph):=a.cross b=0∨a.cross b=2
lemma Glyph.Orthogonal.symm {a b:Glyph}:a.Orthogonal b→b.Orthogonal a:=by
  unfold Orthogonal;rw [cross_comm];exact id
def Compat:(i:Hue)→(a:Glyph)→(j:Hue)→(b:Glyph)→Prop
  | red,a,blue,b | blue,a,red,b | blue,a,mark,b | mark,a,blue,b=>a=b
  | red,a,mark,b | mark,a,red,b=>a.Orthogonal b
  | fog,_,j,_=>j≠fog
  | i,_,fog,_=>i≠fog
  | _,_,_,_=>False
lemma Compat.symm {i j a b}:Compat i a j b → Compat j b i a:=by
  cases i <;> cases j <;> simp [Compat,eq_comm]
  all_goals exact Glyph.Orthogonal.symm
lemma Compat.ne {i j a b}:Compat i a j b→i≠j:=by
  rintro h rfl;cases i <;> simp [Compat] at h
lemma Compat.fog_left {j a b} (ne:fog≠j):Compat fog a j b:=by cases j <;> exact Ne.symm ne
lemma Compat.fog_right {i a b} (ne:i≠fog):Compat i a fog b:=(fog_left (Ne.symm ne)).symm
structure Board (p:Stage) extends Shape p where
  glyph:Hue→Glyph
  blank:∀ i,n i=p.full i → glyph i=default
  grey:glyph fog=default
  compat:∀ {i j},n i<p.full i→n j<p.full j→i≠j →
    Compat i (glyph i) j (glyph j)
namespace Board
variable {p:Stage} (s:Board p)
lemma ext {s t:Board p} (e:∀ i,s.n i=t.n i)
    (g:∀ i,s.n i<p.full i→s.glyph i=t.glyph i):s=t:=by
  have e₁:s.toShape=t.toShape:=Shape.ext (funext e)
  have e₂:s.glyph=t.glyph:=by
    funext i
    rcases (s.le i).eq_or_lt with h|h
    · rw [s.blank i h,t.blank i ((e i).symm.trans h)]
    · exact g i h
  cases s;cases t;cases e₁;cases e₂;rfl
def grow (i:Hue) (k:ℕ) (j:Hue) :=
  if j=i then min (s.n i+k) (p.full i) else s.n j
lemma lower (i k j):s.n j ≤ s.grow i k j:=by
  by_cases h:j=i
  · simp [grow,h,s.le]
  · simp [grow,h]
lemma upper (i k j):s.grow i k j≤p.full j:=by
  by_cases h:j=i <;> simp [grow,h,s.le]
def push (i:Hue) (k:ℕ):Board p where
  n:=s.grow i k
  le:=s.upper i k
  hit:=by
    obtain ⟨j,nj,e⟩:=s.hit
    exact ⟨j,nj,le_antisymm (s.upper ..) (e ▸ s.lower ..)⟩
  glyph j:=if s.grow i k j<p.full j then s.glyph j else default
  blank j e:=by simp [e]
  grey:=by simp [s.grey]
  compat:=by
    intro r t hr ht ne
    simpa only [ite_eq_left hr,ite_eq_left ht] using
      s.compat ((s.lower ..).trans_lt hr) ((s.lower ..).trans_lt ht) ne
lemma push_n (i k j) :
    (s.push i k).n j=if j=i then min (s.n i+k) (p.full i) else s.n j:=rfl
@[simp] theorem push_on (i k):(s.push i k).n i=min (s.n i+k) (p.full i):=by simp [push_n]
@[simp] theorem push_off (i k j) (ne:j≠i):(s.push i k).n j=s.n j:=ite_eq_right ne
lemma n_le_push (i k j):s.n j≤(s.push i k).n j:=s.lower i k j
lemma push_glyph (i k j) (h:(s.push i k).n j<p.full j) :
    (s.push i k).glyph j=s.glyph j:=ite_eq_left h
lemma push_glyph_off (i k j) (ne:j≠i) :
    (s.push i k).glyph j=s.glyph j:=by
  rcases ((s.push i k).le j).eq_or_lt with h|h
  · rw [(s.push i k).blank j h,s.blank j (by simpa [ne] using h)]
  · exact s.push_glyph i k j h
@[simp] theorem push_zero (i):s.push i 0=s:=by
  refine ext (fun j => ?_) (s.push_glyph _ _)
  by_cases e:j=i <;> simp [e,s.le]
lemma push_self (i k) (h:s.n i=p.full i):s.push i k=s:=by
  refine ext (fun j => ?_) (s.push_glyph _ _)
  by_cases e:j=i <;> simp [e,h]
lemma push_add (i k l):(s.push i k).push i l=s.push i (k+l):=by
  have e j:((s.push i k).push i l).n j=(s.push i (k+l)).n j:=by
    simp only [push_n];split_ifs <;> omega
  apply ext e
  intro j h
  rw [push_glyph _ _ _ _ h,push_glyph _ _ _ _ ((n_le_push ..).trans_lt h),
    push_glyph _ _ _ _ (by rwa [← e])]
lemma push_comm (i k j l):(s.push i k).push j l=(s.push j l).push i k:=by
  by_cases ne:i=j
  · rw [ne,push_add,push_add,add_comm]
  have e r:((s.push i k).push j l).n r=((s.push j l).push i k).n r:=by
    by_cases ei:r=i
    · simp [ei,ne]
    by_cases ej:r=j
    · simp [ej,Ne.symm ne]
    simp [ei,ej]
  apply ext e
  intro r h
  have g:((s.push j l).push i k).n r<p.full r:=by rwa [← e]
  rw [push_glyph _ _ _ _ h,push_glyph _ _ _ _ ((n_le_push ..).trans_lt h),
    push_glyph _ _ _ _ g,push_glyph _ _ _ _ ((n_le_push ..).trans_lt g)]
lemma push_move (i k) (h:s.n i+k≤p.full i) :
    s.Move (s.push i k).toShape i k where
  off j:=s.push_off i k j
  on:=by rw [push_on,min_eq_left h]
end Board
end OAI.NumberTheory.EllipticRank.FW
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open scoped Classical
open Finset
open OAI.NumberTheory.EllipticRank.Housing
open scoped BigOperators
def yn (p:Prop):ℝ:=if p then 1 else 0
@[simp] theorem yn_true:yn True=1:=ite_eq_left trivial
@[simp] theorem yn_false:yn False=0:=ite_eq_right id
lemma yn_eq_one {p} (h:p):yn p=1:=ite_eq_left h
lemma yn_eq_zero {p} (h:¬ p):yn p=0:=ite_eq_right h
lemma yn_mono {p q} (h:p→q):yn p≤yn q:=by
  unfold yn;split_ifs <;> simp_all
lemma yn_nonneg (p):0≤yn p:=by
  unfold yn;split_ifs <;> simp
lemma yn_le_one (p):yn p≤1:=by
  unfold yn;split_ifs <;> simp
@[simp] theorem yn_not (p):yn (¬ p)=1 - yn p:=by
  by_cases p <;> simp_all
@[simp] theorem yn_and (p q):yn (p∧q)=yn p*yn q:=by
  by_cases p <;> simp_all
lemma yn_or (p q):yn (p∨q)≤yn p+yn q:=by
  by_cases p <;> by_cases q <;> simp_all
variable {ι α β:Type} [Fintype ι] [Fintype α] [Fintype β]
lemma sum_yn (P:α→Prop) [DecidablePred P] :
    ∑ a,yn (P a)=(#{a | P a}:ℝ):=by
  have h (a):yn (P a)=if P a then 1 else 0:=by
    unfold yn;split_ifs <;> rfl
  simp [h]
lemma sum_yn_card (P:α→Prop) [Fintype {a // P a}] :
    ∑ a,yn (P a)=(Fintype.card {a // P a}:ℝ):=by
  rw [Fintype.card_subtype,sum_yn]
lemma yn_all (P:α→Prop) :
    yn (∀ a,P a) = ∏ a,yn (P a):=by
  by_cases h:∀ a,P a
  · simp [h]
  · rw [yn_eq_zero h]
    obtain ⟨a,ha⟩:=not_forall.mp h
    exact (prod_eq_zero (mem_univ a) (yn_eq_zero ha)).symm
lemma yn_ex (P:α→Prop) :
    yn (∃ a,P a) ≤ ∑ a,yn (P a):=by
  by_cases h:∃ a,P a
  · obtain ⟨a,ha⟩:=h
    exact le_trans (yn_mono fun _=>ha)
      (single_le_sum (f:=fun a=>yn (P a)) (fun _ _=>yn_nonneg _) (mem_univ a))
  · rw [yn_eq_zero h]
    exact sum_nonneg (fun _ _=>yn_nonneg _)
lemma yn_ex_unique (P:α→Prop) (h:∀ a b,P a→P b→a=b) :
    yn (∃ a,P a) = ∑ a,yn (P a):=by
  by_cases g:∃ a,P a
  · rw [yn_eq_one g]
    obtain ⟨a,ha⟩:=g
    rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ ne=>yn_eq_zero fun hb=>ne (h b a hb ha)),
      yn_eq_one ha]
  · push Not at g
    simp [g]
def freq (P:α→Prop):=𝔼 a,yn (P a)
variable {P Q:α→Prop}
lemma freq_congr (h:∀ a,P a↔Q a):freq P=freq Q :=
  congrArg freq (funext (fun a=>propext (h a)))
lemma freq_mono (h:∀ a,P a→Q a):freq P≤freq Q :=
  expect_le_expect (fun a _=>yn_mono (h a))
lemma freq_nonneg (P:α→Prop):0≤freq P :=
  expect_nonneg (fun _ _=>yn_nonneg _)
@[simp] theorem freq_true [Nonempty α]:freq (fun _:α=>True)=1:=by simp [freq]
@[simp] theorem freq_false:freq (fun _:α=>False)=0:=by simp [freq]
lemma freq_or (P Q:α→Prop) :
    freq (fun a=>P a∨Q a)≤freq P+freq Q:=by
  unfold freq
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _=>yn_or _ _
@[simp] theorem freq_not [Nonempty α] (P:α→Prop) :
    freq (fun a=>¬ P a)=1 - freq P:=by
  simp [freq,expect_sub_distrib]
lemma freq_exists (P:β→α→Prop) :
    freq (fun a=>∃ b,P b a) ≤ ∑ b,freq (P b):=by
  unfold freq
  exact (expect_le_expect (fun a _=>yn_ex (fun b=>P b a))).trans_eq (expect_sum_comm ..)
lemma freq_exists_le (P:β→α→Prop) {r:ℝ} (h:∀ b,freq (P b)≤r) :
    freq (fun a=>∃ b,P b a)≤Fintype.card β*r :=
  (freq_exists P).trans (by simpa using sum_le_sum (s:=univ) (fun b _=>h b))
lemma freq_exists_eq (P:β→α→Prop) (h:∀ a b c,P b a→P c a→b=c) :
    freq (fun a=>∃ b,P b a) = ∑ b,freq (P b):=by
  unfold freq
  exact (expect_congr rfl (fun a _=>yn_ex_unique _ (h a))).trans (expect_sum_comm ..)
lemma freq_equiv (e:α ≃ β) {Q:β→Prop} (h:∀ a,P a↔Q (e a)) :
    freq P=freq Q :=
  Fintype.expect_equiv e _ _ fun a=>congrArg yn (propext (h a))
lemma card_mul_freq (P:α→Prop) [Fintype {a // P a}] :
    Fintype.card α*freq P=(Fintype.card {a // P a}:ℝ):=by
  rw [freq,Fintype.card_mul_expect,sum_yn_card]
lemma freq_prod (P:α×β→Prop) :
    freq P=𝔼 a,freq fun b=>P (a,b):=by
  unfold freq
  simpa using expect_product univ univ (fun p=>yn (P p))
lemma freq_pi [DecidableEq ι] (P:ι→α→Prop) :
    freq (fun f:ι→α=>∀ i,P i (f i)) = ∏ i,freq (P i):=by
  simp only [freq,yn_all,Fintype.expect_eq_sum_div_card,prod_div_distrib,
    prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
  rw [Fintype.prod_sum]
lemma freq_eval [DecidableEq ι] [Nonempty α] (i:ι) (P:α→Prop) :
    freq (fun f:ι→α=>P (f i))=freq P:=by
  let Q j (a:α):=j=i→P a
  rw [freq_congr (Q:=fun f=>∀ j,Q j (f j)) (by simp [Q]),freq_pi,
    prod_eq_single_of_mem i (mem_univ _) (by intro j _ ne;simp [Q,ne])]
  apply freq_congr
  simp [Q]
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank.Apex
namespace Canon
variable {ι:Type} [Fintype ι] (A:Problem ι)
def x (a:A.X):Set (A.Y×A.Z):={p | A.edge a p.1 p.2}
def y (b:A.Y):Set (A.X×A.Z):={p | A.edge p.1 b p.2}
def z (c:A.Z):Set (A.X×A.Y):={p | A.edge p.1 p.2 c}
def group:Grouping A where
  X:=Set (A.Y×A.Z)
  Y:=Set (A.X×A.Z)
  Z:=Set (A.X×A.Y)
  gx:=x A
  gy:=y A
  gz:=z A
  E X Y Z:=∃ a b c,x A a=X∧y A b=Y∧z A c=Z∧A.edge a b c
lemma valid:(group A).Valid:=by
  intro a b c
  refine ⟨fun h=>⟨_,_,_,rfl,rfl,rfl,h⟩, ?_⟩
  rintro ⟨a',b',c',ha,hb,hc,h⟩
  change z A c'=z A c at hc
  change y A b'=y A b at hb
  change x A a'=x A a at ha
  change (a,b)∈z A c
  rw [←hc]
  change (a,c')∈y A b
  rw [←hb]
  change (b',c')∈x A a
  rw [←ha]
  exact h
end Canon
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum
structure Stage (K:Type) [Field K] where
  S:Scene
  T:Tripods S
  A:Type 1
  [ring:CommRing A]
  [alg:Algebra K A]
  p:Action S K A
  I:Type
  Tot:(I→A)→A→Prop
  zero:Tot (fun _=>0) 0
  add {f x g y}:Tot f x→Tot g y→Tot (fun i=>f i+g i) (x+y)
  unique {f x y}:Tot f x→Tot f y→x=y
  right {f x}:Tot f x → ∀ y,Tot (fun i=>f i*y) (x*y)
  cell {f x}:Tot f x → ∀ F U,Tot (fun i=>p.e F U (f i)) (p.e F U x)
  slice:I→A →ₗ[K] A
  slices x:Tot (fun i=>slice i x) x
  slice_tot {f x}:Tot f x → ∀ j,Tot (fun i=>slice j (f i)) (slice j x)
  slice_comm i F U:IsCell U→Function.Commute (slice i) (p.e F U)
  slice_id i x:slice i (slice i x)=slice i x
  decides i (c:ℝ) (hc:c≠0) :
    (∀ x,Below (hdir S) p c (slice i x)) ∨
    (∀ x,Below (-hdir S) p (-c) (slice i x))
  high:Line→ℝ→A →ₗ[K] A
  high_tot {f x}:Tot f x → ∀ l t,Tot (fun i=>high l t (f i)) (high l t x)
  high_slice l t i:Function.Commute (high l t) (slice i)
  high_cut l t {n:Normal S} :
    (l.tilt T t).Compatible n → ∀ {c},c≠0→Function.Commute (high l t) (n.cut p c)
  high_high {l m:Line}:l.Compatible m →
    ∀ t u,Function.Commute (high l t) (high m u)
  high_split l t x:high l t x+high (-l) (-t) x=x
  high_bound l t x:Ceiling (l.tilt T t) p 0 (high l t x)
instance rinst065d69f6:rankInstanceType (@Stage.ring) := @Stage.ring
instance rinstd9ed702d:rankInstanceType (@Stage.alg) := @Stage.alg
namespace Stage
variable {K:Type} [Field K] {R:Stage K} {x y:R.A} {f g:R.I→R.A}
def Regular (R:Stage K) (j:R.A→R.A):Prop :=
  ∀ ⦃f x⦄, R.Tot f x→R.Tot (fun i=>j (f i)) (j x)
lemma Tot.map (h:R.Tot f x) {j} (hj:R.Regular j):R.Tot (fun i=>j (f i)) (j x) :=
  hj h
namespace Tot
lemma eq_of (h:R.Tot f x) (h':R.Tot g y) (e:∀ i,f i=g i):x=y :=
  R.unique h ((funext e).symm ▸ h')
lemma eq_zero (h:R.Tot f x) (e:∀ i,f i=0):x=0 :=
  h.eq_of R.zero e
lemma add (h:R.Tot f x) (h':R.Tot g y):R.Tot (fun i=>f i+g i) (x+y) :=
  R.add h h'
lemma right (h:R.Tot f x) (y):R.Tot (fun i=>f i*y) (x*y):=R.right h y
lemma left (h:R.Tot f x) (y):R.Tot (fun i=>y*f i) (y*x):=by
  simpa only [mul_comm _ y] using R.right h y
lemma neg (h:R.Tot f x):R.Tot (fun i => -f i) (-x):=by
  simpa only [mul_neg_one] using R.right h (-1)
lemma sub (h:R.Tot f x) (h':R.Tot g y):R.Tot (fun i=>f i - g i) (x-y):=by
  simpa only [sub_eq_add_neg] using h.add h'.neg
lemma smul (h:R.Tot f x) (c:K):R.Tot (fun i=>c•f i) (c•x):=by
  simpa only [Algebra.smul_def] using h.left (algebraMap K R.A c)
lemma slice (h:R.Tot f x) (j) :
    R.Tot (fun i=>R.slice j (f i)) (R.slice j x) :=
  R.slice_tot h j
lemma high (h:R.Tot f x) (l t) :
    R.Tot (fun i=>R.high l t (f i)) (R.high l t x) :=
  R.high_tot h l t
lemma cell (h:R.Tot f x) (F U) :
    R.Tot (fun i=>R.p.e F U (f i)) (R.p.e F U x) :=
  R.cell h F U
lemma cut (h:R.Tot f x) (n:Normal R.S) (c:ℝ) :
    R.Tot (fun i=>n.cut R.p c (f i)) (n.cut R.p c x) :=
  h.cell _ _
lemma sum {J:Type*} {f:J→R.I→R.A} {x:J→R.A} {s:Finset J}
    (h:∀ j∈s,R.Tot (f j) (x j)) :
    R.Tot (fun i => ∑ j∈s,f j i) (∑ j∈s,x j):=by
  classical
  induction s using Finset.induction with
  | empty=>simpa only [Finset.sum_empty] using R.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact R.add (h a (Finset.mem_insert_self ..))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
end Tot
structure Port (R:Stage K) where
  ok:R.A→Prop
  zero:ok 0
  addition {x y:_}:ok x → ok y → ok (x+y)
  negative {x:_}:ok x → ok (-x)
  total {f:_} {x:_}:R.Tot f x→(∀ i,ok (f i)) → ok x
  slicing {x:_}:ok x → ∀ i,ok (R.slice i x)
  cutting {x:_} {n:_}:ok x→Normal.Horizontal n → ∀ ⦃c⦄, c≠0 → ok (n.cut R.p c x)
instance:CoeFun R.Port (fun _=>R.A→Prop):=⟨Port.ok⟩
variable {P Q V:R.Port}
namespace Port
def Safe (P:R.Port) (l:Line) :=
  ∀ ⦃x⦄, P x → ∀ t,P (R.high l t x)
def All (P:R.Port):=∀ l,P.Safe l
def Scalar (P:R.Port):=∀ ⦃x⦄, P x → ∀ (c:K),P (c•x)
def Ideal (P:R.Port):=∀ ⦃x⦄, P x → ∀ y,P (x*y)
def Product (P Q V:R.Port) :=
  ∀ ⦃x y⦄, P x→Q y→V (x*y)
def subgroup (P:R.Port):AddSubgroup R.A:={
  carrier:={x | P x}
  zero_mem':=P.zero
  , add_mem':=P.addition
  neg_mem':=P.negative
}
namespace ok
lemma add (h:P x) (h':P y):P (x+y):=P.addition h h'
lemma neg (h:P x):P (-x):=P.negative h
lemma sub (h:P x) (h':P y):P (x-y):=P.subgroup.sub_mem h h'
lemma slice (h:P x) (i):P (R.slice i x):=P.slicing h i
lemma cut (h:P x) {n:Normal R.S} (hn:n.Horizontal) {c:ℝ} (hc:c≠0) :
    P (n.cut R.p c x) :=
  P.cutting h hn hc
lemma high (h:P x) {l} (hl:P.Safe l) (t) :
    P (R.high l t x) :=
  hl h t
end ok
lemma sum (P:R.Port) {J:Type*} {f:J→R.A} {s:Finset J}
    (h:∀ j∈s,P (f j)):P (∑ j∈s,f j) :=
  P.subgroup.sum_mem h
lemma of_slice (P:R.Port) {x:R.A} (h:∀ i,P (R.slice i x)):P x :=
  P.total (R.slices x) h
lemma Safe.neg {l} (h:P.Safe l):P.Safe (-l):=by
  intro x hx t
  have e:R.high l (-t) x+R.high (-l) t x=x:=by simpa using R.high_split l (-t) x
  rw [eq_sub_of_add_eq' e]
  exact hx.sub (h hx _)
lemma Product.symm (h:P.Product Q V):Q.Product P V:=by
  intro x y hx hy
  rw [mul_comm]
  exact h hy hx
lemma Ideal.scalar (h:P.Ideal):P.Scalar:=by
  intro x hx c
  rw [Algebra.smul_def,mul_comm]
  exact h hx _
instance:Preorder R.Port where
  le P Q:=∀ ⦃x⦄, P x→Q x
  le_refl _:=fun _=>id
  le_trans _ _ _ h g:=fun _ hx=>g (h hx)
lemma le_def:P≤Q ↔ ∀ ⦃x⦄, P x→Q x:=Iff.rfl
instance:OrderTop R.Port where
  top :=
    ⟨fun _=>True,trivial,by intros;trivial,by intros;trivial,
      by intros;trivial,by intros;trivial,by intros;trivial⟩
  le_top _:=fun _ _=>trivial
lemma top_all:(⊤ : R.Port).All:=fun _ _ _ _=>trivial
lemma top_ideal:(⊤ : R.Port).Ideal:=fun _ _ _=>trivial
lemma Ideal.product_top (h:P.Ideal):P.Product ⊤ P:=fun _ y hx _=>h hx y
def nil (R:Stage K):R.Port where
  ok x:=x=0
  zero:=rfl
  addition:=by rintro _ _ rfl rfl;exact add_zero _
  negative:=by rintro _ rfl;exact neg_zero
  total:=Tot.eq_zero
  slicing:=by rintro _ rfl i;exact map_zero _
  cutting:=by rintro _ _ rfl _ _ _;exact map_zero _
instance:OrderBot R.Port where
  bot:=nil R
  bot_le P:=fun _ (h:_=(0:R.A))=>h.symm ▸ P.zero
lemma bot_iff:(⊥ : R.Port) x↔x=0:=Iff.rfl
lemma bot_all:(⊥ : R.Port).All:=by
  intro _ x hx t
  rw [bot_iff.mp hx,map_zero]
  exact zero _
lemma bot_ideal:(⊥ : R.Port).Ideal:=by
  intro x hx y
  rw [bot_iff.mp hx,zero_mul]
  exact zero _
def meet {J:Sort*} (P:J→R.Port):R.Port where
  ok x:=∀ j,P j x
  zero j:=(P j).zero
  addition hx hy j:=(hx j).add (hy j)
  negative hx j:=(hx j).neg
  total hf h j:=(P j).total hf (fun i=>h i j)
  slicing hx i j:=(hx j).slice i
  cutting hx hn _ hc j:=(hx j).cut hn hc
end Port
lemma Tot.port (hf:R.Tot f x) (h:∀ i,P (f i)):P x:=P.total hf h
variable {n:Normal R.S} {c d a b t:ℝ} {l m:Line}
def under (R:Stage K) (n:Normal R.S) (c:ℝ):R.Port where
  ok x:=c≠0→n.cut R.p c x=x
  zero _:=map_zero _
  addition h g hc:=by rw [map_add,h hc,g hc]
  negative h hc:=by rw [map_neg,h hc]
  total hf h hc:=(hf.cut n c).eq_of hf (fun i=>h i hc)
  slicing h i hc:=by
    unfold Normal.cut at *
    rw [← R.slice_comm _ _ _ (isCell_half _ hc) _,h hc]
  cutting h hn _ hd hc:=by rw [← (hn.compat n).comm hd hc _,h hc]
lemma under_iff (hc:c≠0):R.under n c x↔Below n R.p c x :=
  ⟨fun h=>⟨hc,h hc⟩,fun h _=>h.eq⟩
lemma under_prod (hc:c≠0) (hd:d≠0) :
    (R.under n c).Product (R.under n d) (R.under n (c+d)) :=
  fun _ _ h g h0 =>
    (((under_iff hc).mp h).mul ((under_iff hd).mp g) le_rfl h0).eq
lemma under_scalar:(R.under n c).Scalar:=by
  intro x h t hc
  rw [map_smul,h hc]
lemma under_safe (hm:∀ t,(m.tilt R.T t).Compatible n):(R.under n c).Safe m:=by
  intro x h t hc
  rw [← R.high_cut _ _ (hm t) hc _,h hc]
lemma under_all (hn:n.Horizontal):(R.under n c).All :=
  fun _=>under_safe (fun _=>(hn.compat _).symm)
def cap (R:Stage K) (n:Normal R.S) (c:ℝ):R.Port where
  ok:=Ceiling n R.p c
  zero _ _ hd:=⟨hd,map_zero _⟩
  addition h g _ e hd:=⟨hd,by rw [map_add,(h e hd).eq,(g e hd).eq]⟩
  negative h _ e hd:=⟨hd,by rw [map_neg,(h e hd).eq]⟩
  total hf h _ e hd :=
    ⟨hd,(hf.cut _ _).eq_of hf (fun i=>(h i e hd).eq)⟩
  slicing h i _ e hd :=
    (h e hd).map _ (R.slice_comm _ _ _ (isCell_half _ hd)).symm
  cutting h hn _ hc _ e hd :=
    (h e hd).map _ ((hn.compat n).comm hc hd).symm
lemma cap_prod:(R.cap n c).Product (R.cap n d) (R.cap n (c+d)) :=
  fun _ _ h g=>Ceiling.mul h g
lemma cap_scalar:(R.cap n c).Scalar:=by
  intro x h t _ e hd
  exact ⟨hd,by rw [map_smul,(h e hd).eq]⟩
lemma cap_safe (hm:∀ t,(m.tilt R.T t).Compatible n):(R.cap n c).Safe m :=
  fun _ h t _ e hd=>(h e hd).map _ (R.high_cut _ _ (hm t) hd).symm
lemma cap_all (hn:n.Horizontal):(R.cap n c).All :=
  fun _=>cap_safe (fun _=>(hn.compat _).symm)
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Stage
variable {K:Type} [Field K] {R:Stage K}
         {x y:R.A} {a b c d r s t:ℝ} {i:R.I}
         {P Q V:R.Port}
section
variable (R:Stage K)
def below (c:ℝ):=(hdir R.S).cut R.p c
def above (c:ℝ):=(-hdir R.S).cut R.p (-c)
def Lt (c:ℝ):=R.under (hdir R.S) c
def Gt (c:ℝ):=R.under (-hdir R.S) (-c)
def Le (c:ℝ):=R.cap (hdir R.S) c
def Ge (c:ℝ):=R.cap (-hdir R.S) (-c)
structure Rate (r:ℝ) (x:R.A):Prop where
  ge:R.Ge r x
  le:R.Le r x
def At (i:R.I) (r:ℝ):Prop :=
  ∀ x,R.Rate r (R.slice i x)
abbrev Pos:=R.Ge 0
lemma split (hc:c≠0) (x):R.below c x+R.above c x=x :=
  (hdir _).split _ hc x
end
lemma lt_all:(R.Lt c).All:=under_all Normal.horiz_pos
lemma gt_all:(R.Gt c).All:=under_all Normal.horiz_neg
lemma le_all:(R.Le c).All:=cap_all Normal.horiz_pos
lemma ge_all:(R.Ge c).All:=cap_all Normal.horiz_neg
lemma ge_scalar:(R.Ge c).Scalar:=cap_scalar
lemma lt_prod (hc:c≠0) (hd:d≠0):(R.Lt c).Product (R.Lt d) (R.Lt (c+d)) :=
  under_prod hc hd
lemma gt_prod (hc:c≠0) (hd:d≠0):(R.Gt c).Product (R.Gt d) (R.Gt (c+d)):=by
  unfold Gt
  rw [neg_add]
  exact under_prod (neg_ne_zero.mpr hc) (neg_ne_zero.mpr hd)
lemma le_prod:(R.Le c).Product (R.Le d) (R.Le (c+d)):=cap_prod
lemma ge_prod:(R.Ge c).Product (R.Ge d) (R.Ge (c+d)):=by
  unfold Ge
  rw [neg_add]
  exact cap_prod
lemma pos_prod:R.Pos.Product R.Pos R.Pos:=by
  simpa only [add_zero] using (ge_prod (R:=R) (c:=0) (d:=0))
lemma rate_one (R:Stage K):R.Rate 0 1:=by
  refine ⟨?_,Ceiling.one⟩
  unfold Ge
  rw [neg_zero]
  exact Ceiling.one
lemma Tot.below {f} (h:R.Tot f x) (c) :
    R.Tot (fun i=>R.below c (f i)) (R.below c x) :=
  h.cut _ _
lemma Tot.above {f} (h:R.Tot f x) (c) :
    R.Tot (fun i=>R.above c (f i)) (R.above c x) :=
  h.cut _ _
lemma below_lt (R:Stage K) (c:ℝ) (x):R.Lt c (R.below c x) :=
  fun hc=>(Normal.below _ _ hc x).eq
lemma above_gt (R:Stage K) (c:ℝ) (x):R.Gt c (R.above c x) :=
  fun hc=>(Normal.below _ _ hc x).eq
lemma slice_below (R:Stage K) (i) (hc:c≠0) :
    Function.Commute (R.slice i) (R.below c) :=
  R.slice_comm _ _ _ (Spectrum.isCell_half _ hc)
lemma slice_above (R:Stage K) (i) (hc:c≠0) :
    Function.Commute (R.slice i) (R.above c) :=
  R.slice_comm _ _ _ (Spectrum.isCell_half _ (neg_ne_zero.mpr hc))
namespace Port.ok
lemma below (h:P x) (hc:c≠0):P (R.below c x) :=
  h.cut Normal.horiz_pos hc
lemma above (h:P x) (hc:c≠0):P (R.above c x) :=
  h.cut Normal.horiz_neg (neg_ne_zero.mpr hc)
lemma below_eq (h:R.Lt c x) (hc:c≠0):R.below c x=x:=h hc
lemma above_eq (h:R.Gt c x) (hc:c≠0):R.above c x=x:=h (neg_ne_zero.mpr hc)
lemma above_zero (h:R.Lt c x) (hc:c≠0):R.above c x=0:=by
  simpa only [h.below_eq hc,add_eq_left] using R.split hc x
lemma below_zero (h:R.Gt c x) (hc:c≠0):R.below c x=0:=by
  simpa only [h.above_eq hc,add_eq_right] using R.split hc x
lemma le (h:R.Lt c x) (hc:c≠0):R.Le c x :=
  ((under_iff hc).mp h).closure
lemma ge (h:R.Gt c x) (hc:c≠0):R.Ge c x :=
  ((under_iff (neg_ne_zero.mpr hc)).mp h).closure
lemma lt (h:R.Le c x) (e:c<d):R.Lt d x :=
  fun hd=>(h e hd).eq
lemma gt (h:R.Ge c x) (e:d<c):R.Gt d x :=
  fun hd=>(h (neg_lt_neg e) hd).eq
lemma conflict (h:R.Ge c x) (g:R.Le d x) (e:d<c):x=0 :=
  Ceiling.zero g h (by linarith)
lemma gap (h:R.Ge c x) (g:R.Le d x) (ne:x≠0):c≤d :=
  le_of_not_gt (fun e=>ne (h.conflict g e))
end Port.ok
namespace Rate
lemma unique (h:R.Rate r x) (g:R.Rate s x) (ne:x≠0):r=s :=
  le_antisymm (h.ge.gap g.le ne) (g.ge.gap h.le ne)
lemma slice (h:R.Rate r x) (i):R.Rate r (R.slice i x) :=
  ⟨h.ge.slice i,h.le.slice i⟩
lemma high (h:R.Rate r x) (l t):R.Rate r (R.high l t x) :=
  ⟨h.ge.high (ge_all l) _,h.le.high (le_all l) _⟩
lemma mul (h:R.Rate r x) (g:R.Rate s y):R.Rate (r+s) (x*y) :=
  ⟨ge_prod h.ge g.ge,le_prod h.le g.le⟩
end Rate
lemma At.ge (h:R.At i r) (x:R.A):R.Ge r (R.slice i x):=(h x).ge
lemma At.le (h:R.At i r) (x:R.A):R.Le r (R.slice i x):=(h x).le
lemma locate
    (hl:∀ c,(∀ x,R.Le c (R.slice i x))→a≤c)
    (hh:∀ c,(∀ x,R.Ge c (R.slice i x))→c≤b) :
    ∃ r,a≤r∧r≤b∧R.At i r:=by
  let S:={c | ∀ x,R.Le c (R.slice i x)}
  have alt (c:ℝ) (hc:c≠0):c∈S ∨ ∀ x,R.Ge c (R.slice i x):=by
    rcases R.decides i c hc with g|g
    · exact Or.inl (fun x=>(g x).closure)
    · exact Or.inr (fun x=>(g x).closure)
  have hne:S.Nonempty:=by
    let c := |b|+1
    have h:b<c:=by dsimp [c];grind
    exact ⟨c,(alt c (by dsimp [c];positivity)).resolve_right (fun g=>h.not_ge (hh c g))⟩
  let r:=sInf S
  have hb:BddBelow S:=⟨a,fun c=>hl c⟩
  have le (x):R.Le r (R.slice i x):=by
    intro d hd hd0
    obtain ⟨c,hc,hcd⟩:=exists_lt_of_csInf_lt hne hd
    exact hc x hcd hd0
  have ge (x):R.Ge r (R.slice i x):=by
    intro d hd hd0
    obtain ⟨c,hc,hcr,hc0⟩:=nonzero_between (show -d<r by linarith)
    have:=(alt c hc0).resolve_left (fun h=>hcr.not_ge (csInf_le hb h))
    exact this x (by linarith : -c<d) hd0
  exact ⟨r,hl r le,hh r ge,fun x=>⟨ge x,le x⟩⟩
lemma bounded_slice (hl:R.Ge a (R.slice i x)) (hh:R.Le b (R.slice i x))
    (ne:R.slice i x≠0):∃ r,a≤r∧r≤b∧R.At i r :=
  locate (fun _ h=>hl.gap (h x) ne) (fun _ h=>(h x).gap hh ne)
def slab (R:Stage K) (a b:ℝ):R.A →ₗ[K] R.A :=
  (R.above a).comp (R.below b)
lemma slab_gt (R:Stage K) (a b) (x):R.Gt a (R.slab a b x) :=
  R.above_gt _ _
lemma slab_lt (R:Stage K) (ha:a≠0) (b) (x):R.Lt b (R.slab a b x) :=
  (R.below_lt _ _).above ha
lemma slice_slab (R:Stage K) (i) (ha:a≠0) (hb:b≠0) :
    Function.Commute (R.slice i) (R.slab a b) :=
  (R.slice_above i ha).comp_right (R.slice_below i hb)
lemma Rate.slab_eq (h:R.Rate r x) (ha:a≠0) (hb:b≠0) (l:a<r) (u:r<b) :
    R.slab a b x=x:=by
  unfold Stage.slab
  rw [LinearMap.comp_apply,(h.le.lt u).below_eq hb,(h.ge.gt l).above_eq ha]
lemma Port.ok.slab (h:P x) (ha:a≠0) (hb:b≠0) :
    P (R.slab a b x) :=
  (h.below hb).above ha
lemma Port.ok.of_slab (h:P (R.slab a b x)) (ha:a≠0) (hb:b≠0)
    (l:a<r) (u:r<b) (hi:R.At i r):P (R.slice i x):=by
  have:=h.slice i
  rw [R.slice_slab i ha hb x,(hi x).slab_eq ha hb l u] at this
  exact this
lemma Port.slab (P:R.Port) (ha:a≠0) (hb:b≠0)
    (h:∀ i r,a≤r → r≤b→R.At i r→P (R.slice i x)) :
    P (R.slab a b x):=by
  apply P.of_slice
  intro i
  by_cases hz:R.slice i (R.slab a b x)=0
  · rw [hz];exact P.zero
  obtain ⟨r,l,u,hr⟩:=bounded_slice
    (((R.slab_gt a b x).ge ha).slice i)
    (((R.slab_lt ha b x).le hb).slice i) hz
  rw [R.slice_slab i ha hb x]
  exact (h i r l u hr).slab ha hb
structure Point (R:Stage K) where
  i:R.I
  r:ℝ
  pos:0<r
  loc:R.At i r
abbrev Point.e (p:R.Point):=R.slice p.i
lemma Point.one (p:R.Point):p.e 1=0 :=
  (p.loc 1).ge.conflict ((R.rate_one.slice p.i).le) p.pos
namespace Port
def On (P:R.Port) (x:R.A) :=
  ∀ p:R.Point,P (p.e x)
namespace On
lemma slab (h:P.On x) (ha:0<a) (hb:0<b) :
    P (R.slab a b x) :=
  P.slab ha.ne' hb.ne' (fun i r l _ hr=>h ⟨i,r,ha.trans_le l,hr⟩)
lemma zero:P.On 0:=by intro p;rw [map_zero];exact P.zero
lemma one:P.On 1:=by intro p;rw [p.one];exact P.zero
lemma add (h:P.On x) (g:P.On y):P.On (x+y):=by
  intro p;rw [map_add];exact (h p).add (g p)
lemma neg (h:P.On x):P.On (-x):=by
  intro p;rw [map_neg];exact (h p).neg
lemma sub (h:P.On x) (g:P.On y):P.On (x-y):=by
  intro p;rw [map_sub];exact (h p).sub (g p)
lemma sum {J:Type*} {f:J→R.A} {s:Finset J} (h:∀ j∈s,P.On (f j)) :
    P.On (∑ j∈s,f j):=by
  intro p;rw [map_sum];exact P.sum (fun j hj=>h j hj p)
lemma smul (h:P.On x) (hp:P.Scalar) (s:K):P.On (s•x):=by
  intro p;rw [map_smul];exact hp (h p) s
end On
lemma ok.on (h:P x):P.On x:=fun _=>h.slice _
lemma on_of_slab (h:∀ a b,0<a→a<b→P (R.slab a b x)) :
    P.On x:=by
  intro p
  obtain ⟨a,ha,l⟩:=exists_between p.pos
  obtain ⟨b,u⟩:=exists_gt p.r
  exact (h a b ha (l.trans u)).of_slab ha.ne' (p.pos.trans u).ne' l u p.loc
end Port
variable {l m:Line}
def Mark (R:Stage K) (l:Line) (a:ℝ) :=
  R.cap (l.tilt R.T 0) (-a)
lemma mark_safe (e:l.Compatible m):(R.Mark l a).Safe m :=
  cap_safe (fun _=>e.symm.tilt _ _ _)
lemma mark_prod :
    (R.Mark l a).Product (R.Mark l b) (R.Mark l (a+b)):=by
  unfold Mark;rw [neg_add];exact cap_prod
lemma Port.ok.lower (h:R.Mark l b x) (e:a≤b):R.Mark l a x :=
  Ceiling.mono h (neg_le_neg e)
lemma Port.ok.fork (h:R.Mark l a x) (e:l.Fork m):R.Mark m a x :=
  Ceiling.cross h (e.site _ _)
lemma Port.ok.clash (h:R.Mark l a x) (g:R.Mark (-l) b x) (e:0<a+b):x=0:=by
  have eq:=(l.flip R.T 0).1
  rw [neg_zero] at eq
  exact Ceiling.zero h (Ceiling.cross g eq) (by linarith)
lemma Rate.untilt (h:R.Rate r x) (g:Ceiling (l.tilt R.T t) R.p 0 x) :
    R.Mark l (t*r) x:=by
  have:=g.tilt h.le h.ge 0
  rw [zero_sub,neg_mul,zero_add] at this
  exact this
lemma Rate.mark_high (h:R.Rate r x) (l t) :
    R.Mark l (t*r) (R.high l t x) :=
  (h.high _ _).untilt (R.high_bound ..)
lemma Rate.high_eq (h:R.Rate r x) (g:R.Mark l a x) (e:t*r<a) :
    R.high l t x=x:=by
  have g':=g.high (mark_safe ((Line.Compatible.refl l).neg.symm)) (-t)
  have z:=g'.clash (h.mark_high _ _) (by linarith)
  simpa only [z,add_zero] using R.high_split l t x
lemma Rate.high_zero (h:R.Rate r x) (g:R.Mark (-l) b x) (e : -b<t*r) :
    R.high l t x=0 :=
  (h.mark_high _ _).clash (g.high (mark_safe ((Line.Compatible.refl l).neg)) _) (by linarith)
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
def spindle:Axis:=6
namespace Stage
variable {K:Type} [Field K] {R:Stage K} {x y z:R.A}
         {a b c r s:ℝ} {P Q V:R.Port} {l:Line}
structure Lin (R:Stage K) (f:R.A→R.A):Prop where
  add x y:f (x+y)=f x+f y
  smul (s:K) x:f (s•x)=s•f x
  tot:R.Regular f
namespace Lin
variable {f g:R.A→R.A}
def linear (h:R.Lin f):R.A →ₗ[K] R.A :=
  { toFun:=f,map_add':=h.add,map_smul':=h.smul }
lemma zero (h:R.Lin f):f 0=0:=map_zero h.linear
lemma neg (h:R.Lin f) (x):f (-x) = -f x:=map_neg h.linear x
lemma sub (h:R.Lin f) (x y):f (x-y)=f x - f y:=map_sub h.linear x y
lemma sum (h:R.Lin f) {J:Type*} (s:Finset J) (x:J→R.A) :
    f (∑ j∈s,x j) = ∑ j∈s,f (x j) :=
  map_sum h.linear x s
lemma of_map (f:R.A →ₗ[K] R.A) (h:R.Regular f):R.Lin f :=
  ⟨map_add f,f.map_smul,h⟩
lemma id:R.Lin (fun x=>x):=⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _ h=>h⟩
lemma comp (hf:R.Lin f) (hg:R.Lin g):R.Lin (fun x=>f (g x)) :=
  ⟨fun x y=>by simp only [hg.add,hf.add],
   fun s x=>by simp only [hg.smul,hf.smul],
   fun _ _ h=>hf.tot (hg.tot h)⟩
lemma nul:R.Lin (fun _=>0) :=
  ⟨fun _ _=>(add_zero _).symm,fun _ _=>(smul_zero _).symm,fun _ _ _=>R.zero⟩
lemma plus (hf:R.Lin f) (hg:R.Lin g):R.Lin (fun x=>f x+g x) :=
  of_map (hf.linear+hg.linear) (fun _ _ h=>(hf.tot h).add (hg.tot h))
lemma minus (hf:R.Lin f) (hg:R.Lin g):R.Lin (fun x=>f x - g x) :=
  of_map (hf.linear - hg.linear) (fun _ _ h=>(hf.tot h).sub (hg.tot h))
lemma right (y:R.A):R.Lin (fun x=>x*y) :=
  ⟨fun x z=>add_mul x z y,fun s x=>smul_mul_assoc s x y,fun _ _ h=>h.right y⟩
lemma left (y:R.A):R.Lin (fun x=>y*x):=by
  simp only [mul_comm y]
  exact right y
lemma high (l t):R.Lin (R.high l t) :=
  of_map _ (fun _ _ h=>h.high l t)
lemma slice (i):R.Lin (R.slice i) :=
  of_map _ (fun _ _ h=>h.slice i)
end Lin
def Port.Hardy (P:R.Port):=∀ l:Line,l.axis=spindle→P.Safe l
lemma Port.All.hardy (h:P.All):P.Hardy:=fun l _=>h l
lemma mark_hardy (hl:l.axis≠spindle):(R.Mark l a).Hardy :=
  fun _ e=>mark_safe (.diff (e.symm ▸ hl))
structure Blade (R:Stage K) (f:R.A→R.A):Prop extends R.Lin f where
  pass:∀ {P:R.Port},P.Hardy → ∀ {x},P x→P (f x)
namespace Blade
variable {f g:R.A→R.A}
lemma id:R.Blade (fun x=>x):=⟨.id,fun _ _ h=>h⟩
lemma minus (hf:R.Blade f) (hg:R.Blade g):R.Blade (fun x=>f x - g x) :=
  ⟨hf.toLin.minus hg.toLin,fun p _ h=>(hf.pass p h).sub (hg.pass p h)⟩
lemma comp (hf:R.Blade f) (hg:R.Blade g):R.Blade (fun x=>f (g x)) :=
  ⟨hf.toLin.comp hg.toLin,fun p _ h=>hf.pass p (hg.pass p h)⟩
lemma high (hl:l.axis=spindle) (t):R.Blade (R.high l t) :=
  ⟨.high l t,fun p _ h=>h.high (p l hl) t⟩
lemma slice (i):R.Blade (R.slice i) :=
  ⟨.slice i,fun _ _ h=>h.slice i⟩
lemma above (hc:c≠0):R.Blade (R.above c) :=
  ⟨.of_map _ (fun _ _ h=>h.above c),fun _ _ h=>h.above hc⟩
lemma below (hc:c≠0):R.Blade (R.below c) :=
  ⟨.of_map _ (fun _ _ h=>h.below c),fun _ _ h=>h.below hc⟩
lemma slab (ha:a≠0) (hb:b≠0):R.Blade (R.slab a b) :=
  (above ha).comp (below hb)
end Blade
structure Form (R:Stage K) (f:R.A→R.A→R.A):Prop where
  lin1 y:R.Lin (fun x=>f x y)
  lin2 x:R.Lin (f x)
  pass {P Q V:R.Port}:P.Hardy→Q.Hardy→V.Hardy→P.Product Q V →
    ∀ ⦃x y⦄, P x→Q y→V (f x y)
namespace Form
variable {f g:R.A→R.A→R.A}
lemma nul:R.Form (fun _ _=>0) :=
  ⟨fun _ => .nul,fun _ => .nul,fun _ _ _ _ _ _ _ _=>Port.zero _⟩
lemma mul:R.Form (fun x y=>x*y) :=
  ⟨Lin.right,Lin.left,fun _ _ _ h=>h⟩
lemma flip (h:R.Form f):R.Form (fun x y=>f y x) :=
  ⟨h.lin2,h.lin1,fun p q v t _ _ hx hy=>h.pass q p v t.symm hy hx⟩
lemma plus (hf:R.Form f) (hg:R.Form g):R.Form (fun x y=>f x y+g x y) :=
  ⟨fun y=>(hf.lin1 y).plus (hg.lin1 y),fun x=>(hf.lin2 x).plus (hg.lin2 x),
   fun p q v t _ _ hx hy=>(hf.pass p q v t hx hy).add (hg.pass p q v t hx hy)⟩
lemma minus (hf:R.Form f) (hg:R.Form g):R.Form (fun x y=>f x y - g x y) :=
  ⟨fun y=>(hf.lin1 y).minus (hg.lin1 y),fun x=>(hf.lin2 x).minus (hg.lin2 x),
   fun p q v t _ _ hx hy=>(hf.pass p q v t hx hy).sub (hg.pass p q v t hx hy)⟩
lemma sum {J:Type*} {f:J→R.A→R.A→R.A} (h:∀ j,R.Form (f j))
    (s:Finset J):R.Form (fun x y => ∑ j∈s,f j x y):=by
  classical
  induction s using Finset.induction with
  | empty=>simp only [Finset.sum_empty];exact nul
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).plus ih
lemma pre (hf:R.Form f) {g h} (hg:R.Blade g) (hh:R.Blade h) :
    R.Form (fun x y=>f (g x) (h y)) :=
  ⟨fun _=>(hf.lin1 _).comp hg.toLin,fun _=>(hf.lin2 _).comp hh.toLin,
    fun p q v t _ _ hx hy=>hf.pass p q v t (hg.pass p hx) (hh.pass q hy)⟩
lemma post (hf:R.Form f) {g} (hg:R.Blade g):R.Form (fun x y=>g (f x y)) :=
  ⟨fun _=>hg.toLin.comp (hf.lin1 _),fun _=>hg.toLin.comp (hf.lin2 _),
    fun p q v t _ _ hx hy=>hg.pass v (hf.pass p q v t hx hy)⟩
lemma zero1 (hf:R.Form f) (y):f 0 y=0:=(hf.lin1 y).zero
lemma zero2 (hf:R.Form f) (x):f x 0=0:=(hf.lin2 x).zero
lemma add1 (hf:R.Form f) (x y z):f (x+z) y=f x y+f z y :=
  (hf.lin1 y).add _ _
lemma sub1 (hf:R.Form f) (x y z):f (x-z) y=f x y - f z y :=
  (hf.lin1 y).sub _ _
lemma smul1 (hf:R.Form f) (c:K) (x y):f (c•x) y=c•f x y :=
  (hf.lin1 y).smul _ _
lemma sum1 (hf:R.Form f) {J:Type*} (s:Finset J) (x:J→R.A) (y) :
    f (∑ j∈s,x j) y = ∑ j∈s,f (x j) y :=
  (hf.lin1 y).sum _ _
lemma add2 (hf:R.Form f) (x y z):f x (y+z)=f x y+f x z :=
  (hf.lin2 x).add _ _
lemma sub2 (hf:R.Form f) (x y z):f x (y-z)=f x y - f x z :=
  (hf.lin2 x).sub _ _
lemma smul2 (hf:R.Form f) (c:K) (x y):f x (c•y)=c•f x y :=
  (hf.lin2 x).smul _ _
lemma sum2 (hf:R.Form f) {J:Type*} (s:Finset J) (y:J→R.A) (x) :
    f x (∑ j∈s,y j) = ∑ j∈s,f x (y j) :=
  (hf.lin2 x).sum _ _
lemma slices1 (hf:R.Form f) (x y):R.Tot (fun i=>f (R.slice i x) y) (f x y) :=
  (hf.lin1 y).tot (R.slices x)
lemma slices2 (hf:R.Form f) (x y):R.Tot (fun i=>f x (R.slice i y)) (f x y) :=
  (hf.lin2 x).tot (R.slices y)
lemma ge (hf:R.Form f) (hx:R.Ge a x) (hy:R.Ge b y) :
    R.Ge (a+b) (f x y) :=
  hf.pass ge_all.hardy ge_all.hardy ge_all.hardy ge_prod hx hy
lemma le (hf:R.Form f) (hx:R.Le a x) (hy:R.Le b y) :
    R.Le (a+b) (f x y) :=
  hf.pass le_all.hardy le_all.hardy le_all.hardy le_prod hx hy
lemma pos (hf:R.Form f) (hx:R.Pos x) (hy:R.Pos y) :
    R.Pos (f x y) :=
  hf.pass ge_all.hardy ge_all.hardy ge_all.hardy pos_prod hx hy
lemma rate (hf:R.Form f) (hx:R.Rate a x) (hy:R.Rate b y) :
    R.Rate (a+b) (f x y) :=
  ⟨hf.ge hx.ge hy.ge,hf.le hx.le hy.le⟩
lemma mark (hf:R.Form f) (hl:l.axis≠spindle) (hx:R.Mark l a x) (hy:R.Mark l b y) :
    R.Mark l (a+b) (f x y) :=
  hf.pass (mark_hardy hl) (mark_hardy hl) (mark_hardy hl) mark_prod hx hy
end Form
variable {i j:R.I}
lemma input (hx:R.Pos x) (hx':R.slice i x≠0)
    (hz:R.Rate r z) (hne:z≠0)
    (hg:∀ ⦃c⦄, R.Ge c (R.slice i x)→R.Ge c z) :
    ∃ a,0≤a∧R.At i a:=by
  obtain ⟨a,ha,_,hi⟩:=locate
    (fun c h=>(hx.slice i).gap (h x) hx')
    (fun c h=>(hg (h x)).gap hz.le hne)
  exact ⟨a,ha,hi⟩
structure Join (R:Stage K) (i j:R.I) (a b r:ℝ):Prop where
  left:R.At i a
  right:R.At j b
  nn1:0≤a
  nn2:0≤b
  eq:a+b=r
lemma Join.flip (h:R.Join i j a b r):R.Join j i b a r :=
  ⟨h.right,h.left,h.nn2,h.nn1,(add_comm ..).trans h.eq⟩
namespace Form
variable {f:R.A→R.A→R.A}
lemma join (hf:R.Form f) (hx:R.Pos x) (hy:R.Pos y)
    (hr:R.Rate r (f (R.slice i x) (R.slice j y)))
    (ne:f (R.slice i x) (R.slice j y)≠0):∃ a b,R.Join i j a b r:=by
  obtain ⟨a,ha,hi⟩:=input (i:=i) hx (fun e=>ne (by rw [e,hf.zero1])) hr ne
    (fun _ h=>by simpa only [add_zero] using hf.ge h (hy.slice j))
  obtain ⟨b,hb,hj⟩:=input (i:=j) hy (fun e=>ne (by rw [e,hf.zero2])) hr ne
    (fun _ h=>by simpa only [zero_add] using hf.ge (hx.slice i) h)
  exact ⟨a,b,hi,hj,ha,hb,(hf.rate (hi x) (hj y)).unique hr ne⟩
end Form
structure Double (R:Stage K) (r:ℝ) (f:R.I→R.I→R.A) (x:R.A):Prop where
  total:∃ g,R.Tot g x ∧ ∀ i,R.Tot (f i) (g i)
  support:∀ i j,(¬ ∃ a b,R.Join i j a b r)→f i j=0
lemma Form.double {f:R.A→R.A→R.A} (hf:R.Form f)
    (hr:∀ x y,R.Rate r (f x y)) (hx:R.Pos x) (hy:R.Pos y) :
    R.Double r (fun i j=>f (R.slice i x) (R.slice j y)) (f x y) where
  total:=⟨_,hf.slices1 ..,fun _=>hf.slices2 ..⟩
  support _ _ hn:=by_contra fun ne=>hn (hf.join hx hy (hr ..) ne)
namespace Double
variable {f g:R.I→R.I→R.A}
lemma eq_of (hf:R.Double r f x) (hg:R.Double r g y)
    (h:∀ i j a b,R.Join i j a b r→f i j=g i j):x=y:=by
  obtain ⟨_,p,q⟩:=hf.total
  obtain ⟨_,p',q'⟩:=hg.total
  refine p.eq_of p' (fun i=>(q i).eq_of (q' i) (fun j => ?_))
  by_cases hj:∃ a b,R.Join i j a b r
  · obtain ⟨a,b,hj⟩:=hj
    exact h i j _ _ hj
  · rw [hf.support i j hj,hg.support i j hj]
lemma port (hf:R.Double r f x) (h:∀ i j a b,R.Join i j a b r→P (f i j)):P x:=by
  obtain ⟨_,p,q⟩:=hf.total
  refine p.port (fun i=>(q i).port (fun j => ?_))
  by_cases hj:∃ a b,R.Join i j a b r
  · obtain ⟨a,b,hj⟩:=hj
    exact h i j _ _ hj
  · rw [hf.support i j hj]
    exact P.zero
lemma sub (hf:R.Double r f x) (hg:R.Double r g y) :
    R.Double r (fun i j=>f i j - g i j) (x-y) where
  total:=by
    obtain ⟨_,p,q⟩:=hf.total
    obtain ⟨_,p',q'⟩:=hg.total
    exact ⟨_,p.sub p',fun i=>(q i).sub (q' i)⟩
  support i j h:=sub_eq_zero.mpr ((hf.support i j h).trans (hg.support i j h).symm)
lemma sum {J:Type*} {f:J→R.I→R.I→R.A} {x:J→R.A}
    (h:∀ k,R.Double r (f k) (x k)) (s:Finset J) :
    R.Double r (fun i j => ∑ k∈s,f k i j) (∑ k∈s,x k) where
  total:=by
    choose g p q using fun k=>(h k).total
    exact ⟨_,Tot.sum (fun k _=>p k),fun i=>Tot.sum (fun k _=>q k i)⟩
  support i j hj:=Finset.sum_eq_zero (fun k _=>(h k).support i j hj)
end Double
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Line
def turn (l:Line):Bool→Line
  | false=>l
  | true => -l
@[simp] lemma turn_false (l):turn l false=l:=rfl
@[simp] lemma turn_true (l):turn l true = -l:=rfl
@[simp] lemma axis_turn (l k):(turn l k).axis=l.axis:=by cases k <;> rfl
def other (l:Line):Line :=
  ⟨l.axis,l.fst+1,l.fst+2,(by
    have:∀ r:Fin 3,r+1≠r+2:=by decide
    exact this _)⟩
def away (l:Line):=l.other.turn
lemma away_ne (l:Line) (k):l.fst≠(l.away k).fst:=by
  have:∀ r:Fin 3,r≠r+1∧r≠r+2:=by decide
  cases k
  · exact (this l.fst).1
  · exact (this l.fst).2
def meet (l:Line) (k:Bool):Line :=
  ⟨l.axis,l.fst,(l.away k).fst,l.away_ne k⟩
@[simp] lemma axis_other (l):(other l).axis=l.axis:=rfl
@[simp] lemma axis_away (l k):(away l k).axis=l.axis:=by simp [away]
@[simp] lemma axis_meet (l k):(meet l k).axis=l.axis:=rfl
lemma fork_meet (l:Line) (k):l.Fork (l.meet k):=⟨rfl,rfl⟩
lemma fork_away (l k):(away l k).Fork (-meet l k):=⟨axis_away l k,rfl⟩
end Line
namespace Stage
variable {K:Type} [Field K] {R:Stage K} {x y:R.A} {i:R.I}
         {a b c r s t:ℝ} {l m:Line} {P:R.Port}
def Slope (R:Stage K) (l:Line) (a:ℝ) (x:R.A) :=
  ∀ p:R.Point,R.Mark l (a*p.r) (p.e x)
def Rooted (R:Stage K) (x:R.A) :=
  ∀ i,R.At i 0 → ∀ l,R.Mark l 0 (R.slice i x)
lemma Slope.slice (h:R.Slope l a x) (hx:R.Rooted x)
    (hi:R.At i r) (hr:0≤r):R.Mark l (a*r) (R.slice i x):=by
  rcases hr.eq_or_lt with e|e
  · subst r;rw [mul_zero];exact hx i hi l
  · exact h ⟨i,r,e,hi⟩
namespace Slope
lemma lower (h:R.Slope l b x) (e:a≤b):R.Slope l a x :=
  fun p=>(h p).lower (mul_le_mul_of_nonneg_right e p.pos.le)
lemma fork (h:R.Slope l a x) (e:l.Fork m):R.Slope m a x :=
  fun p=>(h p).fork e
lemma zero:R.Slope l a 0:=by
  intro p;rw [map_zero];exact Port.zero _
lemma add (h:R.Slope l a x) (g:R.Slope l a y):R.Slope l a (x+y):=by
  intro p;rw [map_add];exact (h p).add (g p)
lemma sub (h:R.Slope l a x) (g:R.Slope l a y):R.Slope l a (x-y):=by
  intro p;rw [map_sub];exact (h p).sub (g p)
lemma high_eq (h:R.Slope l a x) (e:t<a) (p:R.Point) :
    R.high l t (p.e x)=p.e x :=
  (p.loc x).high_eq (h p) (by (gcongr <;> linarith [p.pos]))
lemma high_zero (h:R.Slope (-l) a x) (e : -a<t) (p:R.Point) :
    R.high l t (p.e x)=0 :=
  (p.loc x).high_zero (h p) (by nlinarith [p.pos])
end Slope
def box (R:Stage K) (l:Line) (a b:ℝ) :=
  (R.high l a - R.high l b:R.A →ₗ[K] R.A)
lemma blade_box (hl:l.axis=spindle) (a b):R.Blade (R.box l a b) :=
  (Blade.high hl a).minus (Blade.high hl b)
lemma lin_box (l a b):R.Lin (R.box l a b) :=
  (Lin.high l a).minus (Lin.high l b)
lemma box_def:R.box l a b x=R.high l a x - R.high l b x:=rfl
lemma box_flip (R:Stage K) (l a b x) :
    R.box l a b x=R.box (-l) (-b) (-a) x:=by
  rw [box_def,box_def,sub_eq_sub_iff_add_eq_add]
  rw [R.high_split,add_comm,R.high_split]
lemma Port.ok.box (h:P x) (hs:P.Safe l) (a b):P (R.box l a b x) :=
  (h.high hs a).sub (h.high hs b)
lemma Rate.box (h:R.Rate r x) (l a b):R.Rate r (R.box l a b x) :=
  ⟨h.ge.box (ge_all l) _ _,h.le.box (le_all l) _ _⟩
lemma Rate.box_lo (h:R.Rate r x) (hr:0≤r) (e:a≤b) (l) :
    R.Mark l (a*r) (R.box l a b x) :=
  (h.mark_high l a).sub ((h.mark_high l b).lower (by nlinarith))
lemma Rate.box_hi (h:R.Rate r x) (hr:0≤r) (e:a≤b) (l) :
    R.Mark (-l) (-b*r) (R.box l a b x):=by
  rw [box_flip]
  exact h.box_lo hr (neg_le_neg e) _
def Matches (R:Stage K) (f:R.A→R.A) (x y:R.A) :=
  ∀ p:R.Point,p.e y=f (p.e x)
namespace Matches
variable {f g:R.A→R.A} {z:R.A}
lemma trans (h:R.Matches f x y) (g':R.Matches g y z) :
    R.Matches (fun x=>g (f x)) x z :=
  fun p=>(g' p).trans (congrArg _ (h p))
lemma slope (h:R.Matches (R.high l a) x y):R.Slope l a y :=
  fun p=>(h p).symm ▸ (p.loc x).mark_high _ _
lemma low (h:R.Matches (R.box l a b) x y) (e:a≤b):R.Slope l a y :=
  fun p=>(h p).symm ▸ (p.loc x).box_lo p.pos.le e l
lemma upper (h:R.Matches (R.box l a b) x y) (e:a≤b):R.Slope (-l) (-b) y :=
  fun p=>(h p).symm ▸ (p.loc x).box_hi p.pos.le e l
lemma diff (h:R.Matches (R.high l a) x y) (h':R.Matches (R.high l b) x z) :
    R.Matches (R.box l a b) x (y-z):=by
  intro p;rw [map_sub,h p,h' p,box_def]
end Matches
lemma Slope.all (h:R.Slope l a x) (e:t<a) :
    R.Matches (R.high l t) x x :=
  fun p=>(h.high_eq e p).symm
lemma Slope.none (h:R.Slope (-l) a x) (e : -a<t) :
    R.Matches (R.high l t) x 0:=by
  intro p;rw [map_zero,h.high_zero e p]
lemma matches_split (hx:R.Slope l a x) (hy:R.Slope (-l) b y)
    (h:t<a) (h' : -b<t):R.Matches (R.high l t) (x+y) x:=by
  intro p;rw [map_add,map_add,hx.high_eq h,hy.high_zero h',add_zero]
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
structure Watch (K:Type) [Field K] (Ω:Type) where
  R:Stage K
  e:(Ω→K) →ₐ[K] R.A
  pos x:R.Pos (e x)
  root x:R.Rooted (e x)
structure Game (K:Type) [Field K] where
  Ω:Type
  State:Type 1
  sees:State→Set (Watch K Ω)
  Step:State→State→ℝ→Prop
  narrower {s t c}:Step s t c→sees t ⊆ sees s
  refl s:Step s s 0
  mono {s t b c}:Step s t b→b≤c→Step s t c
  add {s t u b c}:Step s t b→Step t u c→Step s u (b+c)
open Real
namespace Game
variable {K:Type} [Field K] {G:Game K}
abbrev Signal (G:Game K):=G.Ω→K
abbrev Scope (G:Game K):=Set (Watch K G.Ω)
def Win (G:Game K) (c:ℝ) (P:G.Scope→Prop) :=
  ∀ s:G.State, ∃ t:G.State,G.Step s t c ∧ ∀ U ⊆ G.sees t,P U
def Get (G:Game K) (g:ℝ):=G.Win (exp (-g))
variable {P Q:G.Scope→Prop} {a b c:ℝ}
namespace Win
lemma pure (hc:0≤c) (h:∀ U,P U):G.Win c P :=
  fun s=>⟨s,G.mono (G.refl s) hc,fun U _=>h U⟩
lemma weaken (h:G.Win a P) (e:a≤b):G.Win b P:=by
  intro s
  obtain ⟨t,k,u⟩:=h s
  exact ⟨t,G.mono k e,u⟩
lemma map (h:G.Win a P) (f:∀ U,P U→Q U):G.Win a Q:=by
  intro s
  obtain ⟨t,k,u⟩:=h s
  exact ⟨t,k,fun V hv=>f V (u V hv)⟩
lemma bind (h:G.Win a P) (e:a+b≤c)
    (f:∀ U,P U→G.Win b (fun V=>V ⊆ U→Q V)) :
    G.Win c Q:=by
  intro s
  obtain ⟨t,k,u⟩:=h s
  obtain ⟨t',k',u'⟩:=f _ (u _ Set.Subset.rfl) t
  exact ⟨t',G.mono (G.add k k') e,fun V hv=>u' V hv (hv.trans (G.narrower k'))⟩
lemma both (hp:G.Win a P) (hq:G.Win b Q) :
    G.Win (a+b) (fun U=>P U∧Q U):=by
  intro s
  obtain ⟨t,k,u⟩:=hp s
  obtain ⟨t',k',u'⟩:=hq t
  exact ⟨t',G.add k k',fun V hv=>⟨u V (hv.trans (G.narrower k')),u' V hv⟩⟩
lemma batchOn {I:Type*} {cost:I→ℝ} {P:I→G.Scope→Prop} {s:Finset I}
    (h:∀ i∈s,G.Win (cost i) (P i)) :
    G.Win (∑ i∈s,cost i) (fun U=>∀ i∈s,P i U):=by
  classical
  induction s using Finset.induction with
  | empty=>simp only [Finset.sum_empty];exact pure le_rfl (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i (by simp)).both (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))).map ?_
    intro U h j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h.1
    · exact h.2 _ hj
lemma batch {I:Type*} [Fintype I] {cost:I→ℝ} {P:I→G.Scope→Prop}
    (h:∀ i,G.Win (cost i) (P i)) :
    G.Win (∑ i,cost i) (fun U=>∀ i,P i U) :=
  (batchOn (fun i _=>h i)).map (fun _ f i=>f i (Finset.mem_univ _))
end Win
namespace Get
lemma win (h:G.Get a P):G.Win (exp (-a)) P:=h
lemma pure (h:∀ U,P U):G.Get a P :=
  Win.pure (exp_pos _).le h
lemma map (h:G.Get a P) (f:∀ U,P U→Q U):G.Get a Q :=
  Win.map h f
lemma weaken (h:G.Get a P) (e:b≤a):G.Get b P :=
  Win.weaken h (exp_le_exp.mpr (neg_le_neg e))
lemma use (h:G.Get a P) (e:b≤a) (f:∀ U,P U→Q U):G.Get b Q :=
  (h.weaken e).map f
lemma pair_cost (c:ℝ):exp (-(c+1))+exp (-(c+1))≤exp (-c):=by
  rw [← two_mul]
  (have h:=mul_le_mul_of_nonneg_right (show 2≤exp 1 by linarith [Real.add_one_le_exp 1]) (Real.exp_pos (-(c+1))).le;rw [← Real.exp_add,show 1+ -(c+1) = -c by ring] at h;exact h)
lemma bind (h:G.Get a P) (e:c+1≤a)
    (f:∀ U,P U→G.Get (c+1) (fun V=>V ⊆ U→Q V)) :
    G.Get c Q :=
  Win.bind (h.weaken e) (pair_cost _) f
lemma both (hp:G.Get a P) (hq:G.Get b Q) (e:c+1≤a) (g:c+1≤b) :
    G.Get c (fun U=>P U∧Q U) :=
  Win.weaken (Win.both (hp.weaken e) (hq.weaken g)) (pair_cost _)
variable {I:Type*}
lemma batch_cost {n:ℕ} (h:n≤exp (a-b)) :
    n•exp (-a)≤exp (-b):=by
  rw [nsmul_eq_mul]
  (refine (mul_le_mul_of_nonneg_right h (Real.exp_pos (-a)).le).trans ?_;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith))
lemma batchOn {P:I→G.Scope→Prop} {s:Finset I}
    (h:∀ i∈s,G.Get a (P i)) (b:ℝ) (hc:s.card≤exp (a-b)) :
    G.Get b (fun U=>∀ i∈s,P i U) :=
  (Win.batchOn (fun i hi=>(h i hi).win)).weaken
    (by rw [Finset.sum_const];exact batch_cost hc)
lemma batch [Fintype I] {P:I→G.Scope→Prop}
    (h:∀ i,G.Get a (P i)) (b:ℝ) (hc:Fintype.card I≤exp (a-b)) :
    G.Get b (fun U=>∀ i,P i U) :=
  (Win.batch (fun i=>(h i).win)).weaken
    (by rw [Finset.sum_const];exact batch_cost hc)
lemma pair {P:Bool→G.Scope→Prop} (h:∀ i,G.Get a (P i)) :
    G.Get (a-1) (fun U=>∀ i,P i U) :=
  batch h _ (by rw [Fintype.card_bool];(push_cast;linarith [Real.add_one_le_exp (a-(a-1))]))
lemma fraction [Fintype I] {P:I→G.Scope→Prop} {c:I→ℝ}
    (hc : ∑ i,exp (-c i)≤1) (h:∀ i,G.Get (a+c i) (P i)) :
    G.Get a (fun U=>∀ i,P i U):=by
  apply (Win.batch (fun i=>(h i).win)).weaken
  simp only [neg_add,exp_add, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (exp_pos _).le hc
end Get
end Game
variable {K:Type} [Field K] {Ω:Type} {x y:Ω→K} {a b c:ℝ}
def Integer (w:ℝ) (x:Ω→K):Prop :=
  ∀ i, ∃ z:ℤ,x i=z ∧ |(z:ℝ)| ≤ exp w
namespace Integer
lemma mono (hx:Integer a x) (h:a≤b):Integer b x:=by
  intro i
  obtain ⟨z,e,g⟩:=hx i
  exact ⟨z,e,g.trans (exp_le_exp.mpr h)⟩
lemma zero:Integer a (0:Ω→K) :=
  fun _=>⟨0,by simp,by simpa using (exp_pos a).le⟩
lemma sub (hx:Integer a x) (hy:Integer a y):Integer (a+1) (x-y):=by
  intro i
  obtain ⟨z,e,g⟩:=hx i
  obtain ⟨t,f,h⟩:=hy i
  refine ⟨z-t,by simp [e,f],?_⟩
  rw [Int.cast_sub,exp_add]
  (simp only [abs_le,abs_lt] at *; constructor <;> nlinarith [add_one_le_exp 1])
lemma mul (hx:Integer a x) (hy:Integer b y):Integer (a+b) (x*y):=by
  intro i
  obtain ⟨z,e,g⟩:=hx i
  obtain ⟨t,f,h⟩:=hy i
  refine ⟨z*t,by simp [e,f],?_⟩
  rw [Int.cast_mul,abs_mul,exp_add]
  exact mul_le_mul g h (abs_nonneg _) (exp_pos _).le
lemma sum {I:Type*} {s:Finset I} {x:I→Ω→K} (h:∀ i∈s,Integer a (x i))
    (b:ℝ) (hs:s.card≤exp (b-a)) :
    Integer b (∑ i∈s,x i):=by
  intro j
  choose! z hz hw using fun i hi=>h i hi j
  refine ⟨∑ i∈s,z i, ?_,?_⟩
  · rw [Int.cast_sum,Finset.sum_apply];exact Finset.sum_congr rfl hz
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hw).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  (refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos a).le).trans ?_;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith))
lemma sum_bool {x:Bool→Ω→K} (h:∀ i,Integer a (x i)) :
    Integer (a+1) (∑ i,x i) :=
  sum (fun i _=>h i) _ (by rw [Finset.card_univ,Fintype.card_bool];(push_cast;linarith [Real.add_one_le_exp (a+1-a)]))
end Integer
abbrev Watch.Slope (w:Watch K Ω) (l:Line) (a:ℝ) (x:Ω→K) :=
  w.R.Slope l a (w.e x)
namespace Game
class Live (G:Game K):Prop where
  compact {g:ℝ} {s:G.Signal} (hg:1≤g) (hs:Integer g s) (l:Line) :
    G.Get g (fun U=>∀ w∈U,w.Slope l (-exp (32*g)) s)
  split {g:ℝ} {s:G.Signal} (hg:1≤g) (hs:Integer g s) (l:Line) (t:ℝ) :
    G.Get g (fun U =>
      ∃ u v,u+v=s ∧
        Integer (32*g) u∧Integer (32*g) v ∧
        ∀ w∈U,w.Slope l (t+exp (-32*g)) u∧w.Slope (-l) (-t+exp (-32*g)) v)
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
variable {K:Type} [Field K] {Ω:Type}
abbrev Watch.Take (w:Watch K Ω) (l:Line) (a:ℝ) (x y:Ω→K) :=
  w.R.Matches (w.R.high l a) (w.e x) (w.e y)
abbrev Watch.Box (w:Watch K Ω) (l:Line) (a b:ℝ) (x y:Ω→K) :=
  w.R.Matches (w.R.box l a b) (w.e x) (w.e y)
namespace Game
open Real
variable (G:Game K) [G.Live] {g:ℝ} {x:G.Signal}
lemma take_int (hg:1≤g) (hx:Integer g x) (l:Line) (t:ℝ) :
    G.Get g (fun U=>∃ y,Integer (32*g) y ∧ ∀ w∈U,w.Take l t x y):=by
  refine (Live.split (G:=G) hg hx l t).map ?_
  rintro U ⟨u,v,rfl,hu,_,h⟩
  refine ⟨u,hu,?_⟩
  intro w hw
  unfold Watch.Take
  rw [map_add]
  exact Stage.matches_split (h w hw).1 (h w hw).2 (by exact lt_add_of_pos_right _ (Real.exp_pos _)) (by linarith [Real.exp_pos (-32*g)])
lemma scatter (hg:1≤g) (hx:Integer g x) (l:Line) :
    G.Get g (fun U=>∃ f:Bool→G.Signal,(∑ u,f u)=x ∧
      (∀ u,Integer (32*g) (f u)) ∧
      ∀ w∈U, ∀ u,w.Take (l.turn u) 0 x (f u) ∧
        w.Slope (l.turn u) (exp (-32*g)) (f u)):=by
  refine (Live.split (G:=G) hg hx l 0).map ?_
  rintro U ⟨u,v,rfl,hu,hv,h⟩
  simp only [neg_zero,zero_add] at h
  refine ⟨fun a=>if a then v else u,by simp [add_comm], ?_, ?_⟩
  · rintro (_|_)
    · exact hu
    · exact hv
  intro w hw
  obtain ⟨hu,hv⟩:=h w hw
  unfold Watch.Take
  rw [map_add]
  rintro (_|_)
  · exact ⟨Stage.matches_split hu hv (exp_pos _) (by exact neg_lt_zero.mpr (Real.exp_pos _)),hu⟩
  · rw [add_comm]
    exact ⟨Stage.matches_split (b:=exp (-32*g)) hv (by rwa [Line.turn_true,neg_neg]) (exp_pos _) (by exact neg_lt_zero.mpr (Real.exp_pos _)),hv⟩
lemma telescope {A:Type*} [AddCommGroup A] (f:ℤ→A) {a b:ℤ} (h:a≤b) :
    ∑ k∈Finset.Ico a b,(f k - f (k+1))=f a - f b:=by
  induction b,h using Int.leInduction with
  | base=>simp
  | succ b hb ih =>
    have e:Finset.Ico a (b+1)=insert b (Finset.Ico a b):=by
      ext;simp;omega
    rw [e,Finset.sum_insert (by simp),ih,add_comm,sub_add_sub_cancel]
lemma bin (hg:1≤g) (hx:Integer g x) (l:Line)
    (t:ℤ→ℝ) (ht:Monotone t) (a b:ℤ) (e:a<b)
    (cnt:(b:ℝ)-a≤exp g) :
    G.Get g (fun U =>
      ∃ f:ℤ→G.Signal,
        (∑ k∈Finset.Ico a b,f k)=x ∧
        (∀ k,k∉Finset.Ico a b→f k=0) ∧
        (∀ k,Integer (65*g) (f k)) ∧
        ∀ w∈U, ∀ s r,t a<s → -r<t b →
          w.Slope l s x→w.Slope (-l) r x →
          ∀ k,w.Box l (t k) (t (k+1)) x (f k)):=by
  refine (Get.batchOn (s:=Finset.Ico a b)
    (fun k _=>G.take_int (show 1≤2*g by linarith) (hx.mono (by linarith)) l (t k))
    g ?_).map ?_
  · rw [Int.card_Ico];(have u:(((b-a).toNat:ℕ):ℝ)=b-a:=(by exact_mod_cast Int.toNat_of_nonneg (show 0≤b-a by omega));rw [u,show 2*g-g=g by ring];exact cnt)
  intro U h
  choose! y hy cut using h
  let z k:=if k≤a then x else if b≤k then 0 else y k
  refine ⟨fun k=>z k - z (k+1), ?_, ?_, ?_, ?_⟩
  · simpa [z,e.not_ge] using telescope z e.le
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    apply sub_eq_zero.mpr
    dsimp [z]
    split_ifs <;> first | rfl | omega
  · have hz k:Integer (32*(2*g)) (z k):=by
      dsimp [z]
      split_ifs
      · exact hx.mono (by linarith)
      · exact .zero
      exact hy k (Finset.mem_Ico.mpr (by omega))
    exact fun k=>((hz _).sub (hz _)).mono (by linarith)
  · intro w hw s r hs hr hl hu
    have hz k:w.Take l (t k) x (z k):=by
      dsimp [z]
      split_ifs with ha hb
      · exact hl.all ((ht ha).trans_lt hs)
      · unfold Watch.Take
        rw [map_zero]
        exact hu.none (hr.trans_le (ht hb))
      exact cut k (Finset.mem_Ico.mpr (by omega)) w hw
    intro k
    change w.Box _ _ _ _ (_ - _)
    unfold Watch.Box
    rw [map_sub]
    exact (hz k).diff (hz (k+1))
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
namespace Clock
variable (c:Clock G)
abbrev Time:=HFin c.N
instance:Nonempty c.Time:=by
  have pos:0<c.N:=by
    apply (hnatCast_lt (α:=ℝ)).mp
    rw [hnatCast_zero]
    exact (c.N_trigger.2.lt_of_mod (Grow.zero _) (trop_hnatCast _))
  unfold Time
  generalize c.N=n at pos ⊢
  (suffices q7:∀ (n:ℕ),0<n→Nonempty (Fin n) by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zp (pos) (plt (zs (0)) w2) (fun w3 w4=>(zb (zf (zj (rep_hfin (w2.reidx w3))) (fun w5=>(@q7 (w1 (w3.run w5)) (w4 w5))))))))))));intro n pos;exact ⟨⟨0,pos⟩⟩
instance small_Time:G.Small c.Time:=Scale.small_hFin c.N_mod
end Clock
namespace Std
def jump (n:ℕ) (a:ℤ) (z:Fin n):Fin n :=
  ⟨((z.val+a) % n).toNat,by
    have hz:=z.isLt
    have:=Int.emod_lt_of_pos (z.val+a) (show 0<(n:ℤ) by omega)
    omega⟩
lemma jump_val (n:ℕ) (a:ℤ) (z:Fin n) :
    ((jump n a z).val:ℤ)=(z.val+a) % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have:=z.isLt;omega))
lemma jump_inv (n:ℕ) (a:ℤ) (z:Fin n) :
    jump n (-a) (jump n a z)=z:=by
  ext;apply Int.ofNat_inj.mp
  rw [jump_val,jump_val,Int.emod_add_emod]
  simp
  exact Int.emod_eq_of_lt (by omega) (by omega)
def jumpPerm (n:ℕ) (a:ℤ):Fin n ≃ Fin n :=
  ⟨jump n a,jump n (-a),jump_inv n a,fun z=>by simpa using jump_inv n (-a) z⟩
lemma hit (b:ℕ) (a:ℤ) (h:¬(2:ℤ)^b ∣ a) :
    ∃ s k:ℤ,2*s*a=2^b*(1+2*k):=by
  induction b with
  | zero=>simp at h
  | succ b ih =>
    by_cases g:(2:ℤ)^b ∣ a
    · obtain ⟨k,rfl⟩:=g
      have:k % 2=1:=by
        by_contra hh
        have:k=2*(k/2):=by omega
        exact h ⟨k/2,by rw [pow_succ,mul_assoc,←this]⟩
      refine ⟨1,k/2, ?_⟩
      rw [show 1+2*(k/2)=k by omega,pow_succ];ring
    · obtain ⟨s,k,e⟩:=ih g
      refine ⟨2*s,k,?_⟩
      rw [pow_succ',mul_assoc,e];ring
lemma hit' (b:ℕ) (a:ℤ) (lt : |a| < (2^b:ℕ)) (h:a≠0) :
    ∃ s k:ℤ,s*a=((2^b/2:ℕ):ℤ)+((2^b:ℕ):ℤ)*k:=by
  have g:¬(2:ℤ)^b ∣ a:=by
    intro ha;push_cast at lt
    exact lt.not_ge (Int.le_of_dvd (abs_pos.mpr h) (by rcases abs_choice a with e|e <;> simpa [e]))
  cases b with
  | zero=>simp at g
  | succ b =>
    obtain ⟨s,k,e⟩:=hit _ _ g
    refine ⟨s,k,?_⟩
    rw [pow_succ,Nat.mul_div_left _ (by decide)]
    rw [pow_succ] at e
    push_cast;linarith only [e]
end Std
def jump (n:(fixed ℕ)) (a:(fixed ℤ)):HPerm (HFin n) :=
  (Prog.read ((_:(_:PUnit.{1})×ℕ)×ℤ) (fun ρ=>Fin ρ.1.2 ≃ Fin ρ.1.2) (fun ρ=>Std.jumpPerm ρ.1.2 ρ.2) (push _ (fun ρ=>ℤ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (a)) _ (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (a) (zs (ℤ)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zt (zm (zm zk (rep_hfin w2)) (rep_hfin w2))))))))))))
def zval {n:(fixed ℕ)} (z:HFin n):(fixed ℤ):=hval z
lemma zval_jump {n:(fixed ℕ)} (z:HFin n) (a:(fixed ℤ)) :
    ∃ k:(fixed ℤ),zval (jump n a z)=zval z+a+n*k:=by
  (suffices q7:∀ {n:ℕ} (a:ℤ) (z:Fin n), ∃ (k:ℤ),(((Std.jumpPerm n a) z).val:ℤ)=z.val+a+n*k by exact (zc (fun w0=>(zx (n) (zs (ℕ)) (fun w1 w2=>(zx (a) (zs (ℤ)) (fun w3 w4=>(zd (z) (rep_hfin w2) (fun w5 w6 w7=>(zb (zf (zw (q:=fun i k=>((Std.jumpPerm (w1 (w5 i)) (w3 (w5 i)) (w6 i)).val:ℤ)=(w6 i).val+w3 (w5 i)+(w1 (w5 i):ℤ)*k) (zs (ℤ)) (fun w8 w9 w10 w11=>(ze (phnat (α:=ℤ) (rep_hval ((w2.reidx w5).reidx w9) (x:=(jump n a) z) (ax:=fun i=>Std.jumpPerm (w1 (w5 (w9 i))) (w3 (w5 (w9 i))) (w6 (w9 i))) (by exact zr (zm (zm (zm (zm zk (rep_hfin ((w2.reidx w5).reidx w9))) (rep_hfin ((w2.reidx w5).reidx w9))) (by exact zr (zm (zm zk ((w2.reidx w5).reidx w9)) ((w4.reidx w5).reidx w9)))) (w7.reidx w9))))) (pa (pa (phnat (α:=ℤ) (rep_hval ((w2.reidx w5).reidx w9) (w7.reidx w9))) ((w4.reidx w5).reidx w9)) (pm (phnat (α:=ℤ) ((w2.reidx w5).reidx w9)) w11))))) (fun w8=>(@q7 (w1 (w5.run w8)) (w3 (w5.run w8)) (w6 w8))))))))))))));intro n a z
  refine ⟨-((z.val+a)/n),?_⟩
  change ((Std.jump n a z).val:ℤ)=_
  rw [Std.jump_val,mul_neg]
  linarith only [Int.emod_add_mul_ediv (z.val+a) (n:ℤ)]
variable {c:Clock G} {X:C.Obj}
namespace Beat
variable (u:Beat c X)
lemma add_period (a k:(fixed ℤ)):u.w (a+c.N*k)=u.w a:=by
  rw [u.add,u.period];apply Hom.ext;intro x;simp
lemma add_half (a:(fixed ℤ)):u.w (a+((c.N/2:(fixed ℕ)):(fixed ℤ))) = -u.w a:=by
  rw [u.add,u.half];apply Hom.ext;intro x;simp
include u
lemma eq_zero_of_neg (f:HX.Hom X X) (h:f = -f):f=0:=by
  have hh:f+f=0:=(congrArg (f + ·) h).trans (add_neg_cancel f)
  apply Hom.ext;intro x
  have:(Hom.id X+Hom.id X).ker.contains (f x):=by
    simpa using HX.Hom.congr hh x
  rw [u.two_ker] at this;simpa using this
lemma orthogonal (a:(fixed ℤ)) (h : -(c.N:(fixed ℤ))<a) (h':a<c.N) (ne:a≠0) :
    (HX.Hom.sum fun z:c.Time=>u.w (zval z*a))=0:=by
  have hit (b:(fixed ℕ)) (l : -((2^b:(fixed ℕ)):(fixed ℤ))<a) (r:a<((2^b:(fixed ℕ)):(fixed ℤ))) :
      ∃ s k:(fixed ℤ),s*a=((2^b/2:(fixed ℕ)):(fixed ℤ))+((2^b:(fixed ℕ)):(fixed ℤ))*k:=by
    (suffices q7:∀ (a:ℤ), ¬a=0 → ∀ (b:ℕ), -((2^b:ℕ):ℤ)<a→a<((2^b:ℕ):ℤ) → ∃ (s:ℤ) (k:ℤ),s*a=((2^b/2:ℕ):ℤ)+((2^b:ℕ):ℤ)*k by exact (zc (fun w0=>(zx (a) (zs (ℤ)) (fun w1 w2=>(zp (ne) (zn (ze w2 (zs (0)))) (fun w3 w4=>(zx (b) (zs (ℕ)) (fun w5 w6=>(zp (l) (plt (pn (phnat (α:=ℤ) (ppow (zs (2:ℕ)) w6))) (w2.reidx w3)) (fun w7 w8=>(zp (r) (plt ((w2.reidx w3).reidx w7) (phnat (α:=ℤ) (ppow (zs (2:ℕ)) (w6.reidx w7)))) (fun w9 w10=>(zb (zf (zw (zs (ℤ)) (fun w11 w12 w13 w14=>(zw (zs (ℤ)) (fun w15 w16 w17 w18=>(ze (pm (w14.reidx w16) (((((w2.reidx w3).reidx w7).reidx w9).reidx w12).reidx w16)) (pa (phnat (α:=ℤ) (pd (ppow (zs (2:ℕ)) ((((w6.reidx w7).reidx w9).reidx w12).reidx w16)) (zs (2:ℕ)))) (pm (phnat (α:=ℤ) (ppow (zs (2:ℕ)) ((((w6.reidx w7).reidx w9).reidx w12).reidx w16))) w18))))))) (fun w11=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w7.run i)) (w9.run w11)) ((fun i=>w4 (w7.run i)) (w9.run w11)) ((fun i=>w5 (w7.run i)) (w9.run w11)) (w8 (w9.run w11)) (w10 w11))))))))))))))))));intro a ne b l r
    exact Std.hit' _ _ (abs_lt.mpr ⟨l,r⟩) ne
  obtain ⟨s,k,e⟩:∃ s k:(fixed ℤ),s*a=((c.N/2:(fixed ℕ)):(fixed ℤ))+c.N*k:=hit _ h h'
  apply u.eq_zero_of_neg
  have l:Legal (fun z:c.Time=>u.w (zval z*a)):=fun _=>plot_fun fun P _ _ hz =>
    Plot.app (u.legal_w P) (Lift.plot_map₂ (· * ·)
      (Lift.plot_map (fun x:ℕ=>(x:ℤ)) (Prog.plot_read _ _ _ (Prog.plot_push _ _ (legal_auto _ P) hz))) (legal_auto a P))
  rw [← Hom.sum_neg l]
  refine (Hom.sum_reindex (jump _ s) _ l).symm.trans (Hom.sum_congr fun z => ?_)
  obtain ⟨j,hj⟩:=zval_jump z s
  have:zval (jump c.N s z)*a=zval z*a+((c.N/2:(fixed ℕ)):(fixed ℤ))+c.N*(k+j*a):=by
    rw [hj,add_mul,add_mul,e];ring
  rw [this,u.add_period,u.add_half]
end Beat
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {c:Clock G} {X Z:C.Obj}
open Hom
namespace Beat
variable (u:Beat c X)
private lemma lX {I:NSA.Obj.{0}} {A:C.Obj}:Legal (fun _:I=>A) :=
  fun _=>plot_fun fun P _ _ _=>legal_auto A P
private lemma lv:Legal (fun z:c.Time=>zval z) :=
  fun _=>plot_fun fun P _ _ hz=>Lift.plot_map (fun x:ℕ=>(x:ℤ)) (Prog.plot_read _ _ _ (Prog.plot_push _ _ (legal_auto _ P) hz))
private lemma lW (t:c.Time):Legal (fun z:c.Time=>u.w (zval z*zval t)) :=
  fun _=>plot_fun fun P _ _ hz=>Plot.app (u.legal_w P) (Lift.plot_map₂ (· * ·) (Plot.app (lv P) hz) (legal_auto _ P))
private lemma lNeg (t:c.Time):Legal (fun z:c.Time=>u.w (-(zval z*zval t))) :=
  fun _=>plot_fun fun P _ _ hz=>Plot.app (u.legal_w P) (Lift.plot_map (fun x:ℤ => -x) (Lift.plot_map₂ (· * ·) (Plot.app (lv P) hz) (legal_auto _ P)))
def pulse (t:c.Time):HX.Hom X (Stage X c.N) :=
  Hom.pi fun z=>u.w (zval z*zval t)
lemma legal_pulse:Legal u.pulse:=by unfold pulse;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi w1) (legal_auto _ w1)) (plot_proof _)) (legal_auto X w1)) (plot_fun (fun w5 _ w7 _=>(legal_auto X w5)))) (plot_fun (fun w5 w6 w7 w8=>(Plot.app (legal_w u w5) (Lift.plot_map₂ (· * ·) (Plot.app (lv w5) w8) (Plot.app (lv w5) (w4.reindex w6))))))))))
lemma read_pulse (z t:c.Time) :
    (Hom.eval _ z).comp (u.pulse t)=u.w (zval z*zval t) :=
  eval_comp_pi lX (u.lW t)
def fourier:=Hom.copi u.pulse
lemma fourier_single (t:c.Time) :
    u.fourier.comp (Hom.single _ t)=u.pulse t :=
  copi_comp_single lX u.legal_pulse
def pick (t:c.Time):HX.Hom (Stage X c.N) X :=
  Hom.copi fun z=>u.w (-(zval z*zval t))
lemma legal_pick:Legal u.pick:=by unfold pick;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_copi w1) (legal_auto _ w1)) (plot_proof _)) (legal_auto X w1)) (plot_fun (fun w5 _ w7 _=>(legal_auto X w5)))) (plot_fun (fun w5 w6 w7 w8=>(Plot.app (legal_w u w5) (Lift.plot_map (fun z:ℤ => -z) (Lift.plot_map₂ (· * ·) (Plot.app (lv w5) w8) (Plot.app (lv w5) (w4.reindex w6)))))))))))
lemma pick_pulse (t v:c.Time) :
    (u.pick t).comp (u.pulse v) =
    HX.Hom.sum fun z:c.Time=>u.w (zval z*(zval v - zval t)):=by
  unfold pick pulse
  rw [copi_comp_pi lX (u.lNeg t) (u.lW v)]
  apply Hom.sum_congr;intro z
  rw [←u.add];congr 1
  ring
lemma pick_pulse_ker (t:c.Time) :
    ((u.pick t).comp (u.pulse t)).ker = ⊥ := by
  have e:(u.pick t).comp (u.pulse t)=HX.Hom.sum fun _:c.Time=>Hom.id X:=by
    rw [pick_pulse]
    apply Hom.sum_congr;intro z
    rw [sub_self,mul_zero,u.zero]
  rw [e]
  have:G.Small (HFin (2^(c.L*c.g^3))):=c.small_Time
  have k:(HX.Hom.sum fun _:c.Time=>Hom.id X).ker=(Hom.id X).ker :=
    copies_two_ker u.two_ker (Hom.id X) (c.L*c.g^3)
  rw [k];exact Hom.ker_eq_bot_iff.mpr (by intro s x y h;simpa using h)
lemma pick_pulse_other {t v:c.Time} (h:t≠v) :
    (u.pick t).comp (u.pulse v)=0:=by
  rw [pick_pulse]
  have hh : -(c.N:Hy ℤ)<zval v-zval t∧zval v-zval t<c.N∧zval v-zval t≠0:=by
    refine zc fun _=>zx c.N (zs ℕ) fun a ha=>zd t (rep_hfin ha) fun r x hx =>
      zd v (rep_hfin (ha.reidx r)) fun p y hy=>zp h (zn (ze (hx.reidx p) hy)) fun q hq=>zb (zf (za (plt (pn (phnat (α:=ℤ) (((ha.reidx r).reidx p).reidx q))) (ps (phnat (α:=ℤ) (rep_hval (((ha.reidx r).reidx p).reidx q) (hy.reidx q))) (phnat (α:=ℤ) (rep_hval (((ha.reidx r).reidx p).reidx q) ((hx.reidx p).reidx q))))) (za (plt (ps (phnat (α:=ℤ) (rep_hval (((ha.reidx r).reidx p).reidx q) (hy.reidx q))) (phnat (α:=ℤ) (rep_hval (((ha.reidx r).reidx p).reidx q) ((hx.reidx p).reidx q)))) (phnat (α:=ℤ) (((ha.reidx r).reidx p).reidx q))) (zn (ze (ps (phnat (α:=ℤ) (rep_hval (((ha.reidx r).reidx p).reidx q) (hy.reidx q))) (phnat (α:=ℤ) (rep_hval (((ha.reidx r).reidx p).reidx q) ((hx.reidx p).reidx q)))) (zs (0:ℤ)))))) ?_)
    intro i
    have:=hq i
    omega
  exact u.orthogonal _ hh.1 hh.2.1 hh.2.2
lemma fourier_ker:u.fourier.ker = ⊥ := by
  have diag (t:c.Time):((u.pick t).comp (u.pulse t)).rank=X.dim:=by
    simpa [rank,u.pick_pulse_ker] using ((u.pick t).comp (u.pulse t)).dim_ker_add_range
  have pulse (t:c.Time):(u.pulse t).range≤u.fourier.range:=by
    rw [← fourier_single,range,image_comp]
    exact Hom.image_mono _ le_top
  have e:=Sub.triangular_rank (fun _:c.Time=>0) u.fourier.range u.pulse u.pick
    pulse (fun _ _ h _=>pick_pulse_other u h)
    (fun _=>plot_fun fun P _ _ _=>legal_auto _ P) lX lX u.legal_pulse u.legal_pick
  simp only [diag] at e
  have m:(Stage X c.N).dim≤u.fourier.range.dim :=
    (Obj.dim_pi _ lX).le.trans e
  rw [← Sub.dim_eq_zero]
  linarith only [u.fourier.dim_ker_add_range,m,u.fourier.ker.dim_nonneg]
end Beat
namespace Clock
variable (c:Clock G)
def T:(fixed ℕ):=c.N - c.M^2
lemma T_trigger:(c.T:(fixed ℝ))=c.N - (c.M:(fixed ℝ))^2:=by
  have le:c.M^2≤c.N:=by
    apply (hnatCast_le (α:=ℝ)).mp
    rw [hnatCast_pow]
    exact (c.N_trigger.2.lt_of_mod (pow_mod _ 2) (trop_hnatCast _)).le
  unfold T
  generalize c.N=n,c.M=m at *
  refine zc fun _=>zx m (zs ℕ) fun u hu=>zx n (zs ℕ) fun a ha =>
    zp le (ple (pnp 2 hu) ha) fun r h=>zb (zf (ze (phnat (α:=ℝ) (ps (ha.reidx r) (pnp 2 (hu.reidx r))))
      (ps (phnat (α:=ℝ) (ha.reidx r)) (pnp 2 (phnat (α:=ℝ) (hu.reidx r))))) ?_)
  intro i
  rw [Nat.cast_sub (h i),Nat.cast_pow]
instance:G.Small (HFin c.T):=Scale.small_hFin ((Grow.of_nonneg_le (trop_hnatCast c.T) (by rw [c.T_trigger];exact sub_le_self _ (sq_nonneg _))).trans c.N_mod)
abbrev Lane:=HFin c.T
def fin (n t:(fixed ℕ)) (h:0<n):HFin n :=
  (Prog.read ({ ρ:(_:(_:PUnit.{1})×ℕ)×ℕ // 0<ρ.1.2 }) (fun ρ=>Fin ρ.1.1.2) (fun ρ=>⟨ρ.1.2 % ρ.1.1.2,Nat.mod_lt ρ.1.2 ρ.2⟩) (assumeProof _ (fun ρ=>0<ρ.1.2) _ (push _ (fun ρ=>ℕ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (n)) (t)) (h)) _ (zc (fun w0=>(zx (t) (zs (ℕ)) (fun w1 w2=>(zx (n) (zs (ℕ)) (fun w3 w4=>(zp (h) (plt (zs (0)) w4) (fun w5 w6=>(zb (zg (zv (s:=fun i=>⟨⟨(),w3 (w5 i)⟩,w1 (w5 i)⟩) (y:=w6) (zm (zm zk (w4.reidx w5)) (w2.reidx w5))) (rep_hfin (w4.reidx w5)))))))))))))
def encode (t:(fixed ℕ)):c.Time :=
  fin c.N t (by
    apply (hnatCast_lt (α:=ℝ)).mp
    rw [hnatCast_zero]
    exact (c.N_trigger.2.lt_of_mod (Grow.zero _) (trop_hnatCast _)))
lemma legal_encode:Legal c.encode:=by
  unfold encode fin
  apply legal_fun
  intro P x hx
  apply Prog.plot_read
  apply Prog.plot_assumeProof
  apply Prog.plot_push
  · exact legal_auto _ P
  · exact hx
lemma val_fin {n t:Hy ℕ} (p:0<n) (h:t<n):hval (fin n t p)=t:=by
  refine zc fun _=>zx t (zs ℕ) fun b hb=>zx n (zs ℕ) fun a ha =>
    zp p (plt (zs (0:ℕ)) ha) fun r hp=>zp h (plt (hb.reidx r) (ha.reidx r)) fun q hq =>
    zb (zf (ze (rep_hval ((ha.reidx r).reidx q) (x:=fin n t p)
      (ax:=fun i=>⟨b (r (q i)) % a (r (q i)),Nat.mod_lt _ (hp (q i))⟩)
      (by
          unfold fin
          refine rep_read (j:=q.stage) ({ ρ:(_:(_:PUnit.{1})×ℕ)×ℕ // 0<ρ.1.2 }) (fun ρ=>Fin ρ.1.1.2) (fun ρ=>⟨ρ.1.2 % ρ.1.1.2,Nat.mod_lt ρ.1.2 ρ.2⟩) _ (HFin n) _ (fun i=>⟨⟨⟨(),a (r (q i))⟩,b (r (q i))⟩,hp (q i)⟩) ?_
          exact (models_assumeProof ((_:(_:PUnit.{1})×ℕ)×ℕ) (fun ρ=>0<ρ.1.2) (0<n) _ p (fun i=>⟨⟨(),a (r (q i))⟩,b (r (q i))⟩) (fun i=>hp (q i)) (models_push ((_:PUnit.{1})×ℕ) (fun _=>ℕ) (fixed ℕ) _ t _ _ (models_push PUnit.{1} (fun _=>ℕ) (fixed ℕ) _ n _ _ zk ((ha.reidx r).reidx q)) ((hb.reidx r).reidx q)))))
      ((hb.reidx r).reidx q)) ?_)
  exact fun i=>Nat.mod_eq_of_lt (hq i)
lemma val_encode {t} (h:t<c.N):hval (c.encode t)=t:=val_fin _ h
lemma lane_bound (t:c.Lane) {m} (h:m≤c.M^2):hval t+m<c.N:=by
  revert t;unfold Lane T;(suffices q7:∀ {m:ℕ} (capture:ℕ),m≤capture^2 → ∀ (capture_1:ℕ) (t:Fin (capture_1 - capture^2)), ↑t+m<capture_1 by exact (zc (fun w0=>(zx (m) (zs (ℕ)) (fun w1 w2=>(zx (c.M) (zs (ℕ)) (fun w3 w4=>(zp (h) (ple w2 (pnp 2 w4)) (fun w5 w6=>(zx (c.N) (zs (ℕ)) (fun w7 w8=>(zb (zf (zl (rep_hfin (ps w8 (pnp 2 (w4.reidx w5)))) (fun w9 w10 w11 w12=>(plt (pa (rep_hval (ps (w8.reidx w10) (pnp 2 ((w4.reidx w5).reidx w10))) w12) ((w2.reidx w5).reidx w10)) (w8.reidx w10)))) (fun w9=>(@q7 (w1 (w5.run w9)) (w3 (w5.run w9)) (w6 w9) (w7 w9))))))))))))))));intro m capture h capture
  intro t;omega
end Clock
namespace Convolution
variable {I:NSA.Obj.{0}} [G.Small I]
variable (c:Clock G) (d:I→(fixed ℕ)) (f:I→(HX.Hom X Z))
def ray (t:c.Lane):HX.Hom X (Stage Z c.N) :=
  HX.Hom.sum fun i=>(Hom.single _ (c.encode (hval t+d i))).comp (f i)
def conv:HX.Hom (Stage X c.T) (Stage Z c.N) :=
  Hom.copi (ray c d f)
lemma legal_ray:Legal (ray (X:=X) (Z:=Z) (I:=I) c):=by unfold ray;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum w9) (legal_auto I w9)) (plot_proof _)) (legal_auto X w9)) (legal_auto _ w9)) (plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w13) (legal_auto X w13)) (legal_auto Z w13)) (legal_auto _ w13)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_single w13) (legal_auto _ w13)) (plot_proof _)) (plot_fun (fun w17 _ _ _=>(legal_auto Z w17)))) (Plot.app (Clock.legal_encode c w13) (Lift.plot_map₂ (· + ·) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w13) (w12.reindex w14))) (Plot.app (((w4.reindex w6).reindex w10).reindex w14) w16))))) (Plot.app ((w8.reindex w10).reindex w14) w16))))))))))))
lemma legal_conv:Legal (conv (X:=X) (Z:=Z) (I:=I) c):=by unfold conv;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_copi w5) (legal_auto _ w5)) (plot_proof _)) (legal_auto _ w5)) (plot_fun (fun w9 _ _ _=>(legal_auto X w9)))) (Plot.app (Plot.app (legal_ray c w5) (w4.reindex w6)) w8)))))))
def tuned (v:Beat c Z) (d:I→(fixed ℕ)) (f:I→(HX.Hom X Z)) (z:c.Time):HX.Hom X Z :=
  HX.Hom.sum fun i=>(v.w (zval z*d i)).comp (f i)
lemma legal_tuned (v:Beat c Z) :
    Legal (tuned (X:=X) (I:=I) c v):=by unfold tuned;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_sum w9) (legal_auto I w9)) (plot_proof _)) (legal_auto X w9)) (legal_auto Z w9)) (plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp w13) (legal_auto X w13)) (legal_auto Z w13)) (legal_auto Z w13)) (Plot.app (Beat.legal_w v w13) (Lift.plot_map₂ (· * ·) (Plot.app (Beat.lv w13) (w12.reindex w14)) (Lift.plot_map (fun x:ℕ=>(x:ℤ)) (Plot.app (((w4.reindex w6).reindex w10).reindex w14) w16))))) (Plot.app ((w8.reindex w10).reindex w14) w16))))))))))))
structure Good (u:Beat c X) (v:Beat c Z):Prop where
  bound (i):d i≤c.M^2
  lock (i):u.Locks v (f i)
  ld:Legal d
  lf:Legal f
namespace Good
variable {c d f} {u:Beat c X} {v:Beat c Z}
variable (h:Good c d f u v)
include h
lemma read_ray (z:c.Time) (t:c.Lane) :
    (Hom.eval _ z).comp (v.fourier.comp (ray c d f t)) =
    (tuned c v d f z).comp (u.w (zval z*zval t)):=by
  have ld:=h.ld
  have:=h.lf
  unfold ray tuned
  have l1:Legal (fun i=>(Hom.single (fun _:c.Time=>Z) (c.encode (hval t+d i))).comp (f i)):=fun _=>plot_fun fun P _ _ hi =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp P) (legal_auto X P)) (legal_auto Z P)) (legal_auto _ P))
      (Plot.app (Plot.app (Plot.app (Plot.app (legal_single P) (legal_auto _ P)) (plot_proof _)) (plot_fun (fun Q _ _ _=>legal_auto Z Q)))
        (Plot.app (Clock.legal_encode c P) (Lift.plot_map₂ (· + ·) (legal_auto _ P) (Plot.app (h.ld P) hi))))) (Plot.app (h.lf P) hi)
  have l2:Legal (fun i=>(v.w (zval z*d i)).comp (f i)):=fun _=>plot_fun fun P _ _ hi =>
    Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp P) (legal_auto X P)) (legal_auto Z P)) (legal_auto Z P))
      (Plot.app (v.legal_w P) (Lift.plot_map₂ (· * ·) (legal_auto _ P)
        (Lift.plot_map (fun n:ℕ=>(n:ℤ)) (Plot.app (h.ld P) hi))))) (Plot.app (h.lf P) hi)
  rw [← Hom.comp_assoc,comp_sum _ l1,sum_comp _ l2]
  apply Hom.sum_congr;intro i
  rw [Hom.comp_assoc _ v.fourier,← Hom.comp_assoc v.fourier,v.fourier_single, ← Hom.comp_assoc,v.read_pulse]
  have e (m:(fixed ℕ)) (hm:m≤c.M^2) :
      zval z*zval (c.encode (hval t+m))=zval z*m+zval z*zval t:=by
    unfold zval;rw [c.val_encode (c.lane_bound t hm)]
    rw [hnatCast_add];ring
  rw [e _ (h.bound i),v.add,Hom.comp_assoc,Hom.comp_assoc,h.lock]
lemma bound_dim (U:X.Sub) (hu:u.Stable U) :
    ((conv c d f).image (Sub.pi fun _=>U)).dim ≤
      Scale.sum fun z=>((tuned c v d f z).image U).dim:=by
  have ld:=h.ld
  have lf:=h.lf
  have e:=v.fourier.dim_inf_ker_add_image ((conv c d f).image (Sub.pi fun _=>U))
  rw [v.fourier_ker,inf_bot_eq,Sub.dim_bot,zero_add] at e
  have ltun:=((legal_tuned c v).app ld).app lf
  have lr:=((legal_ray c).app ld).app lf
  have lI:Legal (fun z:c.Time=>(tuned c v d f z).image U):=fun _=>plot_fun fun P _ _ hz =>
    Plot.app (Plot.app (Plot.app (Plot.app (legal_image P) (legal_auto _ P)) (legal_auto _ P)) (Plot.app (ltun P) hz)) (legal_auto U P)
  rw [← e, ← Sub.dim_pi _ Beat.lX lI]
  apply Sub.dim_mono
  rw [conv,image_copi_pi Beat.lX lr (fun _=>plot_fun fun P _ _ _=>legal_auto U P),Hom.image_le]
  refine Sub.join_le ?_ (fun _=>plot_fun fun P _ _ hz =>
    Plot.app (Plot.app (Plot.app (Plot.app (legal_image P) (legal_auto _ P)) (legal_auto _ P)) (Plot.app (lr P) hz)) (legal_auto U P))
  intro t
  rw [← Hom.image_le, ← image_comp,Hom.image_le]
  refine Sub.le_iff.mpr fun x hx => ?_
  rw [Hom.mem_preimage,Sub.mem_pi Beat.lX lI]
  intro z
  rw [← Hom.eval_apply, ← Hom.comp_apply,h.read_ray,Hom.comp_apply]
  exact Hom.mem_image_of_mem _ (hu _ (Hom.mem_image_of_mem _ hx))
end Good
end Convolution
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx)
open Translator
structure Panel (S:Scene) (K:Type) [Field K] (Ω α:Type) where
  base:Clock → Config S K Ω
  a:Ω→α
  h:ℝ
namespace Panel
section
variable (p:Panel S K Ω α) (t:Test (Hot S v) α)
def run (r:Clock):Session S v Ω :=
  (wick p.h).run (stage (p.base r) p.a t) (Tape.pull p.a (tape t))
def Valid:=∀ᶠ r in horizon,Plug p.h (p.base r) p.a
def Prices [Finite Ω] [Nonempty Ω] (R:Spectrum.Arena C v.2) (Q:Test (Hot S v) α→ℝ):Prop :=
  ∀ t u:Test (Hot S v) α,
    Tendsto (fun r=>(p.run t r).cost R - (p.run u r).cost R) horizon (𝓝 (Q t - Q u))
omit [NumberField K]
lemma run_light (g:Light p.base):Light (p.run t) :=
  g.map fun b=>(wick p.h).run (stage b p.a t) (Tape.pull p.a (tape t))
lemma run_zero (r:Clock):p.run (v:=v) 0 r=⟨p.base r,0⟩:=by
  simp [run,Translator.run]
lemma run_exact (d:ℝ) (f:α→β) (r:Clock) :
    p.run (t+Test.exact d f) r=(p.run t r).put (send d (f ∘ p.a)):=by
  simp [run,Translator.run,stage_add,stage_exact,Session.put]
def dial (p:Panel S K Ω α) (v:FinPlace K) (l:WLabel S) (d:ℝ) :=
  (wick (v:=v) p.h).dial l d
lemma ready (p:Panel S K Ω α) (v:FinPlace K) (l:WLabel S) (d:ℝ) :
    l.Ready v.1 (p.dial v l d) 0 (d-p.h) :=
  (l.eventually_ready _ _ _).exists.choose_spec
lemma run_probe (d:ℝ) (l:WLabel S) (f:α→Ainf v.1) (r:Clock) :
    p.run (t+Test.probe d l f) r =
      (p.run t r).ask (l.compile (f ∘ p.a) (p.dial v l d) p.h 0 (d-p.h)):=by
  simp only [run,Translator.run,stage_add,stage_probe,map_add,tape_probe,
    Tape.pull_read]
  rw [Translator.read]
  rfl
lemma sub (u) (r:Clock):(p.run t r).Sub (p.run (t+u) r):=by
  rw [run,run,stage_add,map_add,map_add]
  simp only [Session.Sub,Translator.run,map_add]
  exact ⟨⟨_,rfl⟩,_,rfl⟩
variable {p}
lemma Valid.open (g:p.Valid):∀ᶠ r in horizon,(p.run t r).Open p.h p.a:=by
  filter_upwards [g] with r u
  exact ⟨(wick p.h).valid ((u.stage t).legit _),(u.stage t).port⟩
lemma Valid.spectator (g:p.Valid) (u):Sees.Spectator (p.run t) (p.run (t+u)) :=
  (g.open (t+u)).mono fun r h=>⟨p.sub t u r,h.valid⟩
end
lemma shell_eq (p:Nat.Primes) (F:Frame S) (b:Band)
    (e:b.a*p.val=b.b) (n:ℕ) :
    WLabel.shell p F b.a b.pos n=bandLabel F b n:=by
  rcases b with ⟨a,b,h,g⟩
  have:(p.val:ℝ)*a=b:=(mul_comm _ _).trans e
  subst b
  rfl
variable [Finite Ω] [Nonempty Ω] [World.Rules S v.1]
variable {P:Setup K S} [Flow.Laws P.flow] {c:Ctx P.flow}
variable {s:c.I→ℝ} {t:Test (Hot S v) c.Ω}
variable {p:Panel S K Ω c.Ω} {w:World S v.1 c.Ω} {R:Spectrum.Arena C v.2}
lemma Prices.digit_cap (q:p.Prices R (c.Q (some v) s)) (g:p.Valid)
    (sw:Sees R (p.run t) p.h p.a w) (fw:w.Forward)
    (d:ℝ) (F:Frame S) (b:Band) (n:ℕ) (f:c.Ω→ℤ)
    (e:b.a*v.1.val=b.b) (le:p.h≤d)
    (hit:w.Hit (bandLabel F b n) 0 (d-p.h) (fun i=>(f i:Ainf v.1))) :
    Cap c (some v) s t (Test.exact d (fun i=>(f i:ZMod (v.1.val^n)))) 0:=by
  rw [← shell_eq v.1 F b e] at hit
  have digit:=World.Rules.digit fw f b.pos n F (sub_nonneg.mpr le) hit
  apply Cap.via_bits
  intro z u
  let bit:=z ∘ (fun i=>(f i:ZMod (v.1.val^n)))
  rw [← sub_le_iff_le_add']
  refine sw.bit_le (g.spectator t u) F le bit (digit bit ?_) ?_
  · intro i j h
    exact congrArg z ((ZMod.intCast_eq_intCast_iff ..).mpr (by rwa [Nat.cast_pow]))
  · refine (q (t+u+Test.exact d bit) (t+u)).congr' (Eventually.of_forall fun r => ?_)
    rw [p.run_exact (t+u) d bit r]
set_option maxHeartbeats 400000 in
lemma Prices.sound (q:p.Prices R (c.Q (some v) s)) (g:p.Valid)
    (sw:Sees R (p.run t) p.h p.a w) (fw:w.Forward)
    (carry:∀ i,((c.desk i).2.world v).Carries id w (c.sym i))
    (starts:∀ i, ∀ᶠ r in horizon,(p.base r).Holds (S.core (s i)) (c.sym i ∘ p.a)) :
    Sound c v s t p.h w:=by
  refine ⟨fw,carry, ?_, ?_, ?_, ?_⟩
  · intro d A f hf k l
    have ev:∀ᶠ r in horizon,(p.run t r).c.Holds (S.core d) (f ∘ p.a):=by
      rcases Test.mem_add.mp hf with h|h
      · exact Eventually.of_forall fun _=>stage_holds h
      · obtain ⟨i,-,e⟩:=Test.mem_sum.mp h
        cases Test.mem_exact.mp e
        exact (starts i).mono fun _ u=>u.add
    exact sw.exact (ev.mono fun _ u=>u.comp k)
  · intro d l f hf
    apply sw.to_hit
    filter_upwards [g] with r plug
    exact (wick p.h).installed R (wick_ready _ _) ((plug.stage t).legit _)
      (Lab.tape_has p.a hf)
  · intro u d l f b c m hm sl low high
    rw [← sub_le_iff_le_add']
    refine sw.scan_le (g.spectator t u) (p.ready v l d) sl hm low high ?_
    have ht:=q (t+u+Test.probe d l f) (t+u)
    simp only [p.run_probe (t+u) d l f] at ht
    exact ht
  · intro u d F b n f e le hit
    simpa only [add_zero] using q.digit_cap g sw fw d F b n f e le hit u
end Panel
namespace Reel
variable [Finite Ω] [Nonempty Ω]
variable {x:Reel C Ω α} {h:ℝ}
lemma prices [World.Rules S v.1] (R:Spectrum.Arena C v.2) (hx:x.Run)
    (a:x.Anchor h) {base:Clock → Config S K Ω}
    (g:Panel.Valid ⟨base,x.port,h⟩)
    (m:∀ᶠ r in horizon,Match (base r) ((x.shot r).cfg+send h x.port)) :
    Panel.Prices ⟨base,x.port,h⟩ R ((hotLab R).pay x):=by
  intro t u
  rw [(hotLab R).pay_eq hx a t,(hotLab R).pay_eq hx a u,sub_sub_sub_cancel_right]
  refine (((hotLab R).tendsto_mount hx.toRoll h t).sub
    ((hotLab R).tendsto_mount hx.toRoll h u)).congr' ?_
  filter_upwards [g,m,eventually_ge 0] with r plug i hr
  rw [(hotLab R).raw_eq_meter plug i (hx.valid hr) t,
    (hotLab R).raw_eq_meter plug i (hx.valid hr) u,
    sub_sub_sub_cancel_right]
  rfl
def panel (x:Reel C Ω α) (h:ℝ):Panel S K Ω α :=
  ⟨fun r=>(x.shot r).cfg+send h x.port,x.port,h⟩
lemma Pulse.panel (hx:x.Pulse) (h):(x.panel h).Valid :=
  (eventually_ge 0).mono fun _ hr=>Lab.mount_plug (hx.valid hr) _ _
lemma Pulse.panel_light (hx:x.Pulse) (h):Light (x.panel h).base :=
  hx.light.map fun z=>z.cfg+send h x.port
omit [Finite Ω] [Nonempty Ω] in
lemma panel_run_add (x:Reel C Ω α) (h) (t:Test (Hot S v) α) (r) :
    ∃ d,((x.panel h).run t r).c=(x.shot r).cfg+d :=
  ⟨_,add_assoc ..⟩
lemma Run.panel_prices [World.Rules S v.1] (R:Spectrum.Arena C v.2)
    (hx:x.Run) (a:x.Anchor h) :
    (x.panel h).Prices R ((hotLab R).pay x) :=
  prices R hx a (hx.panel _) (Eventually.of_forall fun _=>Match.refl _)
def console (x:Reel C Ω α):Panel S K Ω α :=
  ⟨fun r=>(x.shot r).cfg,x.port,0⟩
lemma Ready.console (hx:x.Ready):x.console.Valid :=
  (eventually_ge 0).mono fun _ hr=>⟨hx.valid hr,hx.ported hr⟩
lemma Ready.console_prices [World.Rules S v.1] (R:Spectrum.Arena C v.2)
    (hx:x.Ready) :
    x.console.Prices R ((hotLab R).pay x) :=
  prices R hx.run (hx.anchor le_rfl) hx.console
    ((eventually_ge 0).mono fun _ hr=>(RD.holds (hx.ported hr)).cert)
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
