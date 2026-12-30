import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P043
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P052
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P053
import Mathlib
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial Classical Jet
variable {K:Amb} {I:Type*} {k:ℕ} {p:Nat.Primes}
    {e:ℂ ≃+* Cp p} {Y:I→ℂ[X]} {x:I→Jet k ℂ}
namespace Record
lemma shift (h:Record K e Y x) (r:ℕ) :
    Record K e Y (fun i=>(Jet.trunc k (Y i))^r*x i):=by
  obtain ⟨f,hf,h⟩:=h
  refine ⟨X^r*f,mul_mem (pow_mem polys.x _) hf,fun i => ?_⟩
  simp [h]
lemma shorten [Finite I] (h:Record K e Y x) (hy:∀ i,Y i∈polys (slice K e)) :
    ∃ f∈polys (slice K e),(∀ i,x i=Jet.trunc k (f.comp (Y i))) ∧
      f.degree<(Nat.card I*k:ℕ):=by
  obtain ⟨g,hg,h⟩:=h
  let:=Fintype.ofFinite I
  let M := ∏ i,(X-C ((Y i).eval 0))^k
  have hm:M∈polys (slice K e):=prod_mem fun i _ =>
    pow_mem (sub_mem polys.x (polys.c (polys.eval (hy i) (zero_mem _)))) _
  have monic:M.Monic:=monic_prod_of_monic _ _ fun _ _=>(monic_X_sub_C _).pow _
  refine ⟨g %ₘ M,polys.mod hg hm monic,fun i => ?_, ?_⟩
  · rw [h,Jet.trunc_eq, ← sub_comp]
    rw [show g - g %ₘ M=M*(g /ₘ M) from (sub_eq_iff_eq_add'.mpr (modByMonic_add_div g M).symm)]
    obtain ⟨q,hq⟩:(X-C ((Y i).eval 0))^k ∣ M :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [mul_comp,hq,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow_of_dvd
    rw [X_dvd_iff]
    simp [coeff_zero_eq_eval_zero]
  · refine (degree_modByMonic_lt _ monic).trans_eq ?_
    rw [degree_eq_natDegree monic.ne_zero,natDegree_prod_of_monic _ _ (fun _ _=>(monic_X_sub_C _).pow _)]
    simp [Nat.card_eq_fintype_card,natDegree_pow]
lemma blocks [Finite I] (h:Record K e Y x) (hy:∀ i,Y i∈polys (slice K e))
    {n:ℕ} (hn:Nat.card I≤n) :
    ∃ c:Fin n→Fin k→K,(∀ r j,(c r j:ℂ)∈slice K e) ∧
      ∀ i (l:Fin k),cf l (x i) =
        ∑ r, ∑ j,(c r j:ℂ)*cf l (Jet.trunc k (Y i)^(j.val+r.val*k)):=by
  obtain ⟨f,hf,h,hd⟩:=h.shorten hy
  let a (i):K:=⟨f.coeff i,(polys.cf hf i).1⟩
  refine ⟨fun r j=>a (j.val+r.val*k),fun _ _=>polys.cf hf _,fun i l => ?_⟩
  have hd':f.natDegree<n*k:=by
    have:Nonempty I:=⟨i⟩
    rcases eq_or_ne f 0 with rfl|hne
    · rw [natDegree_zero]
      exact Nat.mul_pos (Nat.card_pos.trans_le hn) (Fin.pos l)
    rw [degree_eq_natDegree hne] at hd
    exact (WithBot.coe_lt_coe.mp hd).trans_le (Nat.mul_le_mul_right _ hn)
  rw [h,Jet.trunc,aeval_comp]
  rw [f.as_sum_range_C_mul_X_pow' hd', ← Fin.sum_univ_eq_sum_range, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  simp [a,Nat.mul_comm,Jet.algebraMap_eq]
end Record
lemma row_cf (x:K) (r:ℕ) (j l:Fin k) :
    (Gauge.rows x k r j l:ℂ) =
      cf l (Jet.trunc k (rowVar x)^(j.val+r*k)):=by
  rw [← map_pow,cf_trunc,rowVar,mul_pow, ← C_pow,coeff_C_mul,
    coeff_one_add_X_pow]
  simp [Gauge.rows]
lemma cf_prod (p q:Jet k ℂ) (l:Fin k) :
    cf l (p*q) = ∑ j,cf j p*toe q j l:=by
  have:NeZero k:=⟨(Fin.pos l).ne'⟩
  have h (p:Jet k ℂ) (j):toe p 0 j=cf j p:=by
    rw [toe_coeff,ite_eq_left (Fin.zero_le _),Fin.val_zero,show diff j 0=j by ext;simp]
  rw [← h,map_mul,Matrix.mul_apply]
  simp only [h]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma rowSpan [Finite I] {h:I→K} {M:I→Matrix (ι×Fin k) (ι×Fin k) K}
    {B:I→Matrix ι ι (Jet k ℂ)}
    (copy:∀ i,Copy (M i) (flat (B i)))
    (hy:∀ i,rowVar (h i)∈polys (slice K e))
    (recB:∀ x y,Record K e (fun i=>rowVar (h i)) (fun i=>B i x y))
    {n:ℕ} (hn:Nat.card I≤n) (r:ℕ) :
    ∃ D:Fin n→Matrix (ι×Fin k) (ι×Fin k) K,
      (∀ s x y,(D s x y:ℂ)∈slice K e) ∧
      ∀ i,separate (fun _=>Gauge.rows (h i) k r)*M i =
        ∑ s,D s*separate (fun _=>Gauge.rows (h i) k s.val):=by
  choose c mem eq using fun (x y:ι) (j:Fin k) =>
    ((recB x y).shift (j.val+r*k)).blocks hy hn
  refine ⟨fun s=>Matrix.of fun x y=>c x.1 y.1 x.2 s y.2,fun _ _ _=>mem .., fun i => ?_⟩
  refine Matrix.ext fun x y=>Subtype.ext ?_
  simp only [separate_mul,Matrix.sum_apply,mul_separate,Matrix.of_apply]
  simp only [IntermediateField.coe_sum,IntermediateField.coe_mul,
    copy i _ _,flat_apply,row_cf]
  simpa only [cf_prod] using eq x.1 y.1 x.2 i y.2
variable {E:Geo} {u:Param} [NumberField K] [IsGalois ℚ K] {A:Arena E u K}
    {v:FinEmb K p} {τ:Gal(K/ℚ)} {d:ℕ} [NeZero d]
lemma Fixture.ram_path (F:Fixture A d) {z:Gal(K/ℚ)→Pt}
    (need:A.Need p) (hz:∀ σ,F.Site (z σ))
    (hf:Still v τ z∨A.Follows v τ z) :
    ∃ a:Circle v τ→Option (Arc E K),
      (Still v τ z → ∀ σ,a σ=none) ∧
      (∀ σ,F.LocalPath (v.comp σ.val) (z σ.val) (a σ)) ∧
      ∀ j,Dyad j → ∀ k r,
        ∃ D:Fin (Module.finrank ℚ K+1)→LeafMat K d j k,
          (∀ s (σ:Circle v τ),LocalMat (v.comp σ.val) (D s)) ∧
          ∀ σ:Circle v τ,
            separate (fun _=>Gauge.rows (A.h σ.val) k r) *
              Ring.inverse (F.forward (z σ.val) (a σ) j k) =
              ∑ s,D s*separate (fun _=>Gauge.rows (A.h σ.val) k s.val):=by
  obtain ⟨e,he,a,hs,t⟩:=ram_track need (fun σ=>(hz σ).point) hf
  have ball (σ:Circle v τ):SameBall e (v.comp σ.val) :=
    fun x hx=>(inertia_eval σ.property x (by rw [← he];exact hx.2)).2
  have card:Nat.card (Circle v τ)≤Module.finrank ℚ K:=by
    simpa only [IsGalois.card_aut_eq_finrank] using Nat.card_le_card_of_injective
      (fun σ:Circle v τ=>σ.val) Subtype.val_injective
  refine ⟨a,hs,fun σ=>Site.localPath need (hz τ) t (ball σ) σ (hz _),
    fun j hj k r => ?_⟩
  obtain ⟨D,hm,h⟩:=rowSpan (h:=fun σ:Circle v τ=>A.h σ.val)
    (fun σ=>(hz σ.val).forward_inv (a σ) hj k)
    (node_poly A e) (Site.record_inv need (hz τ) hj t k) (Nat.le_succ_of_le card) r
  exact ⟨D,fun s σ x y=>ball σ _ (hm s x y),h⟩
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Polynomial Jet Classical
variable {B:Type*} [Field B] {k:ℕ}
def translateEnd (x:B) (k:ℕ):Module.End B (Jet k B) :=
  (Jet.trunc k).toLinearMap.comp ((taylor x).comp Jet.rem)
def translate (x:B) (k:ℕ):Matrix (Fin k) (Fin k) B :=
  scan (translateEnd x k)
lemma rem_trunc (k:ℕ) (f:B[X]):Jet.rem (Jet.trunc k f)=f %ₘ X^k:=by
  rw [show Jet.trunc k f=AdjoinRoot.mk _ f from AdjoinRoot.aeval_eq ..]
  exact AdjoinRoot.modByMonicHom_mk _ _
lemma rem_small {f:B[X]} (h:f.degree<k) :
    Jet.rem (Jet.trunc k f)=f:=by
  rwa [rem_trunc,modByMonic_eq_self_iff (monic_X_pow k),degree_X_pow]
lemma translate_ind (x:B) (i:Fin k) :
    translateEnd x k (ind^i.val)=Jet.trunc k ((X+C x)^i.val):=by
  change Jet.trunc k (taylor x (Jet.rem _))=_
  rw [← trunc_X, ← map_pow,rem_small (by simp)]
  simp
lemma translate_apply (x:B) (i j:Fin k) :
    translate x k i j=x^(j.rev.val-i.rev.val)*j.rev.val.choose i.rev.val:=by
  rw [translate,scan_apply,translate_ind,cf_trunc,coeff_X_add_C_pow]
lemma translate_inverse (x:B) (k):translate x k*translate (-x) k=1:=by
  rw [translate,translate, ← map_mul, ← map_one scan]
  ext i j
  rw [scan_apply,scan_apply,Module.End.mul_apply,Module.End.one_apply,
    translate_ind]
  congr 1
  change Jet.trunc k (taylor x (Jet.rem _))=_
  rw [rem_small]
  · simp
  · rw [degree_pow,degree_X_add_C]
    simpa using j.rev.isLt
lemma translate_unit (x:B) (k):IsUnit (translate x k) :=
  IsUnit.of_mul_eq_one _ (translate_inverse x k)
lemma toe_scan (q:Jet k B):toe q=scan ((Algebra.lmul B _) q):=Matrix.ext fun _ _=>by
  rw [toe_apply,scan_apply];rfl
lemma scan_bracket (V:Module.End B (Jet k B)) (p q:Jet k B) (i j:Fin k) :
    (scan V*toe p - toe q*scan V) i j =
      cf i.rev (V (p*ind^j.rev.val)) - cf i.rev (q*V (ind^j.rev.val)):=by
  rw [toe_scan,toe_scan,← map_mul,← map_mul,Matrix.sub_apply,scan_apply,scan_apply]
  rfl
lemma translate_error (x:B) (i j:Fin k) (f:B[X]) :
    let g:=f*X^j.rev.val
    (translate x k*toe (Jet.trunc k f) -
      toe (Jet.trunc k (taylor x f))*translate x k) i j =
        (taylor x (g %ₘ X^k - g)).coeff i.rev:=by
  dsimp only
  rw [translate,scan_bracket,translate_ind]
  change cf _ (Jet.trunc k (taylor x (Jet.rem (Jet.trunc k f*_)))) -
    cf _ (Jet.trunc k _*_)=_
  rw [← trunc_X, ← map_pow, ← map_mul,rem_trunc,cf_trunc,
    ← map_mul,cf_trunc,map_sub,coeff_sub,taylor_mul,taylor_pow,taylor_X]
variable {p:Nat.Primes} {e:ℂ ≃+* Cp p}
lemma norm_tail {f:ℂ[X]} (hf:f∈polys (ball e)) (i:Fin k) :
    (World.fin e).v ((taylor (p.val:ℂ) (f %ₘ X^k - f)).coeff i.rev) ≤
      ((p.val:ℝ)⁻¹)^i.val:=by
  let g:=f %ₘ X^k - f
  have hg:g∈polys (ball e) :=
    sub_mem (polys.mod hf (pow_mem polys.x _) (monic_X_pow _)) hf
  have hv:X^k ∣ g:=by
    unfold g
    rw [modByMonic_eq_sub_mul_div,sub_sub_cancel_left,dvd_neg]
    exact dvd_mul_right _ _
  rw [taylor_coeff,eval_eq_sum]
  have hp:(1:ℝ)≤p.val:=by exact_mod_cast p.prop.one_lt.le
  apply le_trans ((World.fin e).v_sum _ _
    (by positivity:0≤((p.val:ℝ)⁻¹)^i.val) _)
  · simp
  intro n hn
  replace hn:=Polynomial.mem_support_iff.mp hn
  rw [hasseDeriv_coeff] at hn ⊢
  have hnk:k≤n+i.rev.val:=by
    by_contra! h
    exact hn (by rw [X_pow_dvd_iff.mp hv _ h,mul_zero])
  have hc:=mul_mem (natCast_mem _ ((n+i.rev.val).choose i.rev.val))
    (polys.cf hg (n+i.rev.val))
  rw [map_mul,map_pow]
  refine le_trans (mul_le_of_le_one_left (pow_nonneg ((World.fin e).v.nonneg _) _) hc) ?_
  change ‖e (p.val:ℂ)‖ ^ n≤_
  rw [map_natCast,cp_norm_p]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp) (by simp at hnk;omega)
variable {K:Amb}
lemma pair_record {ι:Type*} [Fintype ι] [DecidableEq ι]
    {M:Bool→Matrix (ι×Fin k) (ι×Fin k) K}
    {R:Bool→Matrix ι ι (Jet k ℂ)}
    (copy:∀ b,Copy (M b) (flat (R b)))
    (recR:∀ x y,Record K e (pairNode p) (fun b=>R b x y))
    (x y:ι×Fin k) :
    let V:=separate (fun _:ι=>translate (p.val:K) k)
    (World.fin e).v ((V*M false - M true*V) x y:ℂ) ≤
      ((p.val:ℝ)⁻¹)^x.2.val:=by
  have hc (i j:Fin k):(translate (p.val:K) k i j:ℂ) =
      translate (p.val:ℂ) k i j:=by simp [translate_apply]
  obtain ⟨f,hf,h⟩:=recR x.1 y.1
  dsimp only at h ⊢
  have he:R false x.1 y.1=Jet.trunc k f:=by rw [h];simp [pairNode,pair]
  have ht:R true x.1 y.1=Jet.trunc k (taylor (p.val:ℂ) f):=h true
  have cs (a b:K):((a-b:K):ℂ)=(a:ℂ) - b:=rfl
  simp only [Matrix.sub_apply,separate_mul,mul_separate,cs,
    IntermediateField.coe_sum,IntermediateField.coe_mul,copy _ _ _,flat_apply,hc,he,ht]
  rw [← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.sub_apply,translate_error]
  exact norm_tail (mul_mem (polys.mem.mpr (fun n=>(polys.cf hf n).2)) (pow_mem polys.x _)) _
variable {E:Geo} {u:Param} [NumberField K] [IsGalois ℚ K] {A:Arena E u K}
    {d:ℕ} [NeZero d]
lemma Fixture.p_path (F:Fixture A d)
    {v:FinEmb K A.p} {e:ℂ ≃+* Cp A.p} (he:∀ x:K,e x=v x)
    {P Q} (hp:F.Site P) (hq:F.Site Q) (h:E.delta (.fin e) (P-Q)<1) :
    ∃ a b,F.LocalPath v P a∧F.LocalPath v Q b ∧
      ∀ j,Dyad j → ∀ k (x y:Leaf d j k),
        let V:=separate (fun _:Coord d j=>translate (A.p.val:K) k)
        ‖v ((V*F.forward P a j k - F.forward Q b j k*V) x y)‖ ≤
          ((A.p.val:ℝ)⁻¹)^x.2.val:=by
  obtain ⟨a,t⟩:=pair_track A hp.point hq.point h
  have hs (i):F.Site (pair P Q i):=by cases i;exact hp;exact hq
  have hv:=Site.localPath A.need hp t (sameBall_of_ext he)
  refine ⟨_,_,hv false hp,hv true hq,fun j hj k x y => ?_⟩
  dsimp only;rw [← he]
  exact pair_record (fun i=>(hs i).forward_copy (a i) hj k)
    (Site.record A.need hp hj t k) x y
lemma translate_integral {x:B} (hx:IsIntegral ℤ x) (i j:Fin k) :
    IsIntegral ℤ (translate x k i j):=by
  rw [translate_apply]
  exact (hx.pow _).mul (isIntegral_natCast _)
lemma translate_arch (v:Arch B) (p:Nat.Primes) (i j:Fin k) :
    ‖v (translate (p.val:B) k i j)‖ ≤ (p.val*2:ℝ)^k:=by
  rw [translate_apply,map_mul,map_pow,map_natCast,map_natCast,norm_mul,norm_pow,mul_pow]
  simp only [Complex.norm_natCast]
  refine mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast p.prop.one_lt.le)
    ((Nat.sub_le ..).trans j.rev.isLt.le)) ?_ (by positivity) (by positivity)
  exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) j.rev.isLt.le)
lemma translate_small (v:FinEmb B p) (i j:Fin k) :
    ‖v (translate (p.val:B) k i j)‖ ≤ ((p.val:ℝ)⁻¹)^(i.val-j.val):=by
  rw [translate_apply,map_mul,map_pow,map_natCast,map_natCast,norm_mul,norm_pow,cp_norm_p,
    show j.rev.val - i.rev.val=i.val - j.val by simp;omega]
  exact mul_le_of_le_one_right (by positivity) (show _∈cpInt p from natCast_mem ..)
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Jet Classical
variable {K:Amb} {E:Geo} {u:Param} {d j k:ℕ} {P:Pt}
namespace Packet
variable [NeZero d] {H:Packet E d j} (m:ℕ) [NeZero m]
lemma Based.test (h:H.Based K) (hp:P∈Defined E K) (x y:Leaf d j k) :
    H.test P m k x y∈K:=by
  rw [Packet.test,Matrix.smul_apply,smul_eq_mul]
  exact mul_mem (pow_mem (natCast_mem _ _) _)
    (flat_mem (h.transfer ((Chart.based_scaled m hp).jet k)) x y)
lemma test_unit (h:H.Safe P):IsUnit (H.test P m k):=by
  rw [test,Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr (pow_ne_zero j (NeZero.ne (m:ℂ)))).map _).mul
    ((H.transfer_unit h _).map _)
lemma test_one (H:Packet E d j) (P) (x y) :
    H.test P m 1 (x,0) (y,0)=(m:ℂ)^j*H.center P x y:=by
  rw [test,Matrix.smul_apply,smul_eq_mul,flat_coeff,ite_eq_left le_rfl]
  simp only [show Jet.diff (0:Fin 1) (0:Fin 1).val=0 by exact Subsingleton.elim .., transfer_zero_coeff]
end Packet
namespace Caliber
variable [NumberField K] [IsGalois ℚ K] (c:Caliber E u) (A:Arena E u K)
private def family (P:Pt) (d j k:ℕ):Matrix (Leaf d j k) (Leaf d j k) K :=
  if h:d ∣ u.D∧Dyad j then
    haveI:NeZero d:=⟨(Nat.pos_of_dvd_of_pos h.1 u.D_pos).ne'⟩
    copy K (((reference A h.1).packet h.2).test P c.m k)
  else 0
section
variable [NeZero d] (hd:d ∣ u.D) (hj:Dyad j)
private lemma copy_family (hp:P∈grid u.D) :
    Copy (c.family A P d j k) (((reference A hd).packet hj).test P c.m k):=by
  rw [family,dite_eq_left (And.intro hd hj)]
  exact copy_of_mem (((reference A hd).based hj).test c.m (A.grid_le hp))
include hd hj
private lemma rank (hp:P∈grid u.D) :
    (c.family A P d j k).rank=Fintype.card (Leaf d j k):=by
  rw [(c.copy_family A hd hj hp).rank]
  exact Matrix.rank_of_isUnit _ (Packet.test_unit c.m (((reference A hd).site_grid hp).safe hj))
private lemma integral (hp:P∈grid u.D) (x y:Leaf d j k) :
    IsIntegral ℤ (c.family A P d j k x y):=by
  apply integral_fin
  intro p e
  rw [c.copy_family A hd hj hp x y]
  exact c.fin_bound A hd hj hp e x y
private lemma tri (hp:P∈grid u.D) (x y:Leaf d j k)
    (hne:y.2<x.2):c.family A P d j k x y=0 :=
  Subtype.ext ((c.copy_family A hd hj hp x y).trans (Packet.test_tri _ _ _ _ _ hne))
private lemma bound (hp:P∈grid u.D) (x y:Leaf d j k) (v:Arch K) :
    ‖v (c.family A P d j k x y)‖ ≤
      Real.exp (((j:ℝ)+y.2.val - x.2.val)*u.L^2):=by
  rcases lt_or_ge y.2 x.2 with h|h
  · rw [c.tri A hd hj hp x y h,map_zero,norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨e,he⟩:=extendInfinite v
  rw [← he,c.copy_family A hd hj hp x y]
  exact (c.arch_bound A hd hj hp e x y).trans (Real.exp_le_exp.mpr
    (by (have a:(x.2.val:ℝ)≤y.2.val:=(by exact_mod_cast Fin.le_def.mp h);rw [mul_right_comm,pow_two,mul_assoc];have k:0≤(j:ℝ)+y.2.val-x.2.val:=(by linarith only [a,Nat.cast_nonneg (α:=ℝ) j]);linarith only [mul_le_mul_of_nonneg_right (show 1e21≤u.L by linarith only [u.ubL]) (mul_nonneg k u.L_pos.le)])))
private lemma loc (hp:P∈grid u.D) {ι:Type} [Fintype ι]
    (a:ι ≃ Leaf d j k) (ε τ R) (h:LocParams u d j k ε τ R) :
    Localizes E u (fun i=>(a i).1.1) P ε τ R
      ((c.family A P d j k).submatrix a a) :=
  Packet.localizes (((reference A hd).site_grid hp).safe hj).clear h hd hp c.m_bound
    c.slack (c.arch_coarse A hd hj hp) a _ (fun i l=>c.copy_family A hd hj hp (a i) (a l))
end
private def single:Coord d j ≃ Leaf d j 1 where
  toFun i:=(i,0)
  invFun i:=i.1
  left_inv _:=rfl
  right_inv _:=Prod.ext rfl (Subsingleton.elim ..)
def arch:ArchKit A where
  formal:=c.family A 0
  tor d j t:=(c.family A (A.iso t).val d j 1).submatrix single single
  formal_good d j _ hd hj k :=
    ⟨c.rank A hd hj (zero_mem _),c.integral A hd hj (zero_mem _),
      c.bound A hd hj (zero_mem _),c.tri A hd hj (zero_mem _),
      c.loc A hd hj (zero_mem _) (Equiv.refl _)⟩
  tor_good d j _ hd hj t:=by
    have hp:=(A.iso t).property
    refine ⟨?_,fun x y=>c.integral A hd hj hp (single x) (single y), ?_,
      c.loc A hd hj hp single⟩
    · rw [Matrix.rank_submatrix,c.rank A hd hj hp,Fintype.card_congr single]
    · intro x y v
      have:=c.bound A hd hj hp (single x) (single y) v
      rw [show (single x).2=(single y).2 from rfl,add_sub_cancel_right] at this
      exact this
variable [NeZero d] (hd:d ∣ u.D) (hj:Dyad j)
lemma formal :
    Copy ((c.arch A).formal d j k) (((reference A hd).packet hj).test 0 c.m k) :=
  c.copy_family A hd hj (zero_mem _)
lemma tor (t:u.Γ) :
    Copy ((c.arch A).tor d j t)
      ((c.m:ℂ)^j•((reference A hd).packet hj).center (A.iso t).val) :=
  fun x y=>(c.copy_family A hd hj (A.iso t).property (single x) (single y)).trans
    (Packet.test_one _ _ _ x y)
end Caliber
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Anchor.Wire
variable {W:WC wt} {R:Anchor W} [R.Law] {A B:W.Bundle}
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
variable (h:R.Wire A B f g) (X:A.obj.Cut) (Y:B.obj.Cut)
include h in
def challenge (v):Challenge (g v) where
  X:=A.red v X
  Y:=B.red v Y
  U:=A.red v (X⊓f.comap Y)
  V:=B.red v (f.map X⊔Y)
  left:=A.red_mono v inf_le_left
  right:=B.red_mono v le_sup_right
  stop:=h.carries v ((f.gc ..).mpr inf_le_right)
  pass:=h.carries v le_sup_left
  balance:=by simp only [R.rank_red];exact (f.len_grade X Y).symm
lemma defect_nonneg (v d) :
    0≤A.defect B.face f (h.sends v) X Y d :=
  let a:Challenge.Endpt (g v):=⟨_,_,h.sends v⟩
  (h.challenge X Y v).loss_nonneg a (a.down d)
private lemma combine {a b c d:WithBot ℝ} {x y u v z w:ℝ}
    (p:a+b + ↑w≤c+d)
    (q:x+y+z≤w+(u+v)) :
    (a + ↑x)+(b + ↑y) + ↑z≤(c + ↑u)+(d + ↑v):=by
  rw [add_add_add_comm a,add_add_add_comm c,add_assoc (a+b),
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add]
  refine (add_le_add (le_refl (a+b)) (WithBot.coe_le_coe.mpr q)).trans ?_
  rw [WithBot.coe_add, ← add_assoc]
  exact add_le_add p le_rfl
lemma rebate' (s:Finset V) (hA:A.changes ⊆ s) (hB:B.changes ⊆ s)
    (d:V→ℝ) :
    A.deg X+B.deg Y +
      ↑(∑ v∈s,wt v*A.defect B.face f (h.sends v) X Y (d v)) ≤
      A.deg (X⊓f.comap Y)+B.deg (f.map X⊔Y):=by
  let a (v):Challenge.Endpt (g v):=⟨_,_,h.sends v⟩
  let b (v):Challenge.Endpt (g v):=⟨_,_,h.arrow.sends v⟩
  choose e he using fun v =>
    (h.challenge X Y v).compare (a v) (b v) (W.unit v) (d v)
  rw [A.deg_on hA,A.deg_on hA,B.deg_on hB,B.deg_on hB]
  refine combine (h.arrow.rebate X Y s e) ?_
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun v _=>mul_le_mul_of_nonneg_left ?_ (W.pos v).le
  rw [← sub_le_iff_le_add,add_comm,add_sub_assoc, ← sub_sub]
  exact he v
lemma rebate (s:Finset V) (d:V→ℝ) :
    A.deg X+B.deg Y +
      ↑(∑ v∈s,wt v*A.defect B.face f (h.sends v) X Y (d v)) ≤
      A.deg (X⊓f.comap Y)+B.deg (f.map X⊔Y):=by
  classical
  let t:=(A.changes ∪ B.changes) ∪ s
  apply le_trans _ (h.rebate' X Y t
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left) d)
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun v _ _=>mul_nonneg (W.pos v).le (h.defect_nonneg ..))
end Anchor.Wire
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
namespace Chart
variable {A:K.Chart F} {B:K.Chart G}
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)} {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))}
variable {i:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.big.obj B.big.obj)} {j:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.big.loc v) (B.big.loc v))}
variable [K.Law]
namespace Square
variable (h:A.Square B f g i j)
variable (v:V) (s:(g v).Sends (F.base v) (G.base v))
lemma barPre_map (t) {U U'} (le:(F.barMap G s t).map U≤U') :
    (A.big.barMap B.big (h.arrow.sends v) t).map (A.barPre v t U)≤B.barPre v t U':=by
  refine Obj.Hom.map_le.mpr fun z hz => ?_
  obtain ⟨x,hx,k,rfl⟩:=(A.mem_barPre ..).mp hz
  obtain ⟨y,e,r⟩:=h.hot v x
  have hy:y.1∈B.big.base v:=e ▸ h.arrow.sends v hx
  erw [barMap_atBar,B.mem_barPre]
  refine ⟨y,hy,?_,atBar_congr v t e.symm⟩
  have k':=Obj.Hom.map_le.mp le k
  rwa [barMap_atBar,atBar_congr v t (hy:=(B.onto v).sends hy) r] at k'
lemma defect_le (X Y t):F.defect G f s X Y t ≤
    A.big.defect B.big i (h.arrow.sends v) (A.pre X) (B.pre Y) t:=by
  rw [Contour.defect,Contour.defect,← h.pre_pass,B.trace_pre,A.trace_pre,B.trace_pre]
  rw [← add_sub_add_right_eq_sub _ _ (len (B.barPre v t ⊥)),← B.len_barPre,← B.len_barPre]
  exact sub_le_sub_left (len_mono (sup_le (h.barPre_map v s t le_sup_left)
    (B.barPre_mono _ _ le_sup_right))) _
end Square
lemma Arrow.rebate (h:A.Arrow B f g) (X Y) (s:Finset V) (t:V→ℝ) :
    A.d X+B.d Y + ↑(∑ v∈s,wt v*F.defect G f (h.sends v) X Y (t v)) ≤
    A.d (X⊓f.comap Y)+B.d (f.map X⊔Y):=by
  obtain ⟨i,j,r⟩:=h
  have pair (X Y):A.d X+B.d Y =
      K.d A.label (A.pre X)+K.d B.label (B.pre Y)+(↑(-A.offset) + ↑(-B.offset)):=add_add_add_comm ..
  rw [pair,pair,add_right_comm,r.pre_stop,r.pre_pass]
  refine add_le_add (le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
    (r.arrow.rebate _ _ s t)) le_rfl
  exact Finset.sum_le_sum fun v _=>mul_le_mul_of_nonneg_left
    (r.defect_le v _ _ _ _) (K.pos v).le
end Chart
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.Grid
variable [D.Strict] {X:TowerFam M} {x:Tower N} {R:X.Lats} {R':x.Lat}
variable (G:S.Grid R R')
variable {a b c d:ℝ} {L K A B:X.Lats} {L' K' A' B':x.Lat}
lemma extend :
    ∃ (l:S.TLink X x) (h:l.Join R R'),l.root=R ∧
      ∀ a b,l.window (h.down a) (h.down b)=G.cell a b:=by
  have root:G.Join R R':=by
    have e:R.down 0=R:=funext fun _=>Lat.down_zero _
    simpa only [e,Lat.down_zero] using G.mark 0
  exact ⟨G.link,root,rfl,fun a b=>(G.full_half a (G.mark b)).trans (G.half_cell a b)⟩
end StagePortal.Swing.Grid
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Anchor
variable {W:WC wt} (R:Anchor W) [R.Law] (A B:W.Bundle)
abbrev expanded:Kit wt where
  pos:=W.pos
  C:=W.C
  H:=W.H
  motion:=W.motion
  unit:=W.unit
  cFull:=W.cFull
  cBounded:=W.cBounded
  hFull:=W.hFull
  hBounded:=W.hBounded
  Label:=W.Coat
  d c:=c.bundle.deg
  prod c d:=⟨_,_,(c.bundle.prod d.bundle).coat⟩
  Arrow c d:=R.Wire c.bundle d.bundle
instance:R.expanded.Law where
  has:=by
    obtain ⟨F,⟨a⟩⟩:=Kit.Law.has (K:=R.kit)
    exact ⟨F,⟨⟨F.base,Eventually.of_forall fun _=>rfl,a⟩⟩⟩
  rank_red c:=R.rank_red (Coat.bundle c)
  red_top c:=R.red_top (Coat.bundle c)
  red_bot c:=R.red_bot (Coat.bundle c)
  d_bot c:=R.deg_bot (Coat.bundle c)
  good_top c:=R.good_top (Coat.bundle c)
  bdd c:=R.deg_bdd (Coat.bundle c)
  usc c:=R.usc (Coat.bundle c)
  id c:=R.id (Coat.bundle c)
  zero _ _:=R.zero _ _
  comp h k:=Wire.comp h k
  add:=Wire.add
  neg:=Wire.neg
  fst c d:=R.fst (Coat.bundle c) (Coat.bundle d)
  snd c d:=R.snd (Coat.bundle c) (Coat.bundle d)
  inl c d:=R.inl (Coat.bundle c) (Coat.bundle d)
  inr c d:=R.inr (Coat.bundle c) (Coat.bundle d)
  sends:=Wire.sends
  carries:=Wire.carries
  rebate:=Wire.rebate
include R
lemma deg_prod (X Y) :
    (A.prod B).deg (X.prod Y)=A.deg X+B.deg Y :=
  Kit.d_prod (K:=R.expanded) A.coat B.coat X Y
lemma red_prod (v X Y) :
    (A.prod B).red v (X.prod Y)=(A.red v X).prod (B.red v Y) :=
  Kit.red_prod (K:=R.expanded) A.coat B.coat v X Y
namespace Wire
variable {R A B} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
lemma grade (h:R.Wire A B f g) (X Y) :
    A.deg X+B.deg Y≤A.deg (X⊓f.comap Y)+B.deg (f.map X⊔Y) :=
  Kit.Arrow.grade (K:=R.expanded) (a:=A.coat) (b:=B.coat) h X Y
lemma map (h:R.Wire A B f g) (X) :
    A.deg X≤A.deg (X⊓f.ker)+B.deg (f.map X) :=
  Kit.Arrow.map (K:=R.expanded) (a:=A.coat) (b:=B.coat) h X
lemma inject (h:R.Wire A B f g) (X) (hi:X⊓f.ker = ⊥) :
    A.deg X≤B.deg (f.map X):=by
  simpa only [hi,R.deg_bot,zero_add] using h.map X
end Wire
end Anchor
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing
variable [D.Strict] {X:TowerFam M} (R:X.Lats)
omit [D.Strict] in
private lemma fits (h:ScoreScale.FitsTower s X) (a b:ℝ) :
    s.Fits ((R.down a).window (R.down b)):=by
  rcases le_total a b with hab|hab
  · refine (h.mul_const (b-a)).congr fun i => ?_
    have e:=((R i).down a).vol_down (sub_nonneg.mpr hab)
    rw [Lat.down_down,add_sub_cancel, ← mul_assoc] at e
    exact e.symm
  · exact s.bound_zero.congr fun i=>(Lat.vol_zero ((R i).down_anti hab)).symm
variable {R} (S) {A:ℝ→ℝ→D.Obj}
variable (l:∀ a b,P.Link ((R.down a).window (R.down b)) (A a b))
private def bars:Tower.Bars N where
  bar:=A
  trim ha hb:=(l _ _).map (l _ _) (fun i=>(R i).bars.trim ha hb)
  shift t _ _ _ _ ha hb:=S.mapSemi (l _ _) (l _ _) t
    (fun i=>(R i).bars.shift t ha hb) (fun i=>(R i).bars.semi_shift t ha hb)
  semi_shift _ _ _ _ _ _ _:=S.semi ..
  trim_self {a b} z:=by
    have e:(fun i=>(R i).bars.trim (le_refl a) (le_refl b))=fun i=>Obj.id _ :=
      funext fun i=>Obj.Hom.ext fun x=>(R i).bars.trim_self x
    erw [e,(l a b).map_id]
    rfl
  inj h:=Link.injective _ _ fun i=>(R i).bars.inj h
  surj h:=Link.surjective _ _ fun i=>(R i).bars.surj h
  exact h k:=by
    erw [← Link.cut_range, ← Link.cut_ker]
    exact congrArg _ (funext fun i=>(R i).bars.exact h k)
  shift_zero ha hb z:=by
    erw [← Obj.Hom.toAdd_apply, ← S.mapSemi_zero]
    congr 1
    exact S.mapSemi_congr _ _ rfl (fun i=>funext fun _=>(R i).bars.shift_zero _ _ _)
  shift_shift s t _ _ _ _ _ _ ha hb hc hd z:=by
    erw [← AddMonoidHom.comp_apply, ← S.mapSemi_comp]
    congr 1
    exact S.mapSemi_congr _ _ rfl (fun i=>funext fun _=>(R i).bars.shift_shift s t _ _ _ _ _)
omit [D.Strict] in
private lemma bar_iso (T:Tower N) (a b:ℝ) {L K:T.Lat}
    (ha:T.tail a=L) (hb:T.tail b=K) :
    ∃ e:(OAI.NumberTheory.RFS.Stage.Obj.Iso (T.bar a b) (L.window K)), ∀ x,
      e (T.see a b x)=L.cls K ⟨_,ha.le x.property⟩:=by
  subst L;subst K
  use (T.tailIso a b).symm
  intro x
  apply (T.tailIso a b).injective
  simp;rfl
omit [D.Strict] in
private lemma bar_isos (T:Tower N) :
    ∃ e:∀ a b,(OAI.NumberTheory.RFS.Stage.Obj.Iso (T.bar a b) (((T.tail 0).down a).window ((T.tail 0).down b))),
      ∀ t {a b c d} (ha:c≤a+t) (hb:d≤b+t) z,
        Lat.peekShift t _ _ _ _ (e a b z)=e c d (T.bars.shift t ha hb z):=by
  have h (a):T.tail a=(T.tail 0).down a:=by simp [Lat.tail_down]
  choose e he using fun a b=>bar_iso T a b (h a) (h b)
  use e
  intro t a b c d ha hb z
  obtain ⟨x,rfl⟩:=T.surj a b z
  rw [Lat.peekShift_eq t ((T.tail 0).down_down_le ha) ((T.tail 0).down_down_le hb),
      he,T.bars_shift_see]
  erw [he,Lat.shiftWin_cls]
private lemma grid_exists :
    Nonempty (S.Grid R ((bars S l).tower.tail 0)):=by
  obtain ⟨e,he⟩:=bar_isos (bars S l).tower
  refine ⟨(fun a b=>(l a b).relink (e a b)), ?_⟩
  intro t a b c d ha hb z
  obtain ⟨w,rfl⟩:=(e a b).surjective z
  erw [he t ha hb,Tower.Bars.tower_shift,S.post_relink]
  congr 1
  unfold bars
  dsimp only
  congr 1
  exact S.mapSemi_congr _ _ rfl (fun i=>Lat.peekShift_eq t
    ((R i).down_down_le ha) ((R i).down_down_le hb))
lemma hasTowerRoot (h:ScoreScale.FitsTower s X) (L:X.Lats) :
    ∃ x, ∃ l:S.TLink X x,l.root=L:=by
  obtain ⟨G⟩:=grid_exists S (fun a b=>P.root (fits L h a b))
  obtain ⟨l,_,e,_⟩:=G.extend
  exact ⟨_,l,e⟩
lemma hasTower (h:ScoreScale.FitsTower s X) (L:X.Lats) :
    ∃ x, ∃ l:S.TLink X x,l.Bound L :=
  let ⟨x,l,e⟩:=S.hasTowerRoot h L
  ⟨x,l,e ▸ l.bound_root⟩
end StagePortal.Swing
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.TLink
variable {X Y Z:TowerFam M} {x y z:Tower N}
variable {l:S.TLink X x} {m:S.TLink Y y} {n:S.TLink Z z}
variable {L K:X.Lats} {L' K':x.Lat} {A B:Y.Lats} {A' B':y.Lat}
variable {f g:X.Arrow Y} {f' g':(OAI.NumberTheory.RFS.Tower.Hom x y)}
variable [D.Strict]
lemma maps_of_down_peek (h:l.Join L L') (k:m.Join A A')
    (p:∀ᶠ i in s.filter,(f i).Sends (L i) (A i))
    (p':f'.Sends L' A')
    (e:∀ t,(l.window (h.down 0) (h.down t)).map (m.window (k.down 0) (k.down t))
      (f.peek _ _ _ _)=f'.peek _ _ _ _) :
    l.Maps m f f':=by
  apply maps_of_peek h k p p'
  intro t
  suffices ∀ S0 S1 D0 D1 (i:l.Join S0 S1) (j:m.Join D0 D1),
      S0=L→S1=L'→D0=A→D1=A' →
      (l.window i (h.down t)).map (m.window j (k.down t)) (f.peek _ _ _ _)=f'.peek _ _ _ _ →
      (l.window h (h.down t)).map (m.window k (k.down t)) (f.peek _ _ _ _)=f'.peek _ _ _ _ from
    this _ _ _ _ (h.down 0) (k.down 0) (by simp) (by simp) (by simp) (by simp) (e t)
  rintro _ _ _ _ _ _ rfl rfl rfl rfl v;exact v
omit [D.Strict] in
private lemma win_iso (e:(OAI.NumberTheory.RFS.Tower.Iso x y)) (L K:x.Lat) (A B:y.Lat)
    (h:e.lat L=A) (k:e.lat K=B) :
    ∃ d:(OAI.NumberTheory.RFS.Stage.Obj.Iso (L.window K) (A.window B)),d.hom=e.hom.peek L K A B:=by
  subst A;subst B
  rw [Tower.Hom.peek_eq (e.sends _) (e.sends _)]
  refine ⟨⟨_,e.win_injective L K, ?_⟩,rfl⟩
  intro z
  obtain ⟨⟨v,hv⟩,rfl⟩:=(e.lat L).cls_surj _ z
  obtain ⟨u,rfl⟩:=e.bijective.2 v
  exact ⟨_,Tower.Hom.win_cls _ _ _ ⟨u,(e.apply_mem_lat ..).mp hv⟩⟩
lemma exists_relink (l:S.TLink X x) (e:(OAI.NumberTheory.RFS.Tower.Iso x y)) :
    ∃ k:S.TLink X y,k.root=l.root ∧
      l.Maps k (fun i=>(X i).id) e.hom∧k.Maps l (fun i=>(X i).id) e.inv:=by
  let R:=l.lat l.root
  have h:=l.join_root
  choose d hd using fun a b=>win_iso e _ _ _ _ (e.lat_down R a) (e.lat_down R b)
  let G:S.Grid l.root (e.lat R):={
    cell:=fun a b=>(l.window (h.down a) (h.down b)).relink (d a b)
    resonant:=by
      intro t a b c v ha hb z
      obtain ⟨w,rfl⟩:=(d a b).surjective z
      erw [S.post_relink]
      erw [l.resonant _ _ _ _ t (.of_forall fun i=>(l.root i).down_down_le ha)
                             (.of_forall fun i=>(l.root i).down_down_le hb)]
      erw [← Obj.Iso.hom_apply,hd, ← Obj.Iso.hom_apply,hd]
      have hs:=(e.sends R).down
      exact (Tower.Hom.peek_square (hs _) (hs _) (hs _) (hs _) t
        (R.down_down_le ha) (R.down_down_le hb)
        ((e.lat R).down_down_le ha) ((e.lat R).down_down_le hb) w).symm
  }
  obtain ⟨k,q,r,w⟩:=G.extend
  have fwd:l.Maps k (fun i=>(X i).id) e.hom:=by
    apply maps_of_down_peek h q (.of_forall fun _ => .id) (e.sends R)
    intro t
    rw [w]
    erw [← hd]
    exact (congrArg _ (funext fun i=>Lat.peek_id _ _)).trans
      ((l.window (h.down 0) (h.down t)).map_relink (d 0 t))
  refine ⟨k,r,fwd, ?_⟩
  have b:k.Bounded l (fun i=>(X i).id) :=
    bounded_of_sends q.bound h.bound (.of_forall fun _ => .id)
  have eq:=(fwd.comp b.maps).eq k.maps_id (.of_forall fun _=>rfl)
  have eq':k.map l (fun i=>(X i).id)=e.inv:=Tower.Hom.ext fun z =>
    e.bijective.1 ((DFunLike.congr_fun eq z).trans (e.right z).symm)
  exact maps_iff.mpr ⟨b,eq'⟩
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Anchor
variable {W:WC wt} (R:Anchor W) [R.Law] {A B C D E:W.Bundle}
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {g:∀ v,(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
include R
variable {k l:ℝ}
lemma graphOn_le (X:A.obj.Cut) :
    (A.prod B).deg (f.graphOn X)≤A.deg X:=by
  have hi:(f.graphOn X)⊓(A.obj.fst B.obj).ker = ⊥ := by
    apply le_bot_iff.mp
    intro p hp
    have he:p.1=0:=hp.2
    exact Prod.ext he (by rw [← (Obj.Hom.mem_graphOn.mp hp.1).2,he,map_zero];rfl)
  simpa only [Obj.Hom.fst_map_graphOn] using! (R.fst A B).inject _ hi
variable {R}
lemma Wire.integral (h:R.Wire A B f g):A.Integral B f:=by
  rw [Bundle.Integral,Bundle.Fee,WithBot.coe_zero,add_zero]
  have e:(A.obj.id.prod f).map ⊤ = f.graph:=by
    apply le_antisymm
    · exact Obj.Hom.map_le.mpr fun _ _=>rfl
    · intro p hp
      exact Obj.Hom.mem_map.mpr ⟨p.1,trivial,Prod.ext rfl hp⟩
  rw [← e]
  apply ((R.id A).prod h).inject
  exact le_bot_iff.mp fun x hx=>congrArg Prod.fst (Obj.Hom.mem_ker.mp hx.2)
lemma attach (h:A.Fee B f k) {w w'} (hw:R.Wire C A w w') (X) :
    C.deg X≤(C.prod B).deg ((f.comp w).graphOn X) + ↑k:=by
  let p:=(w.comp (C.obj.fst B.obj)).prod (C.obj.snd B.obj)
  have he:X.prod ⊤ ⊓ p.comap f.graph=(f.comp w).graphOn X:=by
    apply OAI.NumberTheory.RFS.Stage.Obj.Cut.ext;intro elem
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,trivial⟩,h.2⟩⟩
  have hj:p.map (X.prod ⊤)⊔f.graph =
      (⊤ : A.obj.Cut).prod ⊤ := by
    apply le_antisymm (fun _ _=>⟨trivial,trivial⟩)
    rintro ⟨x,y⟩ -
    exact Cut.mem_sup.mpr ⟨_,p.map_mem (x:=(0,y-f x)) ⟨X.zero_mem,trivial⟩,
      (x,f x),rfl,Prod.ext (show w 0+x=x by simp) (sub_add_cancel ..)⟩
  have t:=((hw.comp (R.fst C B)).prod (R.snd C B)).grade (X.prod ⊤) f.graph
  rw [he,hj,R.deg_prod,R.deg_prod] at t
  apply (WithBot.add_le_add_iff_right
    (WithBot.add_ne_bot.mpr ⟨R.good_top A,R.good_top B⟩)).mp
  calc
    C.deg X+(A.deg ⊤ + B.deg ⊤)=C.deg X+B.deg ⊤ + A.deg ⊤ := by ac_rfl
    _≤C.deg X+B.deg ⊤ + ((A.prod B).deg f.graph + ↑k):=add_le_add le_rfl h
    _=C.deg X+B.deg ⊤ + (A.prod B).deg f.graph + ↑k:=(add_assoc ..).symm
    _≤_:=(add_le_add t (le_refl (↑k:WithBot ℝ))).trans_eq (add_right_comm ..)
private lemma combineFee {u w w' z z'} {r:(OAI.NumberTheory.RFS.Stage.Obj.Hom C.obj E.obj)}
    (h:A.Fee B f k) (hu:C.Fee D u l)
    (hw:R.Wire (C.prod D) A w w')
    (hz:R.Wire ((C.prod D).prod B) E z z')
    (hr:∀ x,z ((x,u x),f (w (x,u x)))=r x) :
    C.Fee E r (k+l):=by
  let X:=(f.comp w).graphOn u.graph
  have hp:=((R.fst C D).comp (R.fst (C.prod D) B)).prod hz
  let p:=((C.obj.fst D.obj).comp (((OAI.NumberTheory.RFS.Stage.Obj.prod C.obj D.obj)).fst B.obj)).prod z
  have hi:X⊓p.ker = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨⟨x,y⟩,b⟩ hx
    have e:x=0:=congrArg Prod.fst (Obj.Hom.mem_ker.mp hx.2)
    obtain ⟨rfl,rfl⟩:u x=y∧(f.comp w) (x,y)=b:=Obj.Hom.mem_graphOn.mp hx.1
    rw [e,map_zero,show ((0,0):(C.prod D).obj)=0 from rfl,map_zero]
    exact Cut.zero_mem _
  have hm:p.map X=r.graph:=by
    apply le_antisymm
    · apply Obj.Hom.map_le.mpr
      rintro ⟨⟨x,y⟩,b⟩ hx
      obtain ⟨rfl,rfl⟩:u x=y∧(f.comp w) (x,y)=b:=Obj.Hom.mem_graphOn.mp hx
      exact (hr x).symm
    · intro t ht
      exact Obj.Hom.mem_map.mpr ⟨((t.1,u t.1),f (w (t.1,u t.1))),⟨rfl,rfl⟩,
        Prod.ext rfl ((hr t.1).trans ht)⟩
  rw [Bundle.Fee,WithBot.coe_add, ← add_assoc, ← hm]
  exact le_trans hu (add_le_add
    ((attach h hw _).trans (add_le_add (hp.inject X hi) le_rfl)) le_rfl)
variable (R)
lemma compFee (h:A.Fee B f k) {u} (hu:C.Fee A u l) :
    C.Fee B (f.comp u) (k+l) :=
  combineFee h hu (R.snd C A) (R.snd (C.prod A) B) (fun _=>rfl)
lemma addFee (h:A.Fee B f k) {u} (hu:A.Fee B u l) :
    A.Fee B (f+u) (k+l) :=
  combineFee h hu (R.fst A B)
    ((R.snd (A.prod B) B).add ((R.snd A B).comp (R.fst (A.prod B) B))) (fun _=>rfl)
lemma negFee (h:A.Fee B f k):A.Fee B (-f) k:=by
  simpa only [zero_add] using! R.compFee (R.id B).neg.integral h
end Anchor
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
variable {I:Type} {s:ScoreScale I} {C:I→Stage} {D:Stage}
variable {P:StagePortal s C D} {M:∀ i,(C i).Motion} {N:D.Motion}
variable {S:P.Swing M N}
namespace StagePortal.Swing.TLink
variable {X Y Z:TowerFam M} {x y z:Tower N}
variable {l:S.TLink X x} {m:S.TLink Y y} {n:S.TLink Z z}
variable {L K:X.Lats} {L' K':x.Lat} {A B:Y.Lats} {A' B':y.Lat}
variable {f g:X.Arrow Y} {f' g':(OAI.NumberTheory.RFS.Tower.Hom x y)}
variable [D.Strict]
lemma exists_prod (l:S.TLink X x) (m:S.TLink Y y) :
    ∃ k:S.TLink (fun i=>(OAI.NumberTheory.RFS.Tower.prod (X i) (Y i))) ((OAI.NumberTheory.RFS.Tower.prod x y)),
      k.root=(fun i=>(l.root i).prod (m.root i)) ∧
      k.Maps l (fun i=>(X i).fst (Y i)) (x.fst y) ∧
      k.Maps m (fun i=>(X i).snd (Y i)) (x.snd y) ∧
      l.Maps k (fun i=>(X i).inl (Y i)) (x.inl y) ∧
      m.Maps k (fun i=>(X i).inr (Y i)) (x.inr y):=by
  have fit:ScoreScale.FitsTower s (fun i=>(OAI.NumberTheory.RFS.Tower.prod (X i) (Y i))):=by
    refine (l.fits.add m.fits).congr fun i => ?_
    rw [← mul_add]
    congr 1
    unfold Tower.rank
    rw [← add_div, ← vol_prod]
  obtain ⟨z,n,r⟩:=S.hasTowerRoot fit (fun i=>(l.root i).prod (m.root i))
  have b:n.Bound (fun i=>(l.root i).prod (m.root i)):=r ▸ n.bound_root
  let f:=n.map l (fun i=>(X i).fst (Y i))
  let g:=n.map m (fun i=>(X i).snd (Y i))
  let p:=l.map n (fun i=>(X i).inl (Y i))
  let q:=m.map n (fun i=>(X i).inr (Y i))
  have F:n.Maps l (fun i=>(X i).fst (Y i)) f :=
    (bounded_of_sends b l.bound_root (.of_forall fun _ _ h=>h.1)).maps
  have G:n.Maps m (fun i=>(X i).snd (Y i)) g :=
    (bounded_of_sends b m.bound_root (.of_forall fun _ _ h=>h.2)).maps
  have P:l.Maps n (fun i=>(X i).inl (Y i)) p :=
    (bounded_of_sends l.bound_root b (.of_forall fun _ _ h=>⟨h,Lat.zero_mem _⟩)).maps
  have Q:m.Maps n (fun i=>(X i).inr (Y i)) q :=
    (bounded_of_sends m.bound_root b (.of_forall fun _ _ h=>⟨Lat.zero_mem _,h⟩)).maps
  have iden:=((P.comp F).add (Q.comp G)).eq n.maps_id (.of_forall fun i =>
    Tower.Hom.ext fun _=>Prod.ext (add_zero _) (zero_add _))
  have fp (a):f (p a)=a :=
    DFunLike.congr_fun ((F.comp P).eq l.maps_id (.of_forall fun _=>rfl)) a
  have gq (a):g (q a)=a :=
    DFunLike.congr_fun ((G.comp Q).eq m.maps_id (.of_forall fun _=>rfl)) a
  have fq (a):f (q a)=0 :=
    DFunLike.congr_fun ((F.comp Q).eq (m.maps_zero l) (.of_forall fun _=>rfl)) a
  have gp (a):g (p a)=0 :=
    DFunLike.congr_fun ((G.comp P).eq (l.maps_zero m) (.of_forall fun _=>rfl)) a
  let e:(OAI.NumberTheory.RFS.Tower.Iso z ((OAI.NumberTheory.RFS.Tower.prod x y))):={
    hom:=f.prod g
    inv:=p.comp (x.fst y)+q.comp (x.snd y)
    left a:=DFunLike.congr_fun iden a
    right a:=by
      change (f (p a.1+q a.2),g (p a.1+q a.2))=a
      rw [map_add,map_add,fp,fq,gp,gq,add_zero,zero_add]
  }
  obtain ⟨k,w,j,j'⟩:=n.exists_relink e
  have ep:e.hom.comp p=x.inl y:=Tower.Hom.ext fun _=>Prod.ext (fp _) (gp _)
  have eq:e.hom.comp q=x.inr y:=Tower.Hom.ext fun _=>Prod.ext (fq _) (gq _)
  have fe:f.comp e.inv=x.fst y:=Tower.Hom.ext fun a=>congrArg Prod.fst (e.right a)
  have ge:g.comp e.inv=x.snd y:=Tower.Hom.ext fun a=>congrArg Prod.snd (e.right a)
  refine ⟨k,w.trans r, ?_⟩
  rw [← fe, ← ge, ← ep, ← eq]
  exact ⟨F.comp j',G.comp j',j.comp P,j.comp Q⟩
variable (l m)
def prod:S.TLink (fun i=>(OAI.NumberTheory.RFS.Tower.prod (X i) (Y i))) ((OAI.NumberTheory.RFS.Tower.prod x y)):=(l.exists_prod m).choose
@[simp] theorem prod_root:(l.prod m).root=(fun i=>(l.root i).prod (m.root i)) :=
  (l.exists_prod m).choose_spec.1
lemma maps_fst:(l.prod m).Maps l (fun i=>(X i).fst (Y i)) (x.fst y) :=
  (l.exists_prod m).choose_spec.2.1
lemma maps_snd:(l.prod m).Maps m (fun i=>(X i).snd (Y i)) (x.snd y) :=
  (l.exists_prod m).choose_spec.2.2.1
lemma maps_inl:l.Maps (l.prod m) (fun i=>(X i).inl (Y i)) (x.inl y) :=
  (l.exists_prod m).choose_spec.2.2.2.1
lemma maps_inr:m.Maps (l.prod m) (fun i=>(X i).inr (Y i)) (x.inr y) :=
  (l.exists_prod m).choose_spec.2.2.2.2
variable {l m}
private lemma down_prod {H:Stage} {N:H.Motion} {x y:Tower N} (L:x.Lat) (K:y.Lat) (t:ℝ) :
    (L.prod K).down t=(L.down t).prod (K.down t):=by
  apply OAI.NumberTheory.RFS.Tower.Lat.ext;intro z
  obtain ⟨u,rfl⟩:=(((OAI.NumberTheory.RFS.Tower.prod x y)).roll t).surjective z
  rw [Lat.roll_mem_down,Lat.mem_prod,Lat.mem_prod]
  exact (and_congr Lat.roll_mem_down Lat.roll_mem_down).symm
lemma Bound.prod (h:l.Bound L) (k:m.Bound A) :
    (l.prod m).Bound (fun i=>(L i).prod (A i)):=by
  rw [Bound,prod_root]
  constructor
  · obtain ⟨t,a,b⟩:=(h.root_near.upper.and k.root_near.upper).exists
    use t
    filter_upwards [a,b] with i u v
    rw [down_prod]
    exact fun _ h=>⟨u h.1,v h.2⟩
  · obtain ⟨t,a,b⟩:=(h.root_near.lower.and k.root_near.lower).exists
    use t
    filter_upwards [a,b] with i u v
    rw [down_prod]
    exact fun _ h=>⟨u h.1,v h.2⟩
lemma Join.prod (h:l.Join L L') (k:m.Join A A') :
    (l.prod m).Join (fun i=>(L i).prod (A i)) (L'.prod A'):=by
  let R:=(l.prod m).lat (fun i=>(L i).prod (A i))
  have j:=(h.bound.prod k.bound).join
  suffices R=L'.prod A' from this ▸ j
  have f:=(l.maps_fst m).sends j h (.of_forall fun _ _ z=>z.1)
  have g:=(l.maps_snd m).sends j k (.of_forall fun _ _ z=>z.2)
  have p:=(l.maps_inl m).sends h j (.of_forall fun _ _ z=>⟨z,Lat.zero_mem _⟩)
  have q:=(l.maps_inr m).sends k j (.of_forall fun _ _ z=>⟨Lat.zero_mem _,z⟩)
  refine le_antisymm (fun _ hz=>⟨f hz,g hz⟩) ?_
  intro z hz
  have ez:z=x.inl y z.1+x.inr y z.2:=(Prod.ext (add_zero _) (zero_add _)).symm
  rw [ez]
  exact R.add_mem (p hz.1) (q hz.2)
lemma Maps.prod {g:X.Arrow Z} {g':(OAI.NumberTheory.RFS.Tower.Hom x z)}
    (p:l.Maps m f f') (q:l.Maps n g g') :
    l.Maps (m.prod n) (fun i=>(f i).prod (g i)) (f'.prod g'):=by
  have e:f'.prod g'=(y.inl z).comp f'+(y.inr z).comp g' :=
    Tower.Hom.ext fun _=>(Prod.ext (add_zero _) (zero_add _)).symm
  rw [e]
  exact (((m.maps_inl n).comp p).add ((m.maps_inr n).comp q)).congr
    (.of_forall fun _=>Tower.Hom.ext fun _=>Prod.ext (add_zero _) (zero_add _))
lemma Maps.prodMap {U:TowerFam M} {u:Tower N} {k:S.TLink U u}
    {g:Z.Arrow U} {g':(OAI.NumberTheory.RFS.Tower.Hom z u)}
    (p:l.Maps m f f') (q:n.Maps k g g') :
    (l.prod n).Maps (m.prod k) (fun i=>(f i).prodMap (g i)) (f'.prodMap g') :=
  (p.comp (l.maps_fst n)).prod (q.comp (l.maps_snd n))
end StagePortal.Swing.TLink
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
variable {V I:Type} {wt:V→ℝ} {s:ScoreScale I} {W:I→WC wt}
structure PortalFrame.Pass {R:WC wt} (P:PortalFrame s W R.C R.motion)
    (A:BundleFam W) (a:R.Bundle)
    (c:P.cold.Link A.obj a.obj)
    (h:∀ v,(P.swing v).TLink (A.loc v) (a.loc v))
    extends P.Ready A a.face c h where
  bias:ℝ
  relax:Relax (A.Cap c) a.deg bias
namespace PortalFrame.Pass
variable {R:WC wt} {P:PortalFrame s W R.C R.motion}
variable {A B:BundleFam W} {a b:R.Bundle}
variable {c:P.cold.Link A.obj a.obj} {h:∀ v,(P.swing v).TLink (A.loc v) (a.loc v)}
variable {d:P.cold.Link B.obj b.obj} {k:∀ v,(P.swing v).TLink (B.loc v) (b.loc v)}
abbrev Pair (_:P.Pass A a c h) (_:P.Pass B b d k) :=
  P.Pass (A.prod B) (a.prod b) (c.prod d) (fun v=>(h v).prod (k v))
end PortalFrame.Pass
structure WCPortal (s:ScoreScale I) (W:I→WC wt) (R:WC wt)
    extends frame:PortalFrame s W R.C R.motion where
  coat {A F c h} (e:frame.Ready A F c h):R.Coat F
  pass {A F c h} (e:frame.Ready A F c h) :
    frame.Pass A (coat e).bundle c h
  pair {A B F G c h d k} (e:frame.Ready A F c h) (f:frame.Ready B G d k) :
    (pass e).Pair (pass f)
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj
variable {G:Scale} {κ:HX.Sig G}
def here:Obs G:=⟨⊥,bot_le,1,one_pos⟩
namespace Cold
structure Base (C:HX G κ) (D:Stage) where
  mark (X:C.Obj):(Grow 2 X.dim 1)→D.Mark (X.El here)
abbrev Base.obj {C:HX G κ} {D:Stage} (P:Base C D) (X:C.Obj) (h:(Grow 2 X.dim 1)):D.Obj :=
  ⟨_,P.mark X h⟩
end Cold
structure Cold (C:HX G κ) (D:Stage) extends Cold.Base C D where
  hom {X Y} (h k) (f:(HX.Hom X Y)):IsHom (toBase.obj X h) (toBase.obj Y k) (fun u=>f u)
  lifts {X} (h) (w:(toBase.obj X h).Cut) :
    ∃ U:X.Sub, ∀ z:X.El here,z∈w↔((U).contains z)
  cuts {X} (h) (U:X.Sub) :
    ∃ w:(toBase.obj X h).Cut,HasSt U.dim (len w) ∧ ∀ z:X.El here,z∈w↔((U).contains z)
namespace Cold
variable {C:HX G κ} {D:Stage} (P:Cold C D)
    {X Y Z:C.Obj} {x y z:D.Obj}
structure Link (X:C.Obj) (x:D.Obj) where
  finite:(Grow 2 X.dim 1)
  iso:(OAI.NumberTheory.RFS.Stage.Obj.Iso (P.obj X finite) x)
def root (X) (h):P.Link X (P.obj X h):=⟨h, .refl _⟩
namespace Link
variable {P} (l:P.Link X x) (m:P.Link Y y) (n:P.Link Z z)
def pin:X.El here ≃+ x:=l.iso.toEquiv
def cut (U:X.Sub):x.Cut :=
  l.iso.hom.map (P.cuts l.finite U).choose
lemma st_len (U:X.Sub):HasSt U.dim (len (l.cut U)):=by
  rw [cut,Stage.Obj.Hom.len_map_of_injective l.iso.injective]
  exact (P.cuts l.finite U).choose_spec.1
@[simp] theorem mem_cut (u) (U) :
    l.pin u∈l.cut U↔((U).contains u):=by
  rw [cut,Stage.Obj.Hom.mem_map,← (P.cuts l.finite U).choose_spec.2]
  exact ⟨by
    rintro ⟨v,hv,e⟩
    obtain rfl:=l.pin.injective e
    exact hv,fun h=>⟨u,h,rfl⟩⟩
lemma cut_surj:Function.Surjective l.cut:=by
  intro w
  obtain ⟨U,h⟩:=P.lifts l.finite (l.iso.hom.comap w)
  refine ⟨U,Cut.ext <| l.pin.surjective.forall.mpr fun u => ?_⟩
  rw [mem_cut,← h]
  rfl
lemma cut_le {U V}:l.cut U≤l.cut V ↔ ∀ u:X.El here,U.contains u→V.contains u:=by
  rw [Cut.le_def,l.pin.surjective.forall]
  simp only [mem_cut]
lemma cut_mono:Monotone l.cut:=fun _ _ h=>l.cut_le.mpr (fun _ t=>h t)
@[simp] theorem cut_bot:l.cut ⊥ = ⊥ :=
  le_bot_iff.mp <| by
    obtain ⟨U,h⟩:=l.cut_surj ⊥
    rw [← h];exact l.cut_mono bot_le
@[simp] theorem cut_top:l.cut ⊤ = ⊤ :=
  top_le_iff.mp <| by
    obtain ⟨U,h⟩:=l.cut_surj ⊤
    rw [← h];exact l.cut_mono le_top
include l in
lemma st_vol:HasSt X.dim x.vol:=by
  simpa using l.st_len ⊤
lemma cut_inf (U V):l.cut (U⊓V)=l.cut U⊓l.cut V:=by
  apply Cut.ext
  rw [l.pin.surjective.forall]
  simp
lemma st_gap (U V:X.Sub):HasSt (U.leak V) (gap (l.cut U) (l.cut V)):=by
  rw [gap, ← l.cut_inf]
  exact (l.st_len U).sub (l.st_len _)
lemma cut_sup (U V):l.cut (U⊔V)=l.cut U⊔l.cut V:=by
  apply le_antisymm _ (sup_le (l.cut_mono le_sup_left) (l.cut_mono le_sup_right))
  intro u
  obtain ⟨u,rfl⟩:=l.pin.surjective u
  rw [mem_cut,HX.Obj.Sub.mem_sup,Cut.mem_sup]
  rintro ⟨u,hu,v,hv,rfl⟩
  exact ⟨_,(l.mem_cut ..).mpr hu,_,(l.mem_cut ..).mpr hv,(map_add _ _ _).symm⟩
def map (f:(HX.Hom X Y)):(OAI.NumberTheory.RFS.Stage.Obj.Hom x y) :=
  m.iso.hom.comp (Stage.Obj.Hom.comp ⟨_,P.hom _ _ f⟩ l.iso.symm.hom)
@[simp] theorem map_pin (f:(HX.Hom X Y)) (u) :
    l.map m f (l.pin u)=m.pin (f u) :=
  show m.pin (f (l.pin.symm (l.pin u)))=_ from by rw [AddEquiv.symm_apply_apply]
@[simp] theorem map_id:l.map l (HX.Hom.id X)=x.id:=by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  simp
@[simp] theorem map_zero:l.map m 0=0:=by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  simp
lemma map_add (f g):l.map m (f+g)=l.map m f+l.map m g:=by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  simp
lemma map_comp (g:(HX.Hom Y Z)) (f) :
    l.map n (g.comp f)=(m.map n g).comp (l.map m f):=by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  simp
lemma cut_image (f:(HX.Hom X Y)) (U) :
    m.cut (f.image U)=(l.map m f).map (l.cut U):=by
  apply Cut.ext
  rw [m.pin.surjective.forall]
  intro v
  rw [Stage.Obj.Hom.mem_map,l.pin.surjective.exists]
  simp [HX.Hom.mem_image]
lemma cut_preimage (f:(HX.Hom X Y)) (V) :
    l.cut (f.preimage V)=(l.map m f).comap (m.cut V):=by
  apply Cut.ext
  rw [l.pin.surjective.forall]
  simp
lemma cut_range (f:(HX.Hom X Y)) :
    m.cut f.range=(l.map m f).range:=by
  simpa using l.cut_image m f ⊤
lemma cut_ker (f:(HX.Hom X Y)) :
    l.cut f.ker=(l.map m f).ker:=by
  simpa using l.cut_preimage m f ⊥
lemma injective {f:(HX.Hom X Y)} (h:f.Injective) :
    Function.Injective (l.map m f):=by
  rw [← Stage.Obj.Hom.ker_eq_bot, ← cut_ker,h.ker,cut_bot]
lemma surjective {f:(HX.Hom X Y)} (h:f.Surjective) :
    Function.Surjective (l.map m f):=by
  rw [← Stage.Obj.Hom.range_eq_top, ← cut_range,h.range,cut_top]
def relink {z:D.Obj} (e:(OAI.NumberTheory.RFS.Stage.Obj.Iso x z)):P.Link X z:=⟨l.finite,l.iso.trans e⟩
lemma finite_prod (hx:(Grow 2 X.dim 1)) (hy:(Grow 2 Y.dim 1)):(Grow 2 (((HX.Obj.prod X Y)).dim) 1):=by
  rw [HX.Obj.dim_prod]
  (exact Grow.add hx hy)
def prod:P.Link ((HX.Obj.prod X Y)) ((OAI.NumberTheory.RFS.Stage.Obj.prod x y)):=by
  let o:=P.root _ (finite_prod l.finite m.finite)
  refine o.relink ⟨(o.map l (HX.Hom.fst ..)).prod (o.map m (HX.Hom.snd ..)), ?_, ?_⟩
  · rw [Function.Injective,o.pin.surjective.forall]
    intro u
    rw [o.pin.surjective.forall]
    simp -index only [Stage.Obj.Hom.prod_apply,map_pin,HX.Hom.fst_apply,HX.Hom.snd_apply]
    intro v e;apply HX.Obj.El.ext
    · exact l.pin.injective (congrArg Prod.fst e)
    · exact m.pin.injective (congrArg Prod.snd e)
  · rintro ⟨u,v⟩
    obtain ⟨u,rfl⟩:=l.pin.surjective u
    obtain ⟨v,rfl⟩:=m.pin.surjective v
    refine ⟨o.pin (u.pair v), ?_⟩
    simp -index only [Stage.Obj.Hom.prod_apply,map_pin,HX.Hom.fst_apply,HX.Hom.snd_apply,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair]
lemma pin_prod (p) :
    (l.prod m).pin p=(l.pin p.fst,m.pin p.snd):=by
  let o:=P.root _ (finite_prod l.finite m.finite)
  change (o.map l (HX.Hom.fst ..) (o.pin p),o.map m (HX.Hom.snd ..) (o.pin p))=_
  simp -index only [map_pin,HX.Hom.fst_apply,HX.Hom.snd_apply]
lemma cut_graph (f:(HX.Hom X Y)) :
    (l.prod m).cut f.graph=(l.map m f).graph:=by
  apply Cut.ext
  rw [(l.prod m).pin.surjective.forall]
  intro p
  rw [mem_cut,Stage.Obj.Hom.mem_graph,pin_prod]
  simp
@[simp] theorem map_fst:(l.prod m).map l (HX.Hom.fst X Y)=x.fst y:=by
  apply Stage.Obj.Hom.ext
  rw [(l.prod m).pin.surjective.forall]
  intro p
  rw [map_pin,pin_prod]
  rw [HX.Hom.fst_apply];rfl
@[simp] theorem map_snd:(l.prod m).map m (HX.Hom.snd X Y)=x.snd y:=by
  apply Stage.Obj.Hom.ext
  rw [(l.prod m).pin.surjective.forall]
  intro p
  rw [map_pin,pin_prod]
  rw [HX.Hom.snd_apply];rfl
@[simp] theorem map_inl:l.map (l.prod m) (HX.Hom.inl X Y)=x.inl y:=by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  intro u
  rw [map_pin,HX.Hom.inl_apply,pin_prod,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,m.pin.map_zero,Stage.Obj.inl_apply]
@[simp] theorem map_inr:m.map (l.prod m) (HX.Hom.inr X Y)=x.inr y:=by
  apply Stage.Obj.Hom.ext
  rw [m.pin.surjective.forall]
  intro u
  rw [map_pin,HX.Hom.inr_apply,pin_prod,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,l.pin.map_zero,Stage.Obj.inr_apply]
end OAI.NumberTheory.RFS.RC.Cold.Link
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower
variable {G:Scale} {κ:HX.Sig G} {H:HX G κ} [H.Rolls]
variable {B:G.R} {D:Stage} {M:D.Motion}
section
variable {X Y:H.Obj}
def Bar (B:G.R) (X:H.Obj):Prop:=∃ m,X.Free B m∧(Grow 2 m 1)
def Brief (U:X.Sub):Prop:=∃ d:G.R,0≤d∧(Grow 2 d 1)∧X.rollIm d≤U
variable {U V:X.Sub}
lemma Brief.mono (h:Brief U) (e:U≤V):Brief V:=by
  obtain ⟨d,hd,sd,k⟩:=h
  exact ⟨d,hd,sd,k.trans e⟩
lemma brief_top:Brief (⊤ : X.Sub):=⟨0,le_rfl,by (exact Grow.zero _),le_top⟩
lemma brief_rollIm (X:H.Obj) {d:G.R} (hd:(Grow 2 d 1)):Brief (X.rollIm d) :=
  ⟨max d 0,le_max_right .., by
    rcases max_choice d 0 with h|h <;> rw [h]
    · exact hd
    · exact Grow.zero _,X.rollIm_anti (le_max_left ..)⟩
lemma Brief.inf (h:Brief U) (k:Brief V):Brief (U⊓V):=by
  obtain ⟨d,hd,sd,u⟩:=h
  obtain ⟨e,he,se,v⟩:=k
  exact ⟨max d e,hd.trans (le_max_left ..),by
    rcases max_choice d e with h|h <;> rw [h]
    · exact sd
    · exact se,le_inf ((X.rollIm_anti (le_max_left ..)).trans u)
    ((X.rollIm_anti (le_max_right ..)).trans v)⟩
lemma Brief.roll (h:Brief U) {d:G.R} (hd:(Grow 2 d 1)):Brief (U.roll d):=by
  rcases le_total d 0 with le|le
  · rwa [U.roll_nonpos le]
  obtain ⟨e,he,se,u⟩:=h
  refine ⟨e+d,by (positivity),by (exact Grow.add se hd),?_⟩
  unfold HX.Obj.rollIm
  rw [← HX.Obj.Sub.roll_roll _ he le]
  exact HX.Obj.Sub.roll_mono d u
lemma Brief.preimage (h:Brief U) (f:(HX.Hom Y X)):Brief (f.preimage U):=by
  obtain ⟨d,hd,sd,u⟩:=h
  refine ⟨d,hd,sd,?_⟩
  intro s x hx
  exact HX.Hom.mem_preimage.mpr (u (f.apply_mem_rollIm hx))
end
structure Heat (H:HX G κ) [H.Rolls] (B:G.R)
    (read:∀ X:H.Obj,X.Sub→X.Sub→G.R) (M:D.Motion) where
  loc (X:H.Obj):Bar B X→Tower M
  lat {X:H.Obj} (h):X.Sub→(loc X h).Lat
  map {X Y} (h k):((HX.Hom X Y))→((OAI.NumberTheory.RFS.Tower.Hom (loc X h) (loc Y k)))
  map_id {X} (h):map h h (HX.Hom.id X)=(loc X h).id
  map_add {X Y} (h k) (f g:(HX.Hom X Y)) :
    map h k (f+g)=map h k f+map h k g
  map_comp {X Y Z} (h k l) (g:HX.Hom Y Z) (f:(HX.Hom X Y)) :
    map h l (g.comp f)=(map k l g).comp (map h k f)
  inf {X} (h:Bar B X) {U V}:Brief U→Brief V →
    lat h (U⊓V)=lat h U⊓lat h V
  sup {X} (h:Bar B X) {U V}:Brief U→Brief V →
    lat h (U⊔V)=lat h U⊔lat h V
  roll {X} (h:Bar B X) {U:X.Sub} (d:ℝ):Brief U→0≤d →
    lat h (U.roll (G.ofReal d))=(lat h U).down d
  preimage {X Y} (h k) (f:(HX.Hom X Y)) {V}:Brief V →
    ∀ z,z∈lat h (f.preimage V)↔z∈lat h ⊤ ∧ map h k f z∈lat k V
  image {X Y} (h k) (f:(HX.Hom X Y)) {U V}:Brief U→Brief V →
    (lat k (f.image U⊔V)).sg=((lat h U).sg.map (map h k f).toAdd⊔(lat k V).sg)
  measure {X} (h:Bar B X) {U V}:Brief U→Brief V →
    HasSt (read X U V) (gap (lat h U) (lat h V))
namespace Heat
variable {read:∀ X:H.Obj,X.Sub→X.Sub→G.R}
  (P:Heat H B read M)
structure Link (X:H.Obj) (x:Tower M) where
  bar:Bar B X
  iso:(OAI.NumberTheory.RFS.Tower.Iso (P.loc X bar) x)
def root (X) (h):P.Link X (P.loc X h):=⟨h, .refl _⟩
namespace Link
variable {P} {X Y:H.Obj} {x y:Tower M}
  (l:P.Link X x) (m:P.Link Y y)
def lat (U:X.Sub):x.Lat:=l.iso.lat (P.lat l.bar U)
def base:x.Lat:=l.lat ⊤
def map (f:(HX.Hom X Y)):(OAI.NumberTheory.RFS.Tower.Hom x y) :=
  m.iso.hom.comp ((P.map l.bar m.bar f).comp l.iso.inv)
def Models (R:X.Sub) (r:x.Sub):Prop :=
  ∀ {U V},Brief U→Brief V →
    (l.lat (R⊓U⊔V)).sg=r.sg⊓(l.lat U).sg⊔(l.lat V).sg
end OAI.NumberTheory.RFS.RC.Heat.Link
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC FF Jet Stamp Filter Classical
variable {E:Geo} {K:Amb} [NumberField K] {d n:ℕ} [NeZero d] {P:Pt}
namespace Patch
variable {b c:Pt}
lemma ends (p:Patch E K d n P b c) (hp:P∈Defined E K)
    (hd:grid d≤Defined E K) {z:ℂ} (hz:z∈K) :
    ∀ᶠ x in postage E, ∀ j (i v:Coord d j),
      x.Label K j (i.1=v.1) ((z^j•p.left (Read.here E P) j) i v) ∧
      x.Label K j (i.1=v.1) (p.right ℂ j i v):=by
  apply Postage.boost 47
  filter_upwards [
    GridFunds.eventual hp hd p.based.inv p.unitP.inv,
    GridFunds.eventual (zero_mem _) hd p.based p.unit0,
    Postage.scalar E (le_alg K hz)] with x hL hR hx j i v
  refine ⟨((hL.here n i v).scale hz hx j).raise (by omega), ?_⟩
  rw [right,show Read.constantAt E 0 ℂ=Read.here E 0 by apply Read.ext;intro f hf;simp]
  exact (hR.here n i v).raise (by omega)
lemma sides (p:Patch E K d n 0 b c) (a:Arc E K) {L:Chart E 0} (hL:L.Based K)
    (hd:grid d≤Defined E K) {z:ℂ} (hz:z∈K) :
    ∀ᶠ x in postage E, ∀ j k (i v:Leaf d j k),
      x.Label K (j+k) (edge i v) ((z^j•p.before a L j k) i v) ∧
      x.Label K (j+k) (edge i v) (p.after a L j k i v):=by
  apply Postage.boost 200
  filter_upwards [
    GridFunds.eventual (zero_mem _) hd p.based.inv p.unitP.inv,
    GridFunds.eventual (zero_mem _) hd p.based p.unit0,
    Postage.scalar E (le_alg K hz),
    Postage.ready hL,Postage.ready a.hL,Postage.ready a.hM,
    Postage.ready (Chart.based_std hL.point),
    Postage.funded (some a),Postage.funded (E:=E) (K:=K) none]
      with x hP hQ hx h hf hg hs ha h0 j k i v
  constructor
  · have hs':=rows_label (S:=(a.change L k).toAlgHom)
      (fun _ r=>hg.change hs (fun b=>h.change_pow hf b r) _)
      (fun _=>a.change_based hL ((based_ind _).pow _))
      (d:=d) (j:=j)
    rw [before,left,← along_some]
    exact ((label_mul_rows (hP.path n ha) hs' i v).1.scale hz hx j).raise (by omega)
  · exact (label_mul_rows (hQ.path n h0)
      (rows_label (S:=(a.change L k).symm.toAlgHom)
        (fun _ r=>hf.change h (fun b=>hs.change_pow hg b r) _)
        (fun _=>a.change_based_symm hL ((based_ind _).pow _)))
      i v).2.raise (by omega)
end Patch
variable {u:Param} [IsGalois ℚ K] {A:Arena E u K} (F:Fixture A d)
namespace Fixture
variable (c:Caliber E u)
private lemma scaled {ι:Type} [Fintype ι] [DecidableEq ι] {B:Matrix ι ι ℂ}
    (hu:IsUnit B) (j) :
    IsUnit ((c.m:ℂ)⁻¹^(j:ℕ)•B):=by
  rw [Algebra.smul_def]
  exact (((isUnit_iff_ne_zero.mpr (inv_ne_zero (NeZero.ne _))).pow _).map _).mul hu
private lemma cancel_scaled {ι:Type} [Fintype ι] (j:ℕ) (P Q:Matrix ι ι ℂ) :
    ((c.m:ℂ)⁻¹^j•P)*((c.m:ℂ)^j•Q)=P*Q:=by
  rw [Matrix.smul_mul,Matrix.mul_smul,inv_pow,inv_smul_smul₀ (pow_ne_zero _ (NeZero.ne _))]
lemma endpoint (t:u.Γ) (n:ℕ) :
    ∃ cost:ℝ, ∀ j,Dyad j→n ∣ j →
      ∃ L R:Block d j K,
        Margin (fun x y=>x.1=y.1) (j*cost) L ∧
        Margin (fun x y=>x.1=y.1) (j*cost) R ∧
        (F.stem (A.iso t) j - L*(c.arch A).tor d j t*R).rank≤j/n*d^2:=by
  have hp:=F.site_grid (A.iso t).property
  have hp':=(reference A F.dvd).site_grid (A.iso t).property
  obtain ⟨p⟩:=Patch.exists_patch n F.mem A.b15_mem A.b15_order F.avoid.ne hp.avoids.ne hp'.avoids.ne
  obtain ⟨cost,k⟩:=Postage.margin K
    (p.ends hp.point F.grid_le (inv_mem (natCast_mem K c.m)))
  refine ⟨cost,fun j hj hd => ?_⟩
  obtain ⟨L,hl,l⟩:=k (scaled c (p.left_unit (Read.here _ _) j) j)
    (r:=fun x y=>x.1=y.1) (fun _ h i v=>(h j i v).1)
  obtain ⟨R,hr,r⟩:=k (p.right_unit j)
    (r:=fun x y=>x.1=y.1) (fun _ h i v=>(h j i v).2)
  refine ⟨L,R,l,r,?_⟩
  rw [((hp.stem_copy hj).sub ((hl.mul (c.tor A F.dvd hj t)).mul hr)).rank,
    cancel_scaled]
  exact (p.compare hd _ _ (hp.safe hj).clear (hp'.safe hj).clear rfl rfl _).rank
lemma ordinary (hp:F.Site P) (n:ℕ) (a:Arc E K) :
    ∃ cost:ℝ, ∀ j,Dyad j→n ∣ j → ∀ k,
      ∃ L R:LeafMat K d j k,
        Margin edge (((j+k:ℕ):ℝ)*cost) L ∧
        Margin edge (((j+k:ℕ):ℝ)*cost) R ∧
        (F.forward P (some a) j k -
          L*(c.arch A).formal d j k*R*F.forward P none j k).rank≤j/n*d^2*k:=by
  obtain ⟨p⟩:=Patch.exists_patch n (add_mem F.mem (nsmul_mem hp.point d))
    A.b15_mem A.b15_order hp.avoids.ne
    (d:=d) (P:=0) (by simpa using hp.avoids.ne) (by simpa using A.avoid_fifteen.ne)
  let L₀:=Chart.scaled E 0 c.m
  obtain ⟨cost,k₀⟩:=Postage.margin K
    (p.sides a (Chart.based_scaled c.m (zero_mem _)) F.grid_le (inv_mem (natCast_mem K c.m)))
  refine ⟨cost,fun j hj hd k => ?_⟩
  obtain ⟨L,hl,l⟩:=k₀ (scaled c (p.before_unit a L₀ j k) j)
    (fun _ h i v=>(h j k i v).1)
  obtain ⟨R,hr,r⟩:=k₀ (p.after_unit a L₀ j k)
    (fun _ h i v=>(h j k i v).2)
  refine ⟨L,R,l,r,?_⟩
  rw [((hp.forward_copy _ hj k).sub
      (((hl.mul (c.formal A F.dvd hj)).mul hr).mul (hp.forward_copy none hj k))).rank,
    Packet.test,cancel_scaled,spray,spray]
  rw [show along P (none:Option (Arc E K)) k=Read.constantAt _ _ _ by rfl,
    Packet.transfer_constantAt]
  exact p.ordinary a L₀ hd k _ _ (hp.safe hj) rfl rfl
lemma substitution (hp:F.Site P) (a:Option (Arc E K)) :
    ∃ cost:ℝ, ∀ j,Dyad j → ∀ k,
      ∃ Q:LeafMat K d j k,
        Tag Q (((j+k:ℕ):ℝ)*cost)∧(∀ x y,Q x y≠0 →
          edge x y∧y.1.2.val+x.2.val≤x.1.2.val+y.2.val) ∧
        ∀ x y,(F.forward P a j k - Q*F.forward P none j k) x y≠0 →
          j+x.2.val≤x.1.2.val+y.2.val:=by
  have h:∀ᶠ x in postage E, ∀ j k i v,
      x.Paid (j+k) (flat ((along P a k).overlap d j) i v):=by
    apply Postage.boost 96
    filter_upwards [Postage.funded a] with x hx j k i v
    rw [flat_coeff]
    split
    · rw [Read.overlap_apply]
      split
      · exact (hx.move (x.param.pow _) _ _).raise (by omega)
      · rw [map_zero];exact paid_zero
    · exact paid_zero
  obtain ⟨cost,-,t⟩:=Postage.tag (K:=K) h
  refine ⟨cost,fun j hj k => ?_⟩
  have hc:=copy_of_mem (flat_mem (Read.overlap_based (d:=d) (j:=j) _
    (based_along hp.point a k)))
  refine ⟨_,t _ _ (fun _ h i v=>by rw [hc i v];exact h j k i v), ?_, ?_⟩
  · intro x y ne
    have ne':flat ((along P a k).overlap d j) x y≠0 :=
      fun e=>ne (Subtype.ext ((hc x y).trans e))
    refine ⟨?_,Read.overlap_total _ _ _ ne'⟩
    rw [flat_coeff,Read.overlap_apply] at ne'
    split_ifs at ne' with h h'
    · exact ⟨h',h⟩
    · exact (ne' (map_zero _)).elim
    · exact (ne' rfl).elim
  · intro x y ne
    have hc':=((hp.forward_copy a hj k).sub (hc.mul (hp.forward_copy none hj k))) x y
    rw [spray,spray,show along P (none:Option (Arc E K)) k=Read.constantAt _ _ _ by rfl,
      Packet.transfer_constantAt,Jet.algebraMap_eq] at hc'
    exact Packet.overflow _ _ (hp.safe hj).clear _ _
      (fun e=>ne (Subtype.ext (hc'.trans e)))
end Fixture
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC}
structure Board (S:Obj.{0}) (X:C.Obj) where
  seat:zMat S→X.End
  mount:zMat S→zMat S→X.Aut
  seat_legal:Legal seat
  mount_legal:Legal mount
structure Dial (S:Obj.{0}) (X:C.Obj) where
  fire:((Arr S (fixed ℤ)))→X.Aut
  fire_legal:Legal fire
variable {S:Obj.{0}} {X:C.Obj}
instance:Law (Board S X) (((internalSpace Dyn.{0}).hom C.zoneSpace).prod
    ((internalSpace Dyn.{0}).hom ((internalSpace Dyn.{0}).hom C.zoneSpace))) :=
  Law.pull (fun b=>(b.seat,b.mount))
instance:Law (Dial S X) ((internalSpace Dyn.{0}).hom C.zoneSpace) :=
  Law.pull Dial.fire
instance:AllLegal (Board S X) :=
  ⟨fun b I=>⟨b.seat_legal I,b.mount_legal I⟩⟩
instance:AllLegal (Dial S X) :=
  ⟨fun d=>d.fire_legal⟩
instance:CoeFun (Dial S X) (fun _=>((Arr S (fixed ℤ)))→X.Aut) :=
  ⟨Dial.fire⟩
namespace Board
lemma legal_seat:Legal (@seat G _ C):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun I bR2 b hb => ?_;let S:=fun j=>bX0 (bR1 (bR2 j));have hS:Plot S:=((bH0.reindex bR1).reindex bR2);let X:=fun j=>bX1 (bR2 j);have hX:Plot X:=(bH1.reindex bR2)
  exact hb.1
variable (b:Board S X) (d:Dial S X) (a:(fixed ℤ))
  {m:(fixed ℕ)} (x:HP S (HFin m)) (z:(Arr S (fixed ℤ)))
structure Covers [HIdx S] (ok:zMat S→Prop):Prop where
  cheap {P}:(Grow 2 (zHt P) 1) → ok P
  add {P Q}:ok P → ok Q→b.seat (P+Q)=b.seat P+b.seat Q
  mul {P Q}:ok P → ok Q→b.seat (P*Q)=b.seat P*b.seat Q
  one:b.seat 1=1
  mount {P Q}:ok P → ok Q→P*Q=1→Q*P=1→(b.mount P Q).hom=b.seat P
namespace Covers
variable [HIdx S] {b} {ok:zMat S→Prop} (h:b.Covers ok)
include h
lemma ok_zero:ok 0:=h.cheap (by rw [zHt_zero];(exact Grow.zero _))
lemma zero:b.seat 0=0:=by simpa using (h.add h.ok_zero h.ok_zero).symm
end Covers
end Board
end OAI.NumberTheory.RankCircuits.Pas
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {X Y Z X' Y' Z':H.Obj}
  {s:Obs G}
structure Portal (X X':H.Obj) where
  src:H.Obj
  i:(HX.Hom src X)
  j:(HX.Hom src X')
abbrev lawSpace (α:Type*) {S:Space} [Law α S]:=S
namespace Portal
abbrev space {κH:HX.Sig G} (H:HX G κH) :=
  (lawSpace H.Obj).prod (H.zoneSpace.prod H.zoneSpace)
instance:Law (Portal X X') (space H) :=
  Law.pull (β:=Σ S,((HX.Hom S X))×((HX.Hom S X'))) (fun p=>⟨p.src,p.i,p.j⟩)
instance:AllLegal (Portal X X') :=
  ⟨fun p I=>⟨legal_all p.src I,legal_all p.i I,legal_all p.j I⟩⟩
lemma legal_mk:Legal (@mk G _ H):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun _ bR2 bX2 bH2=>plot_fun fun _ bR3 bX3 bH3=>plot_fun fun I bR4 j hj => ?_;let X:=fun j=>bX0 (bR1 (bR2 (bR3 (bR4 j))));have hX:Plot X:=((((bH0.reindex bR1).reindex bR2).reindex bR3).reindex bR4);let X':=fun j=>bX1 (bR2 (bR3 (bR4 j)));have hX':Plot X':=(((bH1.reindex bR2).reindex bR3).reindex bR4);let S:=fun j=>bX2 (bR3 (bR4 j));have hS:Plot S:=((bH2.reindex bR3).reindex bR4);let i:=fun j=>bX3 (bR4 j);have hi:Plot i:=(bH3.reindex bR4)
  exact ⟨hS,hi,hj⟩
lemma legal_src:Legal (@src G _ H):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun I bR2 P hP => ?_;let X:=fun j=>bX0 (bR1 (bR2 j));have hX:Plot X:=((bH0.reindex bR1).reindex bR2);let X':=fun j=>bX1 (bR2 j);have hX':Plot X':=(bH1.reindex bR2)
  exact hP.1
lemma legal_i:Legal (@i G _ H):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun I bR2 P hP => ?_;let X:=fun j=>bX0 (bR1 (bR2 j));have hX:Plot X:=((bH0.reindex bR1).reindex bR2);let X':=fun j=>bX1 (bR2 j);have hX':Plot X':=(bH1.reindex bR2)
  exact hP.2.1
lemma legal_j:Legal (@j G _ H):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun I bR2 P hP => ?_;let X:=fun j=>bX0 (bR1 (bR2 j));have hX:Plot X:=((bH0.reindex bR1).reindex bR2);let X':=fun j=>bX1 (bR2 j);have hX':Plot X':=(bH1.reindex bR2)
  exact hP.2.2
variable (P:Portal X X')
abbrev lattice:=P.i.range
def cross (U:X.Sub):=U⊓P.lattice
def send (U:X.Sub):=P.j.image (P.i.preimage U)
lemma legal_lattice:Legal (@lattice G _ H):=by unfold lattice;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Hom.legal_range J_2) (Plot.app (Plot.app (Plot.app (legal_src J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_i J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
lemma legal_cross:Legal (@cross G _ H):=by unfold cross;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Sub.legal_inf J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›) (Plot.app (Plot.app (Plot.app (legal_lattice J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))
lemma legal_send:Legal (@send G _ H):=by unfold send;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.app (Plot.app (legal_src J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_j J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_3) (Plot.app (Plot.app (Plot.app (legal_src J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_i J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)
def Sees (x:X.El s) (x':X'.El s):=∃ z,P.i z=x∧P.j z=x'
lemma mem_send {U:X.Sub} {x':X'.El s} :
    ((P.send U).contains x') ↔ ∃ x,((U).contains x)∧P.Sees x x':=by
  simp [send,Sees,Hom.mem_image]
lemma mem_lattice {x:X.El s} :
    ((P.lattice).contains x) ↔ ∃ x',P.Sees x x':=by
  simp [lattice,Sees,Hom.mem_range]
lemma send_mono:Monotone P.send:=by
  intro U V h
  exact P.j.image_mono (P.i.preimage_mono h)
lemma send_cross (U:X.Sub):P.send (P.cross U)=P.send U:=by
  unfold send
  congr 1
  apply HX.Obj.Sub.ext;intro x
  simp [cross,lattice]
lemma send_top (h:P.j.Surjective):P.send ⊤ = ⊤ := by
  simp [send,h.range]
lemma zero:P.Sees (0:X.El s) 0:=⟨0,by simp⟩
def Maps (Q:Portal Y Y') (f:(HX.Hom X Y)) (f':(HX.Hom X' Y')) :=
  ∀ ⦃x:X.El ⊤⦄ ⦃x':X'.El ⊤⦄, P.Sees x x'→Q.Sees (f x) (f' x')
lemma maps_id:P.Maps P (Hom.id _) (Hom.id _):=by simp [Maps]
lemma maps_zero (Q:Portal Y Y'):P.Maps Q 0 0:=by simp [Maps,Q.zero]
variable {P}
namespace Sees
variable {x y:X.El s} {x' y':X'.El s}
lemma lattice (h:P.Sees x x'):((P.lattice).contains x) :=
  P.mem_lattice.mpr ⟨_,h⟩
lemma send (h:P.Sees x x') {U:X.Sub} (hx:((U).contains x)):((P.send U).contains x') :=
  P.mem_send.mpr ⟨_,hx,h⟩
lemma add (hx:P.Sees x x') (hy:P.Sees y y') :
    P.Sees (x+y) (x'+y'):=by
  obtain ⟨z,rfl,rfl⟩:=hx
  obtain ⟨w,rfl,rfl⟩:=hy
  exact ⟨z+w,by simp⟩
lemma neg (hx:P.Sees x x'):P.Sees (-x) (-x'):=by
  obtain ⟨z,rfl,rfl⟩:=hx
  exact ⟨-z,by simp⟩
lemma unique (hx:P.Sees x x') (hi:P.i.Injective) (hy:P.Sees x y'):x'=y':=by
  obtain ⟨z,rfl,rfl⟩:=hx
  obtain ⟨w,e,rfl⟩:=hy
  rw [hi e]
end Sees
namespace Maps
variable {Q:Portal Y Y'} {R:Portal Z Z'}
  {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
lemma add (hf:P.Maps Q f f') {g g'} (hg:P.Maps Q g g') :
    P.Maps Q (f+g) (f'+g'):=by
  intro x x' h
  simpa using (hf h).add (hg h)
lemma neg (hf:P.Maps Q f f'):P.Maps Q (-f) (-f'):=by
  intro x x' h
  simpa using (hf h).neg
lemma comp {g g'} (hg:Q.Maps R g g') (hf:P.Maps Q f f') :
    P.Maps R (g.comp f) (g'.comp f'):=by
  intro x x' h
  simpa using hg (hf h)
lemma image (hf:P.Maps Q f f') {U:X.Sub} {V:Y.Sub}
    (h:f.image U≤V) :
    f'.image (P.send U)≤Q.send V:=by
  rw [Hom.image_le_iff]
  intro x' hx
  obtain ⟨x,hx,e⟩:=P.mem_send.mp hx
  exact (hf e).send (Hom.map_mem h hx)
lemma lattice (hf:P.Maps Q f f') :
    f.image P.lattice≤Q.lattice:=by
  rw [Hom.image_le_iff]
  intro x hx
  obtain ⟨x',e⟩:=P.mem_lattice.mp hx
  exact (hf e).lattice
lemma send_image (hf:P.Maps Q f f') (hi:Q.i.Injective)
    (U:X.Sub) (hu:U≤P.lattice) :
    Q.send (f.image U)=f'.image (P.send U):=by
  apply le_antisymm _ (hf.image le_rfl)
  rw [Sub.le_iff]
  intro y' hy'
  obtain ⟨y,hy,e⟩:=Q.mem_send.mp hy'
  obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp hy
  obtain ⟨x',e'⟩:=P.mem_lattice.mp (hu hx)
  exact Hom.mem_image.mpr ⟨x',e'.send hx,(hf e').unique hi e⟩
end Maps
variable (P)
lemma leak_send (U V:X.Sub):(P.send U).leak (P.send V)≤U.leak V :=
  (P.j.leak_image_le ..).trans (P.i.leak_preimage_le ..)
lemma send_sup (U V:X.Sub) (hu:U≤P.lattice) :
    P.send (U⊔V)=P.send U⊔P.send V:=by
  refine le_antisymm ?_ (sup_le (P.send_mono le_sup_left) (P.send_mono le_sup_right))
  intro s x' hx'
  obtain ⟨x,hx,e⟩:=P.mem_send.mp hx'
  obtain ⟨u,hu',v,hv,rfl⟩:=Sub.mem_sup.mp hx
  obtain ⟨u',e'⟩:=P.mem_lattice.mp (hu hu')
  have k:=e'.neg.add e
  rw [neg_add_cancel_left] at k
  exact Sub.mem_sup.mpr ⟨_,e'.send hu',_,k.send hv,by simp⟩
lemma image_preimage (U:X.Sub) :
    P.i.image (P.i.preimage U)=P.cross U:=by
  rw [P.i.image_preimage,inf_comm];rfl
lemma dim_send (hi:P.i.Injective) (U:X.Sub) :
    (P.send U).dim=(P.cross U).leak (P.i.image P.j.ker):=by
  rw [send,← Sub.leak_bot,P.j.leak_image,
    ← P.image_preimage,P.i.leak_image,hi.preimage_image];rfl
lemma leak_send_eq (U V:X.Sub) (hv:P.i.image P.j.ker≤V) :
    (P.send U).leak (P.send V)=(P.cross U).leak V:=by
  rw [send,send,P.j.leak_image,P.j.preimage_image,
    ← P.image_preimage,P.i.leak_image]
  rw [sup_eq_right.mpr (Hom.image_le.mp hv)]
variable {P} {Q:Portal Y Y'} {f:(HX.Hom X Y)} {f':(HX.Hom X' Y')}
lemma Maps.pass (hf:P.Maps Q f f') (hi:Q.i.Injective)
    (U:X.Sub) (V:Y.Sub) :
    Q.send (f.pass (P.cross U) (Q.cross V))=f'.pass (P.send U) (Q.send V):=by
  unfold Hom.pass
  rw [Q.send_sup _ _ ((f.image_mono (show P.cross U≤P.lattice from inf_le_right)).trans hf.lattice),
    hf.send_image hi (P.cross U) inf_le_right,send_cross,send_cross]
lemma Maps.cross_stop (hf:P.Maps Q f f')
    (U:X.Sub) (V:Y.Sub) :
    P.cross (f.stop U V)=f.stop (P.cross U) (Q.cross V):=by
  apply HX.Obj.Sub.ext;intro x
  simp [cross]
  exact ⟨fun ⟨⟨hx,hv⟩,hp⟩=>⟨⟨hx,hp⟩,hv,Hom.map_mem hf.lattice hp⟩,
    fun ⟨⟨hx,hp⟩,hv,_⟩=>⟨⟨hx,hv⟩,hp⟩⟩
lemma Maps.grade (hf:P.Maps Q f f') (hi:Q.i.Injective)
    (U K:X.Sub) (V Z:Y.Sub) (hz:f.pass U V≤Z) :
    (P.cross U).dim+(Q.cross V).dim +
      (Q.send Z).leak (f'.pass (P.send U) (Q.send V)) ≤
    (P.cross K).dim+(Q.cross Z).dim+(f.stop U V).leak K:=by
  have hpass:f.pass (P.cross U) (Q.cross V)≤Q.cross Z:=by
    refine le_inf ((f.pass_mono inf_le_left inf_le_left).trans hz) ?_
    exact sup_le ((f.image_mono inf_le_right).trans hf.lattice) inf_le_right
  have hp:=Q.leak_send (Q.cross Z) (f.pass (P.cross U) (Q.cross V))
  rw [Q.send_cross,hf.pass hi] at hp
  have e:(Q.cross Z).leak (f.pass (P.cross U) (Q.cross V)) =
      (Q.cross Z).dim - (f.pass (P.cross U) (Q.cross V)).dim:=by
    rw [Sub.leak,inf_of_le_right hpass]
  have hst:(P.cross (f.stop U V)).leak (P.cross K)≤(f.stop U V).leak K:=by
    simpa [cross] using (f.stop U V).leak_inf_le P.lattice K P.lattice
  rw [hf.cross_stop] at hst
  linarith [hp,e,hst,(f.stop (P.cross U) (Q.cross V)).dim_le_add_leak (P.cross K),f.dim_stop_pass (P.cross U) (Q.cross V)]
end Portal
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
  {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
  {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {d:W.Bundle R R'}
variable [W.Sound]
lemma mod_sub_dim (a:W.Bundle X X') (U:X.Sub):t.r.Mod U.dim:=by
  (exact Grow.boundedBy (mod_dim a) (Sub.dim_nonneg U) (Sub.dim_le U))
lemma dim_hot (a:W.Bundle X X') (hp:p∈t.primes) :
    (X' p).dim=G.res t.bar*X.dim:=by
  simpa [a.red_top hp] using a.dim_red hp ⊤
lemma red_bot (a:W.Bundle X X') (hp:p∈t.primes):a.red p ⊥ = ⊥ :=
  Sub.dim_eq_zero.mp (by simp [a.dim_red hp])
lemma mod_dim_hot (a:W.Bundle X X') (hp:p∈t.primes) :
    t.r.Mod (X' p).dim:=by
    rw [a.dim_hot hp]
    exact (Scale.res_mod_any (G:=G) t.bar_bounds.2).mul a.mod_dim
lemma red_leak (a:W.Bundle X X') (hp:p∈t.primes) (U V:X.Sub) :
    (a.red p U).leak (a.red p V)≤G.res t.bar*U.leak V:=by
  have h:=Sub.dim_mono (le_inf (a.red_mono hp (inf_le_left (a:=U) (b:=V)))
    (a.red_mono hp inf_le_right))
  rw [a.dim_red hp] at h
  rw [Sub.leak,Sub.leak,a.dim_red hp]
  linarith
namespace Arrow
omit [W.Sound] in
lemma congr {f g f' g'} (hf:a.Arrow b f f')
    (h:f=g) (h':∀ p,f' p=g' p):a.Arrow b g g':=by
  rwa [← h, ← funext h']
lemma pair {f g f' g'} (hf:a.Arrow b f f') (hg:a.Arrow c g g') :
    a.Arrow ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod b c)) (f.pair g) (fun p=>(f' p).pair (g' p)):=by
  refine (((b.arrow_inl c).comp hf).add ((b.arrow_inr c).comp hg)).congr ?_ ?_
  · apply HX.Hom.ext;intro x <;> simp <;> apply HX.Obj.El.ext <;> simp
  · intro;apply HX.Hom.ext;intro x <;> simp <;> apply HX.Obj.El.ext <;> simp
lemma prod {f g f' g'} (hf:a.Arrow b f f') (hg:c.Arrow d g g') :
    ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a c)).Arrow ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod b d)) (f.prod g) (fun p=>(f' p).prod (g' p)) :=
  (hf.comp (arrow_fst a c)).pair (hg.comp (arrow_snd a c))
lemma red_maps {f f'} (hf:a.Arrow b f f') (hp:p∈t.primes)
    {U:X.Sub} {V:Y.Sub} (h:f.image U≤V) :
    (f' p).image (a.red p U)≤b.red p V :=
  (hf.red hp U).trans (b.red_mono hp h)
end Arrow
variable (a b)
lemma arrow_swap :
    ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a b)).Arrow ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod b a)) (Hom.swap X Y) (fun _=>Hom.swap _ _) :=
  (a.arrow_snd b).pair (a.arrow_fst b)
lemma arrow_plus :
    ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a a)).Arrow a (Hom.plus X) (fun _=>Hom.plus _) :=
  ((a.arrow_fst a).add (a.arrow_snd a)).congr (by apply HX.Hom.ext;intro x;simp) (by intro;apply HX.Hom.ext;intro x;simp)
lemma red_prod (hp:p∈t.primes) (U:X.Sub) (V:Y.Sub) :
    ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod a b)).red p (U.prod V)=(a.red p U).prod (b.red p V):=by
  apply Sub.eq_of_le_of_dim_ge
  · intro s x hx
    have h₁:(Hom.fst ..).image (U.prod V)≤U:=by
      simp [Hom.image_le_iff];exact fun _ h _=>h
    have h₂:(Hom.snd ..).image (U.prod V)≤V:=by simp [Hom.image_le_iff]
    simpa using And.intro
      (Hom.map_mem ((a.arrow_fst b).red_maps hp h₁) hx)
      (Hom.map_mem ((a.arrow_snd b).red_maps hp h₂) hx)
  · simp [dim_red _ hp,Sub.dim_prod,mul_add]
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Square HX
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC}
  {κH:HX.Sig G} {H:HX G κH} {t:Roof G}
structure Panels (H:HX G κH) (I:Type) where
  proj (i:I) (X:H.Obj):(HX.Hom X X)
  natural (i:I) {X Y} (f:(HX.Hom X Y)):(proj i Y).comp f=f.comp (proj i X)
  idem (i:I) (X):(proj i X).comp (proj i X)=proj i X
  orthog {i j:I}:i≠j → ∀ X,(proj i X).comp (proj j X)=0
  total [Fintype I] (X) : ∑ i,proj i X=Hom.id X
structure Venue (K:Type) [Field K] [NumberField K] (W:Curve C H t) where
  has (p:Nat.Primes):(std p)∈t.primes
  panels (p:Nat.Primes):Panels H (FinEmb K p)
  red {X X'} (a:W.Bundle X X') (p:Nat.Primes) (v:FinEmb K p) (U:X.Sub) :
    (((panels p).proj v _).image (a.red (std p) U)).dim*Module.finrank ℚ K =
      G.res t.bar*U.dim
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {G:Scale} {κ:Sig G} {C:HX G κ}
variable {X Y:C.Obj}
lemma le_here (U V:X.Sub):LeAt here U V↔(Much 2 (U.leak V) 1):=by
  rw [Obj.Sub.leAt_iff_vanish]
  simp [here,Obs.Vanish]
  (exact { mp:=Much.toWeaker,mpr:=Much.toWeaker })
namespace Realize
def sg (U:X.Sub):AddSubgroup (X.El here):={
  carrier:={x | ((U).contains x)}
  zero_mem':=U.zero_mem
  , add_mem':=U.add_mem
  neg_mem':=U.neg_mem
}
def arrow (f:(HX.Hom X Y)):X.El here →+ Y.El here where
  toFun:=f.apply
  map_zero':=by simp
  map_add':=f.apply_add
@[simp] theorem arrow_act (f:HX.Hom X Y) (x:X.El here):arrow f x=f x:=rfl
@[simp] theorem mem_sg (u:X.El here) (U):u∈sg U↔((U).contains u):=Iff.rfl
lemma sg_bot:sg (⊥ : X.Sub) = ⊥ := by ext;simp
lemma sg_inf (U V:X.Sub):sg (U⊓V)=sg U⊓sg V:=by ext;simp
lemma sg_sup (U V:X.Sub):sg (U⊔V)=sg U⊔sg V:=by
  ext;simp [AddSubgroup.mem_sup,Obj.Sub.mem_sup]
lemma sg_image (f:(HX.Hom X Y)) (U):sg (f.image U)=(sg U).map (arrow f):=by
  ext;simp [Hom.mem_image]
lemma sg_ker (f:(HX.Hom X Y)):sg f.ker=(arrow f).ker:=by ext;simp
structure Tag (C:HX G κ):Type 2 where
  X:C.Obj
  bound:(Grow 2 X.dim 1)
abbrev carrier (i:Tag C):=i.X.El here
def wt (i:Tag C) (A:AddSubgroup (carrier i)):ℝ :=
  sts (Function.invFun sg A).dim
def wire (i j:Tag C):AddSubgroup (carrier i →+ carrier j):={
  carrier:=Set.range arrow
  zero_mem':=⟨0,by ext;simp⟩
  , add_mem':=by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩;exact ⟨f+g,by ext;simp⟩
  neg_mem':=by rintro _ ⟨f,rfl⟩;exact ⟨-f,by ext;simp⟩
}
lemma finite (i:Tag C) (U:i.X.Sub):(Grow 2 U.dim 1):=by
  (exact Grow.boundedBy i.bound (Obj.Sub.dim_nonneg U) (Obj.Sub.dim_le U))
lemma dim_le {U V:X.Sub} (h:sg U ≤ sg V):(AlmostLE 2 U.dim V.dim):=by
  have h:=(le_here U V).mp h
  unfold Obj.Sub.leak at h
  exact h.of_bound (le_max_right _ _) (max_le (sub_le_sub_left (Obj.Sub.dim_mono inf_le_right) _) (sub_nonneg.mpr (Obj.Sub.dim_mono inf_le_left)))
lemma st (i:Tag C) (U:i.X.Sub):HasSt U.dim (wt i (sg U)):=by
  have e:sg (Function.invFun sg (sg U))=sg U:=Function.invFun_eq ⟨U,rfl⟩
  have h:HasSt (Function.invFun sg (sg U)).dim (wt i (sg U)):=has_sts (finite i _)
  exact h.of_approx ((dim_le e.ge).antisymm (dim_le e.le))
variable [Nonempty C.Obj]
def present (C:HX G κ) [Nonempty C.Obj] :
    Stage.Presentation (carrier (C:=C)) where
  adm _ A:=A∈Set.range sg
  wt:=wt
  wire:=wire
  id _:=⟨Hom.id _,by ext;simp⟩
  comp:=by rintro _ _ _ _ _ ⟨g,rfl⟩ ⟨f,rfl⟩;exact ⟨g.comp f,by ext;simp⟩
  adm_bot _:=⟨⊥, sg_bot⟩
  adm_top _:=⟨⊤, by ext;simp⟩
  adm_inf:=by rintro _ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩;exact ⟨_,sg_inf U V⟩
  adm_sup:=by rintro _ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩;exact ⟨_,sg_sup U V⟩
  wt_bot i:=by
    rw [← sg_bot]
    exact (st i ⊥).unique (by rw [Obj.Sub.dim_bot];exact HasSt.zero)
  wt_mono:=by
    rintro i _ _ ⟨U,rfl⟩ ⟨V,rfl⟩ h
    exact ((st i U).le (st i V)).mpr (dim_le h)
  wt_val:=by
    rintro i _ _ ⟨U,rfl⟩ ⟨V,rfl⟩
    rw [← sg_inf, ← sg_sup]
    exact ((st i (U⊓V)).add (st i (U⊔V))).unique
      (by rw [U.dim_inf_add_sup];exact (st i U).add (st i V))
  adm_map:=by rintro _ _ _ _ ⟨f,rfl⟩ ⟨U,rfl⟩;exact ⟨_,sg_image f U⟩
  adm_comap:=by
    rintro _ _ _ _ ⟨f,rfl⟩ ⟨V,rfl⟩
    exact ⟨f.preimage V,by ext;simp⟩
  wt_map:=by
    rintro i j _ _ ⟨f,rfl⟩ ⟨U,rfl⟩
    rw [← sg_image, ← sg_ker, ← sg_inf]
    exact ((st j (f.image U)).add (st i (U⊓f.ker))).unique
      (by rw [add_comm,f.dim_inf_ker_add_image];exact st i U)
  has:=by
    obtain ⟨X⟩ := ‹Nonempty C.Obj›
    exact ⟨⟨(⊥ : X.Sub).obj,by rw [Obj.Sub.dim_obj,Obj.Sub.dim_bot];(exact Grow.zero _)⟩⟩
  sub:=by
    rintro i _ ⟨U,rfl⟩
    refine ⟨⟨U.obj,by rw [U.dim_obj];exact finite i U⟩,
      arrow U.inc,⟨_,rfl⟩,(fun _ _ h=>U.inc_injective h), ?_⟩
    calc (arrow U.inc).range=sg U.inc.range:=by ext;simp [Hom.mem_range, -Obj.Sub.inc_range]
         _=sg U:=by rw [U.inc_range]
  quo:=by
    rintro i _ ⟨U,rfl⟩
    refine ⟨⟨U.quo,by rw [U.dim_quo];exact Grow.boundedBy i.bound (sub_nonneg.mpr U.dim_le) (sub_le_self _ U.dim_nonneg)⟩,
      arrow U.proj,⟨_,rfl⟩,(fun _=>U.proj_surjective _), ?_⟩
    rw [← sg_ker,U.proj_ker]
  prod i j:=by
    refine ⟨⟨(HX.Obj.prod i.X j.X),by rw [HX.Obj.dim_prod];(exact Grow.add i.bound j.bound)⟩,
      arrow (Hom.fst _ _),⟨_,rfl⟩,
      arrow (Hom.snd _ _),⟨_,rfl⟩,
      arrow (Hom.inl _ _),⟨_,rfl⟩,
      arrow (Hom.inr _ _),⟨_,rfl⟩,
      ?_, ?_⟩
    · intros;simp
    · intro;dsimp [carrier];apply HX.Obj.El.ext <;> simp
def raw:Cold C (present C).stage where
  mark X h:=((present C).obj ⟨X,h⟩).mark
  hom {X Y} h k f:=(present C).hom (i:=⟨X,h⟩) (j:=⟨Y,k⟩)
    (f:=arrow f) ⟨_,rfl⟩
  lifts {X} _ w:=by
    obtain ⟨U,h⟩:w.sg∈Set.range sg:=w.adm
    exact ⟨U,fun z=>show z∈w.sg↔_ from by rw [← h];rfl⟩
  cuts {X} h U:=⟨⟨sg U,⟨_,rfl⟩⟩,st ⟨X,h⟩ U,fun _=>Iff.rfl⟩
end Realize
namespace Cold
def Covers {D:Stage} (P:Cold C D):Prop :=
  ∀ x, ∃ X,Nonempty (P.Link X x)
lemma Covers.bounded {D:Stage} {P:Cold C D} (h:P.Covers):D.Bounded:=by
  refine ⟨{ X:C.Obj // (Grow 2 X.dim 1) },fun X=>P.obj X X.property,fun x => ?_⟩
  obtain ⟨X,⟨l⟩⟩:=h x
  exact ⟨⟨X,l.finite⟩,⟨l.iso.symm⟩⟩
lemma exists_cover (C:HX G κ) [Nonempty C.Obj] :
    ∃ (D:Stage) (P:Cold C D),P.Covers:=by
  refine ⟨_,Realize.raw,fun x => ?_⟩
  obtain ⟨i,⟨e⟩⟩:=(Realize.present C).cover x
  exact ⟨i.X,⟨⟨i.bound,e⟩⟩⟩
end OAI.NumberTheory.RFS.RC.Cold
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj
namespace Portal
variable {G:Scale} {κH:HX.Sig G} {H:HX G κH} {X Y Z X' Y' Z':H.Obj}
  {s:Obs G}
variable [H.Rolls] {B:G.R}
structure Valid (P:Portal X X') (B:G.R):Prop where
  injective:P.i.Injective
  suffix_le:X.rollIm B≤P.lattice
  surjective:P.j.Surjective
  ker:P.j.ker=P.src.rollIm B
namespace Valid
variable {P:Portal X X'} (h:P.Valid B)
include h
lemma image_ker:P.i.image P.j.ker=P.lattice.roll B:=by
  rw [h.ker,Hom.image_rollIm]
lemma dim_roll_send (U:X.Sub) (t:G.R) :
    ((P.send U).roll t).dim=((P.cross U).roll t).leak (P.lattice.roll B):=by
  rw [send, ← Hom.image_roll, ← Sub.leak_bot,Hom.leak_image,
    ← P.image_preimage, ← Hom.image_roll, ← h.image_ker,Hom.leak_image,
    h.injective.preimage_image]
  rfl
variable {U:X.Sub} {t m n:G.R}
lemma ker_le (x:X.Free (2*B) n) (ht:t≤B) :
    X.rollKer t≤P.lattice:=by
  rw [x.ker]
  exact (X.rollIm_anti (by linarith:B≤2*B - t)).trans h.suffix_le
variable (x:X.Free (2*B) n) (u:U.Free (2*B) m)
include x u
lemma roll_cross (ht:t≤B) :
    (P.cross U).roll t=U⊓P.lattice.roll t:=by
  have e:=U.roll_inf_back (P.lattice.roll t) t
  rw [P.lattice.back_roll,sup_eq_right.mpr (h.ker_le x ht),
    ← u.inf_rollIm x,inf_assoc,inf_of_le_right (P.lattice.roll_le_rollIm t)] at e
  exact e
lemma dim_roll_cross (ht:t≤B) :
    ((P.cross U).roll t).dim=(P.cross U).dim - max t 0*m:=by
  rw [Sub.dim_roll,cross,inf_assoc,inf_of_le_right (h.ker_le x ht),
    ← Sub.depth_ker,u.depth]
  rw [min_eq_left (by bound [x.nonneg])]
lemma free_send:(P.send U).Free B m:=by
  have nB:0≤B:=by linarith [x.nonneg]
  refine ⟨nB,fun t => ?_⟩
  rw [h.dim_roll_send,Sub.leak]
  rcases le_total t B with ht|ht
  · have e:(P.cross U).roll t⊓P.lattice.roll B=(P.cross U).roll B:=by
      rw [h.roll_cross x u ht,h.roll_cross x u le_rfl,
        inf_assoc,inf_of_le_right (P.lattice.roll_anti ht)]
    rw [e,h.dim_roll_cross x u ht,h.dim_roll_cross x u le_rfl]
    grind
  · rw [inf_of_le_left
      ((Sub.roll_mono t (show P.cross U≤P.lattice from inf_le_right)).trans
        (P.lattice.roll_anti ht))]
    grind
end Valid
lemma Maps.leak_range {P:Portal X X'} {Q:Portal X Y'} {g}
    (hg:Q.Maps P (Hom.id X) g)
    (hp:P.Valid B) (hq:Q.Valid B)
    (U:X.Sub) :
    (P.send U).leak g.range=(P.cross U).dim - (Q.cross U).dim:=by
  have ident (V:X.Sub):(Hom.id X).image V=V:=by apply HX.Obj.Sub.ext;intro x;simp [Hom.mem_image]
  have hqp:Q.lattice≤P.lattice:=by
    simpa [ident] using hg.lattice
  have er:g.range=P.send Q.lattice:=by
    have e:=hg.send_image hp.injective (Q.cross ⊤) inf_le_right
    rw [Q.send_cross,Q.send_top hq.surjective] at e
    simpa [cross,ident] using e.symm
  have hker:P.i.image P.j.ker≤Q.lattice:=by
    rw [hp.image_ker]
    exact (P.lattice.roll_le_rollIm B).trans hq.suffix_le
  rw [er,P.leak_send_eq U _ hker,Sub.leak,cross,inf_assoc,
    inf_of_le_right hqp]
  rfl
end Portal
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {A B D:κC.Wire} {X Y Z:C.Obj}
namespace Yard
structure Gate {κC:HX.Sig G} (C:HX G κC) (A:κC.Wire) where
  num:C.Zone A
  den:C.Zone A
  le:den≤num
namespace Gate
abbrev obj (s:Gate C A):C.Obj:=⟨A,s.num,s.den,s.le⟩
abbrev ofObj (X:C.Obj):Gate C X.wire:=⟨X.num,X.den,X.le⟩
instance:Law (Gate C A) (lawSpace C.Obj):=Law.pull obj
instance:AllLegal (Gate C A):=⟨fun s=>legal_all s.obj⟩
lemma legal_obj:Legal (@obj G _ C):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun I bR1 s hs => ?_;let A:=fun j=>bX0 (bR1 j);have hA:Plot A:=(bH0.reindex bR1)
  exact hs
lemma legal_ofObj:Legal (@ofObj G _ C):=by
  refine legal_fun fun I A hA => ?_
  exact hA
end Gate
structure Stage (A:κC.Wire) (X:C.Obj) where
  gate:Gate C A
  proj:(HX.Hom gate.obj X)
namespace Stage
variable (s:Stage A X)
abbrev space {κC:HX.Sig G} (C:HX G κC):=(lawSpace C.Obj).prod C.zoneSpace
instance:Law (Stage A X) (space C) :=
  Law.pull (β:=Σ g:Gate C A,(HX.Hom g.obj X)) (fun s=>⟨s.gate,s.proj⟩)
instance:AllLegal (Stage A X) :=
  ⟨fun s I=>⟨legal_all s.gate I,legal_all s.proj I⟩⟩
lemma legal_mk:Legal (@mk G _ C):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun _ bR2 bX2 bH2=>plot_fun fun I bR3 p hp => ?_;let A:=fun j=>bX0 (bR1 (bR2 (bR3 j)));have hA:Plot A:=(((bH0.reindex bR1).reindex bR2).reindex bR3);let X:=fun j=>bX1 (bR2 (bR3 j));have hX:Plot X:=((bH1.reindex bR2).reindex bR3);let g:=fun j=>bX2 (bR3 j);have hg:Plot g:=(bH2.reindex bR3)
  exact ⟨hg,hp⟩
lemma legal_gate:Legal (@gate G _ C):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun I bR2 t ht => ?_;let A:=fun j=>bX0 (bR1 (bR2 j));have hA:Plot A:=((bH0.reindex bR1).reindex bR2);let X:=fun j=>bX1 (bR2 j);have hX:Plot X:=(bH1.reindex bR2)
  exact ht.1
lemma legal_proj:Legal (@proj G _ C):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun I bR2 t ht => ?_;let A:=fun j=>bX0 (bR1 (bR2 j));have hA:Plot A:=((bH0.reindex bR1).reindex bR2);let X:=fun j=>bX1 (bR2 j);have hX:Plot X:=(bH1.reindex bR2)
  exact ht.2
abbrev src:C.Obj:=s.gate.obj
abbrev Good:Prop:=s.proj.Surjective
abbrev ofProj (X:C.Obj) {Y:C.Obj} (f:(HX.Hom X Y)):Stage X.wire Y :=
  ⟨.ofObj X,f⟩
def pull (U:X.Sub):C.Zone A:=(s.proj.preimage U).zone
def send (R:C.Zone A):X.Sub:=s.proj.image (s.src.hull R)
lemma legal_src:Legal (@src G _ C):=by unfold src;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Gate.legal_obj J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (legal_gate J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)
lemma legal_ofProj:Legal (@ofProj G _ C):=by unfold ofProj;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) (Plot.app (Gate.legal_ofObj J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) ‹Plot x_2›
lemma legal_pull:Legal (@pull G _ C):=by unfold pull;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Sub.legal_zone J_3) (Plot.app (Plot.app (Gate.legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_gate J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_3) (Plot.app (Plot.app (Gate.legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_gate J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_proj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)
lemma legal_send:Legal (@send G _ C):=by unfold send;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>plot_fun fun J_2 r_1 x_2 a=>plot_fun fun J_3 r_2 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.app (Gate.legal_obj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (legal_gate J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_proj J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (legal_hull J_3) (Plot.app (Plot.app (Plot.app (legal_src J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)
lemma pull_top:s.pull ⊤ = s.src.num:=by simp [pull]
lemma pull_bot:s.pull ⊥ = s.proj.ker.zone:=rfl
lemma pull_mono:Monotone s.pull:=fun _ _ h=>Sub.zone_le.mpr (s.proj.preimage_mono h)
lemma pull_send {R:C.Zone A} (hl:s.pull ⊥ ≤ R) (hu:R ≤ s.pull ⊤) :
    s.pull (s.send R)=R:=by
  rw [s.pull_top] at hu
  rw [s.pull_bot] at hl
  rw [pull,send,Hom.preimage_image,Sub.zone_sup]
  change _⊔(R⊓s.src.num⊔s.src.den)=_
  rw [inf_of_le_left hu,sup_of_le_left (s.proj.ker.lo.trans hl),sup_of_le_right hl]
variable {s}
namespace Good
lemma le (h:s.Good) {U V} (hu:s.pull U ≤ s.pull V):U≤V:=by
  rw [← h.image_preimage U, ← h.image_preimage V]
  exact s.proj.image_mono (Sub.zone_le.mp hu)
lemma inj (h:s.Good):Function.Injective s.pull :=
  fun _ _ e=>le_antisymm (h.le e.le) (h.le e.ge)
lemma dim (h:s.Good) (U:X.Sub) :
    (s.pull U).dim - (s.pull ⊥).dim=U.dim:=by
  have e:(s.pull U).leak (s.pull ⊥)=U.leak ⊥ := by
    unfold pull;rw [Sub.leak_zone,h.leak_preimage]
  rwa [Zone.leak,inf_of_le_right (s.pull_mono bot_le),Sub.leak_bot] at e
end Good
structure Maps (s:Stage A X) (t:Stage B Y) (F:κC.Arr A B) (f:(HX.Hom X Y)):Prop where
  desc:Descends s.src t.src F
  square:t.proj.comp desc.hom=f.comp s.proj
variable {t:Stage B Y} {v:Stage D Z} {F:κC.Arr A B} {f:(HX.Hom X Y)}
lemma maps_id (s:Stage A X):s.Maps s (Knobs.id A) (Hom.id X) :=
  ⟨.id _,by rw [← Hom.id];apply HX.Hom.ext;intro x;simp⟩
lemma maps_zero (s:Stage A X) (t:Stage B Y):s.Maps t 0 0 :=
  ⟨.zero .., by change t.proj.comp 0=_;apply HX.Hom.ext;intro x;simp⟩
namespace Maps
lemma eval (h:s.Maps t F f) {o} (x:s.src.El o) :
    t.proj (h.desc.hom x)=f (s.proj x):=by simpa using Hom.congr h.square x
lemma add (h:s.Maps t F f) {P g} (k:s.Maps t P g) :
    s.Maps t (F+P) (f+g):=by
  refine ⟨h.desc.add k.desc, ?_⟩
  apply HX.Hom.ext;intro x
  simp [← h.eval x, ← k.eval x, ← Hom.apply_add]
  congr 1
  induction x using El.ind
  rw [Descends.hom_view,Descends.hom_view,Descends.hom_view,add_view,view_eq,act_add_map]
  simp
lemma neg (h:s.Maps t F f):s.Maps t (-F) (-f):=by
  refine ⟨h.desc.neg, ?_⟩
  apply HX.Hom.ext;intro x
  rw [Hom.comp_apply,Hom.comp_apply,Hom.neg_apply, ← h.eval x, ← Hom.apply_neg]
  congr 1
  induction x using El.ind
  rw [Descends.hom_view,Descends.hom_view,neg_view,view_eq]
  simp
lemma comp {P g} (k:t.Maps v P g) (h:s.Maps t F f) :
    s.Maps v (P.comp F) (g.comp f):=by
  refine ⟨k.desc.comp h.desc, ?_⟩
  apply HX.Hom.ext;intro x
  rw [Hom.comp_apply,Descends.hom_apply,k.desc.comp_act h.desc,
    ← Descends.hom_apply, ← Descends.hom_apply,k.eval,h.eval]
  simp
lemma stop (h:s.Maps t F f) (U:X.Sub) (V:Y.Sub) :
    s.pull (f.stop U V)=(s.pull U).whereIn F (t.pull V):=by
  have e:s.proj.preimage (f.stop U V) =
      s.proj.preimage U⊓h.desc.hom.preimage (t.proj.preimage V):=by
    apply HX.Obj.Sub.ext;intro x;simp [h.eval]
  unfold pull
  rw [e,Sub.zone_inf,h.desc.zone_preimage]
  apply HX.Zone.ext;intro x
  simp only [Zone.mem_inf,Zone.mem_whereIn]
  exact ⟨fun ⟨u,_,v⟩=>⟨u,v⟩,fun ⟨u,v⟩=>⟨u,(s.proj.preimage U).hi u,v⟩⟩
lemma leak (h:s.Maps t F f) (hs:s.Good) (U:X.Sub) (V:Y.Sub) :
    (f.image U).leak V=((s.pull U).image F).leak (t.pull V):=by
  rw [f.leak_image]
  change U.dim - (f.stop U V).dim=_
  rw [← hs.dim, ← hs.dim (f.stop U V),h.stop,Zone.dim_whereIn]
  ring
lemma carries (h:s.Maps t F f) (hs:s.Good) (U:X.Sub) (V:Y.Sub) :
    (s.pull U).image F≤t.pull V↔f.image U≤V:=by
  rw [← Zone.leak_eq_zero, ← Sub.leak_eq_zero,h.leak hs]
lemma pass (h:s.Maps t F f) (hs:s.Good) (ht:t.Good) (U:X.Sub) (V:Y.Sub) :
    t.pull (f.pass U V)=(s.pull U).image F⊔t.pull V:=by
  symm
  apply Zone.eq_of_le_of_dim_ge
  · exact sup_le ((h.carries hs ..).mpr le_sup_left) (t.pull_mono le_sup_right)
  · have e:=h.leak hs U V
    rw [Sub.leak_eq,Zone.leak_eq] at e
    change (f.pass U V).dim - _=_ at e
    linarith [ht.dim V,ht.dim (f.pass U V)]
end Maps
end Stage
end Yard
end OAI.NumberTheory.RankCircuits.Square
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Build
open Computable
variable (T:Ops)
def mult (s:Input) (P:PtCode) (m:ℕ):PtCode :=
  Nat.rec none (fun _ Q=>T.plus s Q P) m
def uniq (l:A) (ps:List PtCode):Bool×List PtCode :=
  ps.foldr (fun x t=>(!t.2.any (eqPt l x) && t.1,x::t.2)) (true,[])
def checkPoints (s:Input) (m:ℕ) (ps:List PtCode) :=
  ps.length == m^2 && (uniq s.1 ps).1 &&
    ps.all (fun P=>Ops.onCurve s P && eqPt s.1 (mult T s P m) none)
section C
variable {X:Type} [Primcodable X] {s:X→Input} {p:X→PtCode} {m:X→ℕ}
    {l:X→A} {ps:X→List PtCode}
lemma multC (hs:Computable s) (hp:Computable p) (hm:Computable m) :
    Computable fun x=>mult T (s x) (p x) (m x) :=
  Computable.nat_rec hm (const none)
    (T.plusC.comp ((hs.comp fst).pair ((snd.comp snd).pair (hp.comp fst)))).to₂
lemma uniqC (hl:Computable l) (hp:Computable ps) :
    Computable fun x=>uniq (l x) (ps x):=by
  have h:Computable fun x:X×PtCode×Bool×List PtCode =>
      (x.2.2.2.any (eqPt (l x.1) x.2.1)) :=
    anyC (snd.comp (snd.comp snd)) (eqPtC.comp
      ((hl.comp (fst.comp fst)).pair ((fst.comp (snd.comp fst)).pair snd))).to₂
  exact foldC hp (const (true,[])) (((Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp h) (fst.comp (snd.comp snd)))).pair
    (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))).to₂
lemma checkPointsC (hs:Computable s) (hm:Computable m) (hp:Computable ps) :
    Computable fun x=>checkPoints T (s x) (m x) (ps x):=by
  have a:=hs.comp (fst (β:=PtCode))
  have b:=multC T a snd (hm.comp fst)
  have c:=allC hp (Primrec.and.to_comp.comp (Ops.onCurveC a snd)
    (eqPtC.comp ((fst.comp a).pair (b.pair (const none))))).to₂
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.beq.to_comp.comp (list_length.comp hp) (expC.comp hm (const 2)))
    (fst.comp (uniqC (fst.comp hs) hp))) c
end C
variable {T} {F:Type} [Field F] {v:A→F} {s:Input}
    {W:Affine F}
lemma decode_mult (h:T.Models s.1 v) (hw:curve v s=W)
    {P:PtCode} {Y:W.Point} (hy:decodePt v P=coords Y) (m:ℕ) :
    decodePt v (mult T s P m)=coords (m•Y):=by
  induction m with
  | zero=>rw [zero_smul];rfl
  | succ m ih =>
    rw [succ_nsmul]
    exact h.plus hw ih hy
lemma uniq_spec {l:A} (h:T.Models l v) (ps:List PtCode) :
    ((uniq l ps).1=true↔(ps.map (decodePt v)).Nodup)∧(uniq l ps).2=ps:=by
  induction ps with
  | nil=>simp [uniq]
  | cons x ps ih =>
    change ((!((uniq l ps).2.any (eqPt l x)) && (uniq l ps).1)=true↔_) ∧
      x :: (uniq l ps).2=_
    simp only [ih.2,Bool.and_eq_true,ih.1,List.map_cons,List.nodup_cons,List.mem_map]
    simp [Bool.eq_false_iff,List.any_eq_true,h.point]
    exact fun _=>forall_congr' fun y=>forall_congr' fun _=>not_congr eq_comm
variable {K:Type} [Field K] [NumberField K] {E:WeierstrassCurve K} [E.IsElliptic]
    {u:A→L K} {m:ℕ}
def covered (E:WeierstrassCurve K) (m:ℕ) (u:A→L K) (ps:List PtCode) :=
  ∃ ts:List (B E),ts.Nodup∧(∀ Q,Q∈ts↔m•Q=0) ∧
    ps.map (decodePt u)=ts.map coords
omit [NumberField K] in
lemma points_spec (h:T.Models s.1 u) (hw:curve u s=E.toAffine.baseChange (L K))
    (ps:List PtCode) :
    checkPoints T s m ps=true ↔
      (ps.length=m^2∧(ps.map (decodePt u)).Nodup) ∧
      ∀ P∈ps, ∃ Y:B E,decodePt u P=coords Y∧m•Y=0:=by
  have:(E.toAffine.baseChange (L K)).IsElliptic:=by change (E.map (algebraMap K (L K))).IsElliptic;infer_instance
  simp only [checkPoints,Bool.and_eq_true,beq_iff_eq,(uniq_spec h _).1,List.all_eq_true,
    h.on_curve hw,h.point]
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨hp,fun P hP => ?_⟩
    obtain ⟨⟨Y,hy⟩,hz⟩:=hq P hP
    exact ⟨Y,hy,coords_injective ((decode_mult h hw hy m).symm.trans hz)⟩
  rintro ⟨hp,hq⟩
  refine ⟨hp,fun P hP => ?_⟩
  obtain ⟨Y,hy,hz⟩:=hq P hP
  exact ⟨⟨Y,hy⟩,by rw [decode_mult h hw hy,hz];rfl⟩
lemma cover_points (h:T.Models s.1 u) (hw:curve u s=E.toAffine.baseChange (L K))
    (hm:2 ≤ m) {ps:List PtCode} (hc:checkPoints T s m ps=true) :
    covered E m u ps:=by
  obtain ⟨⟨hl,hn⟩,hp⟩:=(points_spec h hw ps).mp hc
  let U:=tors E m
  let f:U→_:=fun Q=>coords Q.val
  obtain ⟨ts,ht⟩:=list_witness f (ps.map (decodePt u)) (by
    intro y hy
    obtain ⟨P,hP,rfl⟩:=List.mem_map.mp hy
    obtain ⟨Y,hY,h0⟩:=hp P hP
    exact ⟨⟨Y,h0⟩,hY.symm⟩)
  have ht':(ts.map (fun t=>t.val)).map coords=ps.map (decodePt u):=by
    rw [List.map_map];exact ht
  rw [← ht',(List.nodup_map_iff coords_injective)] at hn
  have hn':ts.Nodup:=(List.nodup_map_iff (f:=(fun x:U=>x.val)) Subtype.val_injective).mp hn
  have:Finite U:=(Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
  let:Fintype U:=Fintype.ofFinite _
  have hu:ts.toFinset=Finset.univ:=by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hn',← Nat.card_eq_fintype_card,
      show Nat.card U=m^2 from (Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).2]
    have le:=congrArg List.length ht
    simpa [hl] using le
  refine ⟨_,hn,fun Q => ?_,ht'.symm⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨t,_,rfl⟩
    exact t.property
  intro hQ
  exact ⟨⟨Q,hQ⟩,List.mem_toFinset.mp (by rw [hu];exact Finset.mem_univ _),rfl⟩
lemma points_exist (h:T.Models s.1 u) (hw:curve u s=E.toAffine.baseChange (L K))
    (hm:2 ≤ m) (hf:∀ Q:tors E m, ∃ P,decodePt u P=coords Q.val) :
    ∃ ps,checkPoints T s m ps=true:=by
  let U:=tors E m
  have:Finite U:=(Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
  let:Fintype U:=Fintype.ofFinite _
  let ts:=(Finset.univ:Finset U).toList
  let f:U→_:=fun Q=>coords Q.val
  obtain ⟨ps,hp⟩:=list_witness (decodePt u) (ts.map f) (by
    intro y hy
    obtain ⟨Q,_,rfl⟩:=List.mem_map.mp hy
    exact hf Q)
  refine ⟨ps,(points_spec h hw ps).mpr ⟨⟨?_,?_⟩,?_⟩⟩
  · have hlen:=congrArg List.length hp
    simpa [ts,← Nat.card_eq_fintype_card,show Nat.card U=m^2 from
      (Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).2] using hlen
  · rw [hp]
    exact List.Nodup.map (show Function.Injective f from coords_injective.comp Subtype.val_injective)
      (Finset.nodup_toList _)
  intro P hP
  have ht:decodePt u P∈ts.map f:=hp ▸ (List.mem_map_of_mem hP)
  obtain ⟨t,_,ht⟩:=List.mem_map.mp ht
  exact ⟨t.val,ht.symm,t.property⟩
end Build
end
end PRank
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Flag
variable (X Y Z:V.Flag)
lemma norm_nonneg:0≤X.norm:=X.finePt.norm_nonneg
lemma norm_triangle:X.norm≤X.d Y+Y.norm:=by simpa only [d_zero] using X.d_triangle Y 0
lemma d_plus:(X+Z).d (Y+Z)≤X.d Y:=by simpa using X.d_add Y Z Z
lemma absorb_norm:(X+Y).norm^2=X.norm^2+Y.norm^2+2*X.pair Y:=by
  unfold Flag.norm;rw [finePt_add,Arena.Pt.norm_add_sq,pair_finePt]
lemma peak:X.pair X=X.norm^2:=by rw [←pair_finePt,Arena.Pt.pair_self]
lemma metric_cos:X.d Y^2=X.norm^2+Y.norm^2 - 2*X.pair Y:=by
  rw [d_sq_pair,peak,peak]
lemma pair_lip : |X.pair Z - Y.pair Z| ≤ X.d Y*Z.norm:=by
  rw [←pair_finePt,←pair_finePt]
  exact X.finePt.abs_pair_sub Y.finePt Z.finePt
lemma pair_CS : |X.pair Y| ≤ X.norm*Y.norm:=by
  rw [←pair_finePt]
  exact X.finePt.abs_pair Y.finePt
lemma pair_add:X.pair Y+X.pair Z≤X.pair (Y+Z):=by
  simpa only [pair_comm _ X] using Y.pair_superadd Z X
lemma norm_box {X:V.Flag} {b} (h:X.box b) (m:G.Mod b:=by assumption) :
    X.norm^2≤(G.res b)^2*V.dim :=
  by simpa using (h.finePt m).norm_sq
lemma norm_unit {X:V.Flag} (h:X.Within 0 1):X.norm^2≤V.dim:=by
  have b:X.box 1:=h.mono (by norm_num) le_rfl
  simpa using norm_box b G.mod_one
variable {X}
def ringBack (p m X:V.Flag):V.Flag:=X+p+m
def energy (p m X:V.Flag):G.R:=X.d (ringBack p m X)^2
def width (p m X:V.Flag):G.R := - X.pair p - X.pair m
lemma legal_ringBack:Legal (@ringBack G kx C):=by unfold ringBack;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Flag.legal_add w13) (((w4.reindex w6).reindex w10).reindex w14)) (Plot.app (Plot.app (Plot.app (Flag.legal_add w13) (((w4.reindex w6).reindex w10).reindex w14)) w16) ((w8.reindex w10).reindex w14))) (w12.reindex w14)))))))))))
lemma legal_energy:Legal (@energy G kx C):=by unfold energy;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Scale.legal_pow _ w13) (Plot.app (Plot.app (Plot.app (legal_d w13) (((w4.reindex w6).reindex w10).reindex w14)) w16) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ringBack w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14)) w16))))))))))))
lemma legal_width:Legal (@width G kx C):=by unfold width;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Scale.legal_sub w13) (Plot.app (Scale.legal_neg w13) (Plot.app (Plot.app (Plot.app (legal_pair w13) (((w4.reindex w6).reindex w10).reindex w14)) w16) ((w8.reindex w10).reindex w14)))) (Plot.app (Plot.app (Plot.app (legal_pair w13) (((w4.reindex w6).reindex w10).reindex w14)) w16) (w12.reindex w14))))))))))))
def Axis (p m:V.Flag):Prop:=p+m=0
namespace Axis
variable {p m:V.Flag} (h:Axis p m)
include h
lemma add:p+m=0:=h
lemma symm:Axis m p:=(m.plus_comm p).trans h
lemma return_zero:ringBack p m 0=0:=by rw [ringBack,zero_plus,h.add]
lemma return_const (a ma):ringBack p m (V.const a ma)=V.const a ma:=by
  rw [ringBack,plus_comm _ p,plus_const,shift_add,h.add,zero_shift]
lemma within (w:X.Within 0 1):(ringBack p m X).Within 0 1:=by
  rw [within_iff (V:=V) _ 0 1 G.mod_zero G.mod_one] at w ⊢
  constructor
  · rw [←h.return_const];exact add_mono (add_mono w.1 le_rfl) le_rfl
  · rw [←h.return_const];exact add_mono (add_mono w.2 le_rfl) le_rfl
variable (X)
lemma tr:(ringBack p m X).tr=X.tr:=by
  rw [ringBack,tr_add,tr_add,add_assoc,←tr_add,h.add,tr_zero,add_zero]
omit h in
lemma contraction:(ringBack p m X).d (ringBack p m Y)≤X.d Y :=
  (d_plus ..).trans (d_plus ..)
lemma norm:(ringBack p m X).norm≤X.norm:=by
  simpa only [h.return_zero,d_zero] using contraction (p:=p) (m:=m) X 0
private lemma norm_le:p.norm ≤ m.norm:=by
  have z:=d_plus (0:V.Flag) m p
  rwa [zero_plus,h.symm.add,d_zero,d_comm,d_zero] at z
lemma norm_eq:p.norm=m.norm:=le_antisymm h.norm_le h.symm.norm_le
lemma rebate :
    - X.pair p - (X.norm^2 - (ringBack p m X).norm^2)/2 ≤
      (ringBack p m X).pair m:=by
  have t:=pair_superadd (X+p) m m
  rw [peak] at t
  rw [ringBack,absorb_norm,absorb_norm,h.norm_eq]
  linarith only [t]
lemma energy_le:energy p m X≤2*width p m X:=by
  rw [energy,metric_cos,width]
  have t:=pair_add X (X+p) m
  have s:=pair_add X X p
  rw [peak] at s
  have b:=pow_le_pow_left₀ (norm_nonneg _) (h.norm X) 2
  unfold ringBack at *
  linarith only [t,s,b]
lemma width_nonneg:0≤width p m X:=by
  have t:=h.energy_le X
  rw [energy] at t
  linarith only [t,sq_nonneg (X.d (ringBack p m X))]
lemma width_le :
    width p m X≤X.d (ringBack p m X)*(p.norm+X.norm):=by
  let B:=ringBack p m X
  have k:=(abs_le.mp (pair_lip X B m)).1
  rw [width,h.norm_eq]
  linarith only [h.rebate X,k,mul_le_mul_of_nonneg_right
    (norm_triangle X B) (norm_nonneg X),sq_nonneg (X.norm - B.norm)]
lemma improves (flat:Y+m+p=Y) :
    X.pair Y≤(ringBack p m X).pair Y:=by
  have l:=d_plus (Y+m) (0:V.Flag) p
  rw [flat,zero_plus,d_zero] at l
  have z:=pow_le_pow_left₀ (Y.d_nonneg p) l 2
  rw [metric_cos,absorb_norm,h.norm_eq,Y.pair_comm,pair_comm Y] at z
  rw [ringBack]
  linarith only [z,pair_superadd X p Y,pair_superadd (X+p) m Y]
lemma weak :
    energy p m X≤8*X.d Y^2+8*width p m Y:=by
  let B:=ringBack p m
  have d:X.d (B X)≤2*X.d Y+Y.d (B Y):=by
    linarith only [X.d_triangle Y (B X),Y.d_triangle (B Y) (B X),
      show (B Y).d (B X)≤Y.d X from contraction ..,Y.d_comm X]
  apply (pow_le_pow_left₀ (X.d_nonneg _) d 2).trans
  have l:Y.d (B Y)^2≤2*width p m Y:=h.energy_le Y
  linarith only [sq_nonneg (2*X.d Y - Y.d (B Y)),l,h.width_nonneg Y]
end Axis
end OAI.NumberTheory.EllipticRank.SAM
end
section
section
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField Topology
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
variable {K:Type} [Field K] [NumberField K] (E:WeierstrassCurve K)
variable {H M:IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
variable {m q:ℕ}
abbrev res (H:IntermediateField K (L K)) [Normal K H]:G K →* GalH K H :=
  AlgEquiv.restrictNormalHom H
def rise (c:Cand E H q) (σ:G K):B E:=embed E H.val (c (res H σ)).val
lemma act_embed (σ:G K) (P:Pts E H) :
    act E σ (embed E H.val P)=embed E H.val (Action E (res H σ) P):=by
  have hc:σ.toAlgHom.comp H.val=H.val.comp (res H σ).toAlgHom :=
    AlgHom.ext fun x=>(AlgEquiv.restrictNormalHom_apply H σ x).symm
  unfold act Action embed
  rw [Affine.Point.map_map,Affine.Point.map_map,hc]
lemma rise_coc {c:Cand E H q} (h:coc E c) (σ τ:G K) :
    rise E c (σ*τ)=rise E c σ+act E σ (rise E c τ):=by
  unfold rise
  rw [map_mul,h,map_add,act_embed]
lemma over_finite:Module.Finite K H :=
  Module.Finite.of_restrictScalars_finite ℚ K H
lemma continuous_res {X:Type} (f:GalH K H→X):IsLocallyConstant (fun σ=>f (res H σ)):=by
  have:=over_finite (K:=K) (H:=H)
  let b:=Module.finBasis K H
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have ha:∀ᶠ τ in 𝓝 σ, ∀ i,τ (b i:L K)=σ (b i:L K) :=
    eventually_all.mpr fun i=>ArithmeticFibre.constant_coord _ _
  filter_upwards [ha] with τ hτ
  apply congrArg f
  have eq:(res H τ).toLinearMap=(res H σ).toLinearMap:=by
    apply b.ext
    intro i
    exact Subtype.ext (((AlgEquiv.restrictNormalHom_apply H τ (b i)).trans (hτ i)).trans
      (AlgEquiv.restrictNormalHom_apply H σ (b i)).symm)
  exact AlgEquiv.ext fun x=>DFunLike.congr_fun eq x
variable [E.IsElliptic]
lemma finite_solution (d:SplitData E q M H) (hq:4≤q) {c:Cand E H q}
    (h:∀ᶠ n in u,trial E c n (IsIntegral ℤ)) (v:IntegralOrbit.Place K) :
    localSolution E (fun σ=>2•rise E c σ) (v.adicCompletion K):=by
  intro ι
  let V:=v.adicCompletion K
  obtain ⟨w,⟨φ⟩⟩:=IntegralOrbit.over_place (K:=ℚ) v
  let p:=Rat.HeightOneSpectrum.primesEquiv w
  have:Fact p.val.Prime:=⟨p.property⟩
  let j:ℚ_[p.val] →+* V :=
    φ.toRingHom.comp (Rat.HeightOneSpectrum.adicCompletion.padicEquiv w).symm.toAlgEquiv.toRingEquiv.toRingHom
  have:CharZero (L V):=charZero_of_injective_algebraMap (algebraMap K (L V)).injective
  obtain ⟨P,hP⟩:=pass_local E (ι.comp H.val) ((algebraMap V (L V)).comp j) hq d h
  refine ⟨2•P,fun τ σ hτσ => ?_⟩
  have ht:=hP (τ.restrictScalars K) (res H σ) (fun b=>(hτσ b).trans
    (congrArg ι (AlgEquiv.restrictNormalHom_apply H σ b).symm)) (fun a=>τ.commutes (j a))
  change Affine.Point.map (W':=E.toAffine) ι (2•embed E H.val _)=_
  rw [map_nsmul,map_nsmul,← smul_sub,embed,Affine.Point.map_map]
  exact congrArg (fun t=>2•t) ht
lemma doubled (d:SplitData E (2*m) M H) (hm:2 ≤ m) {c:Cand E H (2*m)}
    (hc:coc E c) (h:∀ᶠ n in u,trial E c n (IsIntegral ℤ)) :
    Z E (fun σ=>2•rise E c σ) ∧ ∀ σ,m•(2•rise E c σ)=0:=by
  refine ⟨⟨continuous_res (H:=H) (fun σ=>2•embed E H.val (c σ).val),?_,
    inf_solution E (rise_coc E hc),finite_solution E d (by omega) h⟩,?_⟩
  · intro σ τ;simp only [rise_coc E hc,map_nsmul];abel
  intro σ
  have hy:(2*m)•(c (res H σ)).val=0:=(c _).property
  rw [← mul_smul,mul_comm,rise,← map_nsmul,hy,map_zero]
end Witness
end
end PRank
end
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Witness
open Adic
namespace Residue
open Build Computable DoubleCoset
variable (T:Ops)
def related (l:A) (n:ℕ) (x y:A) :=
  T.integral l (mulA (minus x y) (T.inv l (numA (modulus n))))
def distinct (l:A) (n:ℕ) (xs:List A):Bool×List A :=
  xs.foldr (fun x t=>(!t.2.any (related T l n x) && t.1,x::t.2)) (true,[])
def test (l:A) (n:ℕ) (xs:List A) :=
  xs.all (T.integral l) && (distinct T l n xs).1 &&
    xs.length == (modulus n)^(T.deg l)
lemma relatedC {X:Type} [Primcodable X] {l x y:X→A} {n:X→ℕ}
    (hl:Computable l) (hn:Computable n) (hx:Computable x) (hy:Computable y) :
    Computable fun t=>related T (l t) (n t) (x t) (y t) :=
  T.integralC.comp hl (mulAC.comp (minusC.comp hx hy)
    (T.invC.comp hl (numAC.comp (modulusC.comp hn))))
lemma distinctC {X:Type} [Primcodable X] {l:X→A} {n:X→ℕ} {xs:X→List A}
    (hl:Computable l) (hn:Computable n) (hx:Computable xs) :
    Computable fun t=>distinct T (l t) (n t) (xs t):=by
  have h:Computable fun x:X×A×Bool×List A =>
      x.2.2.2.any (related T (l x.1) (n x.1) x.2.1) :=
    anyC (snd.comp (snd.comp snd)) (relatedC T (hl.comp (fst.comp fst))
      (hn.comp (fst.comp fst)) (fst.comp (snd.comp fst)) snd).to₂
  exact foldC hx (const (true,[])) (((Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp h) (fst.comp (snd.comp snd)))).pair
    (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))).to₂
lemma testC:Computable fun t:A×ℕ×List A=>test T t.1 t.2.1 t.2.2:=by
  have l:Computable fun t:A×ℕ×List A=>t.1:=fst
  have n:Computable fun t:A×ℕ×List A=>t.2.1:=fst.comp snd
  have xs:Computable fun t:A×ℕ×List A=>t.2.2:=snd.comp snd
  have e:=Primrec.and.to_comp.comp (allC xs (T.integralC.comp (l.comp fst) snd).to₂)
    (fst.comp (distinctC T l n xs))
  have h:=Primrec.and.to_comp.comp e (Primrec.beq.to_comp.comp (list_length.comp xs)
    (expC.comp (modulusC.comp n) (T.degC.comp l)))
  refine h.of_eq ?_
  intro u;simp only [test]
variable {H:Type} [Field H] [NumberField H] {β:H} {l:A} {n:ℕ} {T}
lemma related_iff (hb:valid β l) {x y:A} (hx:IsIntegral ℤ (val β x))
    (hy:IsIntegral ℤ (val β y)) :
    related T l n x y=true↔res n (val β x)=res n (val β y):=by
  rw [res_iff hx hy,related,T.integral_iff β hb,Close,val_mulA,T.inv_spec β hb,
    val_minus,numA,val_single,div_eq_mul_inv]
  simp
lemma distinct_iff (hb:valid β l) (xs:List A)
    (hi:∀ x∈xs,IsIntegral ℤ (val β x)) :
    ((distinct T l n xs).1=true↔(xs.map (res n ∘ val β)).Nodup) ∧
      (distinct T l n xs).2=xs:=by
  induction xs with
  | nil=>simp [distinct]
  | cons x xs ih =>
    have hx:=hi x List.mem_cons_self
    have hy:∀ y∈xs,IsIntegral ℤ (val β y) :=
      fun y h=>hi y (List.mem_cons_of_mem _ h)
    specialize ih hy
    change ((!((distinct T l n xs).2.any (related T l n x)) && (distinct T l n xs).1)=true↔_) ∧
      x :: (distinct T l n xs).2=_
    simp only [ih.2,Bool.and_eq_true,ih.1,List.map_cons,List.nodup_cons,List.mem_map]
    simp [Bool.eq_false_iff,List.any_eq_true,-Bool.not_eq_true]
    intro _
    exact forall_congr' fun y=>forall_congr' fun h =>
      not_congr ((related_iff hb hx (hy y h)).trans eq_comm)
lemma test_iff (hb:valid β l) (xs:List A):test T l n xs=true ↔
    ((∀ x∈xs,IsIntegral ℤ (val β x))∧(xs.map (res n ∘ val β)).Nodup) ∧
    xs.length=Nat.card (Q H n):=by
  have he:T.deg l=Module.finrank ℚ H:=(T.deg_eq _).trans (RankPlane.dim_eq hb).symm
  simp only [test,Bool.and_eq_true,List.all_eq_true,T.integral_iff β hb,beq_iff_eq,he,q_card]
  exact and_congr_left' (and_congr_right fun h=>(distinct_iff hb xs h).1)
end Residue
end Witness
end
end PRank
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Flag
variable {X:C.Obj} {f:Hom X V} {F H:X.Flag}
lemma feed_within (f:Hom X V) (h:F.Within 0 1):(F.feed f 0).Within 0 1 where
  low t:=by simp [cut_zero,t]
  high t:=by simp [h.high t,cut_zero,not_le.mpr (zero_lt_one.trans t)]
lemma feed_moment (mono:f.Injective) (h:F.Within 0 1) (U:X.Sub) :
    (F.feed f 0).moment (f.image U)=F.moment U:=by
  unfold moment
  have l {T:C.Obj} (A:T.Sub):Legal (fun B:T.Sub=>(A⊓B).dim) :=
    legal_fun fun P _ h=>((Sub.legal_dim P).app (legal_auto T P)).app
      ((((Sub.legal_inf P).app (legal_auto T P)).app (legal_auto A P)).app h)
  rw [lift_layer _ _ (l _),lift_layer _ _ (l _)]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [density_val,density_val]
  simp only [cut_feed,cut_zero]
  split
  · simp [h.low ‹_›]
  · rw [sup_bot_eq,←f.image_inf_preimage,mono.preimage_image,mono.dim_image];simp
lemma feed_pair (mono:f.Injective) (h:F.Within 0 1) (k:H.Within 0 1) :
    (F.feed f 0).pair (H.feed f 0)=F.pair H:=by
  unfold pair
  have l {T:C.Obj} (A:T.Flag):Legal A.moment :=
    (legal_moment.app (legal_auto T)).app (legal_auto A)
  rw [lift_layer _ _ (l _),lift_layer _ _ (l _)]
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  rw [density_val,density_val]
  simp only [cut_feed,cut_zero]
  split
  · simp [h.low ‹_›]
  · simp [feed_moment mono k]
lemma feed_sq (mono:f.Injective) (h:F.Within 0 1) (k:H.Within 0 1) :
    (F.feed f 0).d (H.feed f 0)^2=F.d H^2:=by
  rw [d_sq_pair,d_sq_pair,feed_pair mono h h,feed_pair mono k k,feed_pair mono h k]
def Embeds (X V:C.Obj):=∃ f:Hom X V,f.Injective
lemma Embeds.trans {Y:C.Obj} (a:Embeds X Y) (b:Embeds Y V):Embeds X V :=
  let ⟨_,h⟩:=a;let ⟨_,k⟩:=b;⟨_,k.comp h⟩
lemma Embeds.dim (a:Embeds X V):X.dim≤V.dim :=
  let ⟨f,h⟩:=a;h.rank ▸ f.rank_le_right
variable {d:G.R} {I J:NSA.Obj.{0}}
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]
lemma Embeds.vol (a:Embeds X V) (m:(Grow d V.dim 1)):(Grow d X.dim 1):=by
  exact (Grow.of_abs_le (by
    rw [abs_of_nonneg X.dim_nonneg,abs_of_nonneg V.dim_nonneg]
    exact a.dim)).trans m
lemma Expands.base {p:Net I J} (e:Expands d V p) (a:Embeds X V):Expands d X p:=by
  obtain ⟨f,h⟩:=a
  intro F l v
  simpa only [variance,edge,feed_sq h (v _) (v _)] using
    e (fun i=>(F i).feed f 0) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_feed w1) (legal_auto X w1)) (legal_auto V w1)) (Plot.app (l w1) w4)) (legal_auto f w1)) (legal_auto _ w1)))))) (fun i=>feed_within f (v i))
end OAI.NumberTheory.EllipticRank.SAM
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Build
open IntegralOrbit
variable {K:Type} [Field K] [NumberField K] {M:IntermediateField K (L K)}
    [NumberField M] {b:M} {g:A} {E:WeierstrassCurve K}
    {P:PtCode} {Q:B E} {ps:List PtCode}
omit [NumberField K] in
lemma fix_point (h:decodePt (readH b) P=coords Q):Fix M Q:=by
  intro σ
  apply coords_injective
  have act:coords (ArithmeticFibre.act E (σ.restrictScalars K) Q) =
      (coords Q).map (fun x=>(σ x.1,σ x.2)):=by cases Q <;> rfl
  rw [act,← h]
  cases P with
  | none=>rfl
  | some p =>
    simp only [decodePt,Option.map_some,Option.some.injEq,Prod.mk.injEq]
    exact ⟨σ.commutes (val b _),σ.commutes (val b _)⟩
lemma lift_point (hb:valid b g) (h:Fix M Q):∃ P,decodePt (readH b) P=coords Q:=by
  have:IsAlgClosure M (L K):=closure M
  cases Q with
  | zero=>exact ⟨none,rfl⟩
  | some x y hp =>
    have hxy (σ:Gal(L K/M)):σ x=x∧σ y=y:=by
      have hh:some (σ x,σ y)=some (x,y) :=
        congrArg coords (h σ)
      exact Prod.mk.inj (Option.some.inj hh)
    obtain ⟨X,hx⟩:=fixed_scalar (fun σ=>(hxy σ).1)
    obtain ⟨Y,hy⟩:=fixed_scalar (fun σ=>(hxy σ).2)
    obtain ⟨u,hu⟩:=read_surj hb x (hx ▸ X.property)
    obtain ⟨v,hv⟩:=read_surj hb y (hy ▸ Y.property)
    exact ⟨some (u,v),by simp [decodePt,hu,hv,coords]⟩
lemma covered.code {m:ℕ} (hc:covered E m (readH b) ps) (hQ:m•Q=0) :
    ∃ P∈ps,decodePt (readH b) P=coords Q:=by
  obtain ⟨ts,_,hm,hps⟩:=hc
  apply List.mem_map.mp
  rw [hps]
  exact List.mem_map_of_mem ((hm Q).mpr hQ)
def xcode (P:PtCode):=(P.getD ([],[])).1
omit [NumberField K] in
lemma point_int {p:Place M} (h:decodePt (readH b) P=coords Q)
    (hq:Q≠0) (hi:p.valuation M (val b (xcode P))≤1) :
    IntegralAt M p Q:=by
  refine ⟨hq,val b (xcode P),?_,hi⟩
  cases Q with
  | zero=>exact (hq rfl).elim
  | some x y hp =>
    cases P with
    | none=>cases h
    | some P=>exact (Prod.mk.inj (Option.some.inj h)).1
lemma some_iff {F:Type} [Field F] {W:Affine F} {Y:W.Point} {u:A→F}
    (h:decodePt u P=coords Y):P.isSome=true↔Y≠0:=by
  cases P <;> cases Y <;> simp [decodePt,coords,Affine.Point.zero_def] at *
lemma val_one {F:Type} [Field F] [NumberField F] {p:Place F} {s:ℕ}
    (hp:(s:𝓞 F)∉p.asIdeal) {x:F} (hx:IsIntegral ℤ ((s:F)*x)) :
    p.valuation F x≤1:=by
  have h:p.valuation F ((s:F)*x)≤1:=p.valuation_le_one (⟨_,hx⟩:𝓞 F)
  have h1:=(p.valuation_eq_one_iff_notMem (K:=F)).mpr hp
  rw [map_natCast] at h1
  rwa [map_mul,h1,one_mul] at h
end Build
end
end PRank
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj
namespace Curve
class IsFree {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls] {t:Roof G}
    (W:Curve C H t):Prop where
  free_red {X X'} (a:W.Bundle X X') {p}:p∈t.primes →
    ∀ U,(a.red p U).Free (G.res t.bar) U.dim
end Curve
namespace Curve.Bundle
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
  {X Y Z R:C.Obj} {X' Y' Z' R':HPrime→H.Obj} {p:HPrime}
  {a:W.Bundle X X'} {b:W.Bundle Y Y'} {c:W.Bundle Z Z'} {e:W.Bundle R R'}
export IsFree (free_red)
variable [H.Rolls] [W.Sound] [W.IsFree]
lemma free (a:W.Bundle X X') (hp:p∈t.primes) :
    (X' p).Free (G.res t.bar) X.dim:=by
  simpa [a.red_top hp] using a.free_red hp ⊤
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
end
