import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_XTR_Lookup_Local
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P001
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P003
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P005
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P009
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P010
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P048
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P050
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P054
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P055
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P056
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Independence.Integration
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
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Real MeasureTheory
private lemma tent_meas {Ω:Type*} [MeasurableSpace Ω] {x y:Ω→ℝ}
    (hx:Measurable x) (hy:Measurable y) (r t:ℝ) :
    Measurable (fun z:ℝ×Ω=>min (exp ((z.1-x z.2)/r)) (exp ((y z.2-z.1)/t))):=by
  fun_prop
set_option maxRecDepth 8192 in
lemma tent_fubini (p:Param) {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] {x y:Ω→ℝ} (hx:Measurable x) (hy:Measurable y)
    (h:Integrable (fun ω=>exp (y ω - x ω)) μ) :
    Integrable (fun z => ∫ ω,tent p (x ω) (y ω) z ∂μ) ∧
    (∫ z, ∫ ω,tent p (x ω) (y ω) z ∂μ) = ∫ ω,exp (y ω - x ω) ∂μ:=by
  have ht:Integrable (fun z:ℝ×Ω=>tent p (x z.2) (y z.2) z.1) (volume.prod μ):=by
    refine (integrable_prod_iff' ?_).mpr ⟨.of_forall (fun ω=>integrable_tent p (x ω) (y ω)), ?_⟩
    · exact (tent_meas hx hy (ρ p) (θ p)).aestronglyMeasurable
    · simp only [Real.norm_of_nonneg (tent_nn ..),integral_tent]
      exact h
  refine ⟨ht.integral_prod_left,(integral_integral_swap (f:=fun z ω=>tent p (x ω) (y ω) z) ht).trans ?_⟩
  simp_rw [integral_tent]
set_option maxRecDepth 8192 in
def mix (p:Param) {X:Type*} [Flags X] (x y:X):X :=
  cadd (dil (ρ p) y) (dil (θ p) x)
section
variable (p:Param) {X:Type*} [Flags X] {S:Set X} {x y:X}
set_option maxRecDepth 8192 in
lemma mix_mem (hs:MaxFlat S) (hx:x∈S) (hy:y∈S):mix p x y∈S :=
  hs.flat.cadd_mem (hs.flat.dil_mem hy _) (hs.flat.dil_mem hx _)
set_option maxRecDepth 8192 in
lemma mix_ae (hs:MaxFlat S) {μ} (m:ScoreLaw S μ) (hx:x∈S) (hy:y∈S) :
    ∀ᵐ ω ∂μ,ω (mix p x y)=ρ p*ω y+θ p*ω x:=by
  filter_upwards [m.ae_cadd (hs.flat.dil_mem hy (ρ p)) (hs.flat.dil_mem hx (θ p)),
    m.ae_dil hy (ρ_pos p).le,m.ae_dil hx (θ_pos p).le] with ω h₁ h₂ h₃
  rw [mix,h₁,h₂,h₃]
end
namespace Lab
universe u
variable {p:Param} {ι:Type} [FlagTheory.{u}] {L:Type u} [RankLat L]
structure Covers (Y X:Lab p ι L):Prop where
  root:Y.x none=X.x none
  dom (i j:ι):X.x (some i)≤Y.x (some j)
variable [Fintype ι] {X Y:Lab p ι L}
set_option maxRecDepth 8192 in
lemma Covers.a (h:Y.Covers X):Y.game.a=X.game.a:=by
  rw [game_a,game_a,μ,μ,h.root]
variable [Nonempty ι]
set_option maxRecDepth 8192 in
lemma Covers.b (h:Y.Covers X) (i:ι) (I:Seg L) :
    I.d (X.μ (some i))≤I.d Y.game.b:=by
  rw [d_b]
  exact le_avg (fun j=>d_mass_mono (α_pos p i).le (X.cap _) (Y.cap _) (h.dom i j) I)
set_option maxRecDepth 8192 in
lemma Covers.value (h:Y.Covers X) (I:Seg L):X.game.value I≤Y.game.value I:=by
  refine X.game.value_mono I Y.game (fun J=>by rw [h.a]) (fun J => ?_)
  rw [d_b]
  exact avg_le_const fun i=>h.b i J
set_option maxRecDepth 8192 in
lemma Covers.guess (h:Y.Covers X) {I J:Seg L} {s:ℝ}
    (b:X.game.Band I s 0) (hJ:J≤I) (i:ι) :
    J.d (X.μ (some i))/N ι≤Y.game.value J/N ι^θ p +
      (X.game.obj 0 J.fst - X.game.obj 0 I.fst) :=
  b.guess (N_pos ι) _ (fun K=>(div_le_iff₀' (N_pos ι)).mpr (X.d_le_b i K))
    h.a (h.b i) hJ
omit [Fintype ι] [Nonempty ι] in
set_option maxHeartbeats 480000 in
set_option maxRecDepth 8192 in
lemma value_le_moment (g:Game p L) (x y:F L) (cx:Capped x) (cy:Capped y)
    (ha:g.a=mass (-(1/ρ p)) x) (hb:g.b=mass (1/θ p) y) :
    g.value ⊤ ≤ ∫ t,exp t ∂displ x y:=by
  obtain ⟨S,hs,hx,hy⟩:=exists_maxFlat_pair x y
  obtain ⟨μ,m⟩:=hs.scores
  have:=m.finite
  have hd:displ x y=μ.map (fun ω=>ω y - ω x):=by simp [m.map_diff hx hy]
  rw [hd,integral_map (by fun_prop) (by fun_prop)]
  have ex:Measurable (fun ω:F L→ℝ=>ω x):=by fun_prop
  have ey:Measurable (fun ω:F L→ℝ=>ω y):=by fun_prop
  obtain ⟨hi,he⟩:=tent_fubini p μ ex ey
    (m.int_two hs hx hy cx cy (f:=fun s t=>exp (t-s)) (by fun_prop))
  rw [← he]
  refine integral_mono (g.risk_int _) hi (fun z => ?_)
  let U:L:=cut (mix p x y) z
  have hm:=mix_mem p hs hx hy
  have hu:indic U∈S:=hs.cut_mem hm z
  have ht:indic (⊤ : L)∈S:=hs.patch.top_mem
  have na : -(1/ρ p)≠0:=neg_ne_zero.mpr (one_div_ne_zero (ρ_pos p).ne')
  have nb:1/θ p≠0:=one_div_ne_zero (θ_pos p).ne'
  refine (g.risk_le_cost ⊤ z (Seg.mem_top U)).trans (le_of_eq ?_)
  rw [Game.cost,Seg.top_fst,Seg.top_snd,ha,hb,mass_bot,sub_zero,
      mass_eq hs m hx cx hu na,mass_eq hs m hy cy ht nb,mass_eq hs m hy cy hu nb,
      ← integral_sub (int_mass hs m hy cy ht _) (int_mass hs m hy cy hu _),
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((int_mass hs m hx cx hu _).const_mul _)]
  swap
  · exact ((int_mass hs m hy cy ht (1/θ p)).sub
      (int_mass hs m hy cy hu (1/θ p))).const_mul _
  refine integral_congr_ae ?_
  filter_upwards [mix_ae p hs m hx hy,m.ae_ind_cut hs hm z,m.ae_anchor 1] with ω e h t
  rw [e] at h
  change ω (indic U)=_ at h
  rw [show indic (⊤ : L)=anchor 1 from ind_top,t,h]
  split
  · rename_i hz
    rw [tent_left p hz,one_mul,one_mul,sub_self,mul_zero,add_zero, ← exp_add]
    apply congrArg exp
    ring
  · rename_i hz
    rw [tent_right p (not_le.mp hz).le,zero_mul,zero_mul,mul_zero,zero_add,
        sub_zero,one_mul, ← exp_add]
    apply congrArg exp
    ring
set_option maxRecDepth 8192 in
lemma exists_cover (X:Lab p ι L) (y:F L) (hy:∀ i,X.x (some i)≤y) (cy:Capped y) :
    ∃ Y:Lab p ι L,Y.Covers X∧Y.game.value ⊤ ≤ ∫ t,exp t ∂displ (X.x none) y:=by
  let Y:Lab p ι L:={
    x:=fun
      | none=>X.x none
      | some _=>y
    cap:=fun
      | none=>X.cap none
      | some _=>cy }
  refine ⟨Y,⟨rfl,fun i _=>hy i⟩,value_le_moment _ _ _ (X.cap _) cy rfl ?_⟩
  ext U
  rw [game_b]
  simp [μ,Y]
end Lab
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Chi
open Tower
variable {H:Stage} {M:H.Motion} {T:Tower M}
structure Track (F:T.Flow) (g:Levels) (N:Fin (g.n+1)→T.Lat)
    (U:Fin g.n→T.Sub):Prop where
  steady i:Steady F (N i)
  step (i:Fin g.n):N i.succ=update F (N i.castSucc) (U i) (g.jump i)
namespace Track
variable {F:T.Flow} {g:Levels} {N:Fin (g.n+1)→T.Lat}
    {U:Fin g.n→T.Sub} (h:Track F g N U)
include h
lemma shrink (j):N j≤N 0:=by
  induction j using Fin.induction with
  | zero=>exact le_rfl
  | succ i ih =>
    rw [h.step i]
    exact (update_le (h.steady _) (g.jump_pos i).le).trans ih
lemma weighted {A:T.Sub} (ha:F.Stable A) {t} (lo:g.lo≤t) (hi:t≤g.hi)
    (stay:∀ i:Fin g.n,g i.succ≤t→A≤U i)
    (pay:∀ i:Fin g.n,t<g i.succ→U i≤A) :
    ∃ d,g.hi - t≤d∧d≤g.hi - t+g.mesh ∧
      Weighted (N (Fin.last _)) A (F.shift d (N 0)):=by
  have aux (j):∃ d,g j - t≤d∧(g j≤t→d=0) ∧
      (t≤g j→d≤g j - t+g.mesh)∧Weighted (N j) A (F.shift d (N 0)):=by
    induction j using Fin.induction with
    | zero =>
      refine ⟨0,sub_nonpos.mpr lo,fun _=>rfl, ?_, ?_⟩
      · intro;linarith [g.mesh_nonneg]
      · simpa using weighted_self (N 0) A
    | succ i ih =>
      obtain ⟨d,a,b,c,w⟩:=ih
      rw [h.step i]
      rcases le_or_gt (g i.succ) t with k|k
      · obtain rfl:=b ((g.lt_succ i).le.trans k)
        refine ⟨0,sub_nonpos.mpr k,fun _=>rfl, ?_, ?_⟩
        · intro;linarith [g.mesh_nonneg]
        · exact w.stay (stay i k) (h.steady _) (g.jump_pos i).le
      refine ⟨g.jump i+d,by unfold Levels.jump;linarith,
        fun e=>(k.not_ge e).elim,fun _ => ?_, ?_⟩
      · rcases le_total (g i.castSucc) t with l|l
        · rw [b l];linarith [g.jump_le i]
        · unfold Levels.jump;linarith [c l]
      · rw [F.shift_add];exact w.pay ha (pay i k) _
  obtain ⟨d,a,_,c,w⟩:=aux (Fin.last _)
  exact ⟨_,a,c hi,w⟩
end Track
lemma track {F:T.Flow} {g:Levels} {N:Fin (g.n+1)→T.Lat}
    {U:Fin g.n→T.Sub} {ι:Type*} [Fintype ι] [Nonempty ι]
    (bp:ι→((OAI.NumberTheory.RFS.Tower.Hom T T))) (sum:∀ x, ∑ s,bp s x=x)
    (start:∀ s,Matches F (bp s) (N 0) (N 0))
    (next:∀ s (i:Fin g.n),Matches F (bp s) (N i.castSucc) (N i.castSucc) →
      Matches F (bp s) (N i.succ) (update F (N i.castSucc) (U i) (g.jump i))) :
    Track F g N U:=by
  have collapse {L K} (h:∀ s,Matches F (bp s) L K):L=K:=by
    apply le_antisymm
    · intro x hx;rw [← sum x];exact K.sg.sum_mem fun _ _=>(h _).sends hx
    · intro x hx;rw [← sum x];exact L.sg.sum_mem fun _ _=>(h _).back hx
  have self (j):∀ s,Matches F (bp s) (N j) (N j):=by
    induction j using Fin.induction with
    | zero=>exact start
    | succ i ih =>
      have p:=fun s=>next s i (ih s)
      rwa [← collapse p] at p
  exact ⟨fun j=>(self j Classical.ofNonempty).steady,
    fun i=>collapse fun s=>next s i (self _ s)⟩
end Chi
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Activation
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set
def scope (u:Param):ℝ:=u.L^(0.1:ℝ)
abbrev band (u:Param):=Icc (-scope u) (scope u)
lemma scope_pos (u:Param):0<scope u:=by exact Real.rpow_pos_of_pos u.L_pos _
def leak (u:Param) (δ:ℝ→ℝ):ℝ := ∫ t in band u,δ t
variable {u:Param} {X:Type*} [Flags X]
private lemma rebound (y f n h:X)
    (s:size n^2=size f^2)
    (d:dist y h^2 ≤ size f^2)
    (o:0≤pair n y) (p:size f^2≤pair f h) :
    dist y (cadd h n)^2≤2*size (cadd f n)*size h:=by
  rw [dist_comm,dist_sq_eq,size_sq_cadd]
  rw [dist_comm,dist_sq_eq] at d
  linarith only [d,o,p,s,pair_cadd f n h,pair_cadd h n y,
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm n h,pair_le (cadd f n) h]
lemma shift_compare {T:X→X} (h:Isometry T) (x y:X) :
    dist (T x) x≤dist (T y) y+2*dist x y:=by
  refine (dist_triangle4 (T x) (T y) y x).trans_eq ?_
  rw [h.dist_eq,dist_comm y x]
  ring
structure Leakage (u:Param) (m:ℝ) (f n:X)
    (e:Obj X→Obj X) (δ:ℝ→ℝ):Prop where
  nonneg:0 ≤ m
  auto:Embed 1 e
  tail_f:dist f (clip f (-scope u) (scope u))^2 ≤ m/u.L^(0.5:ℝ)
  tail_n:dist n (clip n (-scope u) (scope u))^2 ≤ m/u.L^(0.5:ℝ)
  center:len (clip f (-scope u) (scope u))+len (clip n (-scope u) (scope u))=0
  integrable:IntegrableOn δ (band u)
  shield (t:ℝ) (ht:t∈band u):let A:=cut f t;let B:=cut n (-t)
    len A+len B=rate X ∧
    ∃ H,e H=H∧gap B H≤δ t∧len (A⊓H) ≤ m/u.L^(0.9:ℝ)
namespace Leakage
variable {m:ℝ} {f n:X} {e:Obj X→Obj X} {δ:ℝ→ℝ}
variable (k:Leakage u m f n e δ)
include k
lemma leak_nonneg:0≤leak u δ:=by
  refine setIntegral_nonneg measurableSet_Icc fun t ht => ?_
  obtain ⟨_,_,_,h,_⟩:=k.shield t ht
  exact (gap_nonneg ..).trans h
lemma control {g:ℝ→ℝ} (hint:IntegrableOn g (band u))
    (hle:∀ t∈band u,g t≤2*δ t+m/u.L^(0.9:ℝ)) :
    ∫ t in band u,g t≤2*leak u δ+m/u.L^(0.79:ℝ):=by
  refine (setIntegral_mono_on hint ((k.integrable.const_mul _).add (integrable_const _))
      measurableSet_Icc hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (k.integrable.const_mul _) (integrable_const _),
    integral_const_mul,setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
  exact add_le_add le_rfl (by (rw [max_eq_left (sub_nonneg.mpr (neg_le_self (scope_pos u).le)),scope,div_eq_mul_inv m (u.L^(0.79:ℝ)),← Real.rpow_neg u.L_pos.le (0.79:ℝ)];refine le_trans ?_ (u.slackL k.nonneg (-0.8) (-0.79) 2 (by norm_num) (by norm_num));rw [show (-0.8:ℝ)=0.1 - 0.9 by norm_num,Real.rpow_sub u.L_pos];exact le_of_eq (by ring)))
lemma overlap :
    ∫ t in band u,len (cut f t⊓cut n (-t)) ≤
      2*leak u δ+m/u.L^(0.79:ℝ):=by
  refine k.control (gap_cadd_clip f n (scope_pos _).le).1 fun t ht => ?_
  obtain ⟨-, H, -, hb,ha⟩:=k.shield t ht
  have h:=(sub_le_gap _ _).trans (gap_inf_left_le (cut f t) (cut n (-t)) H)
  linarith only [h,hb,ha,gap_nonneg (cut n (-t)) H]
lemma displacement :
    ∫ t in band u,gap (cut (push e n:X) t) (cut n t) ≤
      2*leak u δ+m/u.L^(0.79:ℝ):=by
  have hp:=(volume:Measure ℝ).measurePreserving_neg
  have hm:MeasurableEmbedding (fun t:ℝ => -t):=measurableEmbedding_neg
  have hband:Neg.neg ⁻¹' band u=band u:=by ext;simp [band,neg_le,and_comm]
  have hint:=(hp.integrableOn_comp_preimage hm).mpr
    ((@integrable_gap_cut X inferInstance inferInstance (push e n:X) n).integrableOn (s:=band u))
  rw [← hp.setIntegral_preimage_emb hm,hband]
  rw [hband] at hint
  refine k.control hint fun t ht => ?_
  simp only [k.auto.toPush.cut_push]
  obtain ⟨hc,H,he,hb,ha⟩:=k.shield t ht
  rw [← total_obj] at hc
  refine (gap_triangle _ H _).trans ?_
  have hg:=k.auto.gap_eq (cut n (-t)) H
  rw [he] at hg
  linarith only [hb,ha,hc,hg,len_le_total (cut f t⊔H),
    len_val (cut f t) H,gap_sub_rev H (cut n (-t))]
lemma opposite_sq :
    size (cadd f n)^2 ≤ m/u.L^(0.49:ℝ)+u.L^(0.2:ℝ)*leak u δ:=by
  let clip' (x:X):=clip x (-scope u) (scope u)
  have hcut:size (cadd (clip' f) (clip' n))^2≤_ :=
    (size_cadd_clip (scope_pos u).le k.center).trans
      (mul_le_mul_of_nonneg_left k.overlap (by exact mul_nonneg (by norm_num) (scope_pos u).le))
  have hdist:=dist_cadd_le f n (clip' f) (clip' n)
  have hsize:=size_triangle (cadd f n) (cadd (clip' f) (clip' n))
  refine u.after_clipping (x:=size (cadd (clip' f) (clip' n))) k.nonneg k.leak_nonneg (size_nonneg _) ?_ hcut k.tail_f k.tail_n
  change _ ≤ size (cadd (clip' f) (clip' n))+dist f (clip' f)+dist n (clip' n)
  linarith only [hsize,hdist]
lemma isom:Isometry (push e:X→X):=Isometry.of_dist_eq fun x y =>
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((k.auto.dist_push_sq x y).trans (one_mul _))
lemma shift_sq :
    dist (push e n:X) n^2 ≤ m/u.L^(0.49:ℝ)+u.L^(0.2:ℝ)*leak u δ:=by
  let y:=clip n (-scope u) (scope u)
  have hr:=neg_le_self (scope_pos u).le
  have hy:dist (push e y:X) y^2 ≤
      4*scope u*(2*leak u δ+m/u.L^(0.79:ℝ)):=by
    have he:len (push e y:X)=len y:=(k.auto.len_push y).trans (one_mul _)
    refine (dist_sq_cap ?_ (inCap_clip _ hr)).trans ?_
    · unfold y
      rw [k.auto.toPush.push_clip]
      exact inCap_clip _ hr
    rw [d1_eq_of_len_eq he, ← mul_assoc]
    unfold y
    rw [k.auto.toPush.push_clip,gap_clip _ _ hr,
      show (scope u - -scope u)*2=4*scope u by ring]
    exact mul_le_mul_of_nonneg_left k.displacement (by linarith)
  have hs:=shift_compare k.isom n y
  refine u.after_clipping (x:=dist (push e y:X) y) k.nonneg k.leak_nonneg dist_nonneg ?_ ?_ k.tail_n k.tail_n
  · change _≤dist (push e y:X) y+dist n y+dist n y
    linarith only [hs]
  · exact hy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (scope_pos u).le)
      (by have:=k.leak_nonneg;have:=k.nonneg;have:=u.L_pos;positivity))
lemma transport (y h:X) (s:size n^2=size f^2)
    (d:dist y h^2 ≤ size f^2)
    (o:0≤pair n y) (p:size f^2≤pair f h)
    (small:size h^2 ≤ m*u.L^(0.02:ℝ))
    (absorb:dist (push e h:X) h^2 ≤ m/u.L^(0.15:ℝ)) :
    dist (push e y:X) y^2 ≤ m/u.L^(0.14:ℝ)+u.L*leak u δ:=by
  have hd:=rebound y f n h s d o p
  have hd':dist y (cadd h n)^2 ≤
      m/u.L^(0.2:ℝ)+u.L^(0.8:ℝ)*leak u δ:=by
    (have hp:=u.L_pos
     let t:=u.L^(0.25:ℝ)
     have ht:0<t:=Real.rpow_pos_of_pos hp _
     have hy (a b:ℝ):2*a*b≤a^2*t+b^2/t:=by
       rw [← sub_le_iff_le_add',le_div_iff₀ ht]
       linarith only [sq_nonneg (a*t - b)]
     refine (hd.trans (hy _ _)).trans ((add_le_add
       (mul_le_mul_of_nonneg_right k.opposite_sq ht.le)
       (div_le_div_of_nonneg_right small ht.le)).trans ?_)
     unfold t
     rw [show (m/u.L^(0.49:ℝ)+u.L^(0.2:ℝ)*leak u δ)*u.L^(0.25:ℝ) +
         m*u.L^(0.02:ℝ)/u.L^(0.25:ℝ) =
         m*u.L^(-0.24:ℝ)+leak u δ*u.L^(0.45:ℝ)+m*u.L^(-0.23:ℝ) by
       rw [show (-0.24:ℝ)=0.25 - 0.49 by norm_num,show (0.45:ℝ)=0.2+0.25 by norm_num,
         show (-0.23:ℝ)=0.02 - 0.25 by norm_num,Real.rpow_sub hp,Real.rpow_add hp,
         Real.rpow_sub hp]
       ring,div_eq_mul_inv, ← Real.rpow_neg hp.le]
     linarith only [u.slackL k.nonneg (-0.24) (-0.2) 2 (by norm_num) (by norm_num),
       u.slackL k.nonneg (-0.23) (-0.2) 2 (by norm_num) (by norm_num),
       u.slackL k.leak_nonneg 0.45 0.8 1 (by norm_num) (by norm_num)])
  have hcmp:=shift_compare k.isom y (cadd h n)
  rw [k.auto.push_cadd] at hcmp
  exact u.move_estimate k.nonneg k.leak_nonneg dist_nonneg
    (hcmp.trans (add_le_add (dist_cadd_le (push e h:X) (push e n) h n) le_rfl)) absorb k.shift_sq hd'
end Leakage
lemma Leakage.transport_push {Y:Type*} [Flags Y] {c m:ℝ} {r:Obj Y→Obj X}
    {e:Obj X→Obj X} {δ:ℝ→ℝ} {y f n:Y}
    (k:Leakage u m (push r f:X) (push r n) e δ)
    (hr:Grade c r) (hop:cadd f n=0)
    (o:pair n y=0) (p:pair y f=0)
    (small:c*size (cadd y f)^2 ≤ m*u.L^(0.02:ℝ))
    (absorb:let h:X:=push r (cadd y f)
      dist (push e h:X) h^2 ≤ m/u.L^(0.15:ℝ)) :
    dist (push e (push r y:X):X) (push r y)^2 ≤
      m/u.L^(0.14:ℝ)+u.L*leak u δ:=by
  refine k.transport _ (push r (cadd y f)) ?_ ?_ ?_ ?_ ?_ absorb
  · have h:=dist_cadd_left f n
    rw [hop,dist_origin_left] at h
    rw [hr.size_push_sq,hr.size_push_sq,h]
  · refine (hr.toPush.dist_push_sq_le _ _).trans_eq ?_
    rw [dist_comm,dist_cadd_left,hr.size_push_sq]
  · simpa [o] using hr.le_pair_push (Y:=X) n y
  · rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm]
    refine le_trans ?_ (hr.le_pair_push _ _)
    rw [hr.size_push_sq,pair_cadd_right,p,zero_add]
  · rwa [hr.size_push_sq]
end OAI.NumberTheory.RFS.Activation
end
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u
variable {Γ:Type u}
lemma stepTruth {C:Context Γ} {x:Hy Prop} {a:Γ→Prop} (h:Val C x a) :
    Rel C (Truth x) a:=⟨fun g=>rep_truth (h.get g)⟩
lemma stepReader {C:Context Γ} {x:Oracle.Read} {a:Γ→Oracle.Reader} (h:Val C x a) :
    Val C (Oracle.asReader x) a:=⟨fun g=>Oracle.repr_reader (h.get g)⟩
abbrev askSt (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelB1)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply stepReader | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply stepTruth | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [imB1,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try (solve | exact here1 | exact here2 | exact prev here | exact prev (prev here) | exact prev (prev (prev here)) | exact prev (prev (prev (prev here))))
     all_goals try rfl):=d
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.XTR
open Lookup
namespace Local
open Equiv
variable {I U:Type} {n:ℕ}
def row (e:Fin n×I ↪ U) (j:Fin n):I ↪ U :=
  ⟨fun i=>e (j,i),fun _ _ h=>congrArg Prod.snd (e.injective h)⟩
def echo (e:Fin n×I ↪ U) (g:Op I):Op U :=
  word (fun j=>localize (row e j) g)
lemma quiet {u:U} (w:Fin n→Op U) (h:∀ j x,w j x u=x u) (x) :
    word w x u=x u:=by
  induction n with
  | zero=>rw [word_zero];rfl
  | succ _ ih=>rw [word_succ,Perm.mul_apply,h];exact ih _ (fun j=>h _)
lemma echo_off (e:Fin n×I ↪ U) (g:Op I) (x) (u)
    (h:∀ j i,u≠e (j,i)):echo e g x u=x u :=
  quiet _ (fun j y=>off g y (by rintro ⟨i,rfl⟩;exact h j i rfl)) _
lemma echo_at (e:Fin n×I ↪ U) (g:Op I) (x) (j i) :
    echo e g x (e (j,i))=g (peek (row e j) x) i:=by
  induction n with
  | zero=>exact j.elim0
  | succ n ih =>
    let f:Fin n×I ↪ U:=⟨fun ji=>e (ji.1.succ,ji.2),by
      rintro ⟨a,b⟩ ⟨c,d⟩ h;simpa using e.injective h⟩
    rw [echo,word_succ,Perm.mul_apply]
    induction j using Fin.cases with
    | zero =>
      change localize (row e 0) g (echo f g x) (row e 0 i)=_
      rw [at_bit]
      have q:peek (row e 0) (echo f g x)=peek (row e 0) x :=
        funext fun _=>echo_off _ _ _ _ (fun a b h=>by simpa using e.injective h.symm)
      rw [q]
    | succ k =>
      rw [off]
      · exact ih f k
      rintro ⟨a,h⟩;simpa using e.injective h.symm
end Local
open NSA NSA.Pin21
def Patch (I U:Obj.{0}):Obj.{0}:=by refine obj (adB1 (adB1 start I) U) ?_;exact fun ρ=>ρ.1.2 ↪ ρ.2
variable {I U:Obj.{0}} {n:(fixed ℕ)}
def Patch.eval (e:Patch I U) (i:I):U:=(by refine (imB1 (adB1 (adB1 (adB1 (adB1 start I) U) e) i) _).pick ?_;exact (fun ρ=>DFunLike.coe ρ.1.2 ρ.2))
instance:CoeFun (Patch I U) (fun _=>I→U):=⟨Patch.eval⟩
def implant (e:Patch I U) (g:HPerm (Packet I)):HPerm (Packet U) :=
  (by refine (imB1 (adB1 (adB1 (adB1 (adB1 start I) U) e) g) _).pick ?_;exact (fun ρ=>DFunLike.coe (Local.localize ρ.1.2) ρ.2))
abbrev FieldPatch (n:(fixed ℕ)) (I U:Obj.{0}):=Patch ((ProdObj (HFin n) I)) U
def slotAt (e:FieldPatch n I U) (j:HFin n):Patch I U:=(by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start I) U) n) e) j) _).pick ?_;exact (fun ρ=>Local.row ρ.1.2 ρ.2))
@[simp] theorem slotAt_apply (e:FieldPatch n I U) (j i) :
    slotAt e j i=e (ipair j i):=by (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start U) I) n) e) j) i) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨_,U⟩,I⟩,n⟩,e⟩,j⟩,i⟩);rfl
def echo (e:FieldPatch n I U) (g:HPerm (Packet I)):HPerm (Packet U) :=
  (by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start I) U) n) e) g) _).pick ?_;exact (fun ρ=>Local.echo ρ.1.2 ρ.2))
def echo_path (e:FieldPatch n I U) (g:HPerm (Packet I)) :
    (Arr (HFin n) (HPerm (Packet U))):=(by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start n) I) U) e) g) _).pick ?_;exact (fun ρ j=>DFunLike.coe (Local.localize (Local.row ρ.1.2 j)) ρ.2))
lemma echo_step (e:FieldPatch n I U) (g j) :
    echo_path e g j=implant (slotAt e j) g:=by (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start U) n) I) e) g) j) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨_,U⟩,n⟩,I⟩,e⟩,g⟩,j⟩);rfl
lemma echo_word (e:FieldPatch n I U) (g):echo e g=hword (echo_path e g):=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 start U) I) n) e) g) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨_,U⟩,I⟩,n⟩,e⟩,g⟩);rfl
lemma echo_off (e:FieldPatch n I U) (g x u) (h:∀ j i,u≠slotAt e j i) :
    echo e g x u=x u:=by
    have ht:∀ ij:ProdObj (HFin n) I,u≠e ij:=by
      intro ij
      have:=h (ifst ij) (isnd ij)
      rwa [slotAt_apply,ipair_eta] at this
    clear h
    (revert ht;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start n) I) U) u) e) g) x) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨_,n⟩,I⟩,U⟩,u⟩,e⟩,g⟩,x⟩ h);exact Local.echo_off _ _ _ _ (fun j i=>h (j,i))
lemma echo_at (e:FieldPatch n I U) (g x j) (z:Packet I)
    (h:∀ i,x (slotAt e j i)=z i) (i) :
    echo e g x (slotAt e j i)=g z i:=by
  (revert h;refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start I) U) x) n) e) j) z) g) i) _).use ?_;try dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,U⟩,x⟩,n⟩,e⟩,j⟩,z⟩,g⟩,i⟩ h)
  have k:Local.peek (Local.row e j) x=z:=funext h
  exact k ▸ Local.echo_at ..
structure Scripts (source:Menu I) (menu:Menu U) (m:(fixed ℕ)):Prop where
  size:HFinset.card menu≤hlength m (hcard I)+1
  event {g} (req:g∈source) (e:Patch I U) (r:HFinset U) (s:HFinset I)
      (matchRead:∀ i,e i∈r↔i∈s)
      (large:m*(m+1)+hcard I≤HFinset.card r)
      (pres:Preserves g s) :
    ∃ (σ:HPerm U) (w:(Arr (HFin (hlength m (hcard I))) (HPerm (Packet U)))),
      (∀ j,w j∈menu∧Pure (w j) (himage σ r)) ∧
      ∀ x u,u∈r→hword w (sew σ x) (σ u)=implant e g x u
open Local
private def stScript {I U:Type} (n:ℕ) (source:Finset (Op I)) (menu:Finset (Op U)) (m:ℕ):Prop :=
  ∀ (g:Op I),g∈source →
        ∀ (e:I ↪ U) (r:Finset U) (s:Finset I),(∀ i,e i∈r↔i∈s) →
          m*(m+1)+Nat.card I≤r.card→Pres s g →
          ∃ (σ:Equiv.Perm U) (w:Fin n→Op U),
            (∀ j,w j∈menu∧Pres (r.map σ.toEmbedding) (w j) ∧
              ∀ x u,u∉r.map σ.toEmbedding→w j x u=x u) ∧
            ∀ x u,u∈r→word w (move σ x) (σ u)=localize e g x u
private def stS (n:fixed ℕ) (source:Menu I) (menu:Menu U) (m:fixed ℕ):Prop:=by
  refine pred (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start I) U) source) menu) m) n) ?_
  exact fun ρ=>stScript ρ.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2
private def stPr (g:HPerm (Packet I)) (s:HFinset I):Prop:=by
  refine pred (adB1 (adB1 (adB1 start I) g) s) ?_
  exact fun ρ=>Pres ρ.2 ρ.1.2
private def stSafe (g:HPerm (Packet I)) (s:HFinset I):Prop:=by
  refine pred (adB1 (adB1 (adB1 start I) g) s) ?_
  exact fun ρ=>∀ x u,u∉ρ.2→ρ.1.2 x u=x u
private lemma stMenu [i:HFinite I] [u:HFinite U] (source:Menu I) (m:fixed ℕ)
    (adm:HFinset.card source*2^(hcard I)≤2^m)
    (room:m*(m+1)+hcard I≤hcard U) :
    ∃ menu:Menu U,HFinset.card menu≤hlength m (hcard I)+1∧stS (hlength m (hcard I)) source menu m:=by
  have hi:=i.out
  have hu:=u.out
  (revert room;revert adm;revert hu;revert hi;refine (askSt (adB1 (adB1 (adB1 (adB1 start I) U) source) m) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨_,I⟩,U⟩,source⟩,m⟩ hi hu adm room)
  letI:Finite I:=hi
  letI:Finite U:=hu
  exact Local.small_menu (U:=U) source m adm room
private lemma stPr_iff (g:HPerm (Packet I)) (s:HFinset I):stPr g s↔Preserves g s:=by
  let B:=ProdObj (Packet I) (Packet I)
  constructor
  · intro h x y
    (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start I) g) s) x) y) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨_,I⟩,g⟩,s⟩,x⟩,y⟩ h)
    exact h x y
  · intro h
    have k:∀ z:B,((∀ i∈s,g (ifst z) i=g (isnd z) i)↔(∀ i∈s,ifst z i=isnd z i)) :=
      fun z=>h _ _
    clear h
    unfold B at k
    (revert k;refine (askSt (adB1 (adB1 (adB1 start I) g) s) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨_,I⟩,g⟩,s⟩ k)
    exact fun x y=>k (x,y)
private lemma stPure (g:HPerm (Packet I)) (s:HFinset I) (p:stPr g s) (h:stSafe g s):Pure g s:=by
  refine ⟨(stPr_iff _ _).mp p,.inr ?_⟩
  intro x u hu
  (revert hu;revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start I) g) s) x) u) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨_,I⟩,g⟩,s⟩,x⟩,u⟩ h hu)
  exact h _ _ hu
private def stWRaw {I U:Type} {n:ℕ} (menu:Finset (Op U)) (g:Op I) (e:I ↪ U) (r:Finset U)
    (σ:Equiv.Perm U) (w:Fin n→Op U):Prop :=
  (∀ j,w j∈menu∧Pres (r.map σ.toEmbedding) (w j) ∧
    ∀ x u,u∉r.map σ.toEmbedding→w j x u=x u) ∧
    ∀ x u,u∈r→word w (move σ x) (σ u)=localize e g x u
open NSA.Transfer NSA.Transfer.Prog
private def stW {n:fixed ℕ} (menu:Menu U) (g:HPerm (Packet I)) (e:Patch I U) (r:HFinset U)
    (σ:HPerm U) (w:Arr (HFin n) (HPerm (Packet U))):Prop :=
  readProp ((ρ:((ρ:((ρ:((ρ:((ρ:((ρ:((ρ:((ρ:((ρ:PUnit.{1})×(Type)))×(Type)))×(ℕ)))×(Finset (Op ρ.1.2))))×(Op ρ.1.1.1.2)))×(ρ.1.1.1.1.2 ↪ ρ.1.1.1.2)))×(Finset ρ.1.1.1.1.2)))×(Equiv.Perm ρ.1.1.1.1.1.2)))×(Fin ρ.1.1.1.1.1.2→Op ρ.1.1.1.1.1.1.2))
    (fun ρ => @stWRaw ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)
    (Prog.push _ (fun ρ=>Fin ρ.1.1.1.1.1.2→Op ρ.1.1.1.1.1.1.2) _ (Prog.push _ (fun ρ=>Equiv.Perm ρ.1.1.1.1.1.2) _ (Prog.push _ (fun ρ=>Finset ρ.1.1.1.1.2) _ (Prog.push _ (fun ρ=>ρ.1.1.1.1.2 ↪ ρ.1.1.1.2) _ (Prog.push _ (fun ρ=>Op ρ.1.1.1.2) _ (Prog.push _ (fun ρ=>Finset (Op ρ.1.2)) _ (Prog.push _ (fun ρ=>ℕ) _ (Prog.push _ (fun ρ=>Type) _ (Prog.push _ (fun ρ=>Type) _ Prog.empty I) U) n) menu) g) e) r) σ) w)
set_option maxHeartbeats 410000 in
private lemma stArrange {n m:fixed ℕ} (source:Menu I) (menu:Menu U) (b:stS n source menu m)
    (g:HPerm (Packet I)) (req:g∈source) (e:Patch I U) (r:HFinset U) (s:HFinset I)
    (eq:∀ i,e i∈r↔i∈s) (large:m*(m+1)+hcard I≤HFinset.card r) (p:stPr g s) :
    ∃ (σ:HPerm U) (w:Arr (HFin n) (HPerm (Packet U))),stW (n:=n) menu g e r σ w:=by
  (revert p;revert large;revert eq;revert req;revert b;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start I) U) m) menu) g) e) r) source) s) n) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,U⟩,m⟩,menu⟩,g⟩,e⟩,r⟩,source⟩,s⟩,n⟩ b req eq large p)
  exact b g req e r s eq large p
set_option maxHeartbeats 410000 in
private lemma stEvent {n:fixed ℕ} {menu:Menu U} {g:HPerm (Packet I)} {e:Patch I U} {r:HFinset U}
    {σ:HPerm U} {w:Arr (HFin n) (HPerm (Packet U))} (h:stW (n:=n) menu g e r σ w) :
    (∀ j,w j∈menu∧Pure (w j) (himage σ r)) ∧
    ∀ x u,u∈r→hword w (sew σ x) (σ u)=implant e g x u:=by
  constructor
  · intro j
    suffices b:w j∈menu∧stPr (w j) (himage σ r)∧stSafe (w j) (himage σ r) from
      ⟨b.1,stPure _ _ b.2.1 b.2.2⟩
    (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start I) U) n) menu) g) e) r) σ) w) j) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,U⟩,n⟩,menu⟩,g⟩,e⟩,r⟩,σ⟩,w⟩,j⟩ h)
    exact h.1 j
  · intro x u hu
    (revert hu;revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start I) U) n) menu) g) e) r) σ) w) x) u) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,U⟩,n⟩,menu⟩,g⟩,e⟩,r⟩,σ⟩,w⟩,x⟩,u⟩ h hu)
    exact h.2 x u hu
set_option maxHeartbeats 1300000 in
lemma scripts [i:HFinite I] [u:HFinite U] (source:Menu I) (m:(fixed ℕ))
    (adm:HFinset.card source*2^(hcard I)≤2^m)
    (room:m*(m+1)+hcard I≤hcard U) :
    ∃ menu:Menu U,Scripts source menu m:=by
  obtain ⟨menu,h,b⟩:=stMenu (U:=U) source m adm room
  refine ⟨menu,h,?_⟩
  intro g req e r s eq large pres
  obtain ⟨σ,w,v⟩:=stArrange source menu b g req e r s eq large ((stPr_iff _ _).mpr pres)
  exact ⟨σ,w,stEvent v⟩
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
namespace Reel
open Equiv
variable {P Ω A:Type}
def Display (act:Perm P→Perm Ω) (width bits:ℕ):Prop :=
  ∃ (A N:Type) (_:Finite A) (_:Finite N) (b:ℕ)
    (e:Ω ≃ (A→P)×N),
    Nat.card A=width∧Nat.card N=2^b∧b≤bits ∧
    ∀ g x,e (act g x)=(g ∘ (e x).1,(e x).2)
variable {act:Perm P→Perm Ω} {width bits:ℕ}
lemma Display.array (I:Type) [Finite I] (h:Display act width bits) :
    Display (fun g=>arrowCongr (Equiv.refl I) (act g))
      (Nat.card I*width) (bits*Nat.card I):=by
  obtain ⟨A,N,f,n,b,e,rfl,c,l,m⟩:=h
  let i:=(arrowCongr (Equiv.refl I) e).trans
    ((arrowProdEquivProdArrow I (fun _=>A→P) (fun _=>N)).trans
      (prodCongr (curry I A P).symm (Equiv.refl _)))
  refine ⟨_,_,inferInstance,inferInstance,b*Nat.card I,i,
    Nat.card_prod .., by rw [Nat.card_fun,c,pow_mul],by gcongr, ?_⟩
  intro g x
  refine Prod.ext (funext (fun r => ?_)) (funext (fun j => ?_))
  · exact congrFun (congrArg Prod.fst (m g (x r.1))) r.2
  · have y:=congrArg Prod.snd (m g (x j));exact y
lemma Display.noise (I:Type) [Finite I] (h:Display act width bits)
    (n:ℕ) (s:Nat.card I=2^n) :
    Display (fun g=>prodCongr (act g) (Equiv.refl I)) width (bits+n):=by
  obtain ⟨A,N,f,h,b,e,rfl,c,l,m⟩:=h
  refine ⟨A,N×I,f,inferInstance,b+n,
    ((prodCongr e (Equiv.refl I)).trans (prodAssoc ..)),
    rfl,by rw [Nat.card_prod,s,c,pow_add],by gcongr,?_⟩
  intro g x;simp [m]
lemma display_echo {I U:Type} [Finite U] {n:ℕ}
    (e:Fin n×I ↪ U):Display (Local.echo e) n (Nat.card U):=by
  classical
  let B:={b // b∉Set.range e}
  let k:(Fin n×I) ⊕ B ≃ U :=
    (sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (sumCompl (· ∈ Set.range e))
  let g:=((arrowCongr k.symm (Equiv.refl Bool)).trans
    (sumArrowEquivProdArrow ..)).trans
      (prodCongr (curry ..) (Equiv.refl _))
  refine ⟨_,_,inferInstance,inferInstance,Nat.card B,g,Nat.card_fin _,
    by simp [Nat.card_fun,Nat.card_eq_fintype_card],
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective, ?_⟩
  intro p x
  refine Prod.ext (funext (fun j=>funext (fun i => ?_))) (funext (fun b => ?_))
  · exact Local.echo_at e p x j i
  · exact Local.echo_off e p x b.val (fun j i h=>b.property ⟨(j,i),h.symm⟩)
lemma Display.roll [Finite P] [Nonempty P] (h:Display act width bits) (n:ℕ)
    (w:width≤n) (b:bits≤n) :
    ∃ (S:Type),Finite S∧Nonempty S ∧ ∃ (i:(Fin n→P×Bool) ≃ Ω×S),
      ∀ (g:Perm P) (x:Fin n→P×Bool),(i (fun j=>(g (x j).1,(x j).2))).1=act g (i x).1:=by
  obtain ⟨A,N,f,F,r,e,rfl,c,l,m⟩:=h
  let:=Fintype.ofFinite A;let:=Fintype.ofFinite N
  let B:=Fin (n - Nat.card A)
  let C:=Fin (2^(n-r))
  let a:Fin n ≃ A ⊕ B:=Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,← Nat.card_eq_fintype_card]
    omega)
  let d:(Fin n→Bool) ≃ N×C:=Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin, ← Nat.card_eq_fintype_card (α:=N),c,← pow_add,
      show r+(n-r)=n by omega];simp)
  let k:=(arrowCongr a (Equiv.refl P)).trans (sumArrowEquivProdArrow ..)
  let v:=((arrowProdEquivProdArrow (Fin n) (fun _=>P) (fun _=>Bool)).trans
      (prodCongr k d)).trans (prodProdProdComm ..)
  let:Nonempty C:=Fin.pos_iff_nonempty.mp (by positivity)
  refine ⟨_,inferInstance,inferInstance,v.trans (prodCongr e.symm (Equiv.refl _)),?_⟩
  intro g x
  change e.symm (v _).1=act g (e.symm (v x).1)
  apply e.injective
  rw [m,e.apply_symm_apply,e.apply_symm_apply];rfl
end Reel
end Player
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Chi
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Activation MeasureTheory ProbabilityTheory Set
variable {X Y:Type 1} [Flags X] [Flags Y]
def Normal (u:Param) (x:X):Prop :=
  ∃ v:NNReal,1≤(v:ℝ)∧(v:ℝ)≤u.L^(0.001:ℝ) ∧
    displ 0 x=ENNReal.ofReal (rate X)•gaussianReal 0 v
variable {u:Param} {x y:X}
lemma Normal.through (hx:Normal u x) {c:ℝ} {r:Obj X→Obj Y} (hr:Grade c r) :
    Normal u (push r x:Y):=by
  obtain ⟨v,h,k,law⟩:=hx
  exact ⟨v,h,k,by rw [hr.marginal_push,law,hr.rate_eq,ENNReal.ofReal_mul hr.nonneg,
    mul_smul]⟩
lemma Normal.nobump (hx:Normal u x) (t:ℝ):displ 0 x {t}=0:=by
  obtain ⟨v,h,k,law⟩:=hx
  have hv:v≠0:=by exact_mod_cast ne_of_gt (zero_lt_one.trans_le h)
  have:=nullSingletonClass_gaussianReal (μ:=0) hv
  simp [law]
lemma Normal.tail [FlagTheory.{1}] (hx:Normal u x) :
    dist x (clip x (-scope u) (scope u))^2≤rate X/u.L^(0.5:ℝ):=by
  obtain ⟨v,h,k,law⟩:=hx
  refine (gaussian_clip_weighted law rate_nonneg (scope_pos u)).trans ?_
  (have h1:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.coe_nonneg k 4) (by norm_num:(0:ℝ)≤1e6);rw [← Real.rpow_natCast (u.L^(0.001:ℝ)) 4, ← Real.rpow_mul u.L_pos.le] at h1;have h2:=u.slackL (by norm_num:(0:ℝ)≤1) (0.001*(4:ℕ)) 0.1 1e6 (by norm_num) (by norm_num);rw [one_mul,one_mul] at h2;rw [scope, ← Real.rpow_natCast _ 6, ← Real.rpow_mul u.L_pos.le,show (0.1:ℝ)*(6:ℕ)=0.1+0.5 by norm_num,Real.rpow_add u.L_pos];refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h1.trans h2) (by have:=u.L_pos;positivity)) rate_nonneg).trans_eq ?_;have:=u.L_pos;field_simp)
lemma Normal.bounds (hx:Normal u x) {a b:ℝ} (h:a≤b) :
    len (cut x a) - len (cut x b)≤rate X*(b-a):=by
  obtain ⟨v,hv,-,law⟩:=hx
  have hv':v≠0:=by exact_mod_cast ne_of_gt (zero_lt_one.trans_le hv)
  rw [← tail_displ, ← tail_displ, ← measureReal_sdiff (Ici_subset_Ici.mpr h) measurableSet_Ici,
    Ici_sdiff_Ici,law,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal rate_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ rate_nonneg
  rw [gaussianReal_apply_eq_integral _ hv']
  rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _t in Ico a b,(1:ℝ):=integral_mono (integrable_gaussianPDFReal _ _).integrableOn
      (integrable_const _) fun t=>by
        rw [gaussianPDFReal]
        apply OAI.OrderedMultiplication.mul_le_one_of_nonneg_right _ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
        apply inv_le_one_of_one_le₀
        rw [Real.one_le_sqrt]
        nlinarith [Real.two_le_pi]
    _=b - a:=by rw [setIntegral_const,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr h),
      smul_eq_mul,mul_one]
structure Opp (u:Param) (x y:X):Prop where
  forward:Normal u x
  back:Normal u y
  eq:cadd x y=0
  small:size x^2≤rate X*u.L^(0.001:ℝ)
lemma Opp.transport (hx:Opp u x y) {c:ℝ} {r:Obj X→Obj Y} (hr:Embed c r) :
    Opp u (push r x:Y) (push r y) where
  forward:=hx.forward.through hr.toGrade
  back:=hx.back.through hr.toGrade
  eq:=by rw [← hr.push_cadd,hx.eq,hr.toPush.push_zero]
  small:=by
    rw [hr.toGrade.size_push_sq,hr.toGrade.rate_eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx.small hr.nonneg
lemma Opp.compl (hx:Opp u x y) (t):IsCompl (cut x t) (cut y (-t)) :=
  isCompl_cut hx.eq (hx.forward.nobump t)
lemma Opp.center (hx:Opp u x y) {c:ℝ} {r:Obj X→Obj Y} (hr:Grade c r) :
    len (clip (push r x:Y) (-scope u) (scope u)) +
    len (clip (push r y:Y) (-scope u) (scope u))=0:=by
  rw [← hr.toPush.push_clip, ← hr.toPush.push_clip,hr.len_push,hr.len_push, ← mul_add,
    ← len_cadd,clip_opposite hx.eq (scope_pos _).le,len_zero,mul_zero]
end Chi
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Pas Growth
def PowTwo (m:(fixed ℕ)):Prop:=∃ k:(fixed ℕ),m=2^k
structure SmallPort (A:Obj.{0}) (n:(fixed ℕ)):Prop where
  dyadic:PowTwo (hcard A)
  small:∃ k:ℕ,hcard A≤n^k
structure Room (S:Obj.{0}) (n:(fixed ℕ)):Prop where
  dyadic:PowTwo (hcard S)
  large:∀ k:ℕ,n^k≤hcard S
structure Spectator where
  S:Obj.{0}
  n:(fixed ℕ)
  [idx:HIdx S]
  [ne:Nonempty S]
  [fits:Fits S n]
  room:Room S n
instance rinst47023d7a:rankInstanceType (@Spectator.idx) := @Spectator.idx
instance rinsteeafad01:rankInstanceType (@Spectator.ne) := @Spectator.ne
instance rinst48d3cd2e:rankInstanceType (@Spectator.fits) := @Spectator.fits
variable {S A B:Obj.{0}} {m n:(fixed ℕ)}
lemma Spectator.large (sp:Spectator):(Much 2 1 ((sp.n:(fixed ℝ)))):=sp.fits.large
lemma PowTwo.pos (h:PowTwo m):0 < m:=by
  (revert h;refine (ask (ad start m) _).use ?_;rintro ⟨_,m⟩ h)
  change ∃ k:ℕ,m=2^k at h
  change 0 < m
  obtain ⟨_,rfl⟩:=h;positivity
lemma PowTwo.std {m:ℕ} (h:∃ k:ℕ,m=2^k):PowTwo (std m):=by
  refine (ask start _).use ?_
  intro
  exact h
lemma PowTwo.dvd (hm:PowTwo m) (hn:PowTwo n) (h:m≤n):m ∣ n:=by
  (revert hm hn h;refine (ask (ad (ad start m) n) _).use ?_;rintro ⟨⟨_,m⟩,n⟩ hm hn h)
  change ∃ k:ℕ,m=2^k at hm
  change ∃ k:ℕ,n=2^k at hn
  change m≤n at h
  change m ∣ n
  obtain ⟨_,rfl⟩:=hm;obtain ⟨_,rfl⟩:=hn
  exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide:1<(2:ℕ))).mp h)
lemma PowTwo.mul (hm:PowTwo m) (hn:PowTwo n):PowTwo (m*n):=by
  (revert hm hn;refine (ask (ad (ad start m) n) _).use ?_;rintro ⟨⟨_,m⟩,n⟩ hm hn)
  change ∃ k:ℕ,m=2^k at hm
  change ∃ k:ℕ,n=2^k at hn
  change ∃ k:ℕ,m*n=2^k
  obtain ⟨a,rfl⟩:=hm;obtain ⟨b,rfl⟩:=hn
  exact ⟨a+b,(pow_add ..).symm⟩
lemma PowTwo.finite (h:PowTwo (hcard A)):HFinite A:=by
  have hh:=h.pos
  (revert hh;refine (ask (ad start A) _).use ?_;rintro ⟨_,A⟩ hh)
  exact (Nat.card_pos_iff.mp hh).2
lemma PowTwo.nonempty (h:PowTwo (hcard A)):Nonempty A:=by
  have hh:=h.pos
  (revert hh;refine (ask (ad start A) _).use ?_;rintro ⟨_,A⟩ hh)
  exact (Nat.card_pos_iff.mp hh).1
lemma PowTwo.hfin_ne (h:PowTwo m):Nonempty (HFin m) :=
  PowTwo.nonempty (by simpa)
lemma SmallPort.prod (ha:SmallPort A n) (hb:SmallPort B n) :
    SmallPort ((ProdObj A B)) n:=by
  have he:hcard ((ProdObj A B))=hcard A*hcard B:=by (refine (ask (ad (ad start A) B) _).use ?_;rintro ⟨⟨_,A⟩,B⟩);exact Nat.card_prod ..
  constructor <;> rw [he]
  · exact ha.dyadic.mul hb.dyadic
  obtain ⟨k,hk⟩:=ha.small
  obtain ⟨l,hl⟩:=hb.small
  refine ⟨k+l, ?_⟩
  (revert hk hl;refine (ask (ad (ad (ad start A) n) B) _).use ?_;rintro ⟨⟨⟨_,A⟩,n⟩,B⟩ hk hl)
  rw [pow_add]
  exact Nat.mul_le_mul hk hl
lemma Room.dvd (hs:Room S n) (ha:SmallPort A n):hcard A ∣ hcard S :=
  let ⟨k,hk⟩:=ha.small
  ha.dyadic.dvd hs.dyadic (hk.trans (hs.large k))
lemma Room.port (hs:Room S n) (ha:SmallPort A n):Nonempty (HP S A):=by
  have h:=hs.dvd ha
  have fa:=ha.dyadic.finite
  have fs:=hs.dyadic.finite
  (revert h fa fs;refine (ask (ad (ad start A) S) _).use ?_;rintro ⟨⟨_,A⟩,S⟩ h fa fs)
  exact Port.exists_port h
lemma Room.fresh (hs:Room S n) (ha:SmallPort A n) (hb:SmallPort B n) (x:HP S A) :
    ∃ y:HP S B,hpOrth x y:=by
  have h:=hs.dvd (ha.prod hb)
  have fa:=ha.dyadic.pos
  have na:=ha.dyadic.nonempty
  have fb:=hb.dyadic.finite
  have fs:=hs.dyadic.finite
  (revert h fa na fb fs;refine (ask (ad (ad (ad (ad start A) B) S) x) _).use ?_;rintro ⟨⟨⟨⟨_,A⟩,B⟩,S⟩,x⟩ h fa na fb fs)
  obtain ⟨a⟩:=na
  let z:=Port.full (x.split a)
  change Nat.card (A×B) ∣ Nat.card S at h
  rw [Nat.card_prod,Nat.card_congr (x.split a),Nat.card_prod] at h
  obtain ⟨y⟩:=Port.exists_port ((Nat.mul_dvd_mul_iff_left fa).mp h)
  have he:z.sub .fst=x:=by
    refine Port.ext (fun _=>rfl) ?_
    intro s b
    exact x.put_put s a b
  exact ⟨_,he ▸ (Port.fst_orth_snd.inside z).sub_right y⟩
abbrev roomy (n:(fixed ℕ)):Obj.{0}:=HFin (2^hnceil (hsqrt n))
instance (n:(fixed ℕ)):Nonempty (roomy n):=PowTwo.hfin_ne ⟨_,rfl⟩
open ScaleSeq in
lemma roomy_spec (hn:(Much 2 1 ((n:(fixed ℝ))))):Fits (roomy n) n∧Room (roomy n) n:=by
  let m:=hnceil (hsqrt n)
  let x:=(m:(fixed ℝ))*hlog 2
  have hs:0≤hsqrt n∧hsqrt n^2=n:=by
    (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩)
    exact ⟨Real.sqrt_nonneg _,Real.sq_sqrt (by positivity)⟩
  have hm:hsqrt n ≤ m∧(m:(fixed ℝ))≤hsqrt n+1:=by
    unfold m;(refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩)
    exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity)).le⟩
  have hx:0<x∧(Much 2 1 x)∧(Much 2 x ((n:(fixed ℝ))))∧(Grow x ((n:(fixed ℝ))) 1):=by
    exact growth_band hn hs hm hlog_two
  have he:(hcard (roomy n):(fixed ℝ))=hexp x:=by
    unfold x m roomy;rw [hcard_hFin];(refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩)
    change ((2 ^ ⌈Real.sqrt n⌉₊ : ℕ):ℝ)=Real.exp ((⌈Real.sqrt n⌉₊ : ℕ)*Real.log 2)
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    norm_cast
  refine ⟨⟨hn, ?_⟩,⟨?_, ?_⟩⟩
  · rw [he,show hlog (hexp x)=x by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);exact Real.log_exp _]
    exact hx.2.2.1
  · unfold roomy;rw [hcard_hFin];exact ⟨_,rfl⟩
  intro k
  have hpow:(Grow x ((n:(fixed ℝ))^k) 1):=by
    induction k with
    | zero=>rw [pow_zero];(exact Grow.rfl)
    | succ k ih=>rw [pow_succ];(exact Grow.mulOne ih hx.right.right.right)
  have:(n:(fixed ℝ))^k≤hcard (roomy n):=by
    rw [he]
    have hp:0<hexp x:=by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);exact Real.exp_pos _
    exact ((hexp_fast x hx.1 hx.2.1).lt_of_mod hpow hp.le).le
  apply (hnatCast_le (α:=ℝ)).mp
  rw [hnatCast_pow]
  exact this
def Spectator.ofLarge (n:(fixed ℕ)) (hn:(Much 2 1 ((n:(fixed ℝ))))):Spectator where
  S:=roomy n
  n:=n
  fits:=(roomy_spec hn).1
  room:=(roomy_spec hn).2
instance:Nonempty Spectator :=
  ⟨.ofLarge (ScaleSeq.QN 0) (ScaleSeq.Q_large 0).2⟩
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Run
open ShelfModel Oracle
abbrev Book:=Hy (Ledger Reader)
def incl (A B:Book):Prop:=(by refine pred (adB1 (adB1 start A) B) ?_;exact fun ρ=>ρ.1.2 ⊆ ρ.2)
def origin:Book :=
  (by refine (imB1 (adB1 (adB1 (adB1 start precision) width) size) _).pick ?_;exact (fun ρ=>Tickets.base ρ.1.1.2 ρ.1.2 ρ.2))
def desk:Hy (Desk Reader) :=
  (by refine (imB1 (adB1 start precision) _).pick ?_;exact (fun ρ=>Tickets.desk ρ.2))
def viable (A:Book) (n:(fixed ℕ)):Prop :=
  (by refine pred (adB1 (adB1 (adB1 start desk) A) n) ?_;exact fun ρ=>Desk.Viable ρ.1.1.2 ρ.1.2 ρ.2)
def cost (n:(fixed ℕ)):(fixed ℕ) :=
  (by refine (imB1 (adB1 (adB1 start dial) n) _).pick ?_;exact (fun ρ=>Clock.span ρ.1.2 ρ.2))
def response (A:Book) (k:(fixed ℕ)) (q:Hy Request):Prop :=
  (by refine pred (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start desk) dial) origin) A) k) q) ?_;exact fun ρ=>Desk.Response ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)
structure Trail (reserve:(fixed ℕ)) where
  stage:Plane.Stage→Book
  mono {i j} (h:i≤j):incl (stage i) (stage j)
  low j:incl origin (stage j)
  live j:viable (stage j) 3
  hit (q:Hy Request) (small:(by refine pred (adB1 (adB1 start q) size) ?_;exact fun ρ=>Query.Below ρ.1.2 ρ.2)) :
    ∃ j,response (stage j) reserve q
private def messages (l:Hy (List Scroll)):Hy (List Request) :=
  (by refine (imB1 (adB1 (adB1 start size) l) _).pick ?_;exact (fun ρ=>List.map (bundle ρ.1.2) ρ.2))
set_option maxHeartbeats 610000 in
lemma trail (r:(fixed ℕ)) (A:Book) (b:incl origin A) (v:viable A (cost (r+capacity))) :
    ∃ t:Trail r,incl A (t.stage Plane.Stage.first):=by
  have ok:=window.1
  obtain ⟨f,lo,m,h⟩ :
      ∃ f:(Arr (fixed (List Request)) (fixed (Ledger Reader))),
        (∀ l,incl A (f l)) ∧
        (∀ a b:Hy (List Request),(by refine pred (adB1 (adB1 start a) b) ?_;exact fun ρ=>ρ.1.2 <+: ρ.2)→incl (f a) (f b)) ∧
        ∀ l:Hy (List Request),(by refine pred (adB1 (adB1 start l) capacity) ?_;exact fun ρ=>List.length ρ.1.2≤ρ.2) →
          viable (f l) 3 ∧
          ∀ q:Hy Request,(by refine pred (adB1 (adB1 start l) q) ?_;exact fun ρ=>ρ.2∈ρ.1.2)→(by refine pred (adB1 (adB1 start q) dial) ?_;exact fun ρ=>Query.Below ρ.1.2 ρ.2.N) →
            response (f l) r q:=by
    (revert ok;revert v;revert b;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start origin) A) desk) dial) r) capacity) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,A⟩,cap3⟩,cap4⟩,r⟩,cap6⟩ b v ok)
    exact Desk.tree ok b _ _ v
  let l (j):=messages (queue j)
  have h' j:=h (l j) (by
    have e:=queue_short j
    unfold l
    (revert e;refine (askSt (adB1 (adB1 (adB1 start (queue j)) capacity) size) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap3⟩ e)
    simpa)
  refine ⟨⟨fun j=>f (l j),?_,?_,fun j=>(h' j).1,?_⟩,lo _⟩
  · intro i j g
    apply m
    have e:=queue_mono g
    unfold l
    (revert e;refine (askSt (adB1 (adB1 (adB1 start (queue i)) (queue j)) size) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap3⟩ e)
    exact e.map _
  · intro j
    have e:=lo (l j)
    (revert e;revert b;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start origin) A) f) size) (queue j)) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨_,cap0⟩,A⟩,f⟩,cap4⟩,cap5⟩ b e);exact b.trans e
  · intro q small
    obtain ⟨a,eq⟩:∃ a:Hy Letter,(by refine pred (adB1 (adB1 start a) q) ?_;exact fun ρ=>decode ρ.1.2=ρ.2):=by (refine (askSt (adB1 start q) _).use ?_;dsimp only [askSt,imB1];rintro ⟨_,q⟩);exact decode_onto _
    obtain ⟨j,aj⟩:=queue_hits a
    have g:=(h' j).2
    have n:=queue_bound j
    have u:=horizon
    have tick:(by refine pred (adB1 (adB1 start dial) size) ?_;exact fun ρ=>ρ.1.2.N=ρ.2*ρ.2):=by unfold dial;(refine (askSt (adB1 (adB1 start precision) size) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨_,cap0⟩,cap1⟩);rfl
    refine ⟨j,?_⟩
    unfold l at g ⊢
    (revert aj;revert eq;revert small;revert u;revert n;revert g;revert tick;revert ok;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start dial) size) (queue j)) desk) origin) f) r) horizonN) q) a) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,cap0⟩,cap2⟩,cap4⟩,cap5⟩,cap6⟩,f⟩,r⟩,cap10⟩,q⟩,a⟩ ok tick g n u small eq aj)
    obtain ⟨s,hs,as'⟩:=List.mem_flatten.mp aj
    change decode a=q at eq;subst q
    exact (g _ (List.mem_map_of_mem hs)
      (tick.symm ▸ bundle_below ((n _ hs).trans u))).lift ok (by rfl) le_rfl
        (bundle_contains as' small)
lemma first:Nonempty (Trail capacity):=by
  have w:=window.2
  obtain ⟨t,_⟩:=trail capacity origin (by (refine (askSt (adB1 start origin) _).use ?_;dsimp only [askSt,imB1];rintro ⟨_,cap0⟩);exact fun _ h=>h) (by
    unfold viable desk origin
    (revert w;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start dial) capacity) size) width) precision) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,cap3⟩,cap5⟩ w)
    exact Tickets.feasible _ _ _ w)
  exact ⟨t⟩
end Run
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Particle
open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical
namespace Run
open ShelfModel Oracle
abbrev Vector:=(Arr Read (fixed ℝ))
abbrev Event:=IPred Vector
abbrev Anchor:=Hy (Finset Reader)
abbrev Calls:=Hy (Finset (Reader→Prop))
def ded (A:Book) (P:Event):Prop:=(by refine pred (adB1 (adB1 (adB1 start desk) A) P) ?_;exact fun ρ=>Desk.Ded ρ.1.1.2 ρ.1.2 1 ρ.2)
def pin (s:Anchor) (v:Vector):Event :=
  (by refine (imB1 (adB1 (adB1 start s) v) _).pick ?_;exact (fun ρ x=>∀ f∈ρ.1.2,x f=ρ.2 f))
namespace Trail
variable {r:(fixed ℕ)} (t:Trail r)
def Knows (P:Event):=∃ i,ded (t.stage i) P
lemma query {s:Anchor} {q:Calls} (hs:Fits s) (hq:Fits q) :
    ∃ i,response (t.stage i) r ((by refine (imB1 (adB1 (adB1 start s) q) _).pick ?_;exact (fun ρ=>(ρ.1.2,ρ.2)))):=by
  apply t.hit
  have a:=size_bound hs
  have b:=size_bound hq
  (revert b;revert a;refine (askSt (adB1 (adB1 (adB1 start s) size) q) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨_,s⟩,cap1⟩,q⟩ a b);exact ⟨a,b⟩
lemma pinned {s:Anchor} (hs:Fits s):∃ v,t.Knows (pin s v):=by
  obtain ⟨i,h⟩:=t.query hs fits_empty
  obtain ⟨v,p⟩:∃ v,ded (t.stage i) (pin s v):=by
    (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start desk) dial) origin) (t.stage i)) r) s) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,cap3⟩,r⟩,s⟩ h);exact let ⟨_,e,_⟩:=h;⟨_,e⟩
  exact ⟨v,i,p⟩
variable {t} {P Q R:Event}
lemma learns {A i} (h:incl A (t.stage i)) (p:ded A P):t.Knows P:=by
  refine ⟨i,?_⟩
  (revert p;revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 start A) (t.stage i)) desk) P) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨_,A⟩,cap1⟩,cap3⟩,P⟩ h p);exact p.mono h
lemma consistent3 (p:t.Knows P) (q:t.Knows Q) (b:t.Knows R) :
    ∃ x,x∈P∧x∈Q∧x∈R:=by
  obtain ⟨i,p⟩:=p
  obtain ⟨j,q⟩:=q
  obtain ⟨k,b⟩:=b
  let l:=i.joint (j.joint k)
  have vi:=t.live l
  have il:=t.mono (show i≤l from i.le_joint_left _)
  have jl:=t.mono (show j≤l from (j.le_joint_left _).trans (i.le_joint_right _))
  have kl:=t.mono (show k≤l from (j.le_joint_right _).trans (i.le_joint_right _))
  (revert b;revert q;revert p;revert kl;revert jl;revert il;revert vi;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start desk) (t.stage l)) (t.stage i)) (t.stage j)) (t.stage k)) P) Q) R) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap3⟩,cap5⟩,cap7⟩,P⟩,Q⟩,R⟩ vi il jl kl p q b)
  exact vi.witness ((p.mono il).pair ((q.mono jl).pair (b.mono kl))) le_rfl
lemma consistent (p:t.Knows P) (q:t.Knows Q) :
    ∃ x,x∈P∧x∈Q :=
  let ⟨_,a,b,_⟩:=consistent3 p q q;⟨_,a,b⟩
def atCost (f:Read) (a:(fixed ℝ)):Event:=(by refine (imB1 (adB1 (adB1 start f) a) _).pick ?_;exact (fun ρ x=>x ρ.1.2=ρ.2))
variable (t)
lemma atExists (f:Read):∃ a,t.Knows (atCost f a):=by
  obtain ⟨v,i,h⟩:=t.pinned (fits_singleton ((by refine (imB1 (adB1 start f) _).pick ?_;exact (fun ρ=>ρ.2)):Hy Reader))
  refine ⟨v f,i,?_⟩
  (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 start desk) (t.stage i)) f) v) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,f⟩,v⟩ h);exact h.implies fun _ e=>e _ (mem_singleton_self _)
def residual (f:Read):=(t.atExists f).choose
lemma exactCost (f):t.Knows (atCost f (t.residual f)):=(t.atExists f).choose_spec
lemma at_pin {s v} (p:t.Knows (pin s v)) (f:Read) (hf:inSet (asReader f) s) :
    t.residual f=v f:=by
  obtain ⟨x,a,b⟩:=consistent p (t.exactCost f)
  (revert hf;revert b;revert a;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start s) v) x) f) (residual t f)) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨_,s⟩,v⟩,x⟩,f⟩,cap5⟩ a b hf)
  exact b.symm.trans (a _ hf)
set_option maxHeartbeats 610000 in
def observer:Observer True where
  eval f:=precision - t.residual f
  realize s w hs hw:=by
    obtain ⟨v,p⟩:=t.pinned hs
    let T:Event :=
      (by refine (imB1 (adB1 (adB1 (adB1 start width) w) precision) _).pick ?_;exact (fun ρ x=>∃ σ,(Supports σ fun u=>Nat.cast #u≤ρ.1.1.2∧ρ.1.2 ⊆ u) ∧ ∀ (f:Reader),DFunLike.coe σ f=ρ.2 - x f))
    have k:t.Knows T:=by
      apply learns (t.low .first)
      have nw:=size_bound hw
      unfold T ded desk origin
      (revert nw;refine (askSt (adB1 (adB1 (adB1 (adB1 start w) size) precision) width) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨_,w⟩,cap1⟩,cap3⟩,cap4⟩ nw)
      exact Tickets.honored _ _ _ (by rfl) w nw
    obtain ⟨x,hx,g⟩:=consistent p k
    unfold T at g
    obtain ⟨σ,h,e⟩ :
        ∃ σ:Hy Form,
          coreHonors σ w ∧
          ∀ f:Read,coreApply σ f=precision - x f:=by (revert g;refine (askSt (adB1 (adB1 (adB1 (adB1 start width) w) precision) x) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨_,cap0⟩,w⟩,cap2⟩,x⟩ g);exact g
    refine ⟨σ,?_,fun _=>h,?_⟩
    · (revert h;refine (askSt (adB1 (adB1 (adB1 start σ) width) w) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨_,σ⟩,cap1⟩,w⟩ h);exact h.mono (by simp)
    · intro f hf
      change precision - t.residual f=coreApply σ f
      rw [e,t.at_pin p f hf]
      (revert hf;revert hx;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start s) v) x) f) precision) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨_,s⟩,v⟩,x⟩,f⟩,cap6⟩ hx hf)
      rw [hx f hf]
end Trail
end Run
end Particle
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
variable {x y:(fixed ℝ)}
omit [Group G] [HIdx S] in
private lemma stepCoeffRep {d:ShelfModel.Stage} {a:Sample→Type} {i j:S} {g:Hy G}
    {M:∀ t,Matrix (a t) (a t) (MonoidAlgebra K G)}
    {u v:∀ t,a t} {w:Sample→G}
    (hS:NSA.Rep d S a) (hA:NSA.Rep d A M) (hi:NSA.Rep d i u) (hj:NSA.Rep d j v) (hg:NSA.Rep d g w) :
    NSA.Rep d (A.coeff i j g) (fun t=>(M t (u t) (v t)).coeff (w t)) :=
  zr (zm (zm (zm (zm (zm zk hS) hA) hi) hj) hg)
lemma Bdd.mono (h:A.Bdd x) (e:x≤y):A.Bdd y:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)} {x:ℝ},(∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp x) → ∀ {y:ℝ},x≤y → ∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp y by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zx (x) (zs (ℝ)) (fun w6 w7=>(zp (h) (zq (zm (zm (zm zk (w2.reidx w3)) w5) w7)) (fun w8 w9=>(zx (y) (zs (ℝ)) (fun w10 w11=>(zp (e) (ple (w7.reidx w8) w11) (fun w12 w13=>(zb (zf (zq (zm (zm (zm zk (((w2.reidx w3).reidx w8).reidx w12)) ((w5.reidx w8).reidx w12)) (w11.reidx w12))) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w8.run i)) (w12.run w14)) ((fun i=>w4 (w8.run i)) (w12.run w14)) ((fun i=>w6 (w8.run i)) (w12.run w14)) (w9 (w12.run w14)) (w10 (w12.run w14)) (w13 w14))))))))))))))))))));intro S A x h y e
  exact fun _ _ _ _=>(h ..).trans (Real.exp_le_exp.mpr e)
lemma Bdd.logHouse_le (h:A.Bdd x) (hx:0≤x):A.logHouse≤x:=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)} {x:ℝ},(∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp x)→0≤x→sInf {c:ℝ | 0≤c ∧ ∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c}≤x by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zx (x) (zs (ℝ)) (fun w6 w7=>(zp (h) (zq (zm (zm (zm zk (w2.reidx w3)) w5) w7)) (fun w8 w9=>(zp (hx) (ple (zs (0)) (w7.reidx w8)) (fun w10 w11=>(zb (zf (ple (by exact zr (zm (zm zk (((w2.reidx w3).reidx w8).reidx w10)) ((w5.reidx w8).reidx w10))) ((w7.reidx w8).reidx w10)) (fun w12=>(@q7 ((fun i=>(fun i=>w1 (w3.run i)) (w8.run i)) (w10.run w12)) ((fun i=>w4 (w8.run i)) (w10.run w12)) ((fun i=>w6 (w8.run i)) (w10.run w12)) (w9 (w10.run w12)) (w11 w12))))))))))))))))));intro S A x h hx
  exact csInf_le ⟨0,fun _ he=>he.1⟩ ⟨hx,h⟩
def archBdd (a:Hy K) (x:(fixed ℝ)):Prop :=
  (readProp ((_:(_:PUnit.{1})×K)×ℝ) (fun ρ=>∀ (v:Arch K), ‖v ρ.1.2‖ ≤ Real.exp ρ.2) (Prog.push _ (fun ρ=>ℝ) _ (Prog.push _ (fun ρ=>K) _ Prog.empty (a)) (x)))
omit [Group G] [HIdx S] in
lemma bdd_iff:A.Bdd x ↔ ∀ i j g,archBdd (A.coeff i j g) x:=by (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)} {x:ℝ},(∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp x) ↔ ∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp x by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zx (x) (zs (ℝ)) (fun w6 w7=>(zb (zf (zi (zq (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ℝ)) (F:=(fun ρ=>∀ (i j:ρ.1.1.2) (g:G) (v:Arch K), ‖v ((ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2)) (zm (zm (zm zk (w2.reidx w3)) w5) w7)) (zl (w2.reidx w3) (fun w8 w9 w10 w11=>(zl ((w2.reidx w3).reidx w9) (fun w12 w13 w14 w15=>(zl (zs (G)) (fun w16 w17 w18 w19=>(zq (Γ:=((_:(_:PUnit.{1})×K)×ℝ)) (F:=(fun ρ=>∀ (v:Arch K), ‖v ρ.1.2‖ ≤ Real.exp ρ.2)) (zm (zm zk (stepCoeffRep (K:=K) (G:=G) ((((w2.reidx w3).reidx w9).reidx w13).reidx w17) (((w5.reidx w9).reidx w13).reidx w17) ((w11.reidx w13).reidx w17) (w15.reidx w17) w19)) (((w7.reidx w9).reidx w13).reidx w17)))))))))) (fun w8=>(@q7 (w1 (w3.run w8)) (w4 w8) (w6 w8))))))))))))));intro S A x;rfl
omit [Group G] [HIdx S] in
private lemma arch_zeroStep (c:fixed ℝ):archBdd (0:Hy K) c:=by
  (refine (askB1 (adB1 start c) _).use ?_;dsimp only [askB1,imB1];rintro ⟨_,c⟩);simp [Real.exp_nonneg]
lemma Binary.bdd (h:A.Binary):A.Bdd 0:=by
  apply bdd_iff.mpr
  intro i j g
  rcases h i j g with e|e <;> rw [e]
  · exact arch_zeroStep _
  · refine (askB1 start _).use ?_
    dsimp only [askB1,imB1]
    intro;simp
variable [NumberField K]
private lemma house_spec (A:Op S K G):0≤A.logHouse∧A.Bdd A.logHouse:=by
  have hf:IsHFinite S:=(inferInstance:HFinite S).out
  (suffices q7:∀ {S:Type},Finite S → ∀ (A:Matrix S S (MonoidAlgebra K G)),0 ≤ sInf {c:ℝ | 0≤c ∧ ∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c} ∧ ∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp (sInf {c:ℝ | 0≤c ∧ ∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c}) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zp (hf) (rep_finite w2) (fun w3 w4=>(zd (A) (zt (zm (zm zk (w2.reidx w3)) (w2.reidx w3))) (fun w5 w6 w7=>(zb (zf (za (ple (zs (0)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w5)) w7))) (zq (zm (zm (zm zk ((w2.reidx w3).reidx w5)) w7) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w5)) w7))))) (fun w8=>(@q7 ((fun i=>w1 (w3.run i)) (w5.run w8)) (w4 (w5.run w8)) (w6 w8))))))))))))));intro S hf A
  let s:={c:ℝ | 0≤c ∧ ∀ i j g (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c}
  change sInf s∈s
  refine IsClosed.csInf_mem ?_ ?_ ⟨0,fun _ hc=>hc.1⟩
  · unfold s
    rw [Set.ofPred_and]
    refine isClosed_Ici.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_iInter fun g =>
      isClosed_iInter fun _=>isClosed_le continuous_const Real.continuous_exp
  obtain ⟨M,h⟩:=Finite.exists_le fun t :
      (Σ i:S,Σ j:S,(A i j).coeff.support)×Arch K => ‖t.2 ((A t.1.1 t.1.2.1).coeff t.1.2.2)‖
  refine ⟨max 0 M,le_max_left _ _,fun i j g v => ?_⟩
  by_cases e:(A i j).coeff g=0
  · simp [e,Real.exp_nonneg]
  refine le_trans (h (⟨i,j,g,Finsupp.mem_support_iff.mpr e⟩,v)) ?_
  linarith [Real.add_one_le_exp (max 0 M),le_max_right (0:ℝ) M]
lemma bdd_logHouse (A:Op S K G):A.Bdd A.logHouse:=(house_spec A).2
lemma logHouse_nonneg (A:Op S K G):0≤A.logHouse:=(house_spec A).1
lemma logHouse_le_iff:A.logHouse≤x↔0≤x∧A.Bdd x :=
  ⟨fun e=>⟨A.logHouse_nonneg.trans e,A.bdd_logHouse.mono e⟩,
   fun ⟨h,k⟩=>k.logHouse_le h⟩
lemma From.bdd {S':NSA.Obj.{0}} {G':Type} {C:Op S' K G'}
    (h:A.From C) (k:C.Bdd x):A.Bdd x:=by
  apply bdd_iff.mpr
  intro i j g
  rcases h i j g with e|⟨u,v,w,e⟩ <;> rw [e]
  · exact arch_zeroStep x
  · exact bdd_iff.mp k u v w
lemma From.logHouse_le {S':NSA.Obj.{0}} {G':Type} [Group G'] [HIdx S'] {C:Op S' K G'}
    (h:A.From C):A.logHouse≤C.logHouse :=
  (h.bdd C.bdd_logHouse).logHouse_le C.logHouse_nonneg
lemma Binary.logHouse (h:A.Binary):A.logHouse=0 :=
  (h.bdd.logHouse_le le_rfl).antisymm A.logHouse_nonneg
@[simp] theorem logHouse_neg (A:Op S K G):(-A).logHouse=A.logHouse:=by
  (suffices q7:∀ {S:Type} (A:Matrix S S (MonoidAlgebra K G)),sInf {c:ℝ | 0≤c ∧ ∀ (i j:S) (g:G) (v:Arch K), ‖v (((-A) i j).coeff g)‖ ≤ Real.exp c}=sInf {c:ℝ | 0≤c ∧ ∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c} by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zb (zf (ze (by exact zr (zm (zm zk (w2.reidx w3)) (by exact zr (zm (zm (zm zk (w2.reidx w3)) (w2.reidx w3)) w5)))) (by exact zr (zm (zm zk (w2.reidx w3)) w5))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro S A;simp
lemma Bdd.add (h:A.Bdd x) (k:B.Bdd y):(A+B).Bdd (max x y+1):=by
  (revert h k;refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) B) y) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,B⟩,y⟩ h k)
  intro i j g v
  simp only [Matrix.add_apply,MonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]
  refine (norm_add_le _ _).trans ((add_le_add (h ..) (k ..)).trans ?_)
  rw [Real.exp_add]
  nlinarith [Real.exp_le_exp.mpr (le_max_left x y),Real.exp_le_exp.mpr (le_max_right x y),
    Real.add_one_le_exp 1,Real.exp_pos (max x y)]
private lemma norm_sum_aux {ι:Type} (s:Finset ι) {f:ι→ℂ} {a b:ℝ}
    (hs:(s.card:ℝ)≤Real.exp b) (h:∀ i, ‖f i‖ ≤ Real.exp a) :
    ‖∑ i∈s,f i‖ ≤ Real.exp (a+b):=by
  refine (norm_sum_le_of_le _ fun i _=>h i).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
lemma Bdd.mul (h:A.Bdd x) (k:B.Bdd y) {s:Finset G} (hs:A.Supported s) :
    (A*B).Bdd (x+y+std (s.card:ℝ)+hlog (hcard S)):=by
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)} {x:ℝ},(∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp x) → ∀ {B:Matrix S S (MonoidAlgebra K G)} {y:ℝ},(∀ (i j:S) (g:G) (v:Arch K), ‖v ((B i j).coeff g)‖ ≤ Real.exp y)→(∀ (i j:S) (g:G),(A i j).coeff g≠0 → g ∈ ↑s) → ∀ (capture:Fintype S) (i j:S) (g:G) (v:Arch K), ‖v (((A*B) i j).coeff g)‖ ≤ Real.exp (x+y + ↑s.card+Real.log ↑(Nat.card S)) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zx (x) (zs (ℝ)) (fun w6 w7=>(zp (h) (zq (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ℝ)) (F:=(fun ρ=>∀ (i j:ρ.1.1.2) (g:G) (v:Arch K), ‖v ((ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2)) (zm (zm (zm zk (w2.reidx w3)) w5) w7)) (fun w8 w9=>(zd (B) (zt (zm (zm zk ((w2.reidx w3).reidx w8)) ((w2.reidx w3).reidx w8))) (fun w10 w11 w12=>(zx (y) (zs (ℝ)) (fun w13 w14=>(zp (k) (zq (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ℝ)) (F:=(fun ρ=>∀ (i j:ρ.1.1.2) (g:G) (v:Arch K), ‖v ((ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2)) (zm (zm (zm zk (((w2.reidx w3).reidx w8).reidx w10)) w12) w14)) (fun w15 w16=>(zp (hs) (zq (zm (zm zk ((((w2.reidx w3).reidx w8).reidx w10).reidx w15)) (((w5.reidx w8).reidx w10).reidx w15))) (fun w17 w18=>(zd (idxFin) (zt (zm zk (((((w2.reidx w3).reidx w8).reidx w10).reidx w15).reidx w17))) (fun w19 w20 w21=>(zb (zf (zq (Γ:=((_:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 (MonoidAlgebra K G))×ℝ)) (F:=(fun ρ=>∀ (i j:ρ.1.1.2) (g:G) (v:Arch K), ‖v ((ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2)) (zm (zm (zm zk ((((((w2.reidx w3).reidx w8).reidx w10).reidx w15).reidx w17).reidx w19)) (by exact zr (zm (zm (zm (zm (zm (zm zk ((((((w2.reidx w3).reidx w8).reidx w10).reidx w15).reidx w17).reidx w19)) ((((((w2.reidx w3).reidx w8).reidx w10).reidx w15).reidx w17).reidx w19)) ((((((w2.reidx w3).reidx w8).reidx w10).reidx w15).reidx w17).reidx w19)) w21) (((((w5.reidx w8).reidx w10).reidx w15).reidx w17).reidx w19)) (((w12.reidx w15).reidx w17).reidx w19)))) (pa (pa (pa (((((w7.reidx w8).reidx w10).reidx w15).reidx w17).reidx w19) (((w14.reidx w15).reidx w17).reidx w19)) (zs (s.card:ℝ))) (Lift.rep_map Real.log (Lift.rep_map (fun a:ℕ=>(a:ℝ)) (rep_hcard ((((((w2.reidx w3).reidx w8).reidx w10).reidx w15).reidx w17).reidx w19))))))) (fun w22=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w8.run i)) (w10.run i)) (w15.run i)) (w17.run i)) (w19.run w22)) ((fun i=>(fun i=>(fun i=>(fun i=>w4 (w8.run i)) (w10.run i)) (w15.run i)) (w17.run i)) (w19.run w22)) ((fun i=>(fun i=>(fun i=>(fun i=>w6 (w8.run i)) (w10.run i)) (w15.run i)) (w17.run i)) (w19.run w22)) ((fun i=>(fun i=>(fun i=>w9 (w10.run i)) (w15.run i)) (w17.run i)) (w19.run w22)) ((fun i=>(fun i=>w11 (w15.run i)) (w17.run i)) (w19.run w22)) ((fun i=>(fun i=>w13 (w15.run i)) (w17.run i)) (w19.run w22)) ((fun i=>w16 (w17.run i)) (w19.run w22)) (w18 (w19.run w22)) (w20 w22))))))))))))))))))))))))));intro S A x h B y k hs capture
  intro i j g v
  rw [Matrix.mul_apply,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,map_sum,
    Nat.card_eq_fintype_card]
  have:Nonempty S:=⟨i⟩
  refine norm_sum_aux _ (by rw [Finset.card_univ,Real.exp_log (by positivity)]) ?_
  intro l
  rw [MonoidAlgebra.coeff_mul_apply_left,Finsupp.sum,map_sum]
  have sub:(A i l).coeff.support ⊆ s:=fun g hg=>hs i l g (Finsupp.mem_support_iff.mp hg)
  have le:=Finset.card_le_card sub
  refine norm_sum_aux _ ((Nat.cast_le.mpr le).trans ?_) ?_
  · linarith [Real.add_one_le_exp s.card]
  intro g'
  rw [map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul (h ..) (k ..) (norm_nonneg _) (Real.exp_nonneg _)
lemma bdd_scalar {a:Hy K} (ha:archBdd a x):(scalar a:Op S K G).Bdd x :=
  bdd_iff.mpr fun _ _ _=>by
    rw [coeff_scalar];split
    · exact ha
    · exact arch_zeroStep x
lemma bdd_scalar_iff [Nonempty S] {a:Hy K} :
    (scalar a:Op S K G).Bdd x↔archBdd a x:=by
  inhabit S.El
  exact ⟨fun h=>by simpa [coeff_scalar] using bdd_iff.mp h default default 1,bdd_scalar⟩
lemma Bdd.scalar_mul (h:A.Bdd x) {a:Hy K} (ha:archBdd a y) :
    (scalar a*A).Bdd (y+x):=by
  refine bdd_iff.mpr fun i j g => ?_
  rw [coeff_scalar_mul]
  (suffices q7:∀ {S:Type} {A:Matrix S S (MonoidAlgebra K G)} {x:ℝ},(∀ (i j:S) (g:G) (v:Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp x) → ∀ {a:K} {y:ℝ},(∀ (v:Arch K), ‖v a‖ ≤ Real.exp y) → ∀ (i j:S) (g:G) (v:Arch K), ‖v (a*(A i j).coeff g)‖ ≤ Real.exp (y+x) by exact (zc (fun w0=>(zx (S) (zs (Type)) (fun w1 w2=>(zd (A) (zt (zm (zm zk w2) w2)) (fun w3 w4 w5=>(zx (x) (zs (ℝ)) (fun w6 w7=>(zp (h) (zq (zm (zm (zm zk (w2.reidx w3)) w5) w7)) (fun w8 w9=>(zx (a) (zs (K)) (fun w10 w11=>(zx (y) (zs (ℝ)) (fun w12 w13=>(zp (ha) (zq (Γ:=((_:(_:PUnit.{1})×K)×ℝ)) (F:=(fun ρ=>∀ (v:Arch K), ‖v ρ.1.2‖ ≤ Real.exp ρ.2)) (zm (zm zk w11) w13)) (fun w14 w15=>(zd (i) (((w2.reidx w3).reidx w8).reidx w14) (fun w16 w17 w18=>(zd (j) ((((w2.reidx w3).reidx w8).reidx w14).reidx w16) (fun w19 w20 w21=>(zx (g) (zs (G)) (fun w22 w23=>(zb (zf (zq (Γ:=((_:(_:PUnit.{1})×K)×ℝ)) (F:=(fun ρ=>∀ (v:Arch K), ‖v ρ.1.2‖ ≤ Real.exp ρ.2)) (zm (zm zk (pm (((w11.reidx w14).reidx w16).reidx w19) (stepCoeffRep (K:=K) (G:=G) (((((w2.reidx w3).reidx w8).reidx w14).reidx w16).reidx w19) ((((w5.reidx w8).reidx w14).reidx w16).reidx w19) (w18.reidx w19) w21 w23))) (pa (((w13.reidx w14).reidx w16).reidx w19) ((((w7.reidx w8).reidx w14).reidx w16).reidx w19)))) (fun w24=>(@q7 ((fun i=>(fun i=>(fun i=>(fun i=>w1 (w3.run i)) (w8.run i)) (w14.run i)) (w16.run i)) (w19.run w24)) ((fun i=>(fun i=>(fun i=>w4 (w8.run i)) (w14.run i)) (w16.run i)) (w19.run w24)) ((fun i=>(fun i=>(fun i=>w6 (w8.run i)) (w14.run i)) (w16.run i)) (w19.run w24)) ((fun i=>(fun i=>w9 (w14.run i)) (w16.run i)) (w19.run w24)) ((fun i=>(fun i=>w10 (w14.run i)) (w16.run i)) (w19.run w24)) ((fun i=>(fun i=>w12 (w14.run i)) (w16.run i)) (w19.run w24)) ((fun i=>w15 (w16.run i)) (w19.run w24)) (w17 (w19.run w24)) (w20 w24) (w22 w24))))))))))))))))))))))))))));intro S A x h a y ha i j g
  intro v
  rw [map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul (ha _) (h ..) (norm_nonneg _) (Real.exp_nonneg _)
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S] {A B:Op S K G}
private lemma ratio (A:Op S K G) :
    0≤(A.rawRank:(fixed ℝ))/hcard S∧(A.rawRank:(fixed ℝ))/hcard S≤1:=by
  (refine (ask (ad (ad (ad start S) (idxFin (I:=S))) A) _).use ?_;rintro ⟨⟨⟨_,S⟩,cap1⟩,A⟩;letI:=cap1)
  constructor
  · positivity
  rw [Nat.card_eq_fintype_card]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Matrix.rank_le_card_width _
lemma rank_hasSt (A:Op S K G) :
    HasSt ((A.rawRank:(fixed ℝ))/hcard S) A.rank:=by
  apply has_sts
  rcases ratio A with ⟨h,k⟩
  (apply Grow.of_nonneg_le <;> first | positivity | linarith only [k,trop_hnatCast A.rawRank,trop_hnatCast (hcard S)])
lemma rank_nonneg (A:Op S K G):0≤A.rank :=
  (HasSt.zero.le A.rank_hasSt).mpr (.of_le (ratio A).1)
lemma rank_le_one (A:Op S K G):A.rank≤1 :=
  (A.rank_hasSt.le HasSt.one).mpr (.of_le (ratio A).2)
@[simp] theorem rank_one [Nonempty S]:(1:Op S K G).rank=1 :=
  pure_one.rank_one isUnit_one
lemma rank_mono (h:A.rawRank≤B.rawRank):A.rank≤B.rank:=by
  apply (A.rank_hasSt.le B.rank_hasSt).mpr
  apply AlmostLE.of_le
  (revert h;refine (ask (ad (ad (ad (ad start S) (idxFin (I:=S))) A) B) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,cap1⟩,A⟩,B⟩ h;letI:=cap1)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
private noncomputable def matRankStep (M:HMatrix S S K):fixed ℕ :=
  (by refine (imB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) M) _).pick ?_;exact (fun ρ=>letI:=ρ.1.2;Matrix.rank ρ.2))
private lemma matRank_eq (A:Op S K G):A.rawRank=matRankStep A.matrix:=by
  refine (askB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) A) _).use ?_
  dsimp only [askB1,imB1]
  rintro ⟨⟨⟨_,S⟩,cap⟩,A⟩;rfl
private lemma rank_productStep (M N:HMatrix S S K) :
    matRankStep (M*N) ≤ matRankStep M∧matRankStep (M*N) ≤ matRankStep N:=by
  refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) M) N) _).use ?_
  dsimp only [askB1,imB1]
  rintro ⟨⟨⟨⟨_,S⟩,cap⟩,M⟩,N⟩;letI:=cap
  exact ⟨Matrix.rank_mul_le_left M N,Matrix.rank_mul_le_right M N⟩
lemma Pure.rank_mul_le_left (h:A.Pure) (k:B.Pure):(A*B).rank≤A.rank:=by
  apply rank_mono
  rw [matRank_eq,matRank_eq,h.matrix_mul k]
  exact (rank_productStep ..).1
lemma Pure.rank_mul_le_right (h:A.Pure) (k:B.Pure):(A*B).rank≤B.rank:=by
  apply rank_mono
  rw [matRank_eq,matRank_eq,h.matrix_mul k]
  exact (rank_productStep ..).2
lemma rawRank_mask (f:IPred S) :
    (mask f:Op S K G).rawRank=(by refine (im (ad (ad start S) f) _).pick ?_;exact (fun ρ=>Nat.card { i // ρ.2 i })):=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) (idxDec (I:=S))) f) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨_,S⟩,cap1⟩,cap2⟩,f⟩;letI:=cap1;letI:=cap2)
  classical
  let M:=Matrix.diagonal (fun i=>if f i then (1:K) else 0)
  apply Eq.trans (b:=M.rank)
  · congr 1
    ext i j
    simp [M,Matrix.diagonal_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · simp [M,Matrix.rank_diagonal,Nat.card_eq_fintype_card]
lemma mask_rank_add (f g:IPred S) (h:mask f*(mask g:Op S K G)=0) :
    (mask f+(mask g:Op S K G)).rank=(mask f:Op S K G).rank+(mask g:Op S K G).rank:=by
  apply (rank_hasSt _).unique
  suffices ((mask f+(mask g:Op S K G)).rawRank:(fixed ℝ)) =
      ((mask f:Op S K G).rawRank:(fixed ℝ))+((mask g:Op S K G).rawRank:(fixed ℝ)) by
    rw [this,add_div];exact (rank_hasSt _).add (rank_hasSt _)
  have hfg:∀ i,i∈f→i∈g→False:=by
    intro i hi hj
    have t:=congrArg (fun A:Op S K G=>A.coeff i i 1) h
    change (mask f*(mask g:Op S K G)).coeff i i 1=(0:Op S K G).coeff i i 1 at t
    simp [coeff_mask_mul,coeff_mask,hi,hj] at t
  let u:IPred S:=(by refine (im (ad (ad (ad start S) f) g) _).pick ?_;exact (fun ρ i=>ρ.1.2 i∨ρ.2 i))
  have hu (i:S):i∈u↔i∈f∨i∈g:=by
    unfold u
    refine (ask (ad (ad (ad (ad start S) f) g) i) _).use ?_
    rintro ⟨⟨⟨⟨_,S⟩,f⟩,g⟩,i⟩;rfl
  have he:mask f+(mask g:Op S K G)=mask u:=by
    apply Op.ext
    intro i j z
    rw [coeff_add,coeff_mask,coeff_mask,coeff_mask]
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    · exact (hfg i h1.2.2 h2.2.2).elim
    · exact (hfg i h1.2.2 h2.2.2).elim
    · exact add_zero _
    · exact (h3 ⟨h1.1,h1.2.1,(hu i).mpr (.inl h1.2.2)⟩).elim
    · exact zero_add _
    · exact (h3 ⟨h2.1,h2.2.1,(hu i).mpr (.inr h2.2.2)⟩).elim
    · rcases (hu i).mp h3.2.2 with e|e
      · exact (h1 ⟨h3.1,h3.2.1,e⟩).elim
      · exact (h2 ⟨h3.1,h3.2.1,e⟩).elim
    · exact zero_add _
  rw [he,rawRank_mask,rawRank_mask,rawRank_mask]
  unfold u
  have:HFinite S:=inferInstance
  (revert hfg this;refine (ask (ad (ad (ad start S) f) g) _).use ?_;rintro ⟨⟨⟨_,S⟩,f⟩,g⟩ hfg this)
  classical
  let:=Fintype.ofFinite S
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_subtype_or_disjoint f g
    (fun _ h k i hi=>hfg i (h i hi) (k i hi))
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.NSA.Scale
structure MatZ (G:Scale) (I J:Obj.{0}) [G.Small I] [G.Small J] where
  entry:I→J→G.Integer
  legal:Legal entry
namespace MatZ
variable {G:Scale} {I J K:Obj.{0}} [G.Small I] [G.Small J] [G.Small K]
instance:CoeFun (G.MatZ I J) (fun _=>I→J→G.Integer):=⟨entry⟩
def raw (A:G.MatZ I J):(Arr I ((Arr J (fixed ℤ)))) :=
  ipack fun i=>ipack fun j=>(A i j:(fixed ℤ))
instance:Law (G.MatZ I J) (internalSpace Dyn.{0}):=Law.pull raw
instance:AllLegal (G.MatZ I J):=⟨fun A=>legal_all A.raw⟩
lemma legal_raw:Legal (@raw G):=by
  refine legal_fun fun _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun _ _ _ _=>plot_fun fun T _ A hA => ?_
  exact hA
private lemma plotTargetStep {T:Probe} {J:T→Obj.{0}} (hJ:Plot J) :
    Plot (fun k=>Arr (J k) (fixed ℤ)) :=
  Transfer.Prog.plot_readType ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2→ρ.2)
    (Transfer.Prog.plot_push ((_:PUnit.{1})×Type) (fun _=>Type)
      (Transfer.Prog.plot_push PUnit.{1} (fun _=>Type) (legal_auto Transfer.Prog.empty T) hJ)
      (legal_auto (fixed ℤ) T))
lemma legal_mk:Legal (@MatZ.mk G):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun _ bR2 bX2 bH2=>plot_fun fun _ bR3 bX3 bH3=>plot_fun fun _ bR4 bX4 bH4=>plot_fun fun T bR5 e he => ?_;let I:=fun j=>bX0 (bR1 (bR2 (bR3 (bR4 (bR5 j)))));have hI:Plot I:=(((((bH0.reindex bR1).reindex bR2).reindex bR3).reindex bR4).reindex bR5);let J:=fun j=>bX1 (bR2 (bR3 (bR4 (bR5 j))));have hJ:Plot J:=((((bH1.reindex bR2).reindex bR3).reindex bR4).reindex bR5);let m:=fun j=>bX2 (bR3 (bR4 (bR5 j)));have hm:Plot m:=(((bH2.reindex bR3).reindex bR4).reindex bR5);let n:=fun j=>bX3 (bR4 (bR5 j));have hn:Plot n:=((bH3.reindex bR4).reindex bR5);let f:=fun j=>bX4 (bR5 j);have hf:Plot f:=(bH4.reindex bR5)
  letI:∀ k,Testable (I k):=fun k => @Small.testable G _ (m k)
  refine show Plot (fun k=>ipack fun i=>ipack fun j=>(f k i j:(fixed ℤ))) from plot_ipack hI (plotTargetStep hJ) ?_
  refine plot_fun fun U r i hi => ?_
  letI:∀ k,Testable (J (r k)):=fun k => @Small.testable G _ (n (r k))
  refine plot_ipack (hJ.reindex r) (legal_auto (fixed ℤ) U) ?_
  exact plot_fun fun V t j hj=>plot_val (((hf.reindex r).app hi).reindex t |>.app hj)
lemma raw_apply (A:G.MatZ I J) (i j):A.raw i j=A i j:=by
  unfold raw
  letI:=Small.testable G I
  letI:=Small.testable G J
  rw [ipack_apply _ i,ipack_apply _ j]
  · exact legal_fun fun T _ hj=>plot_val (((A.legal T).app (legal_auto i T)).app hj)
  · exact legal_fun fun T _ hi=>plot_ipack (legal_auto J T) (legal_auto (fixed ℤ) T)
      (plot_fun fun U t _ hj=>plot_val (((A.legal U).app (hi.reindex t)).app hj))
lemma legal_entry:Legal (@entry G):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun _ bR2 bX2 bH2=>plot_fun fun _ bR3 bX3 bH3=>plot_fun fun _ bR4 bX4 bH4=>plot_fun fun _ bR5 bX5 bH5=>plot_fun fun T bR6 j hj => ?_;let I:=fun j=>bX0 (bR1 (bR2 (bR3 (bR4 (bR5 (bR6 j))))));have hI:Plot I:=((((((bH0.reindex bR1).reindex bR2).reindex bR3).reindex bR4).reindex bR5).reindex bR6);let J:=fun j=>bX1 (bR2 (bR3 (bR4 (bR5 (bR6 j)))));have hJ:Plot J:=(((((bH1.reindex bR2).reindex bR3).reindex bR4).reindex bR5).reindex bR6);let m:=fun j=>bX2 (bR3 (bR4 (bR5 (bR6 j))));have hm:Plot m:=((((bH2.reindex bR3).reindex bR4).reindex bR5).reindex bR6);let n:=fun j=>bX3 (bR4 (bR5 (bR6 j)));have hn:Plot n:=(((bH3.reindex bR4).reindex bR5).reindex bR6);let A:=fun j=>bX4 (bR5 (bR6 j));have hA:Plot A:=((bH4.reindex bR5).reindex bR6);let i:=fun j=>bX5 (bR6 j);have hi:Plot i:=(bH5.reindex bR6)
  change Plot (fun k=>(A k (i k) (j k):(fixed ℤ)))
  simp_rw [←raw_apply]
  have hT:Plot (fun k=>Arr (J k) (fixed ℤ)):=plotTargetStep hJ
  exact (((legal_ieval.map hJ).app (legal_auto (fixed ℤ) T)).app
    ((((legal_ieval.map hI).app hT).app ((((legal_raw.map hI).app hJ).app hm).app hn |>.app hA)).app hi)).app hj
private lemma liftEntry {T:Probe} {I J:T→Obj.{0}}
    {m:∀ t,G.Small (I t)} {n:∀ t,G.Small (J t)}
    (hI:Plot I) (hJ:Plot J) (hm:Plot m) (hn:Plot n)
    {A:∀ t, @MatZ G (I t) (J t) (m t) (n t)}
    (hA:Plot (fun t i j=>A t i j)):Plot A :=
  (((((legal_mk.map hI).app hJ).app hm).app hn).app hA).app (plot_proof (fun t=>(A t).legal))
instance:Zero (G.MatZ I J):=⟨⟨fun _ _=>0,by exact byPlot _⟩⟩
instance:Add (G.MatZ I J):=⟨fun A B=>⟨fun i j=>A i j+B i j,legal_fun fun T _ hi=>plot_fun fun U t _ hj=>(Integer.legal_add.map (((A.legal U).app (hi.reindex t)).app hj)).app (((B.legal U).app (hi.reindex t)).app hj)⟩⟩
instance:Neg (G.MatZ I J):=⟨fun A=>⟨fun i j => -A i j,legal_fun fun T _ hi=>plot_fun fun U t _ hj=>Integer.legal_neg.map (((A.legal U).app (hi.reindex t)).app hj)⟩⟩
lemma legal_zero:Legal
    (fun I J [G.Small I] [G.Small J]=>(0:G.MatZ I J)):=by
  refine legal_fun fun UI I hI =>
    plot_fun fun UJ tJ J hJ =>
    plot_fun fun Um tm m hm =>
    plot_fun fun Un tn n hn =>
    liftEntry (((hI.reindex tJ).reindex tm).reindex tn) ((hJ.reindex tm).reindex tn) (hm.reindex tn) hn <|
    plot_fun fun Ui ti i hi =>
    plot_fun fun Uj tj j hj => ?_
  exact (legal_auto (0:G.Integer) Uj)
lemma legal_add:Legal
    (fun I J [G.Small I] [G.Small J] (A B:G.MatZ I J)=>A+B):=by
  refine legal_fun fun UI I hI =>
    plot_fun fun UJ tJ J hJ =>
    plot_fun fun Um tm m hm =>
    plot_fun fun Un tn n hn =>
    plot_fun fun UA tA A hA =>
    plot_fun fun UB tB B hB =>
    liftEntry (((((hI.reindex tJ).reindex tm).reindex tn).reindex tA).reindex tB) ((((hJ.reindex tm).reindex tn).reindex tA).reindex tB) (((hm.reindex tn).reindex tA).reindex tB) ((hn.reindex tA).reindex tB) <|
    plot_fun fun Ui ti i hi =>
    plot_fun fun Uj tj j hj => ?_
  exact ((Integer.legal_add.map (((((((legal_entry.map (((((((hI.reindex tJ).reindex tm).reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app ((((((hJ.reindex tm).reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app (((((hm.reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app ((((hn.reindex tA).reindex tB).reindex ti).reindex tj)).app (((hA.reindex tB).reindex ti).reindex tj)).app (hi.reindex tj)).app hj)).app (((((((legal_entry.map (((((((hI.reindex tJ).reindex tm).reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app ((((((hJ.reindex tm).reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app (((((hm.reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app ((((hn.reindex tA).reindex tB).reindex ti).reindex tj)).app ((hB.reindex ti).reindex tj)).app (hi.reindex tj)).app hj))
lemma legal_neg:Legal
    (fun I J [G.Small I] [G.Small J] (A:G.MatZ I J) => -A):=by
  refine legal_fun fun UI I hI =>
    plot_fun fun UJ tJ J hJ =>
    plot_fun fun Um tm m hm =>
    plot_fun fun Un tn n hn =>
    plot_fun fun UA tA A hA =>
    liftEntry ((((hI.reindex tJ).reindex tm).reindex tn).reindex tA) (((hJ.reindex tm).reindex tn).reindex tA) ((hm.reindex tn).reindex tA) (hn.reindex tA) <|
    plot_fun fun Ui ti i hi =>
    plot_fun fun Uj tj j hj => ?_
  exact (Integer.legal_neg.map (((((((legal_entry.map ((((((hI.reindex tJ).reindex tm).reindex tn).reindex tA).reindex ti).reindex tj)).app (((((hJ.reindex tm).reindex tn).reindex tA).reindex ti).reindex tj)).app ((((hm.reindex tn).reindex tA).reindex ti).reindex tj)).app (((hn.reindex tA).reindex ti).reindex tj)).app ((hA.reindex ti).reindex tj)).app (hi.reindex tj)).app hj))
@[simp] theorem zero_entry (i j):(0:G.MatZ I J) i j=0:=rfl
@[simp] theorem add_entry (A B:G.MatZ I J) (i j):(A+B) i j=A i j+B i j:=rfl
@[simp] theorem neg_entry (A:G.MatZ I J) (i j):(-A) i j = -A i j:=rfl
lemma ext {A B:G.MatZ I J} (h:A.entry=B.entry):A=B:=by cases A;cases B;cases h;rfl
lemma eq_of_entries {A B:G.MatZ I J} (h:∀ i j,A i j=B i j):A=B :=
  MatZ.ext (funext fun i=>funext fun j=>h i j)
instance:AddCommGroup (G.MatZ I J):={
  nsmul:=nsmulRec
  zsmul:=zsmulRec
  zero_add _:=eq_of_entries fun _ _=>zero_add _
  , add_assoc _ _ _:=eq_of_entries fun _ _=>add_assoc _ _ _
  , add_comm _ _:=eq_of_entries fun _ _=>add_comm _ _
  , add_zero _:=eq_of_entries fun _ _=>add_zero _
  neg_add_cancel _:=eq_of_entries fun _ _=>neg_add_cancel _
}
lemma legal_sub:Legal
    (fun I J [G.Small I] [G.Small J] (A B:G.MatZ I J)=>A-B):=by
  refine legal_fun fun UI I hI =>
    plot_fun fun UJ tJ J hJ =>
    plot_fun fun Um tm m hm =>
    plot_fun fun Un tn n hn =>
    plot_fun fun UA tA A hA =>
    plot_fun fun UB tB B hB =>
    liftEntry (((((hI.reindex tJ).reindex tm).reindex tn).reindex tA).reindex tB) ((((hJ.reindex tm).reindex tn).reindex tA).reindex tB) (((hm.reindex tn).reindex tA).reindex tB) ((hn.reindex tA).reindex tB) <|
    plot_fun fun Ui ti i hi =>
    plot_fun fun Uj tj j hj => ?_
  exact ((Integer.legal_add.map (((((((legal_entry.map (((((((hI.reindex tJ).reindex tm).reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app ((((((hJ.reindex tm).reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app (((((hm.reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app ((((hn.reindex tA).reindex tB).reindex ti).reindex tj)).app (((hA.reindex tB).reindex ti).reindex tj)).app (hi.reindex tj)).app hj)).app (Integer.legal_neg.map (((((((legal_entry.map (((((((hI.reindex tJ).reindex tm).reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app ((((((hJ.reindex tm).reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app (((((hm.reindex tn).reindex tA).reindex tB).reindex ti).reindex tj)).app ((((hn.reindex tA).reindex tB).reindex ti).reindex tj)).app ((hB.reindex ti).reindex tj)).app (hi.reindex tj)).app hj)))
@[simp] theorem sub_entry (A B:G.MatZ I J) (i j):(A-B) i j=A i j - B i j:=by
  rw [sub_eq_add_neg,sub_eq_add_neg];rfl
def comp (A:G.MatZ I J) (B:G.MatZ J K):G.MatZ I K :=
  ⟨fun i k=>Integer.sum (fun j=>A i j*B j k),legal_fun fun P _ hi=>plot_fun fun U t _ hk =>
    ((((Integer.legal_sum (G:=G)).map (legal_auto J U)).app (plot_proof (fun _:U=>(inferInstance:G.Small J)))).app
      (plot_fun fun V u _ hj=>(Integer.legal_mul.map (((A.legal V).app ((hi.reindex t).reindex u)).app hj)).app
       (((B.legal V).app hj).app (hk.reindex u))))⟩
lemma comp_entry (A:G.MatZ I J) (B:G.MatZ J K) (i k) :
    A.comp B i k=Integer.sum (fun j=>A i j*B j k):=rfl
lemma legal_comp:Legal (@comp G):=by
  refine legal_fun fun UI I hI =>
    plot_fun fun UJ tJ J hJ =>
    plot_fun fun UK tK K hK =>
    plot_fun fun Um tm m hm =>
    plot_fun fun Un tn n hn =>
    plot_fun fun Ul tl l hl =>
    plot_fun fun UA tA A hA =>
    plot_fun fun UB tB B hB =>
    liftEntry (((((((hI.reindex tJ).reindex tK).reindex tm).reindex tn).reindex tl).reindex tA).reindex tB) (((((hK.reindex tm).reindex tn).reindex tl).reindex tA).reindex tB) ((((hm.reindex tn).reindex tl).reindex tA).reindex tB) ((hl.reindex tA).reindex tB) <|
    plot_fun fun Ui ti i hi =>
    plot_fun fun Uk tk k hk =>
    ((Integer.legal_sum.map ((((((((hJ.reindex tK).reindex tm).reindex tn).reindex tl).reindex tA).reindex tB).reindex ti).reindex tk)).app (((((hn.reindex tl).reindex tA).reindex tB).reindex ti).reindex tk)).app <| plot_fun fun Uj tj j hj => ?_
  exact ((Integer.legal_mul.map (((((((legal_entry.map ((((((((((hI.reindex tJ).reindex tK).reindex tm).reindex tn).reindex tl).reindex tA).reindex tB).reindex ti).reindex tk).reindex tj)).app (((((((((hJ.reindex tK).reindex tm).reindex tn).reindex tl).reindex tA).reindex tB).reindex ti).reindex tk).reindex tj)).app (((((((hm.reindex tn).reindex tl).reindex tA).reindex tB).reindex ti).reindex tk).reindex tj)).app ((((((hn.reindex tl).reindex tA).reindex tB).reindex ti).reindex tk).reindex tj)).app ((((hA.reindex tB).reindex ti).reindex tk).reindex tj)).app ((hi.reindex tk).reindex tj)).app hj)).app (((((((legal_entry.map (((((((((hJ.reindex tK).reindex tm).reindex tn).reindex tl).reindex tA).reindex tB).reindex ti).reindex tk).reindex tj)).app ((((((((hK.reindex tm).reindex tn).reindex tl).reindex tA).reindex tB).reindex ti).reindex tk).reindex tj)).app ((((((hn.reindex tl).reindex tA).reindex tB).reindex ti).reindex tk).reindex tj)).app (((((hl.reindex tA).reindex tB).reindex ti).reindex tk).reindex tj)).app (((hB.reindex ti).reindex tk).reindex tj)).app hj).app (hk.reindex tj)))
open Classical in
def pick (G:Scale) {I J:Obj.{0}} [G.Small I] [G.Small J]
    (p:I→J) (hp:Legal p:=by exact byPlot _):G.MatZ I J :=
  ⟨fun i j=>if p i=j then 1 else 0,legal_fun fun P _ hi=>plot_fun fun U t _ hj =>
      plot_ite (((legal_internal_eq.map (legal_auto J U)).app (hp.map (hi.reindex t))).app hj)
        (legal_auto (1:G.Integer) U) (legal_auto (0:G.Integer) U)⟩
lemma legal_pick:Legal (@pick G):=by
  classical
  refine legal_fun fun UI I hI =>
    plot_fun fun UJ tJ J hJ =>
    plot_fun fun Um tm m hm =>
    plot_fun fun Un tn n hn =>
    plot_fun fun Up tp p hp =>
    plot_fun fun Uhp thp e hhp =>
    liftEntry (((((hI.reindex tJ).reindex tm).reindex tn).reindex tp).reindex thp) ((((hJ.reindex tm).reindex tn).reindex tp).reindex thp) (((hm.reindex tn).reindex tp).reindex thp) ((hn.reindex tp).reindex thp) <|
    plot_fun fun Ui ti i hi =>
    plot_fun fun Uj tj j hj => ?_
  exact (plot_ite (((legal_internal_eq.map ((((((hJ.reindex tm).reindex tn).reindex tp).reindex thp).reindex ti).reindex tj)).app ((((hp.reindex thp).reindex ti).reindex tj).app (hi.reindex tj))).app hj) (legal_auto (1:G.Integer) Uj) (legal_auto (0:G.Integer) Uj))
open Classical in
@[simp] theorem pick_entry (p:I→J) (hp:Legal p) (i j) :
    pick G p hp i j=if p i=j then 1 else 0:=rfl
@[simp] theorem pick_comp_entry (p:I→J) (hp:Legal p) (B:G.MatZ J K) (i k) :
    (pick G p hp).comp B i k=B (p i) k:=by
  rw [comp_entry,Integer.sum_eq_single (p i) _ _ _]
  · rw [pick_entry,ite_eq_left rfl,one_mul]
  · intro j h;rw [pick_entry,ite_eq_right (Ne.symm h),zero_mul]
  · exact legal_fun fun T _ hj=>(Integer.legal_mul.map ((((pick G p hp).legal T).app
      (legal_auto i T)).app hj)).app (((B.legal T).app hj).app (legal_auto k T))
def transpose (A:G.MatZ I J):G.MatZ J I :=
  ⟨fun j i=>A i j,legal_fun fun _ _ hj=>plot_fun fun U t _ hi=>((A.legal U).app hi).app (hj.reindex t)⟩
lemma legal_transpose:Legal (@transpose G):=by
  refine legal_fun fun UI I hI =>
    plot_fun fun UJ tJ J hJ =>
    plot_fun fun Um tm m hm =>
    plot_fun fun Un tn n hn =>
    plot_fun fun UA tA A hA =>
    liftEntry (((hJ.reindex tm).reindex tn).reindex tA) ((((hI.reindex tJ).reindex tm).reindex tn).reindex tA) (hn.reindex tA) ((hm.reindex tn).reindex tA) <|
    plot_fun fun Uj tj j hj =>
    plot_fun fun Ui ti i hi => ?_
  exact (((((((legal_entry.map ((((((hI.reindex tJ).reindex tm).reindex tn).reindex tA).reindex tj).reindex ti)).app (((((hJ.reindex tm).reindex tn).reindex tA).reindex tj).reindex ti)).app ((((hm.reindex tn).reindex tA).reindex tj).reindex ti)).app (((hn.reindex tA).reindex tj).reindex ti)).app ((hA.reindex tj).reindex ti)).app hi).app (hj.reindex ti))
@[simp] theorem transpose_entry (A:G.MatZ I J) (j i):A.transpose j i=A i j:=rfl
@[simp] theorem comp_pick_transpose_entry (A:G.MatZ I J) (p:K→J) (hp:Legal p) (i k) :
    A.comp (pick G p hp).transpose i k=A i (p k):=by
  rw [comp_entry,Integer.sum_eq_single (p k) _ _ _]
  · rw [transpose_entry,pick_entry,ite_eq_left rfl,mul_one]
  · intro j h;rw [transpose_entry,pick_entry,ite_eq_right (Ne.symm h),mul_zero]
  · exact legal_fun fun T _ hj=>(Integer.legal_mul.map (((A.legal T).app
      (legal_auto i T)).app hj)).app ((((pick G p hp).transpose.legal T).app hj).app (legal_auto k T))
def id (G:Scale) (I:Obj.{0}) [G.Small I]:G.MatZ I I :=
  pick G (fun i=>i)
lemma legal_id:Legal (@id G):=by
  classical
  refine legal_fun fun UI I hI =>
    plot_fun fun Um tm m hm =>
    liftEntry (hI.reindex tm) (hI.reindex tm) hm hm <|
    plot_fun fun Ui ti i hi =>
    plot_fun fun Uj tj j hj => ?_
  exact (plot_ite (((legal_internal_eq.map (((hI.reindex tm).reindex ti).reindex tj)).app (hi.reindex tj)).app hj) (legal_auto (1:G.Integer) Uj) (legal_auto (0:G.Integer) Uj))
open Classical in
@[simp] theorem id_entry (i j:I):id G I i j=if i=j then 1 else 0:=rfl
end MatZ
end OAI.NumberTheory.RankCircuits.NSA.Scale
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Growth
open Param Gauge.Ramp
open OAI.NumberTheory.RankCircuits.Square (Stamp)
namespace Budget
lemma core_actSlot (q:ℚ):CoreStamp (actSlot q) :=
  ⟨rfl,by rw [actSlot_ell];norm_num⟩
lemma mark_diff_bound (u:Param) (N:ℕ) {x y:ℝ} (h:x≤y) :
    ((mark u N y).val:ℝ) - (mark u N x).val≤N*u.L*(y - x)+1:=by
  have hL:=u.L_pos
  set d:=(N:ℝ)*u.L*(y - x)
  have hd:0≤d:=mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have hh:(mark u N y).val≤(mark u N x).val + ⌈d⌉₊ := by
    unfold mark
    dsimp only
    rw [← min_add_add_right]
    refine min_le_min (by omega) ?_
    exact Nat.ceil_le.mpr (by
      push_cast
      linarith [Nat.le_ceil (N*u.L*x),Nat.le_ceil d])
  have hh':=(Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at hh'
  linarith [Nat.ceil_lt_add_one hd]
section column
variable (u:Param) (q:ℚ) (N:ℕ) [NeZero N] (x:ℝ) (J n:ℕ)
def col (j:Fin J):ℕ :=
  ⌈n*scale q*((request u N x (bucketStd N J j)).val/(N:ℝ))⌉₊
lemma elim_thinner (i:Fin (N+1)) :
    (thinner q N i).elim 0 (fun s↦s.m n) =
      ⌈n*scale q*(i.val/(N:ℝ))⌉₊ := by
  unfold thinner
  split
  · simp [Stamp.m,thinSlot,mul_assoc]
  · rename_i h
    simp [show i.val=0 by omega]
lemma col_mono:Monotone (col u q N x J n):=by
  intro i j hij
  unfold col
  apply Nat.ceil_mono
  have hr:request u N x (bucketStd N J i)≤request u N x (bucketStd N J j) :=
    monotone_mark _ _ (sub_le_sub_left
      (tilt_strictAnti.antitone (bucketStd_mono hij)) _)
  have:=scale_pos q
  gcongr
  exact hr
lemma col_edge (hN:4≤N) (hx : -(4*C0)<x)
    (j:Fin J) (hj:J≤2*j.val):col u q N x J n j=(actSlot q).m n:=by
  have hN':(0:ℝ)<N:=by exact_mod_cast NeZero.pos N
  have hJ:(0:ℝ)<J:=by exact_mod_cast Fin.pos j
  have hr : -(r0*j.val/(J:ℝ)) ≤ -(r0/2):=by
    have hj':(J:ℝ)≤2*j.val:=by exact_mod_cast hj
    rw [neg_le_neg_iff,div_le_div_iff₀ (by norm_num) hJ]
    unfold r0 C0
    linarith
  have hN'':r0/(N:ℝ)≤r0/4 :=
    div_le_div_of_nonneg_left (by unfold r0 C0;norm_num) (by norm_num) (by exact_mod_cast hN)
  have ht:1≤x - tilt N (bucketStd N J j):=by
    linarith [(bucketStd_tilt_bounds N j).2,show 4*C0+1≤r0/4 by norm_num [C0,r0]]
  have hc:(request u N x (bucketStd N J j)).val=N:=by
    unfold request mark
    refine min_eq_left ?_
    rw [← Nat.cast_le (α:=ℝ)]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [mul_assoc]
    exact le_mul_of_one_le_right hN'.le (one_le_mul_of_one_le_of_one_le (by exact u.L0) ht)
  rw [col,hc,div_self hN'.ne',mul_one]
  rfl
lemma mark_diff_div (i j:Fin J) (h:i≤j) :
    (request u N x (bucketStd N J j)).val/(N:ℝ) -
      (request u N x (bucketStd N J i)).val/(N:ℝ) ≤
    u.L*r0*(j.val - (i.val:ℝ))/J+(u.L*r0+1)/N:=by
  have hN:(0:ℝ)<N:=by exact_mod_cast NeZero.pos N
  have hL:=u.L_pos
  rw [← sub_div]
  unfold request
  calc
    _≤(N*u.L *
        ((x - tilt N (bucketStd N J j)) - (x - tilt N (bucketStd N J i)))+1)/N :=
      div_le_div_of_nonneg_right (mark_diff_bound _ _
        (sub_le_sub_left (tilt_strictAnti.antitone (bucketStd_mono h)) _)) hN.le
    _≤(N*u.L*(r0*(j.val - (i.val:ℝ))/J+r0/N)+1)/N:=by
      refine div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ?_
        (by positivity)) le_rfl) hN.le
      rw [mul_sub,sub_div]
      linarith [(bucketStd_tilt_bounds N i).2,(bucketStd_tilt_bounds N j).1]
    _=_:=by field_simp;ring
lemma col_ramp {α:ℝ} (hα:0<α) (hN:u.P^(100*A)≤(N:ℝ)*α)
    (hJ:n*(scale q*u.L^2)≤(J:ℝ)) (hn:2≤n*scale q*α)
    (i j:Fin J) (h:i≤j) :
    (col u q N x J n j:ℝ) - col u q N x J n i ≤
      (j.val - (i.val:ℝ))+α*(actSlot q).m n:=by
  have hN':(0:ℝ)<N:=by exact_mod_cast NeZero.pos N
  have hJ':(0:ℝ)<J:=by exact_mod_cast Fin.pos i
  have hs:=scale_pos q
  have hji:0≤j.val - (i.val:ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr h)
  have ha:n*scale q*(u.L*r0)/J≤1:=by
    rw [div_le_one hJ']
    refine le_trans ?_ hJ
    rw [← mul_assoc (n:ℝ) _ (_^2)]
    exact mul_le_mul_of_nonneg_left (by (simp only [r0,C0];nlinarith only [u.ubL,u.L_pos])) (by positivity)
  have hb:(u.L*r0+1)/N≤α/2:=by
    rw [div_le_div_iff₀ hN' (by norm_num),mul_comm α]
    exact le_trans (by (have a:=u.coefP (a:=1) (b:=100*A) (c:=1e30) (by norm_num [A]) (by norm_num);rw [pow_one] at a;unfold r0 C0;linarith only [a,u.LP,u.P0])) hN
  have hr:n*scale q≤((actSlot q).m n:ℝ):=Nat.le_ceil _
  let m (l:Fin J):=(request u N x (bucketStd N J l)).val/(N:ℝ)
  calc
    _≤n*scale q*m j+1 - n*scale q*m i :=
      sub_le_sub (Nat.ceil_lt_add_one (by positivity)).le (Nat.le_ceil _)
    _=n*scale q*(m j - m i)+1:=by ring
    _≤n*scale q*(u.L*r0*(j.val - (i.val:ℝ))/J +
        (u.L*r0+1)/N)+1:=by
      gcongr
      exact mark_diff_div _ _ _ _ _ _ h
    _=(n*scale q*(u.L*r0)/J)*(j.val - (i.val:ℝ)) +
        n*scale q*((u.L*r0+1)/N)+1:=by ring
    _≤1*(j.val - (i.val:ℝ))+n*scale q*(α/2)+1:=by gcongr
    _≤_:=by linarith only [hn,mul_le_mul_of_nonneg_right hr hα.le]
end column
lemma padding (u:Param) (q:ℚ) (n J:ℕ) (hn:2≤n*scale q)
    (hJ:n*(scale q*u.L^2)≤(J:ℝ)) :
    2*(actSlot q).m n≤J:=by
  have hs:=scale_pos q
  have hr:((actSlot q).m n:ℝ)<n*scale q+1 :=
    Nat.ceil_lt_add_one (show 0≤n*scale q from le_trans (by norm_num) hn)
  rw [← mul_assoc] at hJ
  rw [← Nat.cast_le (α:=ℝ)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left
    (show 4≤u.L^2 by nlinarith only [u.ubL,u.L_pos]) (show 0≤n*scale q by positivity)]
namespace Plan
variable {u:Param} {q:ℚ} {D:Script} (p:Plan u D q)
lemma l_eq (x:ℝ) :
    (p.ramp x).l=((by refine (im (ad (ad start p.g.J) D.n) _).pick ?_;exact (fun ρ => @col u q p.N (by (exact @pos u D q p)) x ρ.1.2 ρ.2)):(Arr (HFin p.g.J) (fixed ℕ))):=by
  unfold Gauge.Ramp.l ramp ofRequests
  dsimp only
  (refine (ask (ad (ad start p.g.J) D.n) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩)
  ext
  exact elim_thinner ..
lemma large:(Much 2 1 ((D.n:(fixed ℝ)))) :=
  Fits.large (S:=D.S)
lemma eligible {x:ℝ} (hx : -(4*C0)<x):(p.ramp x).Eligible:=by
  have hα:(0:(fixed ℝ))<std (slack D):=std_strictMono (slack_pos _)
  have hs:(0:(fixed ℝ))<std (scale q):=std_strictMono (scale_pos _)
  have np:=(trop_hnatCast D.n).lt_of_ne (Ne.symm (large (D:=D)).nonzero)
  have jump {x:fixed ℝ} (h:Much 2 1 x) {v:ℝ} (hv:(0:fixed ℝ)<std v) :
      Much 2 1 (x*std v):=by
    have l:=h.mul_cancel_right hv.ne'
    rw [one_mul] at l
    exact ((trop_std v).2.resolve_left hv.ne').trans_much l
  have a:=jump (large (D:=D)) hs
  have hn:=a.le_two (mul_pos np hs)
  have hn':=(jump a hα).le_two (mul_pos (mul_pos np hs) hα)
  have hJ:=p.lo
  have hord:(p.ramp x).order=Square.Slot.m (std (actSlot q)) D.n:=rfl
  have hN:4≤p.N:=le_trans (by decide:4≤64)
    (Nat.le_of_dvd (NeZero.pos _) p.many)
  refine ⟨core_actSlot q, ?_,p.dvd, ?_, ?_, ?_⟩
  · change 2*Square.Slot.m (std (actSlot q)) D.n≤p.g.J
    (revert hn hJ;refine (askB1 (adB1 (adB1 start D.n) p.g.J) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨_,cap0⟩,cap2⟩ hn hJ)
    exact padding u q _ _ hn hJ
  · rw [p.l_eq]
    intro i j h
    (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 start p.g.J) D.n) i) j) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,i⟩,j⟩ h)
    exact col_mono _ _ _ _ _ _ (show i≤j from h)
  · rw [p.l_eq,hord]
    intro i
    (refine (askSt (adB1 (adB1 (adB1 start p.g.J) D.n) i) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨_,cap0⟩,cap1⟩,i⟩)
    exact col_edge _ _ _ _ _ _ hN hx i
  · rw [p.l_eq,hord]
    intro i j h
    (revert h;revert hJ;revert hn';revert hα;refine (askSt (adB1 (adB1 (adB1 (adB1 start D.n) p.g.J) i) j) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨_,cap1⟩,cap3⟩,i⟩,j⟩ hα hn' hJ h)
    exact col_ramp _ _ _ _ _ _ hα p.fine hJ hn' i j h
lemma ratio_bounds:0 ≤ sts ((p.g.J:(fixed ℝ))/(D.n:(fixed ℝ))) ∧
    sts ((p.g.J:(fixed ℝ))/(D.n:(fixed ℝ)))≤2*(scale q*u.L^2):=by
  have hn:(0:(fixed ℝ))<D.n:=(trop_hnatCast D.n).lt_of_ne (Ne.symm (large (D:=D)).nonzero)
  have h₁:(0:(fixed ℝ))≤(p.g.J:(fixed ℝ))/(D.n:(fixed ℝ)):=div_nonneg (trop_hnatCast p.g.J) hn.le
  have h₂:(p.g.J:(fixed ℝ))/(D.n:(fixed ℝ)) ≤ std (2*(scale q*u.L^2)):=by
    rw [div_le_iff₀ hn,mul_comm]
    exact p.hi
  have h:=has_sts (show (Grow 2 ((p.g.J:(fixed ℝ))/(D.n:(fixed ℝ))) 1) by (apply Grow.boundedBy ((trop_std (2*(scale q*u.L^2))).1) <;> first | positivity | linarith only [h₂,trop_hnatCast p.g.J,trop_hnatCast D.n]))
  refine ⟨(HasSt.zero.le h).mpr ?_,(h.le (HasSt.of_std _)).mpr ?_⟩ <;> (first | (apply AlmostLE.of_le;positivity) | (apply AlmostLE.of_le;linarith only [trop_hnatCast p.g.J,trop_hnatCast D.n,h,h₂]))
open MeasureTheory
lemma opening {C:ℝ} {f:Fee D→ℝ}
    (hC:1e30*C≤u.L) (ho:Opening C D f):p.bill f≤1:=by
  have hC':C≤u.L/1e30:=by linarith
  rw [bill,div_le_one (by (have:=u.L_pos;have:=(scale_pos q);positivity))]
  have ht:p.ticket f ≤ ∫ _:ℝ in band,C*sts ((p.g.J:(fixed ℝ))/D.n):=by
    refine setIntegral_mono_on (p.integrable _) (integrable_const _) measurableSet_Ioc ?_
    exact fun _ hx↦ho.ramp _ _ _ (p.eligible hx.1)
  rw [setIntegral_const,smul_eq_mul] at ht
  have hv:volume.real band=6*C0:=by rw [Real.volume_real_Ioc];norm_num [C0]
  rw [hv] at ht
  refine le_trans (add_le_add (ho.ordinary (core_actSlot q)) ht) ?_
  rw [actSlot_t]
  refine le_trans (b:=u.L/1e30*scale q +
    6*C0*((u.L/1e30)*(2*(scale q*u.L^2)))) ?_ ?_
  · rcases p.ratio_bounds with ⟨h₁,h₂⟩
    gcongr <;> (first | (exact (scale_pos q).le;done) | (norm_num [C0];done) | ((have:=u.L_pos;have:=(scale_pos q);positivity);done))
  · (simp only [C0];have:=u.L_pos;have:=(scale_pos q);field_simp;nlinarith [u.ubL,u.L_pos,(scale_pos q)])
lemma mesh_large:u.P^(100*A)≤p.N :=
  p.fine.trans (mul_le_of_le_one_right (by positivity) (slack_le _))
end Plan
end Budget
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {A:NSA.Obj.{0}}
open Mask Flag IPred
namespace Screen
variable (s:Screen A V)
def high (f:(Arr A (fixed ℝ))) (t:(fixed ℝ)):IPred A:=(Prog.read ((ρ:(_:(_:PUnit.{1})×Type)×ℝ)×(ρ.1.2→ℝ)) (fun ρ=>ρ.1.1.2→Prop) (fun ρ a=>ρ.1.2≤ρ.2 a) (push _ (fun ρ=>ρ.1.2→ℝ) _ (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>Type) _ Prog.empty (A)) (t)) (f)) _ (zc (fun w0=>(zx (t) (zs (ℝ)) (fun w1 w2=>(zx (A) (zs (Type)) (fun w3 w4=>(zd (f) (rep_arr w4 (zs (ℝ))) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w4.reidx w5)) (w2.reidx w5)) w7) (rep_arr (w4.reidx w5) (zs (Prop))))))))))))))
@[simp] theorem mem_high {f:(Arr A (fixed ℝ))} {t:(fixed ℝ)} {a:A} :
    a∈high f t↔t≤f a:=by (suffices q7:∀ {A:Type} {t:ℝ} {f:A→ℝ} {a:A},(fun (a:A)=>t≤f a) a↔t≤f a by exact (zc (fun w0=>(zx (A) (zs (Type)) (fun w1 w2=>(zx (t) (zs (ℝ)) (fun w3 w4=>(zd (f) (rep_arr w2 (zs (ℝ))) (fun w5 w6 w7=>(zd (a) (w2.reidx w5) (fun w8 w9 w10=>(zb (zf (zi (rep_truth (rep_ieval ((w2.reidx w5).reidx w8) (zs (Prop)) (by exact zr (zm (zm (zm zk ((w2.reidx w5).reidx w8)) ((w4.reidx w5).reidx w8)) (w7.reidx w8))) w10)) (ple ((w4.reidx w5).reidx w8) (rep_ieval ((w2.reidx w5).reidx w8) (zs (ℝ)) (w7.reidx w8) w10))) (fun w11=>(@q7 ((fun i=>w1 (w5.run i)) (w8.run w11)) ((fun i=>w3 (w5.run i)) (w8.run w11)) (w6 (w8.run w11)) (w9 w11))))))))))))))));intro A t f a;rfl
structure Paint (x:A→(fixed ℝ)) (X:V.Flag):Prop where
  grain:∃ g:Grain G, ∀ a,x a∈g
  coeff:∃ f:(Arr A (fixed ℝ)),(fun a=>f a)=x
  cut (t):∃ p,X.cut t=s.atSet p ∧ ∀ a,a∈p↔t≤x a
def canvas (f:(Arr A (fixed ℝ))) (g:Grain G) (h:∀ a,f a∈g):V.Flag :=
  .make g (fun t=>s.atSet (high f t)) {
    le w:=s.mono fun a=>by simp only [mem_high];exact w _ (h a)
    full w:=s.all fun a=>mem_high.mpr (w _ (h a))
    empty w:=s.none fun a h'=>(w _ (h a)).not_ge (mem_high.mp h')
  } (legal_fun fun P _ h=>s.legal_atSet.map
    (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) h) (legal_auto f P))))
lemma legal_canvas:Legal s.canvas:=by unfold canvas;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ _=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_make w9) (legal_auto V w9)) (w8.reindex w10)) (plot_fun (fun w13 w14 _ w16=>(Plot.app (legal_atSet s w13) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w13) w16) (((w4.reindex w6).reindex w10).reindex w14))))))) (plot_proof _)) (plot_proof _)))))))))
lemma paint_canvas (f g h):s.Paint (fun a=>f a) (s.canvas f g h) :=
  ⟨⟨g,h⟩,⟨f,rfl⟩,fun _=>⟨_,rfl,fun _=>mem_high⟩⟩
lemma paint_const (b mb):s.Paint (fun _=>b) (V.const b mb):=by
  refine ⟨⟨.single b mb,by simp⟩,?_,fun t => ?_⟩
  · exact ⟨iconst _ b,funext fun _=>iconst_apply ..⟩
  · rw [cut_const];split
    · exact ⟨_,s.full.symm,by simp [*]⟩
    · exact ⟨_,s.empty.symm,by simp [*]⟩
lemma paint_zero:s.Paint (fun _=>0) 0:=s.paint_const _ _
open scoped Classical
lemma paint_flag (p:IPred A) :
    s.Paint (fun a=>if a∈p then 1 else 0) (s.atSet p).flag:=by
  refine ⟨⟨Grain.single 0 G.mod_zero ∪ Grain.single 1 G.mod_one,fun a => ?_⟩,?_,fun t => ?_⟩
  · split <;> simp
  · obtain ⟨e,l,r⟩:=switch_exists p (iconst A (1:fixed ℝ)) (iconst A (0:fixed ℝ))
    refine ⟨e,funext fun i => ?_⟩
    split
    · rw [l i ‹_›,iconst_apply]
    · rw [r i ‹_›,iconst_apply]
  · rw [Sub.cut_flag];split_ifs
    · refine ⟨_,s.empty.symm,fun a => ?_⟩;split <;> simp <;> grind
    · refine ⟨_,s.full.symm,fun a => ?_⟩;split <;> simp <;> grind
    · refine ⟨_,rfl,fun a => ?_⟩;split <;> grind
namespace Paint
variable {s} {X Y:V.Flag} {x y:A→(fixed ℝ)}
variable (h:s.Paint x X)
lemma congr (h:s.Paint x X) (e:∀ a,x a=y a):s.Paint y X :=
  (funext e) ▸ h
include h
lemma mono (k:s.Paint y Y) (e:∀ a,x a≤y a):X≤Y:=by
  intro t
  obtain ⟨p,ep,hp⟩:=h.cut t
  obtain ⟨q,eq,hq⟩:=k.cut t
  rw [ep,eq]
  exact s.mono fun a ha=>(hq a).mpr (((hp a).mp ha).trans (e a))
lemma eq (k:s.Paint y Y) (e:∀ a,x a=y a):X=Y :=
  le_antisymm (h.mono k (fun a=>(e a).le)) (k.mono h (fun a=>(e a).ge))
lemma slice {t} {p} (e:∀ a,a∈p↔t≤x a):X.cut t=s.atSet p:=by
  obtain ⟨q,hx,hq⟩:=h.cut t
  rwa [ipred_ext (fun a=>(e a).trans (hq a).symm)]
lemma box {b} (e:∀ a, |x a| ≤ b) (m:G.Mod b:=by assumption):X.box b :=
  (within_iff _ _ _ m.neg m).mpr ⟨(s.paint_const _ _).mono h (fun a=>(abs_le.mp (e a)).1),
    h.mono (s.paint_const _ _) (fun a=>(abs_le.mp (e a)).2)⟩
omit h in
lemma high_cut {f:(Arr A (fixed ℝ))} (k:s.Paint (fun a=>f a) X) (t) :
    X.cut t=s.atSet (high f t):=k.slice fun _=>mem_high
lemma add (k:s.Paint y Y):s.Paint (fun a=>x a+y a) (X+Y):=by
  obtain ⟨f,rfl⟩:=h.coeff
  obtain ⟨g,rfl⟩:=k.coeff
  obtain ⟨r,hr⟩:=h.grain
  obtain ⟨u,hu⟩:=k.grain
  obtain ⟨sum,e⟩:∃ z:Arr A (fixed ℝ), ∀ i,z i=f i+g i:=by
    obtain ⟨j,B,m⟩:=exists_rep_hy A
    obtain ⟨r,F,u⟩:=(rep_arr m (rep_std _ ℝ)).exists_rep f
    obtain ⟨q,H,v⟩:=(rep_arr (m.reidx r) (rep_std _ ℝ)).exists_rep g
    have a:=(m.reidx r).reidx q
    obtain ⟨z,hz⟩:=(rep_arr a (rep_std _ ℝ)).exists_represented
      (fun n i=>F (q n) i+H n i)
    refine ⟨z,fun i => ?_⟩
    obtain ⟨p,X,hx⟩:=a.exists_rep i
    exact (rep_ieval (a.reidx p) (rep_std _ ℝ) (hz.reidx p) hx).unique
      (pa (rep_ieval (a.reidx p) (rep_std _ ℝ) ((u.reidx q).reidx p) hx)
        (rep_ieval (a.reidx p) (rep_std _ ℝ) (v.reidx p) hx))
  refine ⟨⟨r+u,fun a=>Grain.add_mem (hr a) (hu a)⟩,⟨sum,funext e⟩,fun t => ?_⟩
  refine ⟨high sum t,le_antisymm ?_ ?_,by simp [e]⟩
  · rw [cut_add_le]
    intro a b l
    rw [h.high_cut,k.high_cut,←s.cap (fun _=>mem_cap)]
    apply s.mono
    simp only [mem_cap,mem_high,e]
    rintro _ ⟨l1,l2⟩
    exact l.trans (add_le_add l1 l2)
  · letI:=Scale.Small.testable G r.index
    obtain ⟨p,hp⟩:=(show Legal (fun i=>Mask.cap (high f (r.weight i)) (high g (t-r.weight i)))
        by
          have hl (u:Arr A (fixed ℝ)):Legal (high u) :=
            legal_fun fun P _ hv=>plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) hv) (legal_auto u P))
          refine legal_fun fun P _ hi => ?_
          have hw:=r.legal_weight.map hi
          exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
            ((hl f).map hw)) ((hl g).map (Lift.plot_map₂ (· - ·) (legal_auto t P) hw)))).internal
    apply s.cover p
    · intro a ha
      obtain ⟨i,hi⟩:=Grain.exists_weight_eq (hr a)
      rw [mem_high,e] at ha
      exact ⟨i,by rw [←congrFun hp i,hi];simp;linarith only [ha]⟩
    · intro i
      rw [←congrFun hp i,s.cap (fun _=>mem_cap),←h.high_cut,←k.high_cut]
      exact le_cut_add (by linarith only)
lemma shift (b mb):s.Paint (fun a=>x a+b) (X.shift b mb) :=
  plus_const X ▸ h.add (s.paint_const b mb)
lemma scale {b} (p:0≤b) (m:G.Mod b:=by assumption) :
    s.Paint (fun a=>b*x a) (X.scale b m):=by
  rcases p.eq_or_lt with e|p
  · subst b
    simpa [scale_of_nonpos] using s.paint_zero
  obtain ⟨f,rfl⟩:=h.coeff
  obtain ⟨r,hr⟩:=h.grain
  refine ⟨⟨r.map (fun z=>b*z) (fun _ h=>m.mul (r.mod h))
    (legal_fun fun P _ h=>Lift.plot_map₂ (· * ·) (legal_auto b P) h),
    fun a=>Grain.mem_map.mpr ⟨_,hr a,rfl⟩⟩,?_,fun t => ?_⟩
  · obtain ⟨j,B,mA⟩:=exists_rep_hy A
    obtain ⟨q,F,u⟩:=(rep_arr mA (rep_std _ ℝ)).exists_rep f
    obtain ⟨v,D,w⟩:=(rep_std q.stage ℝ).exists_rep b
    have a:=(mA.reidx q).reidx v
    obtain ⟨z,hz⟩:=(rep_arr a (rep_std _ ℝ)).exists_represented
      (fun n i=>D n*F (v n) i)
    refine ⟨z,funext fun i => ?_⟩
    obtain ⟨p,X,hx⟩:=a.exists_rep i
    exact (rep_ieval (a.reidx p) (rep_std _ ℝ) (hz.reidx p) hx).unique
      (pm (w.reidx p) (rep_ieval (a.reidx p) (rep_std _ ℝ) ((u.reidx v).reidx p) hx))
  · rw [cut_scale p,h.high_cut]
    exact ⟨_,rfl,by simp [div_le_iff₀' p]⟩
lemma axis (k:s.Paint y Y) (e:∀ a,x a+y a=0):Axis X Y :=
  (h.add k).eq s.paint_zero e
lemma improves (k:s.Paint y Y) (e:∀ a,x a+y a=0)
    {z Z} (l:s.Paint z Z) (F:V.Flag) :
    F.pair Z≤(ringBack X Y F).pair Z :=
  (h.axis k e).improves _ _ (((l.add k).add h).eq l (fun a=>by linarith only [e a]))
end Paint
end Screen
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {X:Type*} [Flags X] {m:Meter X} {ρ:ℝ} {ι α:Type*}
namespace Rare
private lemma target (ht:m.Tensor) (h:0<ρ) (h':ρ≤1/4) :
    ∃ x y:TapeBits→Bool,Balanced x∧Balanced y ∧
      ρ≤prob (fun w=>x w≠y w)∧prob (fun w=>x w≠y w)≤1/2 ∧
      dist (m.read x) (m.read y)≤8 * √(rate X) * √√ρ:=by
  have a:1≤1/(2 * √ρ):=by
    rw [le_div_iff₀ (by positivity)]
    have : √ρ≤1/2:=(Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    linarith
  obtain ⟨k,hk,k'⟩:=exists_nat_pow_near a (show (1:ℝ)<2 by norm_num)
  rw [le_div_iff₀ (by positivity), ← mul_assoc, ← pow_succ] at hk
  rw [div_lt_iff₀ (by positivity),pow_succ] at k'
  obtain ⟨x,y,hx,hy,p,d⟩:=square_pair ht (k+1) (n:=2^k) (by positivity)
    (by rw [pow_succ'])
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · rw [p, ← one_div,le_div_iff₀ (by positivity),mul_comm, ← Real.sq_sqrt h.le,
      ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hk 2).trans (by norm_num)
  · rw [p, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hh:(2:ℝ)≤2^(k+1):=le_self_pow₀ (by norm_num) (by simp)
    nlinarith
  · rw [Nat.cast_pow,Nat.cast_ofNat] at d
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^k by positivity)
    refine d.trans ?_
    rw [mul_pow (8*_:ℝ),Real.sq_sqrt (Real.sqrt_nonneg _)]
    convert mul_le_mul_of_nonneg_left k'.le (sq_nonneg (4 * √(rate X))) using 1 <;> ring
structure Mixer (m:Meter X) (mix:(ι→X)→X):Prop where
  add:∀ {x y:ι→X},(∀ i,m.Ch Set.univ (x i))→(∀ i,m.Ch Set.univ (y i)) →
    mix (fun i=>cadd (x i) (y i))=cadd (mix x) (mix y)
  gates:∀ (g:ι→Gate) {x y:X},m.Ch Set.univ x→m.Ch Set.univ y →
    dist (mix (fun i=>m.act (g i) x)) (mix (fun i=>m.act (g i) y))=dist x y
variable {mix:(ι→X)→X} (hm:Mixer m mix)
include hm
private lemma mixer_bit (ht:m.Tensor)
    {r s:ι→TapeBits→Bool} (hr:∀ i,Balanced (r i)) (hs:∀ i,Balanced (s i))
    (h:∀ i,prob (fun w=>r i w≠s i w)≤ρ) :
    dist (mix (fun i=>m.read (r i))) (mix (fun i=>m.read (s i))) ≤
      16 * √(rate X) * √√ρ:=by
  rcases le_or_gt ρ 0 with h0 | h0
  · have e:r=s:=by
      ext i w
      exact (not_not.mp ((prob_zero_iff
        (((hr i).isLocal.prod (hs i).isLocal).map (fun z=>z.1≠z.2))).mp
        (((h i).trans h0).antisymm (prob_nonneg _)) w))
    rw [e,dist_self]
    positivity
  rw [show (16:ℝ)=8+8 by norm_num,add_mul,add_mul]
  rcases le_or_gt ρ (1/4) with h1 | h1
  · obtain ⟨x,y,hx,hy,p,p',d⟩:=target ht h0 h1
    choose t bt et et' using fun i=>(hr i).exists_middle_bit (hs i)
      ((hx.isLocal.prod hy.isLocal).map (fun z=>z.1≠z.2)) p'
      ((h i).trans (by linarith))
    have step (r:ι→TapeBits→Bool) (hr:∀ i,Balanced (r i))
        (e:∀ i,prob (fun w=>r i w≠t i w)=prob (fun w=>x w≠y w)) :
        dist (mix (fun i=>m.read (r i))) (mix (fun i=>m.read (t i))) ≤
          8 * √(rate X) * √√ρ:=by
      choose g eg eg' using fun i=>(hr i).exists_gate_bit (bt i) hx hy (e i)
      rw [← hm.gates g (m.ch_read hx (dependsOn_univ _))
        (m.ch_read hy (dependsOn_univ _))] at d
      simp_rw [fun i=>m.act_read (g i) hx (hr i) (by simp [eg]),
        fun i=>m.act_read (g i) hy (bt i) (by simp [eg'])] at d
      exact d
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr et) (step _ hs et'))
  · have step (r:ι→TapeBits→Bool) (hr:∀ i,Balanced (r i)) :
        dist (mix (fun i=>m.read (r i))) (mix (fun _=>0)) ≤
          8 * √(rate X) * √√ρ:=by
      have hx:=balanced_bit 0
      choose g eg using fun i=>(hr i).exists_gate hx
      have d:=hm.gates g (m.ch_read hx (dependsOn_univ _)) (m.ch_zero _)
      simp_rw [fun i=>m.act_read (g i) hx (hr i) (by simp [eg]),
        Meter.act,gateAct_zero] at d
      rw [d]
      refine le_trans (b := √(rate X)) ?_ ?_
      · apply Real.le_sqrt_of_sq_le
        rw [← size,m.size_read_sq hx,Nat.card_eq_fintype_card,
          Fintype.card_bool,Nat.cast_ofNat]
        exact mul_le_of_le_one_right rate_nonneg
          ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
      · have hh:1/8 ≤ √√ρ :=
          Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by linarith))
        rw [mul_right_comm]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr) (step _ hs))
private lemma mixer_bits (ht:m.Tensor) (n:ℕ)
    {r s:ι→TapeBits→Fin n→Bool} (hr:∀ i,Balanced (r i)) (hs:∀ i,Balanced (s i))
    (h:∀ i,prob (fun w=>r i w≠s i w)≤ρ) :
    dist (mix (fun i=>m.read (r i))) (mix (fun i=>m.read (s i))) ≤
      n*(16 * √(rate X) * √√ρ):=by
  induction n with
  | zero=>simp [m.read_subsingleton]
  | succ n ih =>
      let e:=(Fin.consEquiv (fun _:Fin (n+1)=>Bool)).symm
      have eq (r:ι→TapeBits→Fin (n+1)→Bool) (hr:∀ i,Balanced (r i)) :
          mix (fun i=>m.read (r i)) =
            cadd (mix (fun i=>m.read (fun w=>(e (r i w)).1)))
                 (mix (fun i=>m.read (fun w=>(e (r i w)).2))):=by
        rw [← hm.add
          (fun i=>m.ch_read ((hr i).equiv e).fst (dependsOn_univ _))
          (fun i=>m.ch_read ((hr i).equiv e).snd (dependsOn_univ _))]
        refine congrArg mix (funext fun i=>(m.read_equiv (hr i) e).symm.trans ?_)
        exact m.read_prod (r:=fun w=>(e (r i w)).1) (s:=fun w=>(e (r i w)).2)
          ((hr i).equiv e)
      rw [eq _ hr,eq _ hs,Nat.cast_succ,add_mul,one_mul,add_comm (↑n*_:ℝ)]
      refine (dist_cadd_le ..).trans (add_le_add
        (mixer_bit hm ht (fun i=>((hr i).equiv e).fst) (fun i=>((hs i).equiv e).fst) ?_)
        (ih (fun i=>((hr i).equiv e).snd) (fun i=>((hs i).equiv e).snd) ?_))
      all_goals
        intro i
        refine le_trans (prob_mono ?_) (h i)
        intro w ne eq
        exact ne (by rw [eq])
lemma Mixer.dist_le [Nonempty ι] (ht:m.Tensor)
    {r s:ι→TapeBits→α} (hr:∀ i,Balanced (r i)) (hs:∀ i,Balanced (s i))
    (h:∀ i,prob (fun w=>r i w≠s i w)≤ρ) :
    dist (mix (fun i=>m.read (r i))) (mix (fun i=>m.read (s i))) ≤
      100 * √(rate X)*Real.log (Nat.card α) * √√ρ:=by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨n,hn⟩:=(hr i).card_pow_two
  have:=(hr i).finite
  obtain ⟨e⟩:Nonempty (α ≃ (Fin n→Bool)) :=
    Finite.card_eq.mp (by simp [hn])
  simp_rw [← fun i=>m.read_equiv (hr i) e, ← fun i=>m.read_equiv (hs i) e]
  refine (mixer_bits hm ht n (fun i=>(hr i).equiv e) (fun i=>(hs i).equiv e)
    (by simpa)).trans ?_
  rw [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have le:16≤100*Real.log 2:=by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  convert mul_le_mul_of_nonneg_right le
    (show 0≤n * √(rate X) * √√ρ by positivity) using 1 <;> ring
end Rare
lemma Meter.Tensor.dist_read_le (ht:m.Tensor)
    {r s:TapeBits→α} (hr:Balanced r) (hs:Balanced s)
    (h:prob (fun w=>r w≠s w)≤ρ) :
    dist (m.read r) (m.read s) ≤
      100 * √(rate X)*Real.log (Nat.card α) * √√ρ:=by
  have hm:Rare.Mixer m (fun x:Unit→X=>x ()):={
    add:=fun _ _=>rfl
    gates:=fun _ {_ _} _ _=>dist_gateAct .. }
  exact hm.dist_le (r:=fun _=>r) (s:=fun _=>s) ht (fun _=>hr) (fun _=>hs) (fun _=>h)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real Module
namespace Seed.Aux
variable {E:Geo} {T:Twist E} {m:ℕ} {H H':ℝ}
private lemma patch [NeZero m] (hk:T.Killed m) (hs:SmallSpan T m H)
    (S:Finset Nat.Primes) (n:ℕ)
    (ht:∀ (q) (e:Pad q), ∃ t,Target T m e n t)
    (hb:2*log m+(adelicCost (⊥ : Amb)+n * ∑ q∈S,log q.val)+H≤H') :
    ∃ f,SmallS T m H' f ∧ ∀ q∈S, ∀ e:Pad q,LocalSplit T m e f:=by
  choose t ht using ht
  obtain ⟨f,hf,hcov,ha,hrest,hinf⟩:=section_target T.twist (Sects E m 1) ⊥ _ hs
    (fun _ h=>h.cov) S (fun _=>n) t
    (fun q _ e _=>⟨(ht q e).1,by simpa using (ht q e).2.1⟩)
  have pos (w P):0≤green E w (m•P)^1:=pow_nonneg (green_pos ..).le _
  have hloc (q) (hq:q∈S) (e:Pad q):LocalSplit T m e f:=by
    obtain ⟨d,hd,g,-,hg⟩:=toRep ⊥ e
    exact LocalSplit.transport hk hcov hg ((ht q d).2.2 f hf hcov (fun P =>
      (ha q hq d hd P (pos (.fin d) P) zero_le_one (fun _ h=>h.fin d P)).trans_eq (mul_one _)))
  refine ⟨f,⟨hf,hcov,?_⟩,hloc⟩
  intro w P
  cases w with
  | inf g =>
    refine (hinf g P (pos (.inf g) P) (exp_pos H).le (fun _ h=>h.arch g P)).trans ?_
    rw [finrank_Sects E m 1 (by have:=Nat.pos_of_neZero m;positivity),mul_one,Nat.cast_pow,
      log_pow,← Finset.mul_sum,← exp_add,exp_le_exp]
    exact_mod_cast hb
  | @fin q e =>
    refine le_trans ?_ exp_zero.ge
    by_cases hq:q∈S
    · exact (hloc q hq e).1 P
    · exact hrest q hq e P (pos _ _) zero_le_one (fun _ h=>h.fin e P)
private lemma small_root [NeZero m] {f} (hf:SmallS T m H f)
    {p} {e:Pad p} (hs:LocalSplit T m e f) :
    ∃ P∈Algebraic E,f P=0∧(T.orbit ⊥ P).ncard ≤ m^2 ∧
      (m:ℝ)^2*height E P≤H:=by
  obtain ⟨ι,_,R,hR⟩:=hs.2.1
  have hc:Fintype.card ι=m^2:=hR.card.trans (mul_one _)
  have:Nonempty ι:=Fintype.card_pos_iff.mp (hc.symm ▸ pow_pos (Nat.pos_of_neZero m) _)
  have hsum : ∑ i,(m:ℝ)^2*height E (R i) ≤ ∑ _i:ι,H:=by
    rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hc,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left
      ((hR.sum_height_le hf.cov.untwist (.winf H) hf.fee).trans_eq (asum_winf H)) (sq_nonneg _)
  obtain ⟨i,-,hi⟩:=Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨R i,hR.algebraic hf.cov.untwist i,hR.zero i,?_,hi⟩
  rw [← hc,← Nat.card_eq_fintype_card,← Set.ncard_range_of_injective hR.inj]
  refine Set.ncard_le_ncard ?_ (Set.finite_range R)
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  exact (hR.eq_zero (T.twist g (R i))).mp (by rw [hf.cov g hg,hR.zero,map_zero])
set_option maxRecDepth 5200 in
private lemma cost_bound {P:Pt} (hP:P∈Algebraic E)
    [NumberField (T.field ⊥ P)]
    (u:Param) (hb:adelicCost (⊥ : Amb)≤u.P)
    (hs:SmallSpan T m (u.P^212))
    (hm:2 ≤ m) (hlog:log m≤u.P^103)
    (hc:(T.orbit ⊥ P).ncard ≤ m^2)
    (hd:finrank ℚ (T.field ⊥ P) ≤ m^2)
    (hh:(m:ℝ)^2*height E P≤u.P^214) :
    adelicCost (T.field ⊥ P)≤u.P^220:=by
  have hr:=section_discr T ⊥ P hP id Function.injective_id hP hs
    (by nlinarith only [hm]) (by rwa [mul_one])
    (fun _ h g hg=>h.cov g hg P) (fun _ h w=>h.fee w P)
  rw [id_eq,Nat.cast_one,mul_one] at hr
  unfold adelicCost
  have hpos:0<finrank ℚ (T.field ⊥ P):=finrank_pos
  have hk:log (finrank ℚ (T.field ⊥ P))≤u.P^104:=by (have e:(finrank ℚ (T.field ⊥ P):ℝ)≤(m:ℝ)^2:=(by exact_mod_cast hd);refine (Real.log_le_log (by exact_mod_cast hpos) e).trans ?_;rw [Real.log_pow];push_cast;linarith only [hlog,u.coefP (a:=103) (b:=104) (c:=2) (by decide) (by norm_num)])
  have hr':rdLog (T.field ⊥ P)≤u.P^216:=by
    refine hr.trans ?_
    grw [hb,hk,hh]
    linarith only [show 1≤u.P by exact u.P0,
      show u.P≤u.P^104 by exact le_self_pow₀ u.P0 (by norm_num),show u.P^104≤u.P^212 by exact pow_le_pow_right₀ u.P0 (by norm_num),
      show u.P^212≤u.P^214 by exact pow_le_pow_right₀ u.P0 (by norm_num),show 100*u.P^214≤u.P^216 by exact u.coefP (by decide) (by norm_num)]
  (have a:=Real.log_nonneg (show (1:ℝ)≤finrank ℚ (T.field ⊥ P) by exact_mod_cast hpos);have e:1+log (finrank ℚ (T.field ⊥ P))≤2*u.P^104:=(by linarith only [hk,one_le_pow₀ u.P0 (n:=104)]);have b:=pow_le_pow_left₀ (by linarith only [a]) e 2;rw [mul_pow,←pow_mul,show 104*2=208 by decide] at b;linarith only [b,hr',pow_le_pow_right₀ u.P0 (show 208≤216 by decide),u.coefP (a:=216) (b:=220) (c:=500) (by decide) (by norm_num),pow_pos u.P_pos 216])
private lemma log_le_cost (L:Amb) [NumberField L] :
    log (finrank ℚ L)≤adelicCost L:=by
  unfold adelicCost
  nlinarith only [rdLog_nonneg L,sq_nonneg (log (finrank ℚ L)+1/2),
    sq_nonneg (log (finrank ℚ L)+1)]
end Seed.Aux
namespace Seed
open Aux
set_option maxRecDepth 5200 in
lemma auxiliary:Auxiliary:=by
  intro E S _
  obtain ⟨C,hspan⟩:=smallSpan_of_split_field E
  have big (c:ℝ):∀ᶠ u in large,c≤u.P :=
    Param.tendsto_P.eventually (eventually_ge_atTop _)
  filter_upwards [targets E,big C,big (adelicCost (⊥ : Amb)),big (∑ q∈S,log q.val)] with
    u ht hC hb hS p m T h
  rintro ⟨L,_,hL,hgrid,hcost⟩
  have hm:2 ≤ m:=p.prop.two_le.trans h.ple
  have:NeZero m:=⟨by omega⟩
  have hs:SmallSpan T m (u.P^212):=by
    apply hspan T m h.killed L hL hgrid
    grw [log_le_cost,hcost,hC,h.logM]
    exact u.span_bound
  obtain ⟨f,hf,hloc⟩:=patch (H':=u.P^214) h.killed hs (insert p S) (prec u)
    (ht T m hm h.killed h.logM) (by
      rw [Finset.sum_insert h.clean]
      grw [h.logM,hb,h.high,hS]
      unfold prec
      exact u.patch_bound)
  obtain ⟨P,hP,hfP,hc,hh⟩:=small_root hf (hloc p (Finset.mem_insert_self ..) Classical.ofNonempty)
  have hd:finrank ℚ (T.field ⊥ P) ≤ m^2:=by
    rwa [T.finrank_field ⊥ hP,IntermediateField.finrank_bot,mul_one]
  have:=T.numberField_field ⊥ hP
  refine ⟨T.field ⊥ P,inferInstance,P,T.defined_field ⊥ hP,hP,?_,hd,
    cost_bound hP u hb hs hm h.logM hc hd hh,fun q hq e => ?_⟩
  ·  have hp:=u.P_pos
     have hm1:(0:ℝ) < m:=by exact_mod_cast (show 0 < m by omega)
     have h1:Real.exp u.P ≤ m:=((Real.le_log_iff_exp_le (by exact_mod_cast p.prop.pos)).mp h.low).trans (by exact_mod_cast h.ple)
     have h2:u.P^214≤(m:ℝ):=by
       refine le_trans ?_ h1
       rw [←Real.log_le_iff_le_exp (by positivity),Real.log_pow,u.logP_eq]
       have a:=u.coefLN (a:=1) (b:=2) (c:=214) (by decide) (by norm_num)
       rw [pow_one] at a
       push_cast
       exact a.trans (u.LpowP (by norm_num))
     rw [Real.exp_neg,←one_div]
     refine le_trans ?_ (one_div_le_one_div_of_le (Real.exp_pos _) h1)
     apply (le_div_iff₀ hm1).mpr
     apply le_of_mul_le_mul_right _ hm1
     linarith only [hh,h2]
  · obtain ⟨j,hj⟩:=(hloc q hq e).2.2
    exact ⟨j,fun g hg hfix =>
      (T.fixes_field_iff hP).mpr ⟨fixes_bot g,hj g hg hfix P hfP⟩⟩
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
set_option maxRecDepth 16384 in
abbrev Vertex (u:Param):=Fin u.d→Fin 2
variable {u:Param}
set_option maxRecDepth 16384 in
def dir (i:Vertex u):Dir u:=fun k=>i k
lemma edge {i j:Vertex u} (h:i≠j):IsEdge (dir i - dir j):=by
  refine ⟨fun k => ?_,sub_ne_zero.mpr (fun eq=>h ?_)⟩
  · change |(i k:ℤ) - j k| ≤ 1
    rw [abs_le]
    omega
  · funext k
    apply Fin.ext
    exact_mod_cast show (i k:ℤ)=(j k:ℤ) from congrFun eq k
set_option maxRecDepth 16384 in
lemma log_card:Real.log (Fintype.card (Vertex u))∈Set.Icc (u.P^95) (u.P^105):=by
  unfold Vertex
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  constructor <;> (have e:(u.d:ℝ)=u.P^100:=(by rw [u.d_real,Param.P,←pow_mul]);rw [e];linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (pow_pos u.P_pos 100).le,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (pow_pos u.P_pos 100).le,u.coefP (a:=95) (b:=100) (c:=2) (by decide) (by norm_num),pow_le_pow_right₀ u.P0 (show 100≤105 by decide),pow_pos u.P_pos 100])
set_option maxRecDepth 16384 in
lemma r_lt_W:u.r<u.W:=by
  have h (n:ℕ) (hn:1<n) (he:u.W=u.r^n):u.r<u.W:=by
    have hx:=u.X1
    unfold Param.X at hx
    rw [he]
    exact lt_self_pow₀ (by exact_mod_cast hx) hn
  exact h 6000100 (by decide) u.W_eq
lemma step_lt (i:Vertex u) (b:Fin u.r) (k:Fin u.d):(b:ℕ)*(i k:ℕ)<u.r :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (show (i k:ℕ)≤1 by omega))
    (by rw [mul_one];exact b.isLt)
set_option maxRecDepth 16384 in
def step (i:Vertex u) (b:Fin u.r):u.Box :=
  fun k=>⟨_,(step_lt i b k).trans r_lt_W⟩
set_option maxRecDepth 16384 in
lemma tag_sub (q:Key u) (i:Vertex u) (e:Dir u) (x:u.Box) (z:u.Γ)
    (b:Fin u.r) (hx:∀ k,u.r≤(x k:ℕ)) :
    tag q e (x - step i b) z b=tag q (e - dir i) x z b:=by
  rw [tag,tag]
  refine congrArg (· + z) (Finset.sum_congr rfl fun k _ => ?_)
  refine congrArg (fun c:ℤ=>c•q k) ?_
  have h:step i b k≤x k:=(step_lt i b k).le.trans (hx k)
  rw [Pi.sub_apply,Fin.sub_val_of_le h,Nat.cast_sub h,Pi.sub_apply]
  simp only [step,dir,Nat.cast_mul]
  ring
set_option maxRecDepth 16384 in
def rotate (i:Vertex u):Equiv.Perm ((u.Box×u.Γ)×Fin u.r) where
  toFun w:=((w.1.1 - step i w.2,w.1.2),w.2)
  invFun w:=((w.1.1+step i w.2,w.1.2),w.2)
  left_inv:=by intro w;simp
  right_inv:=by intro w;simp
variable (p:Packet u)
set_option maxRecDepth 16384 in
lemma boundary :
    prob (fun w=>∃ k,((p.m w).1 k:ℕ)<u.r)≤1/u.P^59000:=by
  refine (prob_exists_le (fun k w=>((p.m w).1 k:ℕ)<u.r)).trans ?_
  have e (k:Fin u.d):prob (fun w=>((p.m w).1 k:ℕ)<u.r)=(u.r:ℝ)/u.W:=by
    let b:Fin u.W:=⟨u.r,r_lt_W⟩
    have he:Finset.univ.filter (· < b)=Finset.Iio b:=by ext;simp
    refine ((p.m.balanced.fst.apply k).prob_eq_frac (· < b)).trans ?_
    rw [frac_card,he,Fin.card_Iio,Fintype.card_fin]
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  (have hx:=u.X_pos;rw [u.W_real,u.d_real,Param.P,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul];change u.X^10000*u.X*_≤_;rw [←pow_succ,←pow_mul,←pow_add];exact pow_le_pow_right₀ u.X0 (by decide))
set_option maxRecDepth 16384 in
lemma gate (i:Vertex u):∃ g:Gate,
    (∀ w,p.b (g⁻¹ w)=p.b w) ∧
    ∀ (q:Key u) (e:Dir u),
      prob (fun w=>p.tag q e (g⁻¹ w)≠p.tag q (e - dir i) w)≤1/u.P^59000:=by
  obtain ⟨g,hg⟩:=p.full.balanced.exists_gate (p.full.balanced.equiv (rotate i))
  have hm (w):p.m (g w)=((p.m w).1 - step i (p.b w),(p.m w).2) :=
    congrArg Prod.fst (hg w)
  have hb (w):p.b (g w)=p.b w:=congrArg Prod.snd (hg w)
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv]
  refine ⟨hb,fun q e=>(prob_mono ?_).trans (boundary p)⟩
  intro w h
  by_contra! hx
  rw [Packet.tag,hm,hb,Packet.tag] at h
  exact h (tag_sub _ _ _ _ _ _ hx)
end OAI.NumberTheory.RFS.Edge
end
