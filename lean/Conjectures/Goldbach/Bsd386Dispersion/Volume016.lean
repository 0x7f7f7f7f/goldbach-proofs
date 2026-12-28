import Conjectures.Goldbach.Bsd386Dispersion.Volume007
import Conjectures.Goldbach.Bsd386Dispersion.Volume012
import Conjectures.Goldbach.Bsd386Dispersion.Volume015
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Basic.ENNReal.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H
open Flat Filter MeasureTheory
open scoped RealInnerProductSpace
variable {E F I K P Q R Λ:Type}
namespace Mask
section
variable [Field K] [Fintype I] (t:ℝ) (M:Mask E I) (f:E → P) (z:Λ → K)
variable (r:I → R) (w:Signal R K Λ)
lemma mem_mtap (x):
  x∈M.taps f r w ↔
   (∃ a∈M.test.pairs,x=(tested r w,a.mapX f)) ∨
   ∃ i, ∃ a∈(M.row i).tail,x=(Signal.X (r i),a.mapX f):=by
 simp only [taps,List.mem_append,List.mem_map,List.mem_flatMap,Finset.mem_toList,
  Finset.mem_univ,true_and]
 simp only [eq_comm]
lemma pull_taps_impl {Γ:Type} (g:Γ → Λ):
  Bose.pull g (M.taps f r w)=M.taps f r (Signal.pull g w):=by
 simp [Bose.pull,taps,List.map_flatMap,Function.comp_def,tested]
lemma rename_taps_impl {S:Type} (g:R → S):
  Bose.rename g (M.taps f r w)=M.taps f (fun i => g (r i)) (Signal.rename g w):=by
 simp [Bose.rename,taps,List.map_flatMap,Function.comp_def,tested]
lemma move_taps_impl (g:P → Q):
  Bose.move (Pair.mapX g) (M.taps f r w)=M.taps (fun x => g (f x)) r w:=by
 simp [Bose.move,taps,List.map_flatMap,Function.comp_def,Pair.mapX]
lemma map_raw_impl (g:P → Q):
  Factor.map g (M.raw t f z)=M.raw t (fun x => g (f x)) z:=by
 unfold raw
 rw [←Bose.fac_move_impl,move_taps_impl]
 rfl
lemma raw_mapX_impl (g:E → F) (v:F → P):
  (M.map (Pair.mapX g)).raw t v z=M.raw t (fun x => v (g x)) z:=by
 unfold raw
 have e:(M.map (Pair.mapX g)).loc v=M.loc (fun x => v (g x)):=rfl
 simp [e,taps,Pair.mapX,Function.comp_def]
lemma taps_const_impl (ρ:R → Pair P) {r}
  (hi:Function.Injective r) (hr : ∀ i,ρ (r i)=M.loc f i):
  Bose.fac t ρ (M.taps f r (Signal.C z))=M.raw t f z:=by
 unfold raw
 rw [←Bose.fac_rename_impl t (M.loc f) hi.injOn (fun i _ => hr i),
  rename_taps_impl,Signal.rename_C]
 rfl
open Bose in
lemma raw_tent_impl (a b:Pair E):
  (tent a b).raw t f z=Factor.of
   ((Layout.leg (f a.1) (fun m:ℕ => a.2/t*m)).prod
    (Layout.leg (f b.1) (fun n:ℕ => -b.2/t*n)))
   (fun l i => ((Polynomial.X+Polynomial.C (z l))^i.1).coeff i.2):=by
 have e:(tent a b).taps f id (Signal.C z) =
   [(Signal.C z+Signal.X (),a.mapX f)]:=by simp [taps,tested]
 rw [raw,e,fac_pf,pf_cons,pf_nil,mul_one,tap,pack_of]
 symm
 apply Factor.of_equiv (Equiv.prodCongr (Equiv.refl ℕ) (Finsupp.uniqueEquiv ()).symm)
 · simp [loc,leg]
 · simp [loc,leg]
 · rintro l ⟨m,n⟩
   simp
   rw [← MvPolynomial.coeff_uniqueAlgEquiv]
   simp [MvPolynomial.uniqueAlgEquiv_apply,add_comm]
lemma vars_taps_impl:
  Bose.vars (M.taps f r w)⊆Set.range r∪w.vars:=by
 have hv (i):(Signal.X (r i):Signal R K Λ).vars⊆Set.range r∪w.vars:=
  (Signal.vars_X _).trans (Set.singleton_subset_iff.mpr (.inl ⟨i,rfl⟩))
 rintro x ⟨y,hy,hx⟩
 rcases (mem_mtap ..).mp hy with ⟨a,-,rfl⟩|⟨i,a,-,rfl⟩
 · exact ((Signal.vars_add w _).trans
    (Set.union_subset Set.subset_union_right (Signal.vars_sum (fun i _ => hv i)))) hx
 · exact hv i hx
private lemma raw_interp_id [PseudoMetricSpace P] {u:ℝ}
  {M N L:Mask P I} (hi:Interp u M N L):
  Factor.Interp u (M.raw t id z) (N.raw t id z) (L.raw t id z):=by
 have aux (x:Signal I K Λ) {l m n} (h:Zip3 (Pair.Interp (P:=P) u) l m n):
   Zip3 (Tap.Interp u) (l.map (x,·)) (m.map (x,·)) (n.map (x,·)):=by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨rfl,rfl,h⟩ ih
 refine Bose.fac_interp_impl t (Zip3.append (aux _ (.cons hi.1.1 hi.1.2)) ?_)
  (fun i _ => (hi.2 i).1)
 generalize (Finset.univ.toList:List I)=l
 induction l with
 | nil => exact .nil
 | cons i l ih => exact Zip3.append (aux _ (hi.2 i).2) ih
lemma raw_interp_impl [PseudoMetricSpace P] {u:ℝ}
  {M N L:Mask E I} {f g h:E → P}
  (hi:Interp u (M.map (Pair.mapX f)) (N.map (Pair.mapX g)) (L.map (Pair.mapX h))):
  Factor.Interp u (M.raw t f z) (N.raw t g z) (L.raw t h z):=by
 simpa only [raw_mapX_impl,id_eq] using raw_interp_id t z hi
end
lemma Proper.mapX_impl {M:Mask E I} (h:M.Proper) (g:E → F):
  (M.map (Pair.mapX g)).Proper:=by
 have aux {a b:Pair E} (h:b.Beats a):(b.mapX g).Beats (a.mapX g):=
  h.imp id (congrArg _)
 constructor
 · intro i a ha
   obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
   exact aux (h.row i _ hb)
 · intro i a ha
   rw [map_test,Clause.map_pairs] at ha
   obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
   exact aux (h.beats i _ hb)
end Mask
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
namespace Mask
section
variable [Fintype I] (t:ℝ) (M:Mask E I)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private lemma transform (k:Pair E → Pair F) (q:E) (r:F) (c:ℝ)
  (h : ∀ a,(k a).eval r=a.eval q+c):
  (M.map k).profile r=M.profile q+c ∧
  (M.map k).beta r=M.beta q:=by
 have hp (u:Clause E):(u.map k).profile r=u.profile q+c:=by
  apply eq_of_forall_le_iff
  intro x
  rw [←sub_le_iff_le_add,Clause.le_profile,Clause.map_pairs,Clause.le_profile]
  simp only [List.mem_map,exists_exists_and_eq_and,h,sub_le_iff_le_add]
 have hm:(M.map k).profile r=M.profile q+c:=
  eq_of_forall_le_iff (fun x => by simp only
   [le_profile,map_clause,hp,←sub_le_iff_le_add])
 exact ⟨hm,by simp [beta,hp,hm,h]⟩
section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
private lemma shift_v (d q):
  (M.shift d).profile q=M.profile q+⟪d,q⟫ ∧
   (M.shift d).beta q=M.beta q:=
 transform M _ _ _ _ (by simp [Pair.eval,inner_add_left,add_right_comm])
lemma profile_shift_impl (d q):
  (M.shift d).profile q=M.profile q+⟪d,q⟫:=by
 exact (shift_v M d q).1
end
lemma base_shift_impl (d):(M.shift d).base t=M.base t:=by
 simp only [base,(shift_v M d _).2]
section
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
private lemma map_v (g:E →ₗᵢ[ℝ] F) (q):
  (M.map (Pair.mapX g)).profile q=M.profile (adj g q) ∧
   (M.map (Pair.mapX g)).beta q=M.beta (adj g q):=by
 simpa using transform M (Pair.mapX g) (adj g q) q 0 (by simp [Pair.eval_adj])
lemma profile_mapX_impl (g:E →ₗᵢ[ℝ] F) (q):
  (M.map (Pair.mapX g)).profile q=M.profile (adj g q):=by
 exact (map_v M g q).1
end
lemma base_mapX_impl (g:E →ₗᵢ[ℝ] F) (hp:M.Proper) (_ht:0<t):
  (M.map (Pair.mapX g)).base t=M.base t:=by
 simp only [base,(map_v M g _).2]
 cases subsingleton_or_nontrivial E
 · have hz:M.beta 0=0:=by
    simp [beta,hp.profile_zero,fun i => (hp.row i).profile_zero]
   have h (x:E):M.beta x=0:=Subsingleton.elim x 0 ▸ hz
   simp [h]
 rw [← (Frequency.mp_nu_impl g t).map_eq,integral_map (by fun_prop)
  M.continuous_beta.aestronglyMeasurable]
def promoted (i:I):Clause E:=
 ⟨(M.row i).head,M.test.pairs ++ (M.row i).tail⟩
section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]
lemma promoted_profile (i) (q):
  (M.promoted i).profile q=max ((M.row i).profile q) (M.test.profile q):=
 eq_of_forall_ge_iff (fun x => by rw [max_le_iff]; simp only
  [Clause.profile_le,promoted,Clause.pairs,List.forall_mem_cons,List.forall_mem_append]; tauto)
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma Proper.promoted {M:Mask E I} (hp:M.Proper) (i):(M.promoted i).Proper:=by
 intro a ha
 rcases List.mem_append.mp ha with h|h
 · exact hp.beats i a h
 exact hp.row i a h
end
def loss (q:E):ℝ:=M.test.profile q-M.profile q
lemma Proper.integrable_loss {M:Mask E I} (hp:M.Proper):
  Integrable M.loss (nu t):=by
 have h:Integrable (fun q => ∑ i,(M.promoted i).gap q) (nu t):=
  integrable_finsetSum _ (fun i _ => (hp.promoted i).integrable_gap _)
 refine h.mono' (M.test.continuous_profile.sub M.continuous_profile).aestronglyMeasurable
  (ae_of_all _ fun q => ?_)
 rw [loss,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (M.le_test q))]
 obtain ⟨_|i,hi⟩:=(M.profile_le q _).mp le_rfl
 · exact (sub_nonpos.mpr hi).trans (Finset.sum_nonneg (fun i _ => Clause.gap_nonneg _))
 refine le_trans ?_ (Finset.single_le_sum (fun i _ => Clause.gap_nonneg _) (Finset.mem_univ i))
 rw [Clause.gap,promoted_profile]
 exact sub_le_sub (le_max_right ..) (((M.row i).head_le q).trans hi)
lemma Proper.integrable_beta_impl {t} {M:Mask E I} (hp:M.Proper) (_ht:0<t):
  Integrable M.beta (nu t):=by
 exact (hp.integrable_loss _).add
  (integrable_finsetSum _ (fun i _ => (hp.row i).integrable_gap _))
variable [Field K] (f:E → P) (z:Λ → K)
lemma map_fac_impl (g:P → Q):
  Factor.map g (M.fac t f z)=M.fac t (fun x => g (f x)) z:=by
 simp [fac,map_raw_impl]
lemma pull_fac_impl {Γ:Type} (g:Γ → Λ):
  Factor.pull g (M.fac t f z)=M.fac t f (fun l => z (g l)):=by
 simp [fac,raw,← Bose.fac_pull_impl,pull_taps_impl]
lemma mapCoeff_fac_impl {L:Type} [Field L] (g:K →+* L):
  Factor.mapCoeff g (M.fac t f z)=M.fac t f (fun l => g (z l)):=by
 simp [fac,raw,← Bose.fac_mapCoeff_impl,taps,tested,Bose.mapCoeff,List.map_flatMap,
  Function.comp_def]
lemma fac_shift_impl (d:E):
  (M.shift d).fac t f z=M.fac t (fun x => f (x+d)) z:=by
 rw [fac,base_shift_impl,shift,raw_mapX_impl,fac]
lemma fac_mapX_impl (g:E →ₗᵢ[ℝ] F) (v:F → P) (hp:M.Proper) (ht:0<t):
  (M.map (Pair.mapX g)).fac t v z=M.fac t (fun x => v (g x)) z:=by
 rw [fac,base_mapX_impl _ _ g hp ht,raw_mapX_impl,fac]
lemma fac_interp_impl [PseudoMetricSpace P] {u:ℝ}
  {M N L:Mask E I} {f g h:E → P}
  (hi:Interp u (M.map (Pair.mapX f)) (N.map (Pair.mapX g)) (L.map (Pair.mapX h)))
  (hb:L.base t=(1-u)*M.base t+u*N.base t):
  Factor.Interp u (M.fac t f z) (N.fac t g z) (L.fac t h z):=by
 exact (raw_interp_impl _ _ hi).mul (Factor.Interp.cash (by rw [hb]; ring))
open scoped Topology in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma vanish {x:Pair E} (h : ∀ᶠ q in 𝓝 0,x.eval q=0)
  (q):x.eval q=0:=by
 have hz:=h.self_of_nhds
 rw [Pair.eval_zero] at hz
 have ht:Tendsto (fun s:ℝ => s•q) (𝓝[>] 0) (𝓝 0):=
  tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
   (tendsto_id (α:=ℝ) (x:=𝓝 0)).smul_const q)
 obtain ⟨s,e,hs⟩:=((ht.eventually h).and self_mem_nhdsWithin).exists
 have hs:0<s:=hs
 simpa [Pair.eval,real_inner_smul_right,hz,hs.ne'] using e
lemma interp_base_impl {u:ℝ} {M N L:Mask E I}
  (hm:M.Proper) (hn:N.Proper) (hl:L.Proper) (ht:0<t)
  (hc : ∀ i q,(L.clause i).profile q =
   (1-u)*(M.clause i).profile q+u*(N.clause i).profile q)
  (hp : ∀ q,L.profile q=(1-u)*M.profile q+u*N.profile q):
  L.base t=(1-u)*M.base t+u*N.base t:=by
 unfold base
 rw [← integral_const_mul, ← integral_const_mul, ← integral_add
  ((hm.integrable_beta_impl ht).const_mul _) ((hn.integrable_beta_impl ht).const_mul _)]
 refine integral_congr_ae (ae_of_all _ (fun q => ?_))
 have gap (i):(L.row i).profile q-(L.row i).head.eval q =
   (1-u)*((M.row i).profile q-(M.row i).head.eval q) +
   u*((N.row i).profile q-(N.row i).head.eval q):=by
  have hai:=hc (some i)
  simp only [clause_some] at hai
  have e:Pair.eval ((L.row i).head -
    ((1-u)•(M.row i).head+u•(N.row i).head)) q=0:=by
   apply vanish
   filter_upwards [(hm.row i).near,(hn.row i).near,(hl.row i).near] with x a b c
   simp [←a,←b,←c,hai]
  simp only [Pair.sub_eval,Pair.add_eval,Pair.smul_eval,sub_eq_zero] at e
  rw [hai,e]
  ring
 have test:=hc none
 simp only [clause_none] at test
 simp only [beta,test,hp,gap,Finset.sum_add_distrib,←Finset.mul_sum]
 ring
end
end Mask
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H.Mask
open Flat MeasureTheory Filter
open scoped RealInnerProductSpace Topology Classical
variable {P Q K R S Λ Γ I J E:Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Bose
variable {f:E → P} {s s':Bose P R K Λ}
lemma span_incr {q h h'} (he:h'≤h) (hs:s⊆s'):
  span s f q h ≤ span s' f q h' := by
 apply (AddSubgroup.closure_le _).mpr
 rintro z ⟨a,ha,h⟩
 exact AddSubgroup.subset_closure ⟨a,hs ha,he.trans h⟩
def bank (f:E → P) (z:Signal R K Λ) (l:List (Pair E)):Bose P R K Λ:=
 l.map (fun a => (z,a.mapX f))
lemma bank_read {z:Signal R K Λ} (c:Clause E) {q h}
  (he:h≤c.profile q) (hs:bank f z c.pairs⊆s):z∈span s f q h:=by
 obtain ⟨a,ha,ha'⟩:=(Clause.le_profile ..).mp he
 exact AddSubgroup.subset_closure ⟨a,hs (List.mem_map.mpr ⟨_,ha,rfl⟩),ha'⟩
variable [Fintype I]
section
variable (M:Mask E I) (f:E → P) (r:I → R)
def sides:Bose P R K Λ:=
 Finset.univ.toList.flatMap (fun i => bank f (Signal.X (r i)) (M.row i).pairs)
def allTaps (z:Signal R K Λ):Bose P R K Λ:=
 bank f (tested r z) M.test.pairs ++ M.sides f r
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma side (i):
  bank f (Signal.X (r i)) (M.row i).pairs⊆M.sides (K:=K) (Λ:=Λ) f r:=
 fun _ h => List.mem_flatMap.mpr ⟨i,by simp,h⟩
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma all_mem (z:Signal R K Λ) (x):
  x∈M.allTaps f r z ↔ x∈M.taps f r z ∨
   ∃ i,(Signal.X (r i),M.loc f i)=x:=by
 simp only [allTaps,sides,taps,bank,List.mem_append,List.mem_flatMap,Finset.mem_toList,
  Finset.mem_univ,true_and,Clause.pairs,List.map_cons,List.mem_cons,loc,exists_or]
 simp only [eq_comm]
 tauto
lemma all_read (z:Signal R K Λ) (hs:M.allTaps f r z⊆s)
  {q h} (hq:h≤M.profile q):z∈span s f q h:=by
 have h1:=bank_read M.test (hq.trans (M.le_test _))
  (fun _ hb => hs (List.mem_append.mpr (.inl hb)))
 rw [← show tested r z - ∑ i,Signal.X (r i)=z from add_sub_cancel_right ..]
 refine AddSubgroup.sub_mem _ h1 (AddSubgroup.sum_mem _ (fun i _ =>
  bank_read (M.row i) (hq.trans (M.le_row _ i)) (fun _ hb =>
   hs (List.mem_append.mpr (.inr (M.side _ _ i hb))))))
end
lemma read_impl
  (M:Mask E I) (f:E → P) (r:I → R) (z:Signal R K Λ)
  (s:Bose P R K Λ) (htaps:M.taps f r z⊆s)
  (hrows : ∀ i,(Signal.X (r i),M.loc f i)∈s)
  (q:E) {h:ℝ} (hq:h≤M.profile q):
  z∈Bose.span s f q h:=by
 refine all_read M f r z (fun x hx => ?_) hq
 rcases (all_mem ..).mp hx with h|⟨i,rfl⟩
 · exact htaps h
 exact hrows i
variable [Finite Λ] {p:TF P K} {t:ℝ} {M:Mask E I}
  (A:Factor P K Λ) (ρ:R → Pair P) {r:I → R}
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma val_all (hl : ∀ i,ρ (r i)=M.loc f i) (z:Signal R K Λ):
  val p t ρ A (M.allTaps f r z ++ s)=val p t ρ A (M.taps f r z ++ s):=by
 apply le_antisymm
 · apply Has.bound
   intro x hx
   rw [List.mem_append,all_mem] at hx
   rcases hx with (h|⟨i,rfl⟩)|h
   · exact Has.mem (List.mem_append.mpr (.inl h))
   · rw [←hl]; exact Has.row _
   · exact Has.mem (List.mem_append.mpr (.inr h))
 · apply val_mono
   intro x hx
   rw [List.mem_append,all_mem]
   exact (List.mem_append.mp hx).imp_left Or.inl
variable [MetricSpace P] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (hp:p.Realizes) (ht:0<t) (hf:Isometry f)
section
include hp ht hf
lemma bill {z:Signal R K Λ} (c:Clause E)
  {g} (hg:Integrable g (nu t))
  (hr : ∀ᵐ q ∂nu t,0≤g q∧z∈span s f q (c.profile q-g q)):
  val p t ρ A (bank f z c.pairs ++ s) ≤
   val p t ρ A s + ↑(∫ q,g q ∂nu t):=by
 suffices ∀ l⊆c.pairs,
   val p t ρ A (bank f z l ++ s)≤val p t ρ A s + ↑(∫ q,g q ∂nu t)
  from this _ (fun _ => id)
 intro l
 induction l using List.reverseRecOn generalizing s g with
 | nil =>
   exact fun _ => le_add_of_nonneg_right (EReal.coe_nonneg.mpr
    (integral_nonneg_of_ae (hr.mono (fun _ h => h.1))))
 | append_singleton l a ih =>
   intro sub
   let w (q):=max 0 (a.eval q-(c.profile q-g q))
   have wa (q) (h:0≤g q):w q≤g q:=
    max_le h (by
     have:a.eval q≤c.profile q:=(Clause.le_profile ..).mpr ⟨_,sub (by simp),le_rfl⟩
     linarith)
   have iw:Integrable w (nu t):=by
    refine hg.mono' (aestronglyMeasurable_const.sup
     ((Pair.continuous_eval a).aestronglyMeasurable.sub
     (c.continuous_profile.aestronglyMeasurable.sub hg.aestronglyMeasurable))) ?_
    filter_upwards [hr] with q hq
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤w q from le_max_left ..)]
    exact wa q hq.1
   let u:=(z,a.mapX f)::s
   have e:val p t ρ A u≤val p t ρ A s + ↑(∫ q,w q ∂nu t):=by
    refine price_read_impl hp ht hf A ρ iw ?_
    filter_upwards [hr] with q hq
    exact ⟨le_max_left .., span_incr (by unfold w; grind) (fun _ => id) hq.2⟩
   have h' : ∀ᵐ q ∂nu t,0≤g q-w q∧z∈span u f q (c.profile q-(g q-w q)):=by
    filter_upwards [hr] with q hq
    refine ⟨sub_nonneg.mpr (wa q hq.1),?_⟩
    by_cases hw:w q=0
    · rw [hw,sub_zero]
      exact span_incr le_rfl (fun _ => List.mem_cons_of_mem _) hq.2
    exact AddSubgroup.subset_closure ⟨a,List.mem_cons_self,by unfold w at *; grind⟩
   rw [bank,List.map_append,List.append_assoc]
   refine (ih (hg.sub iw) h' (fun _ h => sub (List.mem_append.mpr (.inl h)))).trans
    ((add_le_add e le_rfl).trans ?_)
   rw [add_assoc, ← EReal.coe_add,integral_sub' hg iw,add_sub_cancel]
variable (hm:M.Proper) (hi:Function.Injective r)
  (hl : ∀ i,ρ (r i)=M.loc f i) (hs : ∀ i,r i∉Bose.vars s)
include hm hi hl hs
omit [Nontrivial E] in
lemma side_bill:
  val p t ρ A (M.sides f r ++ s) + ↑(∫ q,M.loss q ∂nu t) =
   val p t ρ A s + ↑(M.base t):=by
 have e (i):Bose.star p t (ρ (r i)) ((M.row i).pairs.map (Pair.mapX f)) =
   ↑(∫ q,(M.row i).gap q ∂nu t):=by
  have hp':=pull_realizes hp hf
  rw [hl,loc,star_move,(hm.row i).star_pairs hp' ht,((hm.row i).result hp' ht).2]
 have h:=stars_indep p t ρ A _ r hi hs (Finset.nodup_toList Finset.univ)
  (fun i => (M.row i).pairs.map (Pair.mapX f))
 simp only [bundle,List.map_map,Function.comp_def,e] at h
 rw [sides]
 unfold bank
 rw [h,add_assoc,Finset.sum_map_toList,←real_sum,← EReal.coe_add]
 congr 2
 rw [add_comm, ← integral_finsetSum _ (fun i _ => (hm.row i).integrable_gap t),
  ← integral_add (hm.integrable_loss _)
   (integrable_finsetSum _ (fun i _ => (hm.row i).integrable_gap t))]
 rfl
lemma upper {z:Signal R K Λ} {g} (hg:Integrable g (nu t))
  (hr : ∀ᵐ q ∂nu t,0≤g q∧z∈span s f q (M.profile q-g q)):
  val p t ρ A (M.taps f r z ++ s) ≤
   val p t ρ A s + ↑(M.base t) + ↑(∫ q,g q ∂nu t):=by
 rw [←val_all A ρ hl,allTaps,List.append_assoc,
  ← side_bill A ρ hp ht hf hm hi hl hs, add_assoc, ← EReal.coe_add, ← integral_add (hm.integrable_loss _) hg]

 refine bill A ρ hp ht hf _ ((hm.integrable_loss _).add hg) ?_
 filter_upwards [hr] with q hq
 have htq:=M.le_test q
 simp only [loss,← sub_sub,sub_sub_cancel]
 exact ⟨by linarith [hq.1],AddSubgroup.add_mem _
  (span_incr le_rfl (fun _ h => List.mem_append.mpr (.inr h)) hq.2)
  (AddSubgroup.sum_mem _ (fun i _ => bank_read (M.row i)
   ((sub_le_self _ hq.1).trans (M.le_row q i))
   (fun _ h => List.mem_append.mpr (.inl (M.side _ _ i h)))))⟩
end
def up (M:Mask E I) (i:I):Mask E I:=
 ⟨M.test,fun j => if j=i then M.promoted i else M.row j⟩
section
omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (M) (i:I)
section
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
lemma up_eq:(M.up i).row i=M.promoted i:=ite_eq_left rfl
lemma up_ne {j} (h:j≠i):(M.up i).row j=M.row j:=ite_eq_right h
lemma up_head (j):((M.up i).row j).head=(M.row j).head:=by
 by_cases h:j=i
 · rw [h,up_eq]; rfl
 rw [up_ne _ _ h]
omit [MetricSpace P] in
lemma up_loc (f:E → P):(M.up i).loc f=M.loc f:=by
 funext; rw [loc,up_head,loc]
lemma up_proper (hm:M.Proper):(M.up i).Proper:=by
 constructor
 · intro j
   by_cases h:j=i
   · rw [h,up_eq]; exact hm.promoted i
   rw [up_ne _ _ h]; exact hm.row j
 · intro j
   rw [up_head]
   exact hm.beats j
end
lemma up_delta (q):
  (M.up i).beta q-M.beta q =
   max 0 (M.test.profile q-max ((M.row i).profile q) ((M.up i).profile q)):=by
 have e:M.profile q=min ((M.row i).profile q) ((M.up i).profile q):=by
  apply eq_of_forall_le_iff
  intro x
  rw [le_min_iff,le_profile',le_profile']
  constructor
  · rintro ⟨h,g⟩
    refine ⟨g i,h,fun j => ?_⟩
    by_cases w:j=i
    · rw [w,up_eq,promoted_profile]
      exact le_max_of_le_right h
    rw [up_ne _ _ w]; exact g j
  · rintro ⟨h,h',g⟩
    refine ⟨h',fun j => ?_⟩
    by_cases w:j=i
    · rwa [w]
    rw [← up_ne M i w]; exact g j
 have u:(M.up i).profile q≤M.test.profile q:=(M.up i).le_test q
 rw [beta,beta,show (M.up i).test=M.test from rfl,e,add_sub_add_comm,
  ← Finset.sum_sub_distrib,Finset.sum_eq_single i]
 · rw [up_head,up_eq,promoted_profile]
   grind
 · intro j _ h
   rw [up_ne _ _ h,sub_self]
 · simp
end
omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite Λ] [MetricSpace P] in
lemma up_subset (M:Mask E I) (i) (z:Signal R K Λ):
  (M.up i).allTaps f r z⊆bank f (Signal.X (r i)) M.test.pairs ++ M.allTaps f r z:=by
 intro x hx
 simp only [allTaps,sides,List.mem_append,List.mem_flatMap,Finset.mem_toList,
  Finset.mem_univ,true_and] at hx ⊢
 rcases hx with h|⟨j,h⟩
 · exact .inr (.inl h)
 by_cases w:j=i
 · subst j
   rw [up_eq] at h
   obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
   have e:a∈M.test.pairs∨a∈(M.row i).pairs:=by
    simp only [promoted,Clause.pairs,List.mem_cons,List.mem_append] at ha ⊢
    tauto
   exact e.imp (fun h => List.mem_map.mpr ⟨a,h,rfl⟩)
    (fun h => .inr ⟨i,List.mem_map.mpr ⟨a,h,rfl⟩⟩)
 rw [up_ne _ _ w] at h
 exact .inr (.inr ⟨j,h⟩)
section
include hp ht hf
variable (hm:M.Proper) (r:I → R)
include hm
lemma up_cost (i:I):
  val p t ρ A ((M.up i).allTaps f r 0 ++ s) ≤
   val p t ρ A (M.allTaps f r 0 ++ s) + ↑((M.up i).base t-M.base t):=by
 have ih:=(M.up_proper i hm).integrable_beta_impl ht
 have ig:=hm.integrable_beta_impl ht
 rw [base,base,← integral_sub ih ig]
 refine le_trans ?_ (bill A ρ hp ht hf (z:=Signal.X (r i)) M.test (ih.sub ig)
  (ae_of_all _ (fun q => ?_)))
 · rw [← List.append_assoc]
   apply val_mono
   intro x hx
   rw [List.mem_append] at hx ⊢
   exact hx.imp_left (fun h => M.up_subset i 0 h)
 rw [up_delta]
 refine ⟨le_max_left ..,?_⟩
 generalize hw:M.test.profile q-_=w
 have wle : w ≤ max ((M.row i).profile q) ((M.up i).profile q) := by grind
 let G:=span (M.allTaps f r 0 ++ s) f q w
 have row (j) (h:w≤(M.row j).profile q):Signal.X (r j)∈G:=
  bank_read _ h (fun _ hi => List.mem_append.mpr
   (.inl (List.mem_append.mpr (.inr (M.side _ _ j hi)))))
 rcases le_max_iff.mp wle with h|h
 · exact row _ h
 have hz:tested r 0∈G:=
  bank_read M.test (h.trans ((M.up i).le_test _))
   (fun _ hi => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hi))))
 rw [tested,zero_add,← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hz
 exact (G.add_mem_cancel_right (G.sum_mem (fun j hj => row j (by
  rw [← M.up_ne i (Finset.mem_erase.mp hj).1]
  exact h.trans ((M.up i).le_row q j))))).mp hz
variable (hi:Function.Injective r)
  (hl : ∀ i,ρ (r i)=M.loc f i) (hs : ∀ i,r i∉Bose.vars s)
include hi hl hs
lemma lower_zero:
  val p t ρ A s + ↑(M.base t)≤val p t ρ A (M.allTaps f r 0 ++ s):=by
 suffices ∀ d:Finset I,(∀ i∉d, ∀ q,M.test.profile q≤(M.row i).profile q) →
   val p t ρ A s + ↑(M.base t)≤val p t ρ A (M.allTaps f r 0 ++ s)
  from this Finset.univ (by simp)
 intro d
 induction d using Finset.induction_on generalizing M with
 | empty =>
   intro h
   have el (q):M.loss q=0:=
    sub_eq_zero.mpr (le_antisymm
     ((le_profile' ..).mpr ⟨le_rfl,fun i => h i (by simp) q⟩)
     (M.le_test q))
   rw [← side_bill A ρ hp ht hf hm hi hl hs]
   simp only [el,integral_zero,EReal.coe_zero,add_zero,allTaps,List.append_assoc]
   exact val_mono _ _ _ _ (fun _ h => List.mem_append.mpr (.inr h))
 | @insert i d _ ih =>
   intro h
   apply (EReal.addLECancellable_coe ((M.up i).base t-M.base t)).add_le_add_iff_right.mp
   rw [add_assoc,← EReal.coe_add,add_sub_cancel]
   refine le_trans (ih (M.up_proper i hm) (by rw [up_loc]; exact hl) ?_)
    (up_cost A ρ hp ht hf hm r i)
   intro j hj q
   change M.test.profile q≤_
   by_cases w:j=i
   · rw [w,up_eq,promoted_profile]
     exact le_max_right ..
   rw [up_ne _ _ w]
   exact h j (by simp [w,hj]) q
lemma lower (z:Signal R K Λ) (hz : ∀ i,r i∉z.vars):
  val p t ρ A s + ↑(M.base t)≤val p t ρ A (M.taps f r z ++ s):=by
 rw [←val_all A ρ hl]
 refine (lower_zero A ρ hp ht hf hm r hi hl hs).trans ?_
 let d:R → ℤ:=fun x => if x∈Set.range r then 1 else 0
 have hz':High d 1 z 0:=
  (High.vars_zero (fun x h => ite_eq_right (by rintro ⟨i,rfl⟩; exact hz i h))).drop (by decide)
 have hx (i):High d 1 (Signal.X (r i):Signal R K Λ) (Signal.X (r i)):=by
  rw [← show d (r i)=1 by simp [d]]
  exact High.X _
 have ht':High d 1 (tested r z) (tested r 0):=by
  refine hz'.add ?_
  generalize (Finset.univ:Finset I)=u
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact High.zero
  | @insert _ _ h ih => rw [Finset.sum_insert h]; exact (hx _).add ih
 apply val_face (d:=d)
 refine Face.append (Face.append (Face.of_map (fun _ _ => ⟨rfl,_,ht'⟩))
  (Face.self ?_)) (Face.zero ?_)
 · intro x hw
   obtain ⟨i,-,h⟩:=List.mem_flatMap.mp hw
   obtain ⟨a,-,rfl⟩:=List.mem_map.mp h
   exact ⟨rfl,_,hx i⟩
 · intro x h
   exact ite_eq_right (by rintro ⟨i,rfl⟩; exact hs i h)
end
end CurveBSD.BSD.H.Mask
end
section
open Filter
namespace CurveBSD.BSD.H.Mask
open Flat MeasureTheory Filter
open scoped RealInnerProductSpace Topology Classical
variable {P Q K R S Λ Γ I J E:Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Bose
variable {f:E → P} {s:Bose P R K Λ} {z:Λ → K}
def Readable (s:Bose P R K Λ) (f:E → P) (z:Λ → K) (v:E → ℝ):=
 ∀ q,Signal.C z∈span s f q (v q)
lemma rename_read {q h} (hr:Signal.C z∈span s f q h) (i:R → S)
  {u} (hu:rename i s⊆u):Signal.C z∈span u f q h:=by
 rw [← Signal.rename_C i]
 change Signal.C z∈(span u f q h).comap (Signal.rename i).toAddMonoidHom
 refine ((AddSubgroup.closure_le _).mpr ?_) hr
 rintro x ⟨a,ha,hq⟩
 exact show Signal.rename i x∈span u f q h from AddSubgroup.subset_closure
  ⟨a,hu (List.mem_map.mpr ⟨_,ha,rfl⟩),hq⟩
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma var_leg (i:R → S):vars (rename i s)⊆Set.range i:=
 (vars_rename s _).trans (Set.image_subset_range ..)
lemma join_fac (t:ℝ) (ρ:R → Pair P) (σ:S → Pair P) (s:Bose P R K Λ) (u):
  Bose.fac t (Sum.elim ρ σ) (rename Sum.inl s ++ rename Sum.inr u) =
   Bose.fac t ρ s*Bose.fac t σ u:=by
 rw [fac_append_impl]
 · rw [fac_rename_impl t ρ Sum.inl_injective.injOn (fun _ _ => rfl),
    fac_rename_impl t σ Sum.inr_injective.injOn (fun _ _ => rfl)]
 · refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
   obtain ⟨_,rfl⟩:=var_leg _ hx
   obtain ⟨_,h⟩:=var_leg _ hx'
   cases h
variable [Finite Λ] {p:TF P K} {t:ℝ} {A:Factor P K Λ}
def Access (p:TF P K) (t:ℝ) (f:E → P) (A:Factor P K Λ) (z:Λ → K)
  (V:List (E → ℝ)):Prop:=
 ∃ (R:Type) (ρ:R → Pair P) (s:Bose P R K Λ) (c:ℝ),
  (∀ v∈V,Readable s f z v) ∧
  ∀ B,A∣B → val p t ρ B s=B.price p + ↑c
lemma Access.nil:Access p t f A z []:=
 ⟨Empty,Empty.elim,[],0,by simp,by simp [val,fac_nil_impl]⟩
lemma Access.append {V W} (hv:Access p t f A z V) (hw:Access p t f A z W):
  Access p t f A z (V ++ W):=by
 obtain ⟨R,ρ,s,c,hv,hs⟩:=hv
 obtain ⟨S,σ,u,d,hw,hu⟩:=hw
 refine ⟨_,Sum.elim ρ σ,rename Sum.inl s ++ rename Sum.inr u,c+d, ?_,fun B h => ?_⟩
 · intro v h q
   rcases List.mem_append.mp h with h|h
   · exact rename_read (hv v h q) Sum.inl (fun _ hx => List.mem_append.mpr (.inl hx))
   · exact rename_read (hw v h q) Sum.inr (fun _ hx => List.mem_append.mpr (.inr hx))
 · unfold val at *
   rw [join_fac,←mul_assoc,hu _ (dvd_mul_of_dvd_left h _),hs _ h,EReal.coe_add,add_assoc]
variable [Fintype I] {M:Mask E I} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma norm_price (A:Factor P K Λ):
  (A*M.raw t f z).price p=(A*M.fac t f z).price p + ↑(M.base t):=by
 rw [fac,←mul_assoc,Factor.price_mul_cash,add_assoc,← EReal.coe_add,neg_add_cancel,
  EReal.coe_zero,add_zero]
lemma room_pad (A:Factor P K Λ):
  val p t (M.loc f) A (M.allTaps f id (Signal.C z)) =
   (A*M.fac t f z).price p + ↑(M.base t):=by
 rw [← norm_price]
 simpa only [raw,val,List.append_nil] using
  (val_all (r:=id) (p:=p) (t:=t) (s:=[]) A (M.loc f) (fun _ => rfl) (Signal.C z))
variable [MetricSpace P] [Nontrivial E] (hp:p.Realizes) (ht:0<t)
  (hf:Isometry f)
include hp ht hf
section
variable (hm:M.Proper)
include hm
lemma le_price_fac_impl (A:Factor P K Λ) (z:Λ → K):
  A.price p≤(A*M.fac t f z).price p:=by
 have h:=lower (s:=[]) A (M.loc f) hp ht hf hm id Function.injective_id
  (fun _ => rfl) (by simp) (Signal.C z) (by simp)
 rw [List.append_nil] at h
 apply (EReal.addLECancellable_coe (M.base t)).add_le_add_iff_right.mp
 rw [← norm_price]
 simpa only [raw,val,fac_nil_impl,mul_one] using h
lemma room_add (A:Factor P K Λ) (ρ:R → Pair P)
  {g} (hg:Integrable g (nu t))
  (hr : ∀ᵐ q ∂nu t,0≤g q∧Signal.C z∈span s f q (M.profile q-g q)):
  val p t ρ (A*M.fac t f z) s ≤
   val p t ρ A s + ↑(∫ q,g q ∂nu t):=by
 have hs (i:I):Sum.inl i∉vars (rename Sum.inr s):=by
  intro h
  obtain ⟨_,e⟩:=var_leg _ h
  cases e
 have e:=upper A (Sum.elim (M.loc f) ρ) hp ht hf hm Sum.inl_injective (fun _ => rfl)
  hs hg (hr.mono (fun _ h => ⟨h.1,rename_read h.2 Sum.inr (fun _ => id)⟩))
 have er:rename (Sum.inl (β:=R)) (M.taps f id (Signal.C z)) =
   M.taps f Sum.inl (Signal.C z):=by rw [rename_taps_impl,Signal.rename_C]; rfl
 rw [← er,val,join_fac,val,fac_rename_impl t ρ Sum.inr_injective.injOn (fun _ _ => rfl),
   mul_comm (Bose.fac t (M.loc f) _),← mul_assoc,← raw,norm_price,mul_right_comm A, add_right_comm _ (M.base t:EReal) (↑(∫ q,g q ∂nu t))] at e

 exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp e
lemma repeat_mask (hd:M.fac t f z∣A):(A*M.fac t f z).price p=A.price p:=by
 refine le_antisymm ?_ (le_price_fac_impl hp ht hf hm ..)
 obtain ⟨B,rfl⟩:=hd
 rw [mul_comm _ B]
 apply (EReal.addLECancellable_coe (M.base t)).add_le_add_iff_right.mp
 rw [← room_pad,← room_pad]
 have h:=room_add hp ht hf hm B (M.loc f) (z:=z)
  (s:=M.allTaps f id (Signal.C z)) (integrable_zero _ _ _)
  (ae_of_all _ (fun q => ⟨le_rfl,all_read M f _ _ (fun _ => id) (by simp)⟩))
 simpa using h
end
lemma access_one {v} (hv:Avail p t f A z v):Access p t f A z [v]:=by
 cases hv with
 | held a h hz =>
   refine ⟨Empty,Empty.elim,[(Signal.C z,a.mapX f)],0, ?_,fun B hd => ?_⟩
   · intro v hv q
     obtain rfl:=List.mem_singleton.mp hv
     exact AddSubgroup.subset_closure ⟨a,List.mem_singleton.mpr rfl,le_rfl⟩
   · rw [Has.eq (Has.held (a:=a.mapX f) (h.dvd hd) hz)]
     simp [val,fac_nil_impl]
 | @mask J _ N h hd =>
   refine ⟨_,N.loc f,N.allTaps f id (Signal.C z),N.base t,?_,fun B he => ?_⟩
   · intro v hv q
     obtain rfl:=List.mem_singleton.mp hv
     exact all_read N f _ _ (fun _ => id) le_rfl
   · rw [room_pad,repeat_mask hp ht hf h (hd.trans he)]
variable (hm:M.Proper)
include hm
lemma price_fac_le_impl
  {A:Factor P K Λ} {z:Λ → K} {g:E → ℝ} (hg:Integrable g (nu t))
  (V:List (E → ℝ)) (hv : ∀ v∈V,Avail p t f A z v)
  (hr : ∀ᵐ q ∂nu t,0≤g q ∧ ∃ v∈V,M.profile q-g q≤v q):
  (A*M.fac t f z).price p≤A.price p + ↑(∫ q,g q ∂nu t):=by
 have ac:Access p t f A z V:=by
  clear hr
  induction V with
  | nil => exact .nil
  | cons v V ih =>
    obtain ⟨h,hv⟩:=List.forall_mem_cons.mp hv
    exact Access.append (access_one hp ht hf h) (ih hv)
 obtain ⟨R,ρ,s,c,hv,he⟩:=ac
 apply (EReal.addLECancellable_coe c).add_le_add_iff_right.mp
 rw [← he _ (dvd_mul_right ..),add_right_comm,← he A dvd_rfl]
 refine room_add hp ht hf hm A ρ hg ?_
 filter_upwards [hr] with q h
 obtain ⟨h,v,hv',w⟩:=h
 exact ⟨h,span_incr w (fun _ => id) (hv v hv' q)⟩
end CurveBSD.BSD.H.Mask
end
section
open Filter
namespace CurveBSD.BSD.H
open Flat Filter MeasureTheory
open scoped RealInnerProductSpace
variable {E F I K P Q R Λ:Type}
namespace Mask
section
variable [Field K] [Fintype I] (t:ℝ) (M:Mask E I) (f:E → P) (z:Λ → K)
lemma raw_tent (a b:Pair E):
  (tent a b).raw t f z=Factor.of
   ((Layout.leg (f a.1) (fun m:ℕ => a.2/t*m)).prod
    (Layout.leg (f b.1) (fun n:ℕ => -b.2/t*n)))
   (fun l i => ((Polynomial.X+Polynomial.C (z l))^i.1).coeff i.2):=by
 exact raw_tent_impl t f z a b
lemma taps_const (ρ:R → Pair P) {r}
  (hi:Function.Injective r) (hr : ∀ i,ρ (r i)=M.loc f i):
  Bose.fac t ρ (M.taps f r (Signal.C z))=M.raw t f z:=by
 exact taps_const_impl t M f z ρ hi hr
variable (r:I → R) (w:Signal R K Λ)
lemma vars_taps:
  Bose.vars (M.taps f r w)⊆Set.range r∪w.vars:=by
 exact vars_taps_impl M f r w
@[simp] theorem pull_taps {Γ:Type} (g:Γ → Λ):
  Bose.pull g (M.taps f r w)=M.taps f r (Signal.pull g w):=by
 exact pull_taps_impl M f r w g
@[simp] theorem rename_taps {S:Type} (g:R → S):
  Bose.rename g (M.taps f r w)=M.taps f (fun i => g (r i)) (Signal.rename g w):=by
 exact rename_taps_impl M f r w g
lemma move_taps (g:P → Q):
  Bose.move (Pair.mapX g) (M.taps f r w)=M.taps (fun x => g (f x)) r w:=by
 exact move_taps_impl M f r w g
end
lemma Proper.mapX {M:Mask E I} (h:M.Proper) (g:E → F):
  (M.map (Pair.mapX g)).Proper:=by
 exact Proper.mapX_impl h g
end Mask
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
namespace Mask
section
variable [Fintype I] (t:ℝ) (M:Mask E I)
@[simp] theorem profile_shift {E I:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] (M:Mask E I) (d q):
  (M.shift d).profile q=M.profile q+⟪d,q⟫:=by
 exact profile_shift_impl M d q
@[simp] theorem base_shift (d):(M.shift d).base t=M.base t:=by
 exact base_shift_impl t M d
lemma profile_mapX {E F I:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [Fintype I] (M:Mask E I) (g:E →ₗᵢ[ℝ] F) (q):
  (M.map (Pair.mapX g)).profile q=M.profile (adj g q):=by
 exact profile_mapX_impl M g q
lemma Proper.integrable_beta {t} {M:Mask E I} (hp:M.Proper) (ht:0<t):
  Integrable M.beta (nu t):=by
 exact Proper.integrable_beta_impl hp ht
lemma base_mapX (g:E →ₗᵢ[ℝ] F) (hp:M.Proper) (ht:0<t):
  (M.map (Pair.mapX g)).base t=M.base t:=by
 exact base_mapX_impl t M g hp ht
variable [Field K] (f:E → P) (z:Λ → K)
lemma map_fac (g:P → Q):
  Factor.map g (M.fac t f z)=M.fac t (fun x => g (f x)) z:=by
 exact map_fac_impl t M f z g
lemma pull_fac {Γ:Type} (g:Γ → Λ):
  Factor.pull g (M.fac t f z)=M.fac t f (fun l => z (g l)):=by
 exact pull_fac_impl t M f z g
lemma mapCoeff_fac {L:Type} [Field L] (g:K →+* L):
  Factor.mapCoeff g (M.fac t f z)=M.fac t f (fun l => g (z l)):=by
 exact mapCoeff_fac_impl t M f z g
lemma fac_shift (d:E):
  (M.shift d).fac t f z=M.fac t (fun x => f (x+d)) z:=by
 exact fac_shift_impl t M f z d
lemma fac_mapX (g:E →ₗᵢ[ℝ] F) (v:F → P) (hp:M.Proper) (ht:0<t):
  (M.map (Pair.mapX g)).fac t v z=M.fac t (fun x => v (g x)) z:=by
 exact fac_mapX_impl t M z g v hp ht
lemma interp_base {u:ℝ} {M N L:Mask E I}
  (hm:M.Proper) (hn:N.Proper) (hl:L.Proper) (ht:0<t)
  (hc : ∀ i q,(L.clause i).profile q =
   (1-u)*(M.clause i).profile q+u*(N.clause i).profile q)
  (hp : ∀ q,L.profile q=(1-u)*M.profile q+u*N.profile q):
  L.base t=(1-u)*M.base t+u*N.base t:=by
 exact interp_base_impl t hm hn hl ht hc hp
lemma fac_interp [PseudoMetricSpace P] {u:ℝ}
  {M N L:Mask E I} {f g h:E → P}
  (hi:Interp u (M.map (Pair.mapX f)) (N.map (Pair.mapX g)) (L.map (Pair.mapX h)))
  (hb:L.base t=(1-u)*M.base t+u*N.base t):
  Factor.Interp u (M.fac t f z) (N.fac t g z) (L.fac t h z):=by
 exact fac_interp_impl t z hi hb
end
lemma read {E I K P R Λ:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] [Field K]
  (M:Mask E I) (f:E → P) (r:I → R) (z:Signal R K Λ)
  (s:Bose P R K Λ) (htaps:M.taps f r z⊆s)
  (hrows : ∀ i,(Signal.X (r i),M.loc f i)∈s)
  (q:E) {h:ℝ} (hq:h≤M.profile q):
  z∈Bose.span s f q h:=by
 exact read_impl M f r z s htaps hrows q hq
end Mask
variable [Field K] [Finite Λ] [MetricSpace P] [Nontrivial E]
variable {p:TF P K} {t:ℝ} {f:E → P}
  (hp:p.Realizes) (ht:0<t) (hf:Isometry f)
include hp ht hf
lemma Bose.price_read
  (A:Factor P K Λ) (ρ:R → Pair P)
  {s:Bose P R K Λ} {z:Signal R K Λ} {a:Pair E} {g:E → ℝ}
  (hg:Integrable g (nu t))
  (hr : ∀ᵐ q ∂nu t,0≤g q∧z∈span s f q (a.eval q-g q)):
  (A*fac t ρ ((z,a.mapX f) :: s)).price p ≤
   (A*fac t ρ s).price p + ↑(∫ q,g q ∂nu t):=by
 exact Bose.price_read_impl hp ht hf A ρ hg hr
namespace Mask
variable [Fintype I] {M:Mask E I} (hm:M.Proper)
include hm
section
variable (A:Factor P K Λ) (ρ:R → Pair P)
  {s:Bose P R K Λ} {z:Signal R K Λ} {r:I → R}
  (hi:Function.Injective r)
  (hl : ∀ i,ρ (r i)=M.loc f i)
  (hs : ∀ i,r i∉Bose.vars s)
  (hz : ∀ i,r i∉z.vars)
include hi hl hs
include hz in
lemma le_price_taps:
  (A*Bose.fac t ρ s).price p + ↑(M.base t) ≤
   (A*Bose.fac t ρ (M.taps f r z ++ s)).price p:=by
 exact Mask.lower A ρ hp ht hf hm r hi hl hs z hz
lemma price_taps_le:
  (hz : ∀ i,r i∉z.vars) →
  {g:E → ℝ} → (hg:Integrable g (nu t)) →
  (hr : ∀ᵐ q ∂nu t,0≤g q∧z∈Bose.span s f q (M.profile q-g q)) →
  (A*Bose.fac t ρ (M.taps f r z ++ s)).price p ≤
   (A*Bose.fac t ρ s).price p + ↑(M.base t) + ↑(∫ q,g q ∂nu t):=
 fun _ _ hg hr => Mask.upper A ρ hp ht hf hm hi hl hs hg hr
end
lemma le_price_fac (A:Factor P K Λ) (z:Λ → K):
  A.price p≤(A*M.fac t f z).price p:=by
 exact le_price_fac_impl hp ht hf hm A z
lemma price_fac_le
  {A:Factor P K Λ} {z:Λ → K} {g:E → ℝ} (hg:Integrable g (nu t))
  (V:List (E → ℝ)) (hv : ∀ v∈V,Avail p t f A z v)
  (hr : ∀ᵐ q ∂nu t,0≤g q ∧ ∃ v∈V,M.profile q-g q≤v q):
  (A*M.fac t f z).price p≤A.price p + ↑(∫ q,g q ∂nu t):=by
 exact price_fac_le_impl hp ht hf hm hg V hv hr
end Mask
end CurveBSD.BSD.H
end
end
section
section
noncomputable section
open Filter
namespace CurveBSD.BSD.H.Gates
structure Ticket (X:Type*) where
 holds:ℝ → Set X → Prop
 mono : ∀ {b c s t},holds b s → b≤c → s⊆t → holds c t
namespace Ticket
variable {X:Type*} (T:Ticket X)
def Buys (b:ℝ) (post:Set X → Prop):Prop:=
 ∀ ⦃c s⦄,T.holds c s → ∃ u,T.holds (c+b) (s∩u)∧post u
namespace Buys
variable {T} {b c:ℝ} {p q:Set X → Prop}
protected lemma pure (hb:0≤b) (hp:p Set.univ):T.Buys b p:=
 fun _ _ h => ⟨_,T.mono h (le_add_of_nonneg_right hb) (by simp),hp⟩
protected lemma map (h:T.Buys b p) (f : ∀ u,p u → q u):T.Buys b q:=by
 intro _ _ t
 obtain ⟨u,tu,r⟩:=h t
 exact ⟨_,tu,f u r⟩
protected lemma le (h:T.Buys b p) (l:b≤c):T.Buys c p:=by
 intro _ _ t
 obtain ⟨u,tu,r⟩:=h t
 exact ⟨_,T.mono tu (by gcongr) le_rfl,r⟩
protected lemma bind (h:T.Buys b p)
  (f : ∀ u,p u → T.Buys (c-b) (fun v => q (u∩v))):
  T.Buys c q:=by
 intro _ _ t
 obtain ⟨u,tu,r⟩:=h t
 obtain ⟨v,tv,e⟩:=f u r tu
 rw [Set.inter_assoc,add_assoc,add_sub_cancel] at tv
 exact ⟨_,tv,e⟩
variable {ι:Type*} {β:ι → ℝ} {P:ι → Set X → Prop}
lemma finset (s:Finset ι) (h : ∀ i∈s,T.Buys (β i) (P i)):
  T.Buys (∑ i∈s,β i) (fun u => ∀ i∈s, ∃ v,u⊆v∧P i v):=by
 classical
 induction s using Finset.induction_on with
 | empty => exact .pure (by simp) (by simp)
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi]
   refine (h i (by simp)).bind fun u r => ?_
   rw [add_sub_cancel_left]
   refine (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).map ?_
   intro v t j hj
   rcases Finset.mem_insert.mp hj with rfl|hj
   · exact ⟨_,Set.inter_subset_left,r⟩
   · obtain ⟨w,e,g⟩:=t j hj
     exact ⟨_,Set.inter_subset_right.trans e,g⟩
lemma many [Fintype ι] (h : ∀ i,T.Buys (β i) (P i)):
  T.Buys (∑ i,β i) (fun u => ∀ i, ∃ v,u⊆v∧P i v):=
 (finset Finset.univ (fun i _ => h i)).map fun _ f i => f i (Finset.mem_univ i)
lemma several [Fintype ι] (h : ∀ i,T.Buys b (P i)):
  T.Buys (Fintype.card ι*b) (fun u => ∀ i, ∃ v,u⊆v∧P i v):=by
 simpa using (many (β:=fun _ => b) h)
end Buys
end Ticket
structure Test (W:Type) [CommRing W] where
 R:Type
 [ring:CommRing R]
 [spectra:Spectra R]
 [spectral:Spectral R]
 eval:W →+* R
noncomputable instance projection1237L105p1:BsdAux.TypeOf (@Test.ring) := @Test.ring
noncomputable instance projection1237L105p2:BsdAux.TypeOf (@Test.spectra) := @Test.spectra
noncomputable instance projection1237L105p3:BsdAux.TypeOf (@Test.spectral) := @Test.spectral
instance {W} [CommRing W]:CoeFun (Test W) (fun e => W → e.R):=⟨fun e => e.eval⟩
structure CutPair {R} [CommRing R] [Spectra R] (l:Line) (a T:ℝ) (x y z:R):Prop where
 eq_add:x=y+z
 pos:0<T
 high:Below l y (a+1/T)
 low:Above l z (a-1/T)
 short_y:Short y T
 short_z:Short z T
class Shop (W:Type) [CommRing W] where
 Small:W → ℝ → Prop
 base:ℝ
 base_ge:1000≤base
 zero:Small 0 0
 mono {x B C}:Small x B → B≤C → Small x C
 add {x y B C}:Small x B → Small y C → Small (x+y) (B+C)
 neg {x B}:Small x B → Small (-x) B
 mul {x y B C}:Small x B → Small y C → Small (x*y) (B*C)
 tickets:Ticket (Test W)
 split (l a) {x B N}:Small x B → 1≤B → base≤N → Real.log B≤N →
  tickets.Buys (1/N) (fun u =>
   ∃ y z:W,x=y+z∧Small y (B*N^8)∧Small z (B*N^8) ∧
    ∀ e∈u,CutPair l a (N^8) (e x) (e y) (e z))
export Shop (Small base tickets)
namespace Shop.Small
variable {W:Type} [CommRing W] [Shop W]
variable {x y:W} {B C:ℝ} {ι:Type*}
protected lemma mono (h:Small x B) (e:B≤C):Small x C:=Shop.mono h e
protected lemma add (h:Small x B) (g:Small y C):Small (x+y) (B+C):=
 Shop.add h g
protected lemma neg (h:Small x B):Small (-x) B:=Shop.neg h
protected lemma sub (h:Small x B) (g:Small y C):Small (x-y) (B+C):=by
 rw [sub_eq_add_neg]
 exact h.add g.neg
protected lemma mul (h:Small x B) (g:Small y C):Small (x*y) (B*C):=
 Shop.mul h g
protected lemma sum {s:Finset ι} {f:ι → W} {b:ι → ℝ}
  (h : ∀ i∈s,Small (f i) (b i)):Small (∑ i∈s,f i) (∑ i∈s,b i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using (Shop.zero (W:=W))
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma total [Fintype ι] {f:ι → W}
  (h : ∀ i,Small (f i) B):Small (∑ i,f i) (Fintype.card ι*B):=by
 simpa using Small.sum (s:=Finset.univ) (b:=fun _ => B) (fun i _ => h i)
lemma natCast_mul (h:Small x B) (n:ℕ):Small ((n:W)*x) (n*B):=by
 induction n with
 | zero => simpa using (Shop.zero (W:=W))
 | succ n ih => simpa [add_mul] using ih.add h
end Shop.Small
namespace CutPair
open Spectral Filter Topology
variable {R:Type} [CommRing R] [Spectra R] [Spectral R]
variable {l:Line} {a T:ℝ} {x y z:R}
lemma mono (c:CutPair l a T x y z) {U} (e:T≤U):CutPair l a U x y z:=
 ⟨c.eq_add,c.pos.trans_le e,c.high.mono (by gcongr; exact c.pos),
  c.low.mono (by gcongr; exact c.pos),c.short_y.mono e,c.short_z.mono e⟩
omit [Spectral R] in
lemma disjoint (c:CutPair l a T x y z) {q} (hy:Live {l} y q)
  (hz:Live {l} z q) (hp:0<q.r):False:=by
 have h:=(c.high q hy).trans (c.low q hz)
 rw [EReal.coe_le_coe_iff] at h
 have:a+1/T≤a-1/T:=le_of_mul_le_mul_right h hp
 linarith [one_div_pos.mpr c.pos]
lemma live_on (c:CutPair l a T x y z) {L q} (hl:l∈L)
  (h:Live L y q∨Live L z q) (hp:0<q.r):Live L x q:=by
 have d (hy:Live L y q) (hz:Live L z q):False:=
  c.disjoint (live_restrict (Set.singleton_subset_iff.mpr hl) hy)
   (live_restrict (Set.singleton_subset_iff.mpr hl) hz) hp
 rcases h with hy|hz
 · have hx:Live L (x-z) q:=by simpa [c.eq_add]
   exact (live_sub hx).resolve_right (d hy)
 · have hx:Live L (x-y) q:=by simpa [c.eq_add]
   exact (live_sub hx).resolve_right fun hy => d hy hz
lemma live (c:CutPair l a T x y z) {L q} (hl:Compat (insert l L))
  (h:Live L y q∨Live L z q) (hp:0<q.r):Live L x q:=by
 have hs:L⊆insert l L:=Set.subset_insert _ _
 rcases h with h|h
 · obtain ⟨u,er,es,v⟩:=live_extend h hs hl
   exact live_congr (live_restrict hs (c.live_on (Set.mem_insert _ _)
    (.inl v) (er.symm ▸ hp))) er es
 · obtain ⟨u,er,es,v⟩:=live_extend h hs hl
   exact live_congr (live_restrict hs (c.live_on (Set.mem_insert _ _)
    (.inr v) (er.symm ▸ hp))) er es
lemma zone (c:CutPair l a T x y z) {k:Line} {b d}
  (hk:Compat {l,k}) (h:Zone k x b d):
  Zone k y b d∧Zone k z b d:=
 ⟨c.short_y.inherit h fun _ v => c.live hk (.inl v),
  c.short_z.inherit h fun _ v => c.live hk (.inr v)⟩
lemma listen_eq (c:CutPair l a T x y z) (I:Band) {δ}
  (hδ:0<δ) (hd:δ<(1/T)*I.a):
  up l a δ (listen I x)=listen I y ∧
  down l a δ (listen I x)=listen I z:=by
 have hy:listen I (up l a δ y)=listen I y:=by
  refine listen_up_full hδ ?_
  intro q v hz
  apply lt_of_lt_of_le _ (c.high q v)
  rw [EReal.coe_lt_coe_iff,add_mul]
  exact add_lt_add_right (hd.trans_le
   (mul_le_mul_of_nonneg_left hz.1 (one_div_pos.mpr c.pos).le)) _
 have hz:listen I (up l a δ z)=0:=by
  refine listen_up_zero hδ ?_
  intro q v _
  apply lt_of_le_of_lt (c.low q v)
  rw [EReal.coe_lt_coe_iff,sub_mul]
  linarith [mul_nonneg (one_div_pos.mpr c.pos).le (live_nonneg v)]
 rw [down_apply, ← listen_up,c.eq_add]
 simp [hy,hz]
lemma eventually_listen (c:CutPair l a T x y z) (I:Band):
  ∀ᶠ δ in 𝓝[>] 0,
   up l a δ (listen I x)=listen I y ∧
   down l a δ (listen I x)=listen I z:=by
 filter_upwards [Ioo_mem_nhdsGT
  (mul_pos (one_div_pos.mpr c.pos) I.pos)] with δ d
 exact c.listen_eq I d.1 d.2
end CutPair
variable {W:Type} [CommRing W] [Shop W]
lemma buyHigh (l a) {x:W} {B N} (hx:Small x B) (hB:1≤B)
  (hN:base W≤N) (hb:Real.log B≤N):
  tickets.Buys (1/N) (fun u =>
   ∃ y:W,Small y (B*N^8) ∧
    ∀ e∈u,CutPair l a (N^8) (e x) (e y) (e x-e y)):=
 (Shop.split l a hx hB hN hb).map (by
  rintro u ⟨y,z,-,wy,-,h⟩
  refine ⟨y,wy,fun e he => ?_⟩
  have c:=h e he
  rw [show e x-e y=e z from by rw [c.eq_add]; abel]
  exact c)
lemma CutPair.short {R:Type} [CommRing R] [Spectra R] [Spectral R]
  {l a T} {x y z:R} (c:CutPair l a T x y z):
  Short x T:=by
 rw [c.eq_add]
 intro m
 exact (c.short_y m).add (c.short_z m)
end CurveBSD.BSD.H.Gates
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Gates
def bins (n:ℕ):Finset ℤ:=Finset.Ico (-n) n
@[simp] lemma mem_bins {n:ℕ} {i:ℤ}:
  i ∈ bins n ↔ -(n : ℤ) ≤ i ∧ i < n := Finset.mem_Ico
@[simp] lemma card_bins (n:ℕ):(bins n).card=2*n:=by
 rw [bins,Int.card_Ico]
 omega
def clip {R:Type*} [Zero R] (n:ℕ) (a:R) (i:ℤ) (v:R):R:=
 if i ≤ -(n:ℤ) then a else if i<n then v else 0
lemma telescope {R:Type*} [AddCommGroup R] (y:ℤ → R) {m n:ℤ} (h:m≤n):
  ∑ i∈Finset.Ico m n,(y i-y (i+1))=y m-y n:=by
 induction n,h using Int.leInduction with
 | base => simp
 | succ n h ih =>
   have:Finset.Ico m (n+1)=insert n (Finset.Ico m n):=by
    ext i
    simp
    omega
   rw [this,Finset.sum_insert (by simp),ih]
   abel
open Spectral
variable {R:Type} [CommRing R] [Spectra R]
def tail (l:Line) (g:ℤ → ℝ) (n:ℕ) (δ:ℝ) (i:ℤ):R →+ R:=
 clip n (.id R) i (up l (g i) δ)
def piece (l:Line) (g:ℤ → ℝ) (n:ℕ) (δ:ℝ) (i:ℤ):R →+ R:=
 tail l g n δ i-tail l g n δ (i+1)
variable {l:Line} {g:ℤ → ℝ} {n:ℕ}
lemma sum_piece (hn:0<n) (l g δ) (x:R):
  ∑ i∈bins n,piece l g n δ i x=x:=by
 simp only [bins,piece,AddMonoidHom.sub_apply]
 rw [telescope (fun i => tail l g n δ i x) (by omega)]
 simp [tail,clip,show ¬(n:ℤ) ≤ -(n:ℤ) by omega]
variable [Spectral R]
private lemma live_jump {L} {x:R} {y:ℤ → R} {z i}
  (hl:Monotone g) {d:ℝ} (hd:0≤d)
  (hi:i∈bins n)
  (v:Live L (y i-y (i+1)) z)
  (lower : ∀ j:ℤ, -(n:ℤ)<j → Live L (y j) z →
   ((g j*z.r:ℝ):EReal)≤z.s l)
  (upper : ∀ j:ℤ,j<n → Live L (x-y j) z →
   z.s l≤((g j*z.r+d:ℝ):EReal))
  (overall₁:((g (-n)*z.r:ℝ):EReal)≤z.s l)
  (overall₂:z.s l≤((g n*z.r:ℝ):EReal)):
  ((g i*z.r:ℝ):EReal)≤z.s l ∧
  z.s l≤((g (i+1)*z.r+d:ℝ):EReal):=by
 obtain ⟨hi,hj⟩:=mem_bins.mp hi
 have hm := mul_le_mul_of_nonneg_right (hl (show i ≤ i+1 by omega)) (live_nonneg v)
 constructor
 · rcases hi.eq_or_lt with rfl|hi
   · exact overall₁
   · rcases live_sub v with u|u
     · exact lower _ hi u
     · exact (EReal.coe_le_coe_iff.mpr hm).trans (lower _ (by omega) u)
 · rcases (show i+1≤(n:ℤ) by omega).eq_or_lt with he | he
   · rw [he]; exact overall₂.trans (EReal.coe_le_coe_iff.mpr (by linarith))
   · rw [show y i-y (i+1)=(x-y (i+1))-(x-y i) by abel] at v
     rcases live_sub v with u|u
     · exact upper _ he u
     · exact (upper _ hj u).trans (EReal.coe_le_coe_iff.mpr (by gcongr))
lemma live_piece {L} (hl:Compat (insert l L)) {δ i} {x:R} {z}
  (h:Live L (piece l g n δ i x) z):Live L x z:=by
 have aux (j) (v:Live L (tail l g n δ j x) z):Live L x z:=by
  rw [tail,clip] at v
  split_ifs at v
  · exact v
  · exact live_of_up v hl
  · exact (live_zero v).elim
 rw [piece,AddMonoidHom.sub_apply] at h
 exact (live_sub h).elim (aux i) (aux (i+1))
lemma piece_bounds (hg:Monotone g) {δ:ℝ} (hd:0<δ)
  {i} (hi:i∈bins n) {x:R} {z}
  (v:Live {l} (piece l g n δ i x) z)
  (overall₁:((g (-n)*z.r:ℝ):EReal)≤z.s l)
  (overall₂:z.s l≤((g n*z.r:ℝ):EReal)):
  ((g i*z.r:ℝ):EReal)≤z.s l ∧
  z.s l≤((g (i+1)*z.r+δ:ℝ):EReal):=by
 refine live_jump (x:=x) (y:=fun j => tail l g n δ j x)
  hg hd.le hi v ?_ ?_ overall₁ overall₂
 · intro j hj w
   rw [tail,clip,ite_eq_right (by omega)] at w
   split at w
   · exact le_trans (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right hd.le)) (live_up_bound w hd)
   · exact (live_zero w).elim
 · intro j hj w
   rw [tail,clip,ite_eq_left hj] at w
   split at w
   · simp [live_zero] at w
   · rw [← down_apply] at w; exact live_down_bound w hd
structure SplitGrid {R} [CommRing R] [Spectra R] (l:Line) (g:ℤ → ℝ)
  (n:ℕ) (T:ℝ) (x:R) (y:ℤ → R):Prop where
 van_left : ∀ i:ℤ,i ≤ -(n:ℤ) → y i=x
 van_right : ∀ i : ℤ, (n:ℤ) ≤ i → y i = 0
 cut : ∀ i : ℤ, -(n:ℤ) < i → i < n → CutPair l (g i) T x (y i) (x-y i)
def Sliced {R} [CommRing R] [Spectra R] (l:Line) (g:ℤ → ℝ)
  (n:ℕ) (T:ℝ) (x:R) (F:ℤ → R):Prop:=
 ∃ y,SplitGrid l g n T x y ∧ ∀ i,F i=y i-y (i+1)
variable {T:ℝ} {x:R} {y F:ℤ → R}
namespace SplitGrid
lemma short (h:SplitGrid l g n T x y) (hn:0<n):Short x T:=
 (h.cut 0 (by omega) (by omega)).short
lemma short_piece (h:SplitGrid l g n T x y) (hn:0<n) (i):Short (y i) T:=by
 rcases le_or_gt i (-(n:ℤ)) with a|a
 · rw [h.van_left i a]; exact h.short hn
 rcases le_or_gt (n:ℤ) i with b|b
 · rw [h.van_right i b]; exact .zero _
 exact (h.cut i a b).short_y
lemma zone (h:SplitGrid l g n T x y) {k} (hk:Compat {l,k})
  {a b} (hx:Zone k x a b) (i):Zone k (y i) a b:=by
 rcases le_or_gt i (-(n:ℤ)) with a|a
 · rw [h.van_left i a]; exact hx
 rcases le_or_gt (n:ℤ) i with b|b
 · rw [h.van_right i b]; exact .zero _ _ _
 exact ((h.cut i a b).zone hk hx).1
lemma expand (h:SplitGrid l g n T x y) (hn:0<n) (hg:Monotone g)
  (hx:Zone l x (g (-n)+1/T) (g n-1/T))
  {m} (hm : n ≤ m) : SplitGrid l g m T x y := by
 have hp:=(h.cut 0 (by omega) (by omega)).pos
 refine ⟨fun i a => h.van_left i (by omega),fun i b => h.van_right i (by omega),
  fun i _ _ => ?_⟩
 rcases le_or_gt i (-(n:ℤ)) with a|a
 · rw [h.van_left i a,sub_self]
   exact ⟨(add_zero _).symm,hp,hx.1.mono (by gcongr; exact hg a),fun _ v => (live_zero v).elim,
    h.short hn, .zero _⟩
 rcases le_or_gt (n:ℤ) i with b|b
 · rw [h.van_right i b,sub_zero]
   exact ⟨(zero_add _).symm,hp,fun _ v => (live_zero v).elim,hx.2.mono (by gcongr; exact hg b),
    .zero _,h.short hn⟩
 exact h.cut i a b
open Filter Topology
lemma proj (h:SplitGrid l g n T x y) (I:Band) (i):
  ∀ᶠ δ in 𝓝[>] 0,listen I (y i)=tail l g n δ i (listen I x):=by
 simp only [tail,clip]
 rcases le_or_gt i (-(n:ℤ)) with a|a
 · simp [h.van_left i a,a]
 rcases le_or_gt (n:ℤ) i with b|b
 · simp [h.van_right i b,not_le.mpr a,not_lt.mpr b]
 simp only [ite_eq_right (not_le.mpr a),ite_eq_left b]
 filter_upwards [(h.cut i a b).eventually_listen I] with _ e using e.1.symm
end SplitGrid
namespace Sliced
variable (h:Sliced l g n T x F)
include h
omit [Spectral R] in
lemma zero {i} (hi:i∉bins n):F i=0:=by
 obtain ⟨y,c,e⟩:=h
 rw [mem_bins] at hi
 rw [e]
 by_cases b:i<n
 · rw [c.van_left i (by omega),c.van_left (i+1) (by omega),sub_self]
 · rw [c.van_right i (by omega),c.van_right (i+1) (by omega),sub_self]
omit [Spectral R] in
lemma sum : ∑ i∈bins n,F i=x:=by
 obtain ⟨y,c,e⟩:=h
 simp only [bins,e]
 rw [telescope y (by omega),c.van_left _ le_rfl,c.van_right _ le_rfl,sub_zero]
lemma short (hn:0<n) (i):Short (F i) T:=by
 obtain ⟨y,c,e⟩:=h
 rw [e]; exact (c.short_piece hn _).sub (c.short_piece hn _)
lemma zone {k} (hk:Compat {l,k}) {a b} (hx:Zone k x a b) (i):
  Zone k (F i) a b:=by
 obtain ⟨y,c,e⟩:=h
 rw [e]; exact (c.zone hk hx _).sub (c.zone hk hx _)
lemma cell (hg:Monotone g)
  (hx:Zone l x (g (-n)) (g n)) (i):
  Zone l (F i) (g i) (g (i+1)):=by
 by_cases hi:i∈bins n
 swap
 · rw [h.zero hi]
   exact .zero _ _ _
 have base:=h.zone (by simp) hx i
 obtain ⟨y,c,e⟩:=h
 have aux (z) (v:Live {l} (F i) z):
   ((g i*z.r:ℝ):EReal)≤z.s l ∧
   z.s l≤((g (i+1)*z.r+0:ℝ):EReal):=by
  refine live_jump (x:=x) (y:=y) hg le_rfl hi (e i ▸ v) ?_ ?_ (base.1 z v) (base.2 z v)
  · intro j a w
    rcases le_or_gt (n:ℤ) j with b|b
    · rw [c.van_right _ b] at w; exact (live_zero w).elim
    have cp:=c.cut j a b
    exact cp.high.mono (le_add_of_nonneg_right (one_div_pos.mpr cp.pos).le) z w
  · intro j b w
    rcases le_or_gt j (-(n:ℤ)) with a|a
    · rw [c.van_left _ a,sub_self] at w; exact (live_zero w).elim
    have cp:=c.cut j a b
    rw [add_zero]
    exact cp.low.mono (sub_le_self _ (one_div_pos.mpr cp.pos).le) z w
 exact ⟨fun z v => (aux z v).1,fun z v => by simpa using (aux z v).2⟩
lemma expand (hn:0<n) (hg:Monotone g)
  (hx:Zone l x (g (-n)+1/T) (g n-1/T))
  {m} (hm : n ≤ m) : Sliced l g m T x F := by
 obtain ⟨y,c,e⟩:=h
 exact ⟨_,c.expand hn hg hx hm,e⟩
open Filter Topology
lemma proj (I:Band) (i):
  ∀ᶠ δ in 𝓝[>] 0,listen I (F i)=piece l g n δ i (listen I x):=by
 obtain ⟨y,c,e⟩:=h
 filter_upwards [c.proj I i,c.proj I (i+1)] with δ e₁ e₂
 rw [e,map_sub,e₁,e₂]
 rfl
end Sliced
lemma buySlice {W:Type} [CommRing W] [Shop W] (l g) (n:ℕ) (hn:0<n)
  {x:W} {B N} (hx:Small x B) (hB:1≤B)
  (hN:base W≤N) (hb:Real.log B≤N):
  tickets.Buys (2*n*(1/N)) (fun u =>
   ∃ F:ℤ → W,(∀ i,Small (F i) (2*(B*N^8))) ∧
    ∀ e∈u,Sliced l g n (N^8) (e x) (fun i => e (F i))):=by
 have h:=Ticket.Buys.finset (bins n) fun i _ => buyHigh l (g i) hx hB hN hb
 simp only [Finset.sum_const,card_bins,nsmul_eq_mul,Nat.cast_mul,
  Nat.cast_ofNat] at h
 refine h.map ?_
 intro u hu
 have hNB:B≤B*N^8:=
  le_mul_of_one_le_right (le_trans zero_le_one hB)
   (one_le_pow₀ ((show (1:ℝ)≤1000 by norm_num).trans ((Shop.base_ge (W:=W)).trans hN)))
 have ex (i:ℤ) : ∃ y,Small y (B*N^8) ∧
   (i ≤ -(n:ℤ) → y = x) ∧ ((n:ℤ) ≤ i → y = 0) ∧
   (-(n:ℤ) < i → i < n → ∀ e ∈ u, CutPair l (g i) (N^8) (e x) (e y) (e x - e y)) := by
  rcases le_or_gt i (-(n:ℤ)) with a | a
  · exact ⟨x,hx.mono hNB,fun _ => rfl,by omega,by omega⟩
  rcases le_or_gt (n:ℤ) i with b|b
  · exact ⟨0,Shop.zero.mono ((le_trans zero_le_one hB).trans hNB),
     by omega,fun _ => rfl,by omega⟩
  obtain ⟨v,hv,y,hy,c⟩:=hu i (mem_bins.mpr ⟨a.le,b⟩)
  exact ⟨y,hy,by omega,by omega,fun _ _ e he => c e (hv he)⟩
 choose y hy a b c using ex
 rw [two_mul]
 refine ⟨fun i => y i-y (i+1),fun i => (hy _).sub (hy _),fun e he =>
  ⟨fun i => e (y i),⟨?_,?_,fun i aa bb => c i aa bb e he⟩,fun i => map_sub _ _ _⟩⟩
 · intro i ai; rw [a _ ai]
 · intro i bi; rw [b _ bi,map_zero]
end CurveBSD.BSD.H.Gates
end
namespace CurveBSD.BSD.H.Gates
section
structure Clock (W:Type) [CommRing W] [Shop W] where
 read:ℕ → ℝ
 big (i):base W≤read i
 tick (i):read i^100=read (i+1)
namespace Clock
variable {W:Type} [CommRing W] [Shop W] (M:Clock W)
instance:CoeFun (Clock W) (fun _ => ℕ → ℝ):=⟨Clock.read⟩
def start (N:ℝ) (h:base W≤N):Clock W where
 read i:=N^(100^i:ℕ)
 big i:=by
  have hN:1≤N:=(by norm_num:(1:ℝ)≤1000).trans (Shop.base_ge.trans h)
  exact h.trans (le_self_pow₀ hN (by positivity))
 tick i:=by rw [pow_succ 100 i,pow_mul]
lemma start_zero (N:ℝ) (h:base W≤N):start N h 0=N:=by simp [start]
variable {i j k:ℕ}
lemma huge (i):1000≤M i:=Shop.base_ge.trans (M.big i)
lemma two (i):2≤M i:=le_trans (by norm_num) (M.huge i)
lemma one (i):1≤M i:=one_le_two.trans (M.two i)
lemma pos (i):0<M i:=zero_lt_one.trans_le (M.one i)
lemma nn (i):0≤M i:=(M.pos i).le
lemma mono:Monotone M:=
 monotone_nat_of_le_succ fun i => by rw [← M.tick]; exact le_self_pow₀ (M.one i) (by decide)
lemma step (h:i<j) (d:k≤100):M i^k≤M j:=
 (pow_le_pow_right₀ (M.one i) d).trans ((M.tick i).le.trans (M.mono h))
lemma step_mul (h:i<j):M i*M i≤M j:=by
 rw [← sq]; exact M.step h (by decide)
lemma step_two (h:i<j):2*M i≤M j:=
 (mul_le_mul_of_nonneg_right (M.two i) (M.nn i)).trans (M.step_mul h)
lemma step_add (h:i<j):M i+M i≤M j:=by rw [← two_mul]; exact M.step_two h
def fee (i j:ℕ):=1/M i-1/M j
lemma fee_nn (h:i≤j):0≤M.fee i j:=
 sub_nonneg.mpr (one_div_le_one_div_of_le (M.pos i) (M.mono h))
lemma fee_le (i j):M.fee i j≤1/M i:=sub_le_self _ (one_div_nonneg.mpr (M.nn j))
lemma fee_ge (h:i<j):1/(M i)^2≤M.fee i j:=by
 have sq:0<(M i)^2:=pow_pos (M.pos i) _
 have a:=one_div_le_one_div_of_le sq (M.step h (by decide))
 have b:2/(M i)^2≤1/M i:=by
  rw [div_le_div_iff₀ sq (M.pos i),one_mul,pow_two]
  exact mul_le_mul_of_nonneg_right (M.two i) (M.nn i)
 rw [show (2:ℝ)=1+1 by norm_num,add_div] at b
 exact le_sub_iff_add_le.mpr ((add_le_add le_rfl a).trans b)
lemma fee_parallel {r:ℝ} (hr:0≤r) (hr':r≤M i) (h:i<j) (k) (hik:i<k):
  r*(M.fee j k)≤M.fee i k:=
 calc
  _≤r*(1/M j):=mul_le_mul_of_nonneg_left (M.fee_le _ _) hr
  _≤M i*(1/M i^3):=mul_le_mul hr'
     (one_div_le_one_div_of_le (pow_pos (M.pos _) _) (M.step h (by decide)))
     (one_div_nonneg.mpr (M.nn _)) (M.nn _)
  _=1/(M i)^2:=by have:=M.pos i; field_simp
  _≤_:=M.fee_ge hik
def Run (i j:ℕ):(Set (Test W) → Prop) → Prop:=tickets.Buys (M.fee i j)
namespace Run
variable {M} {p q:Set (Test W) → Prop}
lemma buys (h:M.Run i j p):tickets.Buys (1/M i) p:=
 Ticket.Buys.le h (M.fee_le _ _)
protected lemma pure (h:i≤j) (hp:p Set.univ):M.Run i j p:=
 Ticket.Buys.pure (M.fee_nn h) hp
protected lemma map (h:M.Run i j p) (f : ∀ u,p u → q u):M.Run i j q:=
 Ticket.Buys.map h f
lemma before (h:M.Run j k p) (hij:i≤j):M.Run i k p:=
 Ticket.Buys.le h (sub_le_sub (one_div_le_one_div_of_le (M.pos i) (M.mono hij)) le_rfl)
protected lemma bind (h:M.Run i j p)
  (f : ∀ u,p u → M.Run j k (fun v => q (u∩v))):
  M.Run i k q:=by
 refine Ticket.Buys.bind h ?_
 rw [show M.fee i k-M.fee i j=M.fee j k by simp [fee]]
 exact f
variable {ι:Type*} {Q:ι → Set (Test W) → Prop}
lemma many [Fintype ι] (h : ∀ t,M.Run j k (Q t))
  (hij:i<j) (hik:i<k) (hc:Fintype.card ι≤M i):
  M.Run i k (fun u => ∀ t, ∃ v,u⊆v∧Q t v):=
 (Ticket.Buys.several h).le (M.fee_parallel (Nat.cast_nonneg _) hc hij k hik)
lemma finset (s:Finset ι) (h : ∀ t∈s,M.Run j k (Q t))
  (hij:i<j) (hik:i<k) (hc:s.card≤M i):
  M.Run i k (fun u => ∀ t∈s, ∃ v,u⊆v∧Q t v):=
 (Ticket.Buys.finset s h).le (by simpa using M.fee_parallel (Nat.cast_nonneg _) hc hij k hik)
end Run
structure Nom (i:ℕ) (B:ℝ):Prop where
 ge:1≤B
 log:Real.log B≤M i
structure Fits (i:ℕ) (x:W) (B:ℝ):Prop where
 nom:M.Nom i B
 small:Small x (B*M i)
variable {M} {x y:W} {B C:ℝ}
namespace Nom
lemma mono (h:M.Nom i B) (e:i≤j):M.Nom j B:=
 ⟨h.ge,h.log.trans (M.mono e)⟩
lemma pos (h:M.Nom i B):0<B:=zero_lt_one.trans_le h.ge
lemma nn (h:M.Nom i B):0≤B:=h.pos.le
protected lemma mul (h:M.Nom i B) (g:M.Nom i C) (e:i<j):M.Nom j (B*C):=by
 refine ⟨one_le_mul_of_one_le_of_one_le h.ge g.ge, ?_⟩
 rw [Real.log_mul h.pos.ne' g.pos.ne']
 exact (add_le_add h.log g.log).trans (M.step_add e)
lemma fits (h:M.Nom i B) (hx:Small x B):M.Fits i x B:=
 ⟨h,hx.mono (le_mul_of_one_le_right h.nn (M.one _))⟩
end Nom
lemma nom_self (M:Clock W) (i):M.Nom i (M i):=
 ⟨M.one _,Real.log_le_self (M.nn _)⟩
namespace Fits
lemma mono (h:M.Fits i x B) (e:i≤j):M.Fits j x B:=
 ⟨h.nom.mono e,h.small.mono (mul_le_mul_of_nonneg_left (M.mono e) h.nom.nn)⟩
protected lemma neg (h:M.Fits i x B):M.Fits i (-x) B:=
 ⟨h.nom,h.small.neg⟩
protected lemma add (h:M.Fits i x B) (g:M.Fits i y B) (e:i<j):
  M.Fits j (x+y) B:=
 ⟨h.nom.mono e.le,(h.small.add g.small).mono (by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (M.step_add e) h.nom.nn)⟩
protected lemma sub (h:M.Fits i x B) (g:M.Fits i y B) (e:i<j):
  M.Fits j (x-y) B:=by
 rw [sub_eq_add_neg]
 exact h.add g.neg e
protected lemma mul (h:M.Fits i x B) (g:M.Fits i y C) (e:i<j):
  M.Fits j (x*y) (B*C):=
 ⟨h.nom.mul g.nom e,(h.small.mul g.small).mono (by
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (M.step_mul e) (mul_nonneg h.nom.nn g.nom.nn))⟩
variable {ι:Type*} {f:ι → W} {s:Finset ι}
protected lemma sum (h : ∀ t∈s,M.Fits i (f t) B) (e:i<j)
  (hc:s.card≤M i) (hB:M.Nom j B):
  M.Fits j (∑ t∈s,f t) B:=by
 refine ⟨hB,(Shop.Small.sum (fun t ht => (h t ht).small)).mono ?_⟩
 rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
 exact mul_le_mul_of_nonneg_left
  ((mul_le_mul_of_nonneg_right hc (M.nn _)).trans (M.step_mul e)) hB.nn
lemma sum' (h : ∀ t∈s,M.Fits i (f t) B) (e:i<j)
  (hc:s.card≤M i) (hs:s.Nonempty):
  M.Fits j (∑ t∈s,f t) B:=by
 obtain ⟨t,ht⟩:=hs
 exact .sum h e hc ((h t ht).nom.mono e.le)
lemma total [Fintype ι] [Nonempty ι] (h : ∀ t,M.Fits i (f t) B) (e:i<j)
  (hc:Fintype.card ι≤M i):
  M.Fits j (∑ t,f t) B:=
 sum' (fun t _ => h t) e hc Finset.univ_nonempty
private lemma log (h:M.Fits i x B):Real.log (B*M i)≤M i^4:=by
 rw [Real.log_mul h.nom.pos.ne' (M.pos _).ne']
 calc
  _≤M i+M i:=add_le_add h.nom.log (M.nom_self _).log
  _≤M i^2:=by rw [sq,← two_mul]; gcongr; exact M.nn _; exact M.two _
  _≤_:=pow_le_pow_right₀ (M.one _) (by decide)
private lemma scale (h:M.Fits i x B) (e:i<j):
  1≤B*M i∧base W≤M i^4∧1/M i^4≤M.fee i j ∧
  (M i^4)^8≤M j ∧
  B*M i*(M i^4)^8≤B*M j ∧
  2*(B*M i*(M i^4)^8)≤B*M j:=by
 have hmid:B*M i*(M i^4)^8≤B*M j:=by
  rw [mul_assoc, ← pow_mul, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (M.step e (by decide)) h.nom.nn
 refine ⟨one_le_mul_of_one_le_of_one_le h.nom.ge (M.one _),
  (M.big i).trans (le_self_pow₀ (M.one _) (by decide)),
  (one_div_le_one_div_of_le (pow_pos (M.pos _) _)
   (pow_le_pow_right₀ (M.one _) (show 2≤4 by decide))).trans (M.fee_ge e),
  by rw [← pow_mul]; exact M.step e (by decide),hmid, ?_⟩
 rw [mul_assoc B,mul_left_comm, ← pow_mul, ← pow_succ']
 apply mul_le_mul_of_nonneg_left _ h.nom.nn
 refine (mul_le_mul_of_nonneg_right (M.two i) (pow_nonneg (M.nn _) _)).trans ?_
 rw [← pow_succ']
 exact M.step e (by decide)
lemma split (h:M.Fits i x B) (l a) (e:i<j):
  M.Run i j (fun u => ∃ y z:W,x=y+z∧M.Fits j y B∧M.Fits j z B ∧
   ∀ t∈u,CutPair l a (M j) (t x) (t y) (t z)):=by
 obtain ⟨hB,hN,p,r,w,-⟩:=h.scale e
 refine ((Shop.split l a h.small hB hN h.log).le p).map ?_
 rintro u ⟨y,z,q,my,mz,c⟩
 exact ⟨_,_,q,⟨h.nom.mono e.le,my.mono w⟩,⟨h.nom.mono e.le,mz.mono w⟩,
  fun t ht => (c t ht).mono r⟩
lemma high (h:M.Fits i x B) (l a) (e:i<j):
  M.Run i j (fun u => ∃ y:W,M.Fits j y B ∧
   ∀ t∈u,CutPair l a (M j) (t x) (t y) (t x-t y)):=
 (h.split l a e).map (by
  rintro u ⟨y,z,-,hy,-,c⟩
  refine ⟨y,hy,fun t ht => ?_⟩
  have cp:=c t ht
  rw [show t x-t y=t z by rw [cp.eq_add]; abel]
  exact cp)
lemma slice (h:M.Fits i x B) (l g) {n:ℕ} (hn:0<n)
  (hc:n≤M i) (e:i<j):
  M.Run i j (fun u => ∃ F:ℤ → W,(∀ k,M.Fits j (F k) B) ∧
   ∀ t∈u,Sliced l g n (M j) (t x) (fun k => t (F k))):=by
 obtain ⟨hB,hN,-,r,-,w⟩:=h.scale e
 have p:2*n*(1/M i^4)≤M.fee i j:=
  calc
   _≤(M i*M i)*(1/M i^4):=mul_le_mul_of_nonneg_right
    (mul_le_mul (M.two i) hc (Nat.cast_nonneg _) (M.nn _))
    (one_div_nonneg.mpr (pow_nonneg (M.nn _) _))
   _=1/M i^2:=by have:=M.pos i; field_simp
   _≤_:=M.fee_ge e
 refine ((buySlice l g n hn h.small hB hN h.log).le p).map ?_
 rintro _ ⟨F,d,c⟩
 refine ⟨F,fun k => ⟨h.nom.mono e.le,(d k).mono w⟩,fun t ht => ?_⟩
 obtain ⟨y,c,hf⟩:=c t ht
 exact ⟨y,⟨c.van_left,c.van_right,fun k a b => (c.cut k a b).mono r⟩,hf⟩
end Fits
end Clock
end
section
open Spectral
structure Ink (R:Type) [CommRing R] [Spectra R] where
 holds:R → Prop
 zero:holds 0
 add : ∀ {x y},holds x → holds y → holds (x+y)
 neg : ∀ {x},holds x → holds (-x)
 lo : ∀ {x},holds x → ∀ t,holds (lo t x)
 up : ∀ {x},holds x → ∀ l a δ,holds (up l a δ x)
variable {R:Type} [CommRing R] [Spectra R]
instance:CoeFun (Ink R) (fun _ => R → Prop):=⟨Ink.holds⟩
namespace Ink
variable (I:Ink R)
protected lemma sub {x y} (hx:I x) (hy:I y):I (x-y):=by
 rw [sub_eq_add_neg]; exact I.add hx (I.neg hy)
protected lemma sum {ι:Type*} {f:ι → R} {s:Finset ι}
  (h : ∀ i∈s,I (f i)):I (∑ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty]; exact I.zero
 | insert _ _ hi ih =>
   rw [Finset.sum_insert hi]
   exact I.add (h _ (by simp)) (ih fun _ e => h _ (Finset.mem_insert_of_mem e))
protected lemma natCast_mul {x} (hx:I x) (n:ℕ):I ((n:R)*x):=by
 induction n with
 | zero => simpa using I.zero
 | succ n ih => simpa [add_mul] using I.add ih hx
protected lemma intCast_mul {x} (hx:I x) (n:ℤ):I ((n:R)*x):=by
 cases n with
 | ofNat n => simpa using I.natCast_mul hx n
 | negSucc n =>
   rw [show Int.negSucc n = -(n.succ:ℤ) from rfl,Int.cast_neg,Int.cast_natCast,neg_mul]
   exact I.neg (I.natCast_mul hx (n+1))
protected lemma listen {x} (hx:I x) (A:Band):I (listen A x):=
 I.sub (I.lo hx _) (I.lo hx _)
def Mix (J K:Ink R) := ∀ ⦃x y⦄,I x → J y → K (x*y)
end Ink
inductive Stroke (M:Set (Fin 7)):(R →+ R) → Prop
 | id:Stroke M (.id R)
 | lo (t:ℝ):Stroke M (lo t)
 | up (l:Line) (a δ:ℝ) (hl:l.axis∈M):Stroke M (up l a δ)
 | sub {f g}:Stroke M f → Stroke M g → Stroke M (f-g)
 | comp {f g}:Stroke M f → Stroke M g → Stroke M (f.comp g)
inductive Lace (M:Set (Fin 7)):(R → R → R) → Prop
 | basic {f g h}:Stroke M f → Stroke M g → Stroke M h →
    Lace M (fun x y => h (f x*g y))
 | zero:Lace M (fun _ _ => 0)
 | sub {f g}:Lace M f → Lace M g → Lace M (fun x y => f x y-g x y)
variable {M:Set (Fin 7)}
def Free (L:Set Line) (M:Set (Fin 7)):=
 ∀ l∈L,l.axis∉M
lemma free_empty:Free ∅ M:=by simp [Free]
lemma compat_insert {L:Set Line} (h:Compat L) {l:Line}
  (hl : ∀ k∈L,k.axis≠l.axis):Compat (insert l L):=by
 rintro a (rfl | ha) b (rfl | hb) e
 · rfl
 · exact (hl _ hb e.symm).elim
 · exact (hl _ ha e).elim
 · exact h ha hb e
namespace Stroke
variable {f:R →+ R}
protected lemma zero:Stroke M (0:R →+ R):=by
 simpa using sub (M:=M) (.id (R:=R)) .id
lemma on_ink (hf:Stroke M f) {I:Ink R} {x} (hx:I x):I (f x):=by
 induction hf generalizing x with
 | id => exact hx
 | lo => exact I.lo hx _
 | up => exact I.up hx _ _ _
 | sub _ _ p q => exact I.sub (p hx) (q hx)
 | comp _ _ p q => exact p (q hx)
lemma live [Spectral R] (hf:Stroke M f)
  {L} (hL:Free L M) {x z} (v:Live L (f x) z):Live L x z:=by
 induction hf generalizing x with
 | id => exact v
 | lo => exact (live_lo v).1
 | up _ _ _ hl =>
   exact live_of_up v (compat_insert (live_compat v) (fun k hk e => hL k hk (e ▸ hl)))
 | sub _ _ p q =>
   rw [AddMonoidHom.sub_apply] at v
   exact (live_sub v).elim p q
 | comp _ _ p q => exact q (p v)
protected lemma upper (t):Stroke M (R:=R) (upper t) := .sub .id (.lo _)
protected lemma listen (I):Stroke M (R:=R) (listen I) := .sub (.lo _) (.lo _)
protected lemma down (l:Line) (a δ) (hl:l.axis∈M):Stroke M (R:=R) (down l a δ):=
 .sub .id (.up _ _ _ hl)
protected lemma tail (l:Line) (g n δ i) (hl:l.axis∈M):
  Stroke M (R:=R) (tail l g n δ i):=by
 rw [Gates.tail,clip]
 split_ifs
 · exact .id
 · exact .up _ _ _ hl
 · exact .zero
protected lemma piece (l:Line) (g n δ i) (hl:l.axis∈M):
  Stroke M (R:=R) (piece l g n δ i):=
 .sub (.tail _ _ _ _ _ hl) (.tail _ _ _ _ _ hl)
lemma listen_comm [Spectral R] (hf:Stroke M f) (I:Band) (x:R):
  listen I (f x)=f (listen I x):=by
 induction hf generalizing x with
 | id => rfl
 | lo => exact (lo_listen ..).symm
 | up => exact listen_up ..
 | sub _ _ p q => simp [p,q]
 | comp _ _ p q => simp [p,q]
end Stroke
namespace Lace
variable {f:R → R → R}
lemma mix (hf:Lace M f) {I J K:Ink R} (h:I.Mix J K)
  {x y} (hx:I x) (hy:J y):K (f x y):=by
 induction hf with
 | basic a b c => exact c.on_ink (h (a.on_ink hx) (b.on_ink hy))
 | zero => exact K.zero
 | sub _ _ p q => exact K.sub p q
lemma live [Spectral R] (hf:Lace M f)
  {L} (hL:Free L M) {x y z} (v:Live L (f x y) z):
  ∃ u w,Live L x u∧Live L y w∧Sums L z u w:=by
 induction hf with
 | basic a b c =>
   obtain ⟨u,w,hx,hy,e⟩:=live_mul (c.live hL v)
   exact ⟨u,w,a.live hL hx,b.live hL hy,e⟩
 | zero => exact (live_zero v).elim
 | sub _ _ p q => exact (live_sub v).elim p q
lemma add_left (hf:Lace M f) (x y z):f (x+y) z=f x z+f y z:=by
 induction hf with
 | basic => simp [add_mul]
 | zero => exact (add_zero _).symm
 | sub _ _ p q => simp only [p,q]; abel
lemma add_right (hf:Lace M f) (x y z):f x (y+z)=f x y+f x z:=by
 induction hf with
 | basic => simp [mul_add]
 | zero => exact (add_zero _).symm
 | sub _ _ p q => simp only [p,q]; abel
lemma zero_left (hf:Lace M f) (y):f 0 y=0:=by
 simpa using hf.add_left 0 0 y
lemma zero_right (hf:Lace M f) (x):f x 0=0:=by
 simpa using hf.add_right x 0 0
protected lemma add {g} (hf:Lace M f) (hg:Lace M g):Lace M (fun x y => f x y+g x y):=by
 simpa using hf.sub (zero.sub hg)
protected lemma sum {ι:Type*} {s:Finset ι} {f:ι → R → R → R}
  (hf : ∀ i∈s,Lace M (f i)):
  Lace M (fun x y => ∑ i∈s,f i x y):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using Lace.zero
 | insert _ _ h ih =>
   simp only [Finset.sum_insert h]
   exact (hf _ (by simp)).add (ih fun _ e => hf _ (Finset.mem_insert_of_mem e))
lemma pre {a b} (hf:Lace M f) (ha:Stroke M a) (hb:Stroke M b):
  Lace M (fun x y => f (a x) (b y)):=by
 induction hf with
 | basic u v w => exact Lace.basic (u.comp ha) (v.comp hb) w
 | zero => exact .zero
 | sub _ _ p q => exact p.sub q
end Lace
end
end CurveBSD.BSD.H.Gates
section
open Filter
namespace CurveBSD.BSD.H.Gates
namespace Line
def dir (l:Line):Bool → Line
 | true => l
 | false => l.rev
@[simp] lemma dir_axis (l:Line) (s:Bool):(l.dir s).axis=l.axis:=by cases s <;> rfl
def around (i:Fin 3):TLine:=
 ⟨i+1,i+2,by fin_cases i <;> decide⟩
def other (l:Line):Line:=⟨l.axis,around l.line.neg⟩
@[simp] lemma other_axis (l:Line):l.other.axis=l.axis:=rfl
lemma other_ne (l:Line) (s:Bool):
  (l.other.dir s).line.neg≠l.line.neg:=by
 cases s
 · change l.line.neg+1≠l.line.neg
   generalize l.line.neg=i; fin_cases i <;> decide
 · change l.line.neg+2≠l.line.neg
   generalize l.line.neg=i; fin_cases i <;> decide
def paired (l:Line) (s:Bool):Line:=
 ⟨l.axis,⟨(l.other.dir s).line.neg,l.line.neg,l.other_ne s⟩⟩
@[simp] lemma paired_axis (l:Line) (s:Bool):(l.paired s).axis=l.axis:=rfl
end Line
variable {R:Type} [CommRing R] [Spectra R]
def signCut (l:Line) (δ:ℝ):Bool → (R →+ R)
 | true => up l 0 δ
 | false => down l 0 δ
protected lemma Stroke.signCut (l:Line) (δ s) {A} (hl:l.axis∈A):
  Stroke A (R:=R) (signCut l δ s):=by
 cases s
 · exact .down _ _ _ hl
 · exact .up _ _ _ hl
def Signed (l:Line) (T:ℝ) (x:R) (F:Bool → R):=
 CutPair l 0 T x (F true) (F false)
namespace Signed
variable {l:Line} {T:ℝ} {x:R} {F:Bool → R} (h:Signed l T x F)
include h
lemma pair:CutPair l 0 T x (F true) (F false):=h
lemma sum : ∑ s,F s=x:=by
 simpa [add_comm] using h.pair.eq_add.symm
lemma short (s):Short (F s) T:=by
 cases s
 · exact h.pair.short_z
 · exact h.pair.short_y
variable [Spectral R]
lemma mono {U} (e:T≤U):Signed l U x F:=h.pair.mono e
lemma zone {k} (hk:Compat {l,k}) {a b} (hx:Zone k x a b) (s):
  Zone k (F s) a b:=by
 cases s
 · exact (h.pair.zone hk hx).2
 · exact (h.pair.zone hk hx).1
lemma dir (s):Below (l.dir s) (F s) (1/T):=by
 cases s
 · simpa [Line.dir] using h.pair.low.rev
 · simpa [Line.dir] using h.pair.high
lemma plus (s b):Zone ((l.dir s).paired b) (F s) (1/T) T:=
 ⟨(h.dir s).transfer rfl rfl,(h.short s _).2⟩
open Filter Topology
lemma proj (I:Band) (s):
  ∀ᶠ δ in 𝓝[>] 0,listen I (F s)=signCut l δ s (listen I x):=by
 filter_upwards [h.pair.eventually_listen I] with _ h
 cases s
 · exact h.2.symm
 · exact h.1.symm
omit h in
lemma minus (h':Signed l.other T x F) (s):
  Zone (l.paired s) (F s) (-T) (-(1/T)):=
 ⟨(h'.short s _).1,(h'.dir s).rev.transfer (by simp) rfl⟩
end Signed
lemma Clock.Fits.sign {W:Type} [CommRing W] [Shop W] {M:Clock W} {i j}
  {x:W} {B} (h:M.Fits i x B) (l:Line) (e:i<j):
  M.Run i j (fun u => ∃ F:Bool → W,(∀ s,M.Fits j (F s) B) ∧
   ∀ t∈u,Signed l (M j) (t x) (fun s => t (F s))):=
 (h.split l 0 e).map (by
  rintro u ⟨y,z,-,hy,hz,c⟩
  refine ⟨fun s => if s then y else z, ?_,c⟩
  rintro (_|_)
  · exact hz
  · exact hy)
end CurveBSD.BSD.H.Gates
end
namespace CurveBSD.BSD.H.Gates
section
abbrev Slot:=Fin 3
abbrev Triple (α:Type*):=Slot → α
abbrev Tri (R:Type*) [AddCommGroup R]:=
 MultilinearMap (RingHom.id ℤ) (fun _:Slot => R) R
structure Deck where
 carrier:Type
 [finite:Fintype carrier]
instance:CoeSort Deck (Type):=⟨Deck.carrier⟩
noncomputable instance projection1246L40p1:BsdAux.TypeOf (@Deck.finite) := @Deck.finite
def Deck.of (ι:Type) [Fintype ι]:Deck:=⟨ι⟩
def Deck.card (d:Deck):ℝ:=Fintype.card d
lemma Deck.card_nn (d:Deck):0≤d.card:=Nat.cast_nonneg _
def Deck.sigma (d:Deck) (f:d → Deck):Deck := .of (Σ i,f i)
lemma Deck.card_sigma (d:Deck) (f:d → Deck):
  (d.sigma f).card = ∑ i,(f i).card:=by
 change (Fintype.card (Σ i,f i):ℝ)=_
 simp [Fintype.card_sigma,Deck.card]
namespace Fan
structure Scene (W:Type) [CommRing W] (α:Type) where
 tests:Set (Test W)
 data:Triple (α → W)
variable {W:Type} [CommRing W] {α:Type}
def Scene.vec (s:Scene W α) (t:Test W) (q:Triple α):Triple t.R:=
 fun i => t (s.data i (q i))
def Projected {R:Type} [CommRing R] [Spectra R] (x y:α → R):=
 ∀ I, ∃ f,Stroke Set.univ f ∧ ∀ a,listen I (y a)=f (listen I (x a))
lemma Projected.refl {R:Type} [CommRing R] [Spectra R] (x:α → R):
  Projected x x:=
 fun _ => ⟨_,.id,fun _ => rfl⟩
lemma Projected.trans {R:Type} [CommRing R] [Spectra R] {x y z:α → R}
  (p:Projected x y) (q:Projected y z):Projected x z:=by
 intro I
 obtain ⟨f,a,h⟩:=p I
 obtain ⟨g,b,k⟩:=q I
 exact ⟨_,b.comp a,fun i => by rw [k,h]; rfl⟩
structure Scatter (u:Set (Test W)) (s:Scene W α)
  {ι:Type} [Fintype ι] (f:ι → Scene W α):Prop where
 tests : ∀ i,s.tests∩u⊆(f i).tests
 proj : ∀ t∈s.tests∩u, ∀ i j,Projected
  (fun a => t (s.data j a)) (fun a => t ((f i).data j a))
 sum : ∀ t∈s.tests∩u, ∀ (F:Tri t.R) q,
  ∑ i,F ((f i).vec t q)=F (s.vec t q)
variable {s:Scene W α}
lemma Scatter.one (s:Scene W α):
  Scatter Set.univ s (fun (_:Unit) => s):=
 ⟨fun _ => Set.inter_subset_left,fun _ _ _ _ => .refl _,by simp⟩
lemma Scatter.bind {d:Deck} {e:d → Deck}
  {f:d → Scene W α} {g : ∀ i,e i → Scene W α} {u v} {w:d → Set (Test W)}
  (p:Scatter u s f) (q : ∀ i,Scatter (w i) (f i) (g i)) (h : ∀ i,v⊆w i):
  Scatter (u∩v) s (fun x:(Σ i,e i) => g x.1 x.2):=by
 have old:s.tests∩(u∩v)⊆s.tests∩u:=fun _ z => ⟨z.1,z.2.1⟩
 have sub (i):s.tests∩(u∩v)⊆(f i).tests∩w i:=
  fun _ z => ⟨p.tests i (old z),h i z.2.2⟩
 refine ⟨fun x => (sub x.1).trans ((q x.1).tests x.2), ?_, ?_⟩
 · exact fun t ht x j => (p.proj t (old ht) x.1 j).trans
    ((q x.1).proj t (sub _ ht) x.2 j)
 · intro t ht F a
   rw [Fintype.sum_sigma]
   simp_rw [fun i => (q i).sum t (sub _ ht)]
   exact p.sum t (old ht) F a
variable [Shop W] [Fintype α]
structure Fit (M:Clock W) (B:α → ℝ) (d:ℕ) (s:Scene W α):Prop where
 card:Fintype.card α≤M d
 fits : ∀ i a,M.Fits d (s.data i a) (B a)
variable {M:Clock W} {B:α → ℝ} {d e k:ℕ}
lemma Fit.mono (h:Fit M B d s) (r:d≤e):Fit M B e s:=
 ⟨h.card.trans (M.mono r),fun i a => (h.fits i a).mono r⟩
def Spread (M:Clock W) (B:α → ℝ) (d e:ℕ) (s:Scene W α)
  (P:Scene W α → Prop):=
 M.Run d e (fun u => ∃ (D:Deck) (f:D → Scene W α),
  D.card≤M e/M d∧Scatter u s f ∧
  ∀ i,Fit M B e (f i)∧P (f i))
namespace Spread
variable {P Q:Scene W α → Prop}
protected lemma pure (hs:Fit M B d s) (h:d≤e) (p:P s):
  Spread M B d e s P:=
 Clock.Run.pure h ⟨Deck.of Unit,fun _ => s,by
  change (Fintype.card Unit:ℝ)≤_
  simpa using (one_le_div (M.pos d)).mpr (M.mono h),
  Scatter.one s,fun _ => ⟨hs.mono h,p⟩⟩
protected lemma map (p:Spread M B d e s P) (g : ∀ t,P t → Q t):
  Spread M B d e s Q:=
 Clock.Run.map p (by
  rintro _ ⟨D,f,c,a,b⟩
  exact ⟨_,_,c,a,fun i => ⟨(b i).1,g _ (b i).2⟩⟩)
protected lemma bind (p:Spread M B d e s P) (h:e<k)
  (next : ∀ t,Fit M B (e+1) t → P t → Spread M B (e+1) k t Q):
  Spread M B d k s Q:=by
 refine Clock.Run.bind p ?_
 rintro u ⟨D,f,c,a,b⟩
 have sub (i):=next _ ((b i).1.mono (by omega)) (b i).2
 have small:=c.trans (div_le_self (M.nn _) (M.one _))
 refine (Clock.Run.many sub (by omega) h small).map ?_
 intro v hv
 choose w hw E g r sc post using hv
 refine ⟨D.sigma E,(fun x:(Σ i,E i) => g x.1 x.2), ?_,
  a.bind sc hw,fun x => post x.1 x.2⟩
 rw [Deck.card_sigma]
 calc
  _ ≤ ∑ _:D,M k/M e:=Finset.sum_le_sum fun i _ =>
   (r i).trans (div_le_div_of_nonneg_left (M.nn _) (M.pos _) (M.mono (by omega)))
  _=D.card*(M k/M e):=by simp [Deck.card]
  _≤(M e/M d)*(M k/M e):=
   mul_le_mul_of_nonneg_right c (div_nonneg (M.nn _) (M.nn _))
  _=_:=by have:=M.pos e; have:=M.pos d; field_simp
end Spread
end Fan
end
section
structure Span where
 a:ℝ
 b:ℝ
 ok:a≤b
namespace Span
def sub (s t : Span) := t.a ≤ s.a ∧ s.b ≤ t.b
def width (s:Span):=s.b-s.a
def bound (s : Span) (T : ℝ) := -T ≤ s.a ∧ s.b ≤ T
variable {s t:Span} {T U:ℝ}
lemma bound.mono (h:s.bound T) (e:T≤U):s.bound U:=
 ⟨(neg_le_neg e).trans h.1,h.2.trans e⟩
lemma bound.sub (h:t.bound T) (g:s.sub t):s.bound T:=
 ⟨h.1.trans g.1,g.2.trans h.2⟩
lemma bound.abs (h:s.bound T) : |s.a| ≤ T:=
 abs_le.mpr ⟨h.1,s.ok.trans h.2⟩
lemma bound.width (h:s.bound T):s.width≤2*T:=by
 obtain ⟨p,q⟩:=h; unfold Span.width; linarith
def full (T:ℝ) (_h:0≤T):Span:=⟨-T,T,by linarith⟩
lemma bound_full (T:ℝ) (h:0≤T):(full T h).bound T:=⟨le_rfl,le_rfl⟩
end Span
structure Mesh (s:Span) where
 n:ℕ
 pos:0<n
 g:ℤ → ℝ
 mono:Monotone g
 left:g (-n)=s.a
 right:g n=s.b
namespace Mesh
variable {s:Span} (m:Mesh s)
abbrev Index := ↥(bins m.n)
def cell (i:m.Index):Span:=
 ⟨m.g i,m.g (i+1),m.mono (by omega)⟩
lemma sub (i):(m.cell i).sub s:=by
 obtain ⟨a,b⟩:=mem_bins.mp i.property
 exact ⟨m.left ▸ m.mono a, m.right ▸ m.mono (show (i:ℤ)+1 ≤ m.n by omega)⟩
lemma card:Fintype.card m.Index=2*m.n:=by simp [Index]
variable {W:Type} [CommRing W] [Shop W] {M:Clock W} {d:ℕ}
lemma fine (h:s.bound (M d)):
  ∃ m:Mesh s,(2:ℝ)*m.n≤M (d+1) ∧
   ∀ i,(m.cell i).width≤1/M d:=by
 let n := ⌈M d^2⌉₊
 have hp:=M.pos d
 have hq:0<M d^2:=by positivity
 have pn:0<n:=Nat.ceil_pos.mpr hq
 let w:=(s.b-s.a)/(2*n)
 let g (i:ℤ):=s.a+((i:ℝ)+n)*w
 have mg:Monotone g:=by
  have sw:0≤w:=div_nonneg (sub_nonneg.mpr s.ok) (by positivity)
  intro i j hij
  unfold g
  gcongr
 have gr:g n=s.b:=by
  unfold g w
  rw [Int.cast_natCast,← two_mul,mul_div_cancel₀ _ (by positivity)]
  ring
 refine ⟨⟨n,pn,g,mg,by simp [g],gr⟩, ?_, ?_⟩
 · change 2*(n:ℝ)≤_
   calc
    _≤4*M d^2:=by
     linarith [Nat.ceil_lt_add_one hq.le,one_le_pow₀ (n:=2) (M.one d)]
    _≤M d^3:=by
     rw [pow_succ' _ 2]
     exact mul_le_mul_of_nonneg_right (by linarith [M.huge d]) hq.le
    _≤_:=M.step (by omega) (by decide)
 · intro i
   change g ((i:ℤ)+1)-g i≤_
   rw [show g ((i:ℤ)+1)-g i=w by unfold g; push_cast; ring]
   refine (div_le_div_iff₀ (by positivity:0<(2:ℝ)*n) hp).mpr ?_
   calc
    _≤2*M d*M d:=mul_le_mul_of_nonneg_right h.width hp.le
    _≤_:=by linarith [Nat.le_ceil (M d^2)]
end Mesh
end
end CurveBSD.BSD.H.Gates
section
open Filter
namespace CurveBSD.BSD.H.Gates.Fan
variable {W:Type} [CommRing W] {α:Type}
def Wall (s:Scene W α) (i:Slot) (l:Line) (a b:ℝ):=
 ∀ t∈s.tests, ∀ j,Zone l (t (s.data i j)) a b
abbrev Holds (s:Scene W α) (i:Slot) (l:Line) (I:Span):=
 Wall s i l I.a I.b
def Bounded (s:Scene W α) (i:Slot) (T:ℝ):=
 ∀ l,Wall s i l (-T) T
variable {s s' s'':Scene W α} {i:Slot} {l:Line}
lemma Wall.rev {a b} (h:Wall s i l a b):Wall s i l.rev (-b) (-a):=
 fun t ht j => (h t ht j).rev
lemma Wall.mono {a b c d} (h:Wall s i l a b) (hca:c≤a) (hbd:b≤d):
  Wall s i l c d:=
 fun t ht j => (h t ht j).mono hca hbd
lemma Wall.paired {T a b} (h:Wall s i l a b) (hb:Bounded s i T) (p):
  Wall s i (l.paired p) a T:=
 fun t ht j => ⟨(h t ht j).1.transfer rfl rfl,(hb _ t ht j).2⟩
lemma Bounded.mono {T U} (h:Bounded s i T) (e:T≤U):Bounded s i U:=
 fun l => (h l).mono (neg_le_neg e) e
def Keep (s t:Scene W α) (i:Slot) (k:Fin 7):=
 ∀ ⦃l:Line⦄,l.axis=k → ∀ ⦃a b⦄,Wall s i l a b → Wall t i l a b
lemma Keep.refl {k}:Keep s s i k:=fun _ _ _ _ => id
lemma Keep.trans {k} (h:Keep s s' i k) (g:Keep s' s'' i k):
  Keep s s'' i k:=
 fun _ e _ _ v => g e (h e v)
lemma Wall.keep {a b} (h:Wall s i l a b) (g:Keep s s' i l.axis):
  Wall s' i l a b:=g rfl h
lemma Bounded.keep {T} (h:Bounded s i T) (g : ∀ k,Keep s s' i k):
  Bounded s' i T:=
 fun _ => (h _).keep (g _)
def Off (s t:Scene W α) (i:Slot) (k:Fin 7):=
 ∀ j p,j≠i∨p≠k → Keep s t j p
lemma compatible {l k:Line} (h:k.axis≠l.axis):Compat {l,k}:=
 compat_insert (compat_singleton _) (by simpa)
def Scene.setSlot (s:Scene W α) (u:Set (Test W))
  (i:Slot) (v:α → W):Scene W α:=
 ⟨s.tests∩u,Function.update s.data i v⟩
@[simp] lemma Scene.setSlot_here (s:Scene W α) (u i v):
  (s.setSlot u i v).data i=v:=Function.update_self ..
lemma Scene.setSlot_there (s:Scene W α) (u v) {j} (h:j≠i):
  (s.setSlot u i v).data j=s.data j:=
 Function.update_of_ne h _ _
lemma Scene.setSlot_vec (s:Scene W α) (u i v t q):
  (s.setSlot u i v).vec t q=Function.update (s.vec t q) i (t (v (q i))):=by
 funext j
 by_cases h:j=i
 · subst j; simp [Scene.vec]
 · simp [Scene.vec,h,s.setSlot_there u v h]
lemma Scatter.slot {u:Set (Test W)} {ι:Type} [Fintype ι] {v:ι → α → W}
  (sum : ∀ t∈u, ∀ a, ∑ b,t (v b a)=t (s.data i a))
  (pr : ∀ t∈u, ∀ b,Projected (fun a => t (s.data i a)) (fun a => t (v b a))):
  Scatter u s (fun b => s.setSlot u i (v b)):=by
 refine ⟨fun _ => Set.Subset.rfl, ?_, ?_⟩
 · intro t ht b j
   by_cases h:j=i
   · subst j; simp only [Scene.setSlot_here]; exact pr t ht.2 b
   · simp only [Scene.setSlot_there _ _ _ h]; exact .refl _
 · intro t ht F q
   simp only [Scene.setSlot_vec]
   rw [← F.map_update_sum,sum t ht.2]
   change F (Function.update (s.vec t q) i (s.vec t q i))=_
   simp
lemma Wall.slot {u:Set (Test W)} {v:α → W} {a b}
  (h : ∀ t∈s.tests∩u, ∀ c,Zone l (t (v c)) a b):
  Wall (s.setSlot u i v) i l a b:=by
 intro t ht c
 rw [Scene.setSlot_here]
 exact h t ht c
lemma Off.slot {u:Set (Test W)} {v:α → W}
  (h : ∀ t∈u, ∀ c k,Compat {l,k} → ∀ a b,Zone k (t (s.data i c)) a b →
   Zone k (t (v c)) a b):
  Off s (s.setSlot u i v) i l.axis:=by
 rintro j p hj k rfl a b hw
 by_cases e:j=i
 · subst j
   have hp:=hj.resolve_left (not_not.mpr rfl)
   exact .slot fun t ht c => h t ht.2 c k (compatible hp) _ _ (hw t ht.1 c)
 · intro t ht c
   rw [s.setSlot_there _ _ e]
   exact hw t ht.1 c
variable [Shop W] [Fintype α] {M:Clock W} {B:α → ℝ} {d:ℕ}
lemma Fit.slot (h:Fit M B d s) {u} {v} (f : ∀ a,M.Fits d (v a) (B a)):
  Fit M B d (s.setSlot u i v):=by
 refine ⟨h.card,fun j a => ?_⟩
 by_cases e:j=i
 · subst j; rw [Scene.setSlot_here]; exact f a
 · rw [s.setSlot_there _ _ e]; exact h.fits j a
open Filter
lemma Fit.sign (h:Fit M B d s) (i:Slot) (l:Line):
  Spread M B d (d+2) s (fun s' =>
   Off s s' i l.axis∧Bounded s' i (M (d+2)) ∧
    ∃ p,Wall s' i (l.dir p) (1/M (d+2)) (M (d+2))):=by
 have buy (a):=((h.fits i a).mono (show d≤d+1 by omega)).sign
  l (show d+1<d+2 by omega)
 refine (Clock.Run.many buy (by omega) (by omega) h.card).map ?_
 intro u hu
 choose w ew v f c using hu
 have split (a t) (ht:t∈u):=c a t (ew a ht)
 refine ⟨Deck.of Bool,fun p => s.setSlot u i (fun a => v a p), ?_,?_,?_⟩
 · change (Fintype.card Bool:ℝ)≤_
   simpa using (le_div_iff₀ (M.pos d)).mpr (M.step_two (show d<d+2 by omega))
 · refine Scatter.slot (fun t ht a => (split a t ht).sum) ?_
   intro t ht p I
   obtain ⟨_,hp⟩:=(eventually_all.mpr (fun a => (split a t ht).proj I p)).exists
   exact ⟨_,.signCut _ _ _ (Set.mem_univ _),hp⟩
 · intro p
   refine ⟨(h.mono (by omega)).slot (fun a => f a p),
    Off.slot (fun t ht a _ hl _ _ hz => (split a t ht).zone hl hz p),
    fun k => Wall.slot (fun t ht a => (split a t ht.2).short p k),p,
    Wall.slot fun t ht a => ?_⟩
   exact ⟨(split a t ht.2).dir p,((split a t ht.2).short p _).2⟩
lemma Fit.negative (h:Fit M B d s) (i:Slot) (l:Line):
  Spread M B d (d+2) s (fun s' =>
   Off s s' i l.axis∧Bounded s' i (M (d+2)) ∧
    ∃ p,Wall s' i (l.paired p) (-M (d+2)) (-(1/M (d+2)))):=
 (h.sign i l.other).map (by
  rintro s' ⟨o,b,p,v⟩
  refine ⟨o,b,p,fun t ht a => ⟨(b _ t ht a).1,?_⟩⟩
  exact (v t ht a).1.rev.transfer (by simp) rfl)
lemma Fit.trim (h:Fit M B d s) {I:Span}
  (w:Holds s i l I) (hw:I.bound (M d)):
  Spread M B d (d+2) s (fun s' =>
   Off s s' i l.axis∧Bounded s' i (M (d+2)) ∧
   ∃ J:Span,J.sub I∧J.width≤1/M d∧Holds s' i l J):=by
 obtain ⟨m,hc,fw⟩:=Mesh.fine hw
 have buy (a):=((h.fits i a).mono (show d≤d+1 by omega)).slice
  l m.g m.pos (by linarith) (show d+1<d+2 by omega)
 refine (Clock.Run.many buy (by omega) (by omega) h.card).map ?_
 intro u hu
 choose v ev F f c using hu
 have sl (a t) (ht:t∈u):=c a t (ev a ht)
 refine ⟨Deck.of m.Index,
  (fun j:m.Index => s.setSlot u i (fun a => F a j)), ?_,?_,?_⟩
 · change (Fintype.card m.Index:ℝ)≤_
   rw [m.card,Nat.cast_mul,Nat.cast_ofNat]
   exact hc.trans ((le_div_iff₀ (M.pos _)).mpr
    ((mul_le_mul_of_nonneg_left (M.mono (show d≤d+1 by omega)) (M.nn _)).trans
    (M.step_mul (by omega))))
 · refine Scatter.slot (ι:=m.Index) ?_ ?_
   · intro t ht a
     exact (Finset.sum_attach (bins m.n) (fun b => t (F a b))).trans (sl a t ht).sum
   · intro t ht j I
     obtain ⟨_,hp⟩:=(eventually_all.mpr (fun a => (sl a t ht).proj I j)).exists
     exact ⟨_,.piece _ _ _ _ _ (Set.mem_univ _),hp⟩
 · intro (j:m.Index)
   refine ⟨(h.mono (by omega)).slot (fun a => f a j),
    Off.slot (fun t ht a _ hl _ _ hz => (sl a t ht).zone hl hz j),
    fun k => Wall.slot (fun t ht a => (sl a t ht.2).short m.pos j k),
    m.cell j,m.sub j,fw j,Wall.slot fun t ht a => ?_⟩
   exact (sl a t ht.2).cell m.mono
    (by rw [m.left,m.right]; exact w t ht.1 a) j
end CurveBSD.BSD.H.Gates.Fan
end
namespace CurveBSD.BSD.H.Gates.Fan
variable {W:Type} [CommRing W] {α:Type} {s:Scene W α}
def Away (s t:Scene W α) (a b:Fin 7):=
 ∀ i p,p≠a → p≠b → Keep s t i p
variable [Shop W] [Fintype α] {M:Clock W} {D:α → ℝ} {d:ℕ}
namespace Fit
private lemma trim_slots {a} (h:Fit M D d s) (S:Finset Slot)
  (L:Triple Line) (ax : ∀ i,(L i).axis=a) (A:Triple Span)
  (ba : ∀ i,(A i).bound (M d))
  (w : ∀ i∈S,Holds s i (L i) (A i)):
  Spread M D d (d+3*S.card) s (fun t =>
   (∀ i p,i∉S∨p≠a → Keep s t i p) ∧
   ∀ i∈S,Bounded t i (M (d+3*S.card)) ∧
    ∃ J:Span,J.sub (A i)∧J.width≤1/M d∧Holds t i (L i) J):=by
 induction S using Finset.induction_on generalizing d s with
 | empty => exact .pure h (by simp) ⟨fun _ _ _ => .refl,by simp⟩
 | @insert i S hi ih =>
   rw [Finset.card_insert_of_notMem hi,
     show d+3*(S.card+1)=d+2+1+3*S.card by omega]
   refine (h.trim (w i (by simp)) (ba i)).bind (by omega) ?_
   rintro t ht ⟨k,b,J,j,r,g⟩
   rw [ax] at k
   have w' (m) (hm:m∈S):Holds t m (L m) (A m):=
    (w m (Finset.mem_insert_of_mem hm)).keep
     (k m _ (.inl (ne_of_mem_of_not_mem hm hi)))
   have e:M d≤M (d+2+1):=M.mono (by omega)
   refine (ih ht (fun m => (ba m).mono e) w').map ?_
   rintro u ⟨l,c⟩
   constructor
   · rintro m p (v|v)
     · simp at v
       exact (k m p (.inl v.1)).trans (l m p (.inl v.2))
     · exact (k m p (.inr v)).trans (l m p (.inr v))
   · intro m hm
     rcases Finset.mem_insert.mp hm with rfl|v
     · exact ⟨(b.keep (fun p => l m p (.inl hi))).mono (M.mono (by omega)),
        J,j,r,g.keep (l m _ (.inl hi))⟩
     · obtain ⟨bd,K,x,y,z⟩:=c m v
       exact ⟨bd,K,x,y.trans (one_div_le_one_div_of_le (M.pos d) e),z⟩
lemma trim_all {a} (h:Fit M D d s)
  (L:Triple Line) (ax : ∀ i,(L i).axis=a) (A:Triple Span)
  (ba : ∀ i,(A i).bound (M d))
  (w : ∀ i,Holds s i (L i) (A i)):
  Spread M D d (d+9) s (fun t =>
   (∀ i p,p≠a → Keep s t i p) ∧
   (∀ i,Bounded t i (M (d+9))) ∧
   ∃ B:Triple Span,(∀ i,(B i).sub (A i)) ∧
    (∀ i,(B i).width≤1/M d)∧(∀ i,Holds t i (L i) (B i))):=by
 have e:=trim_slots h Finset.univ L ax A ba (fun i _ => w i)
 rw [show 3*(Finset.univ:Finset Slot).card=9 by simp [Slot]] at e
 refine e.map ?_
 rintro t ⟨k,g⟩
 choose B c f v using fun i => (g i (Finset.mem_univ i)).2
 exact ⟨fun i p n => k i p (.inr n),fun i => (g i (Finset.mem_univ i)).1,
  B,c,f,v⟩
end Fit
structure Trio (x y z:Slot):Prop where
 xy:x≠y
 xz:x≠z
 yz:y≠z
 cases (i:Slot):i=x∨i=y∨i=z
lemma trio (z:Slot) : ∃ x y,Trio x y z:=by
 exact ⟨z+1,z+2,by
  constructor
  · fin_cases z <;> decide
  · fin_cases z <;> decide
  · fin_cases z <;> decide
  · fin_cases z <;> decide⟩
variable {x y z:Slot}
def Signs (s:Scene W α) (x y z:Slot) (l k:Line) (q:Bool) (T:ℝ):=
 (∀ i,Bounded s i T)∧Wall s x l (1/T) T∧Wall s y l (-T) (-(1/T)) ∧
  Wall s z (k.paired q) (-T) (-(1/T))
lemma Fit.signs (h:Fit M D d s) (r:Trio x y z) (a:Fin 7) (k:Line):
  Spread M D d (d+8) s (fun t =>
   Away s t a k.axis ∧
   ∃ l:Line,l.axis=a ∧ ∃ q,Signs t x y z l k q (M (d+8))):=by
 let m:Line:=⟨a,default⟩
 refine (h.sign x m).bind (by omega) ?_
 rintro t ht ⟨o,b,p,v⟩
 refine (ht.negative y (m.dir p)).bind (by omega) ?_
 rintro u hu ⟨o',b',p',v'⟩
 rw [Line.dir_axis] at o'
 refine (hu.negative z k).map ?_
 rintro w ⟨o'',b'',q,v''⟩
 have tx (j):=(o' x j (.inl r.xy)).trans (o'' x j (.inl r.xz))
 have ty (j):=o'' y j (.inl r.yz)
 have ex:M (d+2)≤M (d+8):=M.mono (by omega)
 have ey:M (d+2+1+2)≤M (d+8):=M.mono (by omega)
 refine ⟨fun i j ja jb => (o i j (.inr ja)).trans
   ((o' i j (.inr ja)).trans (o'' i j (.inr jb))),
  (m.dir p).paired p',by simp [m],q, ?_,
  ((v.paired b p').keep (tx _)).mono
   (one_div_le_one_div_of_le (M.pos _) ex) ex,
  (v'.keep (ty _)).mono (neg_le_neg ey)
   (neg_le_neg (one_div_le_one_div_of_le (M.pos _) ey)),
  v''⟩
 intro i
 rcases r.cases i with e|e|e <;> rw [e]
 · exact (b.keep tx).mono ex
 · exact (b'.keep ty).mono ey
 · exact b''
end Fan
section
structure Frac where
 val:Triple ℝ
 nn (i):0≤val i
 sum : ∑ i,val i=1
instance:CoeFun Frac (fun _ => Slot → ℝ):=⟨Frac.val⟩
namespace Frac
instance:Inhabited Frac:=
 ⟨⟨fun _ => 1/3,fun _ => by norm_num,by norm_num [Slot]⟩⟩
lemma le_one (f:Frac) (i):f i≤1:=
 (Finset.single_le_sum (fun j _ => f.nn j) (Finset.mem_univ i)).trans f.sum.le
lemma sum3 (f:Frac):f 0+f 1+f 2=1:=by
 simpa [Slot,Fin.sum_univ_succ,add_assoc] using f.sum
def mean (f:Frac) (x:Triple ℝ) := ∑ i,x i*f i
lemma mean_mono (f:Frac) {x y} (h : ∀ i,x i≤y i):
  f.mean x≤f.mean y:=
 Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (f.nn i)
lemma mean_const (f:Frac) (a):f.mean (fun _ => a)=a:=by
 rw [mean, ← Finset.mul_sum,f.sum,mul_one]
lemma mean_sub (f:Frac) (x y:Triple ℝ):
  f.mean (fun i => x i-y i)=f.mean x-f.mean y:=by
 simp only [mean,sub_mul,Finset.sum_sub_distrib]
lemma mean_mul (f:Frac) (x:Triple ℝ) (l):
  f.mean (fun i => l*x i)=l*f.mean x:=by
 simp only [mean,mul_assoc,← Finset.mul_sum]
lemma detect {f g:Frac} {z:Slot} {x:Triple ℝ} {r:ℝ}
  (hs : ∀ i,i≠z → f i≤g i) (hx : ∀ i,i≠z → x z+r≤x i):
  r*(f z-g z)≤g.mean x-f.mean x:=by
 let p:=fun _:Slot => x z+r
 have e:g.mean x-f.mean x=g.mean (fun i => x i-p i)-f.mean (fun i => x i-p i):=by
  unfold p
  rw [mean_sub,mean_sub,mean_const,mean_const]
  abel
 rw [e,mean,mean,← Finset.sum_sub_distrib]
 simp_rw [← mul_sub]
 rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
 have ez:(x z-p z)*(g z-f z)=r*(f z-g z):=by unfold p; ring
 rw [ez]
 refine le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => ?_)
 have h:=(Finset.mem_erase.mp hi).1
 exact mul_nonneg (sub_nonneg.mpr (hx i h)) (sub_nonneg.mpr (hs i h))
end Frac
def Fuzzy (T:ℝ) (A:Triple Span) (c:ℝ) (f:Frac):=
 f.mean (fun i => (A i).a)-2/T≤c∧c≤f.mean (fun i => (A i).b)+2/T
variable {T U V c h:ℝ} {A B:Triple Span} {f g:Frac} {z:Slot}
lemma Fuzzy.mono (h:Fuzzy U A c f) (p:0<T) (e:T≤U):Fuzzy T A c f:=
 ⟨le_trans (by gcongr) h.1,h.2.trans (by gcongr)⟩
lemma Fuzzy.close (hx:Fuzzy T A c f) (hy:Fuzzy T A c g)
  (hw : ∀ i,(A i).width≤1/T):
  |f.mean (fun i => (A i).a)-g.mean (fun i => (A i).a)| ≤ 5/T:=by
 have gap (r:Frac):r.mean (fun i => (A i).b)-r.mean (fun i => (A i).a)≤1/T:=by
  rw [← r.mean_sub]
  exact (r.mean_mono (fun i => hw i)).trans (r.mean_const (1/T)).le
 rw [abs_le]
 obtain ⟨p,q⟩:=hx
 obtain ⟨v,w⟩:=hy
 simp only [div_eq_mul_inv] at *
 constructor <;> linarith [gap f,gap g]
def Separates (h T:ℝ) (z:Slot) (A B:Triple Span):=
 ∀ (c d:ℝ) (f g:Frac),
  Fuzzy T A c f → Fuzzy T A c g → Fuzzy T B d f → Fuzzy T B d g →
  (∀ i,i≠z → f i≤g i) → f z-g z≤h
lemma Separates.mono (s:Separates h T z A B) (p:0<T) (e:T≤U):
  Separates h U z A B:=
 fun _ _ _ _ q r v w =>
  s _ _ _ _ (q.mono p e) (r.mono p e) (v.mono p e) (w.mono p e)
lemma separates_of_gap {r L:ℝ} (hr:0<r)
  (err:(1+|L|)*(5/T)≤r*h)
  (wa : ∀ i,(A i).width≤1/T)
  (wb : ∀ i,(B i).width≤1/T)
  (gap : ∀ i,i≠z →
   (B z).a-L*(A z).a+r≤(B i).a-L*(A i).a):
  Separates h T z A B:=by
 intro c d f g q v w p hs
 have detect:=Frac.detect (x:=fun i => (B i).a-L*(A i).a) hs gap
 rw [Frac.mean_sub,Frac.mean_sub,Frac.mean_mul,Frac.mean_mul] at detect
 have a:=mul_le_mul_of_nonneg_left (q.close v wa) (abs_nonneg L)
 rw [← abs_mul] at a
 apply le_of_mul_le_mul_right _ hr
 linarith only [detect,(abs_le.mp a).2,(abs_le.mp (p.close w wb)).2,err]
private def OneBig (f g:Frac) (z:Slot) := ∀ i,i≠z → f i≤g i
private lemma one_big_symm (f g:Frac):
  (∃ z,OneBig f g z)∨(∃ z,OneBig g f z):=by
 simp [OneBig,Slot,Fin.forall_fin_succ,Fin.exists_fin_succ]
 grind
private lemma one_big_close (hs:OneBig f g z) (hf:f z-g z≤h) (i:Slot):
  |f i-g i| ≤ h:=by
 have eq:f z-g z = ∑ j∈Finset.univ.erase z,(g j-f j):=by
  have : ∑ j,(g j-f j)=0:=by
   rw [Finset.sum_sub_distrib,g.sum,f.sum,sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)] at this
  linarith
 have nn (j) (hj:j∈Finset.univ.erase z):0≤g j-f j:=
  sub_nonneg.mpr (hs j (Finset.mem_erase.mp hj).1)
 by_cases e:i=z
 · rwa [e,abs_of_nonneg (eq.symm ▸ Finset.sum_nonneg nn)]
 rw [abs_sub_comm,abs_of_nonneg (nn i (by simp [e]))]
 rw [eq] at hf
 exact (Finset.single_le_sum nn (show i∈_ by simp [e])).trans hf
lemma frac_close (OK:Frac → Prop)
  (hsep : ∀ z, ∀ f g:Frac,OK f → OK g →
   (∀ i,i≠z → f i≤g i) → f z-g z≤h)
  (p:OK f) (q:OK g) (i:Slot) : |f i-g i| ≤ h:=by
 rcases one_big_symm f g with ⟨z,s⟩|⟨z,s⟩
 · exact one_big_close s (hsep z f g p q s) i
 · rw [abs_sub_comm]
   exact one_big_close s (hsep z g f q p s) i
end
end CurveBSD.BSD.H.Gates
section
universe v u
open CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CategoryTheory Limits
open scoped MonoidalCategory
structure Len (C:Type u) [Category.{v} C] [Abelian C]
  (M:Type*) [AddCommMonoid M] [PartialOrder M] where
 toFun:C → M
 zero' {X} (h:IsZero X):toFun X=0
 nonneg' (X):0≤toFun X
 iso' {X Y} (e:X ≅ Y):toFun X=toFun Y
 exact' {S:ShortComplex C} (h:S.ShortExact):
  toFun S.X₂=toFun S.X₁+toFun S.X₃
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y:C}
variable {M:Type*} [AddCommMonoid M] [PartialOrder M]
instance:CoeFun (Len C M) (fun _ => C → M):=⟨Len.toFun⟩
def Len.size (L:Len C M) (S:Subobject X):M:=L S
def Len.rk (L:Len C M) (f:X ⟶ Y):M:=L.size (imageSubobject f)
def Len.Faithful (L:Len C M):Prop := ∀ ⦃X⦄,L X=0 → IsZero X
class Length (C:Type u) [Category.{v} C] [Abelian C] where
 chosen:Len C ℝ
 faithful:chosen.Faithful
 isSize (X:C):IsSize (chosen.size:Subobject X → ℝ)
abbrev Length.std (C:Type u) [Category.{v} C] [Abelian C] [Length C]:Len C ℝ:=
 Length.chosen
variable [Length C]
def len (X:C):ℝ:=Length.std C X
def rk (f:X ⟶ Y):ℝ:=(Length.std C).rk f
instance (X:C):MetricSpace (Subobject X):=
 (Length.isSize X).metricSpace
instance (X:C):LengthLattice (Subobject X):=
 (Length.isSize X).lengthLattice
class Length.Multiplicative (C:Type u) [Category.{v} C] [Abelian C] [Length C]
  [MonoidalCategory C]:Prop where
 len_tensor (X Y:C):len (X ⊗ Y)=len X*len Y
 len_unit:len (𝟙_ C)=1
class Length.Complete (C:Type u) [Category.{v} C] [Abelian C] [Length C]:Prop where
 completeSpace (X:C):CompleteSpace (Subobject X)
 lubs (X:C) : ∀ s:Set (Subobject X), ∃ x,IsLUB s x
noncomputable instance projection1345L88p1:BsdAux.TypeOf (@Length.Complete.completeSpace) := @Length.Complete.completeSpace
instance [Length.Complete C]:SubobjectComplete C where
 exists_isLUB:=fun {X} => Length.Complete.lubs X
end CurveBSD.BSD.SharedCat
end
section
universe v u
open CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CategoryTheory Limits
open scoped ENNReal
class LengthInf (C:Type u) [Category.{v} C] [Abelian C] where
 chosen:Len C ℝ≥0∞
 faithful:chosen.Faithful
abbrev LengthInf.std (C:Type u) [Category.{v} C] [Abelian C] [LengthInf C]:Len C ℝ≥0∞ :=
 LengthInf.chosen
variable {C:Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y:C}
def elen (X:C):ℝ≥0∞ := LengthInf.std C X
def esize (S:Subobject X):ℝ≥0∞ := (LengthInf.std C).size S
def erk (f:X ⟶ Y):ℝ≥0∞ := (LengthInf.std C).rk f
end CurveBSD.BSD.SharedCat
end
section
open Filter
namespace CurveBSD
open Set MeasureTheory Filter Topology
namespace BSD.P2.Score.LawBase
open SharedCat
lemma ext_real_Ici {μ ν:Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (h : ∀ a,μ.real (Ici a)=ν.real (Ici a)):μ=ν:=
 Measure.ext_of_Ici μ ν fun a =>
  (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp (h a)
private lemma extend_column {Ω:Type*} [MeasurableSpace Ω] {μ ν:Measure Ω} [IsFiniteMeasure μ]
  {f:Ω → ℝ} (hf:Measurable f) (s:Set Ω)
  (h : ∀ a,μ (f ⁻¹' Ici a∩s)=ν (f ⁻¹' Ici a∩s)) {t} (ht:MeasurableSet t):
  μ (f ⁻¹' t∩s)=ν (f ⁻¹' t∩s):=by
 have key (w:Measure Ω) {r:Set ℝ} (hr:MeasurableSet r):
   (w.restrict s).map f r=w (f ⁻¹' r∩s):=by
  rw [Measure.map_apply hf hr,Measure.restrict_apply (hf hr)]
 have he:(μ.restrict s).map f=(ν.restrict s).map f:=
  Measure.ext_of_Ici _ _ fun a => by
   rw [key _ measurableSet_Ici,key _ measurableSet_Ici]
   exact h a
 rw [← key μ ht, ← key ν ht,he]
lemma ext_real_rect {μ ν:Measure (ℝ×ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (h : ∀ a b,μ.real (Ici a ×ˢ Ici b)=ν.real (Ici a ×ˢ Ici b)):μ=ν:=by
 apply Measure.ext_prod
 intro s t hs ht
 change μ (Prod.fst ⁻¹' s∩Prod.snd ⁻¹' t)=ν (Prod.fst ⁻¹' s∩Prod.snd ⁻¹' t)
 rw [inter_comm]
 refine extend_column measurable_snd _ (fun b => ?_) ht
 rw [inter_comm]
 refine extend_column measurable_fst _ (fun a => ?_) hs
 exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp (h a b)
section Tail
private lemma realize {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
  (s:ℝ → Set Ω) (hs : ∀ a,MeasurableSet (s a))
  (ha : ∀ a b,a<b → s b ≤ᵐ[μ] s a)
  (hL : ∀ a,Tendsto (fun b => μ.real (s b)) (𝓝[<] a) (𝓝 (μ.real (s a))))
  (hT:Tendsto (fun b => μ.real (s b)) atTop (𝓝 0))
  (hB:Tendsto (fun b => μ.real (s b)) atBot (𝓝 (μ.real univ))):
  ∃ p:Ω → ℝ,Measurable p ∧ ∀ a,p ⁻¹' Ici a =ᵐ[μ] s a:=by
 classical
 let X (w:Ω) := ⨆ q:ℚ,if w∈s q then ((q:ℝ):EReal) else ⊥
 have hX:Measurable X:=
  Measurable.iSup fun _ => .ite (hs _) measurable_const measurable_const
 have key (a:ℝ):{w | (a:EReal)≤X w} =ᵐ[μ] s a:=by
  refine (ae_eq_of_ae_subset_of_measure_ge ?_ ?_ (hs a).nullMeasurableSet
   (measure_ne_top _ _)).symm
  · have low (q:ℚ) : ∀ᵐ w ∂μ,(q:ℝ)<a → w∈s a → ((q:ℝ):EReal)≤X w:=by
     by_cases hq:(q:ℝ)<a
     · filter_upwards [ha _ _ hq] with w hw _ hw'
       exact le_iSup_of_le q (ite_eq_left (hw hw')).ge
     · exact Eventually.of_forall fun _ h => (hq h).elim
    filter_upwards [ae_all_iff.mpr low] with w hw hw'
    by_contra! hn
    obtain ⟨b,hb,hba⟩:=EReal.exists_between_coe_real hn
    obtain ⟨q,hq,hqa⟩:=exists_rat_btwn (EReal.coe_lt_coe_iff.mp hba)
    exact (hb.trans (EReal.coe_lt_coe_iff.mpr hq)).not_ge (hw q hqa hw')
  · rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    apply ge_of_tendsto (hL a)
    filter_upwards [self_mem_nhdsWithin] with b hb
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    have high (q:ℚ) : ∀ᵐ w ∂μ,b<(q:ℝ) → w∈s q → w∈s b:=by
     by_cases hq:b<(q:ℝ)
     · filter_upwards [ha _ _ hq] with w hw _ using hw
     · exact Eventually.of_forall fun _ h => (hq h).elim
    filter_upwards [ae_all_iff.mpr high] with w hw hw'
    obtain ⟨q,hq⟩:=lt_iSup_iff.mp (show (b:EReal)<X w from
     (EReal.coe_lt_coe_iff.mpr hb).trans_le hw')
    split at hq
    · exact hw q (EReal.coe_lt_coe_iff.mp hq) ‹_›
    · exact (not_lt_bot hq).elim
 have hmass (a:ℝ):μ.real {w | (a:EReal)≤X w}=μ.real (s a):=
  congrArg ENNReal.toReal (measure_congr (key a))
 have top : ∀ᵐ w ∂μ,X w≠⊤:=by
  rw [ae_iff]
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
   (le_antisymm (ge_of_tendsto' hT fun a => ?_) measureReal_nonneg)
  rw [← hmass]
  exact measureReal_mono fun w hw => le_top.trans_eq (not_ne_iff.mp hw).symm
 have bot : ∀ᵐ w ∂μ,X w≠⊥:=by
  rw [ae_iff]
  have ht:=tendsto_const_nhds (x:=μ.real univ) |>.sub hB
  rw [sub_self] at ht
  refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
   (le_antisymm (ge_of_tendsto' ht fun a => ?_) measureReal_nonneg)
  rw [← hmass, ← measureReal_compl (measurableSet_le measurable_const hX)]
  exact measureReal_mono fun w hw h => (EReal.bot_lt_coe a).not_ge
   (le_of_le_of_eq h (not_ne_iff.mp hw))
 refine ⟨_,hX.ereal_toReal,fun a => ?_⟩
 filter_upwards [top,bot,key a] with w ht hb hw
 change (a≤(X w).toReal) ↔ _
 rw [← EReal.coe_le_coe_iff,EReal.coe_toReal ht hb]
 exact hw
end Tail
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  (f g:Score L)
private lemma realize_score {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
  (s:ℝ → Set Ω) (hs : ∀ a,MeasurableSet (s a))
  (ha : ∀ a b,a<b → s b ≤ᵐ[μ] s a)
  (hm : ∀ a,μ.real (s a)=size (f.level a))
  (hu:μ.real univ=size (⊤:L)):
  ∃ p:Ω → ℝ,Measurable p ∧ ∀ a,p ⁻¹' Ici a =ᵐ[μ] s a:=by
 refine realize μ s hs ha ?_ ?_ ?_
 · simp_rw [hm]
   exact fun a => (continuous_size.tendsto _).comp (f.tendsto_level_left a)
 · simp_rw [hm]
   rw [← size_bot (X:=L)]
   exact (continuous_size.tendsto _).comp f.tendsto_level_atTop
 · simp_rw [hm,hu]
   exact (continuous_size.tendsto _).comp f.tendsto_level_atBot
private lemma law_aux:
  (∀ a,f.law.real (Ici a)=size (f.level a))∧f.law.real univ=size (⊤:L):=by
 let μ:=volume.restrict (Ioc 0 (size (⊤:L)))
 have hu:μ.real univ=size (⊤:L):=by
  rw [measureReal_def,Measure.restrict_apply_univ, ← measureReal_def,Real.volume_real_Ioc,
   sub_zero,max_eq_left (size_nonneg _)]
 let s a:=Ioc 0 (size (f.level a))
 have hm (a:ℝ):μ.real (s a)=size (f.level a):=by
  rw [measureReal_def,Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr
   (Ioc_subset_Ioc_right (size_mono le_top)), ← measureReal_def,Real.volume_real_Ioc,
   sub_zero,max_eq_left (size_nonneg _)]
 obtain ⟨p,hp,ht⟩:=realize_score f μ s (fun _ => measurableSet_Ioc)
  (fun a b h => Eventually.of_forall fun _ hx =>
   Ioc_subset_Ioc_right (size_mono (f.antitone h.le)) hx) hm hu
 have hp' (a:ℝ):(μ.map p).real (Ici a)=size (f.level a):=by
  rw [measureReal_def,Measure.map_apply hp measurableSet_Ici,measure_congr (ht a)]
  exact hm a
 have h:=law_spec_of_exists f ⟨_,inferInstance,hp'⟩
 refine ⟨h,?_⟩
 have he:f.law=μ.map p:=
  ext_real_Ici fun a => (h a).trans (hp' a).symm
 rw [he,measureReal_def,Measure.map_apply hp MeasurableSet.univ]
 exact hu
lemma law_Ici (a:ℝ):f.law.real (Ici a)=size (f.level a):=
 (law_aux f).1 a
private lemma mono {a b:L} (hab:a≤b):
  (g.restrict a).law≤(g.restrict b).law:=by
 have:Fact (a≤b):=⟨hab⟩
 have he:(g.grade a b).law+(g.restrict a).law=(g.restrict b).law:=by
  refine ext_real_Ici fun t => ?_
  rw [measureReal_add_apply,law_Ici,law_Ici,law_Ici,size_Icc,size_Iic,size_Iic,
   level_grade,level_restrict,level_restrict,coe_gradeMap,coe_restrictMap,coe_restrictMap]
  have h:=size_inf_add_size_sup (g.level t⊓b) a
  rw [inf_assoc,inf_eq_right.mpr hab] at h
  linarith only [h]
 rw [← he]
 intro s; rw [Measure.add_apply]; exact le_add_self
section Density
private def unit:Measure ℝ:=volume.restrict (Ioc 0 1)
private local instance bxUnitProbability:IsProbabilityMeasure unit:=
 ⟨by rw [unit,Measure.restrict_apply_univ,Real.volume_Ioc]; simp⟩
private def event (μ ν:Measure ℝ):Set (ℝ×ℝ):=
 {x | x.2≤(min (ν.rnDeriv μ x.1) 1).toReal}
private lemma event_meas (μ ν:Measure ℝ):MeasurableSet (event μ ν):=
 measurableSet_le measurable_snd
  ((((Measure.measurable_rnDeriv _ _).comp measurable_fst).min measurable_const).ennreal_toReal)
variable {μ ν η:Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
private lemma event_mono (h:ν≤η) (he:η≤μ):
  event μ ν ≤ᵐ[μ.prod unit] event μ η:=by
 have hr:ν.rnDeriv μ ≤ᵐ[μ] η.rnDeriv μ:=by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
   (fun s _ _ => ?_)
  rw [Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (h.trans he)),
   Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le he)]
  exact h _
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with x hx
 exact fun hx' => le_trans hx' (ENNReal.toReal_mono ((min_le_right ..).trans_lt ENNReal.one_lt_top).ne
  (min_le_min_right _ hx))
private lemma event_rect (h:ν≤μ) {s:Set ℝ} (hs:MeasurableSet s):
  (μ.prod unit).real (event μ ν∩Prod.fst ⁻¹' s)=ν.real s:=by
 unfold Measure.real
 congr 1
 rw [Measure.prod_apply ((event_meas μ ν).inter (measurable_fst hs)),
   ← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le h), ← lintegral_indicator hs]
 refine lintegral_congr_ae ?_
 filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
 change ν.rnDeriv μ x≤1 at hx
 by_cases hx':x∈s
 · rw [indicator_of_mem hx']
   have he:Prod.mk x ⁻¹' (event μ ν∩Prod.fst ⁻¹' s)=Iic (ν.rnDeriv μ x).toReal:=by
    ext
    simp [event,hx',min_eq_left hx]
   have hlo:(ν.rnDeriv μ x).toReal≤1:=by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hx
   have hi:Iic (ν.rnDeriv μ x).toReal∩Ioc 0 1=Ioc 0 (ν.rnDeriv μ x).toReal:=
    Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hlo⟩⟩
   rw [he,unit,Measure.restrict_apply measurableSet_Iic,hi,
    Real.volume_Ioc,sub_zero,ENNReal.ofReal_toReal (hx.trans_lt ENNReal.one_lt_top).ne]
 · rw [indicator_of_notMem hx']
   have he:Prod.mk x ⁻¹' (event μ ν∩Prod.fst ⁻¹' s) = ∅ := by ext; simp [hx']
   rw [he,measure_empty]
end Density
lemma pair_rect (a b):
  (f.pair g).real (Ici a ×ˢ Ici b)=size (f.level a⊓g.level b):=by
 let μ:=(g.restrict ⊤).law
 let ν (t:ℝ):=(g.restrict (f.level t)).law
 have hle (t):ν t≤μ:=mono g le_top
 letI:IsProbabilityMeasure unit:=bxUnitProbability
 have hm (t):(μ.prod unit).real (event μ (ν t))=size (f.level t):=by
  have h:=event_rect (hle t) MeasurableSet.univ
  rw [preimage_univ,inter_univ] at h
  exact h.trans (law_aux _).2
 have hu:(μ.prod unit).real univ=size (⊤:L):=by
  rw [measureReal_def, ← univ_prod_univ,Measure.prod_prod,measure_univ (μ:=unit),mul_one]
  exact (law_aux _).2
 obtain ⟨p,hp,ht⟩:=realize_score f (μ.prod unit) _ (fun t => event_meas μ (ν t))
  (fun _ _ h => event_mono (mono g (f.antitone h.le)) (hle _)) hm hu
 refine pair_spec_of_exists f g ⟨(μ.prod unit).map (fun w => (p w,w.1)),
  inferInstance,fun t u => ?_⟩ a b
 rw [measureReal_def,Measure.map_apply (hp.prodMk measurable_fst)
  (measurableSet_Ici.prod measurableSet_Ici)]
 change ((μ.prod unit) (p ⁻¹' Ici t∩Prod.fst ⁻¹' Ici u)).toReal=_
 rw [measure_congr ((ht t).inter (.refl _ _)), ← measureReal_def,
  event_rect (hle t) measurableSet_Ici]
 rw [inf_comm]
 exact law_Ici _ _
end BSD.P2.Score.LawBase
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Tape
namespace Rest
open SharedCat Set
variable {L:Type*} [CompleteLattice L]
def shade (D:ℝ) (P A:ℝ → L) (r:ℝ → ℝ):L:=
 ⨆ d∈Icc 0 D,A (r d)⊓P d
def run (η t a d:ℝ):ℝ:=
 min a (max (t-d/η) 0)
def cap (D:ℝ) (P A:ℝ → L) (η t a:ℝ):L:=
 shade D P A (run η t a)
structure Grid [MetricSpace L] [LengthLattice L] (D:ℝ) (P A:ℝ → L) (H m:ℝ):
  Prop where
 d_nonneg:0≤D
 start:P 0=⊥
 full:P D=⊤
 pm:MonotoneOn P (Icc 0 D)
 mono:MonotoneOn A (Icc 0 H)
 nonneg : 0 ≤ m
 rect : ∀ {x},x∈Icc 0 H → ∀ {d},d∈Icc 0 D → size (A x⊓P d)=m*x*d
open Filter MeasureTheory intervalIntegral in
private lemma integral_eq {D m : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ m)
  {F r:ℝ → ℝ} (hr:Antitone r)
  (h : ∀ u v,0≤u → u≤v → v≤D →
   F v-F u∈Icc (m*r v*(v-u)) (m*r u*(v-u))):
  F D-F 0=m * ∫ x in (0:ℝ)..D,r x:=by
 have aux (n:ℕ) (u v:ℝ) (hu:0≤u) (hle:u≤v) (hv:v≤D):
   |F v-F u-m * ∫ x in u..v,r x| ≤ m*(r u-r v)*(v-u)/2^n:=by
  induction n generalizing u v with
  | zero =>
    have low:=integral_mono_on (μ:=volume) (f:=fun _ => r v) hle
     intervalIntegrable_const hr.intervalIntegrable (fun _ hx => hr hx.2)
    have hi:=integral_mono_on (μ:=volume) (g:=fun _ => r u) hle
     hr.intervalIntegrable intervalIntegrable_const (fun _ hx => hr hx.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at low hi
    obtain ⟨hlt,hgt⟩:=h u v hu hle hv
    rw [pow_zero,div_one,abs_le]
    constructor
    · linarith only [hlt,mul_le_mul_of_nonneg_left hi hm]
    · linarith only [hgt,mul_le_mul_of_nonneg_left low hm]
  | succ n ih =>
    let w:=(u+v)/2
    have huw:u≤w:=by dsimp [w]; linarith only [hle]
    have hwv:w≤v:=by dsimp [w]; linarith only [hle]
    rw [← integral_add_adjacent_intervals (b:=w) hr.intervalIntegrable hr.intervalIntegrable, add_comm (∫ x in u..w,r x),mul_add, ← sub_add_sub_cancel (F v) (F w) (F u), add_sub_add_comm]


    refine (abs_add_le ..).trans ((add_le_add
     (ih w v (hu.trans huw) hwv hv) (ih u w hu huw (hwv.trans hv))).trans_eq ?_)
    rw [pow_succ]
    dsimp [w]
    ring
 have:=ge_of_tendsto' (tendsto_const_nhds.div_atTop
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)))
  (fun n => aux n 0 D le_rfl hD le_rfl)
 exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
variable {D:ℝ} {P A:ℝ → L} {r:ℝ → ℝ}
lemma le_shade {d} (hd : d ∈ Icc 0 D) : A (r d) ⊓ P d ≤ shade D P A r :=
 le_iSup₂_of_le d hd le_rfl
lemma run_anti {η t a:ℝ} (hη:0<η):Antitone (run η t a):=
 fun _ _ h => min_le_min le_rfl (max_le_max
  (sub_le_sub_left (div_le_div_of_nonneg_right h hη.le) _) le_rfl)
lemma run_mem {η t a H:ℝ} (ha:a∈Icc 0 H) (d):run η t a d∈Icc 0 H:=
 ⟨le_min ha.1 (le_max_right _ _),(min_le_left ..).trans ha.2⟩
namespace Grid
variable [MetricSpace L] [LengthLattice L]
private lemma inc {X Y U V:L} (h:U≤V) (hxy:X⊓V≤Y⊔U):
  size (X ⊓ V) - size (X ⊓ U) ≤ size (Y ⊓ V) - size (Y ⊓ U) := by
 have le':X⊓V⊔U≤Y⊓V⊔U:=by
  apply sup_le _ le_sup_right
  rw [inf_comm Y,inf_sup_assoc_of_le _ h]
  exact le_inf inf_le_right hxy
 have f (Z:L):=size_inf_add_size_sup (Z⊓V) U
 simp only [inf_assoc,inf_eq_right.mpr h] at f
 linarith only [f X,f Y,size_mono le']
variable {H m:ℝ} (g:Grid D P A H m)
include g
lemma shade_le_sup (hr:Antitone r) (hb : ∀ d,r d∈Icc 0 H) (d) (hd:d∈Icc 0 D):
  shade D P A r≤A (r d)⊔P d:=by
 apply iSup₂_le
 intro e he
 rcases le_total d e with h|h
 · exact le_sup_of_le_left (inf_le_left.trans (g.mono (hb _) (hb _) (hr h)))
 · exact le_sup_of_le_right (inf_le_right.trans (g.pm he hd h))
private lemma area (hr:Antitone r) (hb : ∀ d,r d∈Icc 0 H) {X:L}
  (lo:shade D P A r≤X) (hi : ∀ d∈Icc 0 D,X≤A (r d)⊔P d):
  size X=m * ∫ d in (0:ℝ)..D,r d:=by
 convert integral_eq g.d_nonneg g.nonneg (F:=fun d => size (X⊓P d)) hr ?_ using 1
 · simp [g.start,g.full]
 intro u v hu huv hv
 have i:u∈Icc 0 D:=⟨hu,huv.trans hv⟩
 have j:v∈Icc 0 D:=⟨hu.trans huv,hv⟩
 constructor
 · rw [mul_sub, ← g.rect (hb _) j, ← g.rect (hb _) i]
   exact inc (g.pm i j huv) (le_sup_of_le_left ((le_shade j).trans lo))
 · rw [mul_sub, ← g.rect (hb _) j, ← g.rect (hb _) i]
   exact inc (g.pm i j huv) (inf_le_left.trans (hi u i))
lemma size_shade (hr:Antitone r) (hb : ∀ d,r d∈Icc 0 H):
  size (shade D P A r)=m * ∫ d in (0:ℝ)..D,r d:=
 g.area hr hb le_rfl (g.shade_le_sup hr hb)
lemma le_shade_of_sup (hr:Antitone r) (hb : ∀ d,r d∈Icc 0 H) {X:L}
  (hi : ∀ d ∈ Icc 0 D, X ≤ A (r d) ⊔ P d) : X ≤ shade D P A r := by
 apply sup_eq_left.mp
 refine (eq_of_le_of_size_eq le_sup_left ?_).symm
 rw [g.size_shade hr hb]
 exact (g.area hr hb le_sup_left
  (fun d hd => sup_le (g.shade_le_sup hr hb d hd) (hi d hd))).symm
lemma start_age (h:0≤H):A 0=⊥:=by
 refine (eq_of_le_of_size_eq bot_le ?_).symm
 simpa [g.full] using (g.rect (x:=0) ⟨le_rfl,h⟩ (d:=D) ⟨g.d_nonneg,le_rfl⟩).symm
variable {η t a b:ℝ}
lemma rect_le_cap (ha:a∈Icc 0 H)
  {x d:ℝ} (hx:0≤x) (hxa:x≤a) (hd:d∈Icc 0 D)
  (h:x≤t-d/η):
  A x⊓P d≤cap D P A η t a:=
 (inf_le_inf
  (g.mono ⟨hx,hxa.trans ha.2⟩ (run_mem ha d) (le_min hxa (le_max_of_le_left h)))
  le_rfl).trans (le_shade hd)
lemma cap_le (ha:a∈Icc 0 H) {X:L}
  (h : ∀ x,0<x → x≤a → ∀ d∈Icc 0 D,
   x≤t-d/η → A x⊓P d≤X):
  cap D P A η t a≤X:=by
 apply iSup₂_le
 intro d hd
 rcases (run_mem (η:=η) (t:=t) ha d).1.eq_or_lt with hz | hz
 · rw [← hz,g.start_age (ha.1.trans ha.2),bot_inf_eq]
   exact bot_le
 · refine h _ hz (min_le_left ..) d hd ?_
   exact (le_max_iff.mp (min_le_right ..)).resolve_right (not_le.mpr hz)
lemma cap_le_age (ha:a∈Icc 0 H):cap D P A η t a≤A a:=
 g.cap_le ha (fun _ hx hx' _ _ _ =>
  inf_le_left.trans (g.mono ⟨hx.le,hx'.trans ha.2⟩ ha hx'))
lemma cap_clip (hη:0<η) (ha:0≤a) (hab:a≤b) (hb:b≤H):
  cap D P A η t b⊓A a=cap D P A η t a:=by
 have i:a∈Icc 0 H:=⟨ha,hab.trans hb⟩
 have j:b∈Icc 0 H:=⟨ha.trans hab,hb⟩
 apply le_antisymm
 · apply g.le_shade_of_sup (run_anti hη) (run_mem i)
   intro d hd
   rcases le_total a (max (t-d/η) 0) with h|h
   · unfold run
     rw [min_eq_left h]
     exact le_sup_of_le_left inf_le_right
   · rw [show run η t a d=run η t b d from
      (min_eq_right h).trans (min_eq_right (h.trans hab)).symm]
     exact inf_le_left.trans (g.shade_le_sup (run_anti hη) (run_mem j) d hd)
 · exact le_inf (g.cap_le i fun _ hx hx' _ hd =>
    g.rect_le_cap j hx.le (hx'.trans hab) hd) (g.cap_le_age i)
end Grid
def Cross (D:ℝ) (P A B:ℝ → L) (H η:ℝ):Prop:=
 ∀ d e,0≤d → d<e → e≤D →
  ∀ x y,0≤x → x≤y → y≤H → e-d≤η*(y-x) →
   A x⊓P e≤B y⊔P d
variable {H m m' η t a:ℝ}
lemma Grid.cap_cross [MetricSpace L] [LengthLattice L]
  (g:Grid D P A H m) {B:ℝ → L} (j:Grid D P B H m')
  (hη:0<η) (ht:t≤H) (ha:a∈Icc 0 H) (c:Cross D P A B H η):
  cap D P A η t a≤cap D P B η t H:=by
 apply g.cap_le ha
 intro x hx _ e he h
 have hi:H∈Icc 0 H:=⟨ha.1.trans ha.2,le_rfl⟩
 apply j.le_shade_of_sup (run_anti hη) (run_mem hi)
 intro d hd
 rcases le_or_gt e d with hed|hde
 · exact le_sup_of_le_right (inf_le_right.trans (g.pm he hd hed))
 have hr:t-d/η≤run η t H d:=
  le_min ((sub_le_self _ (div_nonneg hd.1 hη.le)).trans ht) (le_max_left ..)
 apply c d e hd.1 hde he.2 _ _ hx.le
  (h.trans ((sub_le_sub_left (div_le_div_of_nonneg_right hde.le hη.le) _).trans hr))
  (min_le_left ..)
 rw [← div_le_iff₀' hη,sub_div]
 linarith only [h,hr]
open intervalIntegral in
lemma integral_run (hη:0<η) (ha:0≤a) (ht:a≤t) (hD:η*t≤D):
  ∫ d in (0:ℝ)..D,run η t a d=η*a*(t-a/2):=by
 have h₁:EqOn (run η t a) (fun _ => a) (uIcc 0 (η*(t-a))):=by
  rw [uIcc_of_le (mul_nonneg hη.le (sub_nonneg.mpr ht))]
  intro d hd
  exact min_eq_left (le_max_of_le_left
   (le_sub_comm.mp ((div_le_iff₀' hη).mpr hd.2)))
 have h₂:EqOn (run η t a) (fun d => t-d/η) (uIcc (η*(t-a)) (η*t)):=by
  rw [uIcc_of_le (mul_le_mul_of_nonneg_left (sub_le_self _ ha) hη.le)]
  intro d hd
  rw [run,max_eq_left (sub_nonneg.mpr ((div_le_iff₀' hη).mpr hd.2))]
  exact min_eq_right (sub_le_comm.mp ((le_div_iff₀' hη).mpr hd.1))
 have h₃:EqOn (run η t a) (fun _ => 0) (uIcc (η*t) D):=by
  rw [uIcc_of_le hD]
  intro d hd
  rw [run,max_eq_right (sub_nonpos.mpr ((le_div_iff₀' hη).mpr hd.1))]
  exact min_eq_right ha
 have hi (x y):IntervalIntegrable (run η t a) MeasureTheory.volume x y:=
  (run_anti hη).intervalIntegrable
 rw [← integral_add_adjacent_intervals (hi 0 (η*t)) (hi _ D),
  ← integral_add_adjacent_intervals (hi 0 (η*(t-a))) (hi _ (η*t)),
  integral_congr h₁,integral_congr h₂,integral_congr h₃,
  integral_sub intervalIntegrable_const
   ((continuous_id'.div_const η).intervalIntegrable _ _),
  integral_div,integral_id]
 simp only [integral_const,smul_eq_mul]
 field_simp
 ring
lemma Grid.size_cap [MetricSpace L] [LengthLattice L]
  (g:Grid D P A H m) (hη:0<η) (ha:a∈Icc 0 H)
  (ht:a≤t) (hD:η*t≤D):
  size (cap D P A η t a)=m*(η*a*(t-a/2)):=by
 rw [cap,g.size_shade (run_anti hη) (run_mem ha),integral_run hη ha.1 ht hD]
end Rest
namespace Rest
open Set SharedCat
variable {ι:Type*}
private lemma width {s:Finset ι} {η a g:ι → ℝ} {d:ℝ} (hd:0≤d)
  (hη : ∀ i∈s,0<η i) (ha : ∀ i∈s,0≤a i)
  (hg : ∀ i∈s,η i*g i =
   ∑ j∈s,if η i<η j then 0 else η j*a j):
  let r j:=run (η j) (g j) (a j) d
  ∑ j∈s,η j*(a j-r j)≤d:=by
 intro r
 have hr (j) (hj:j∈s):0≤r j:=le_min (ha j hj) (le_max_right ..)
 let low:=s.filter (fun j => r j<a j)
 by_cases h:low.Nonempty
 swap
 · refine le_trans (Finset.sum_nonpos (fun j hj => mul_nonpos_of_nonneg_of_nonpos
    (hη j hj).le (sub_nonpos.mpr ?_))) hd
   exact le_of_not_gt fun e => h ⟨j,Finset.mem_filter.mpr ⟨hj,e⟩⟩
 obtain ⟨k,hk,hm⟩:=Finset.exists_max_image low η h
 obtain ⟨hk,hk'⟩:=Finset.mem_filter.mp hk
 have hi:η k*r k≤η k*g k - ∑ j∈s,η j*(a j-r j):=by
  rw [hg k hk, ← Finset.sum_sub_distrib]
  apply le_trans _ (Finset.single_le_sum _ hk)
  · rw [ite_eq_right (lt_irrefl _)]
    exact le_of_eq (by ring)
  intro j hj
  split
  · rename_i hij
    have eq:a j≤r j:=le_of_not_gt fun e =>
     (hm j (Finset.mem_filter.mpr ⟨hj,e⟩)).not_gt hij
    exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hη j hj).le (sub_nonpos.mpr eq))
  · rw [← mul_sub,sub_sub_cancel]
    exact mul_nonneg (hη j hj).le (hr j hj)
 have hclip:g k-d/η k≤r k:=
  (le_max_left ..).trans (le_min ((min_lt_iff.mp hk').resolve_left (lt_irrefl _)).le le_rfl)
 linarith only [hi,(le_div_iff₀' (hη k hk)).mp (sub_le_comm.mp hclip)]
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]
private lemma deficit_mono {s:Finset ι} {f g:ι → L} (h : ∀ i∈s,f i≤g i):
  ∑ i∈s,size (f i)-size (s.sup f) ≤
   ∑ i∈s,size (g i)-size (s.sup g):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   have hi':=h i (Finset.mem_insert_self ..)
   have hs:=fun j hj => h j (Finset.mem_insert_of_mem hj)
   rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sup_insert,Finset.sup_insert]
   linarith only [ih hs,size_inf_add_size_sup (f i) (s.sup f),size_inf_add_size_sup (g i) (s.sup g),
    size_mono (inf_le_inf hi' (Finset.sup_mono_fun hs))]
private lemma cap_le_shade {D H m:ℝ} {P B:ℝ → L} (j:Grid D P B H m)
  {η t:ℝ} {r:ℝ → ℝ} (hb : ∀ d,r d∈Icc 0 H)
  (h : ∀ d,0≤d → t-d/η≤r d):
  cap D P B η t H ≤ shade D P B r := by
 apply j.cap_le ⟨(hb 0).1.trans (hb 0).2,le_rfl⟩
 intro x hx hx' d hd hr
 exact (inf_le_inf
  (j.mono ⟨hx.le,hx'⟩ (hb d) (hr.trans (h d hd.1))) le_rfl).trans (le_shade hd)
variable {s:Finset ι} {η a:ι → ℝ} {H D:ℝ}
private lemma polygon
  (hη : ∀ i∈s,0<η i) (ha : ∀ i∈s,0≤a i)
  (hh : ∑ i∈s,a i≤H) (hd : ∑ i∈s,η i*a i≤D):
  ∃ (r:ℝ → ℝ) (t:ι → ℝ),
   Antitone r∧(∀ d,r d∈Icc 0 H) ∧
   (∀ i∈s,a i≤t i∧t i≤H∧η i*t i≤D ∧
    ∀ d,0≤d → t i-d/η i≤r d) ∧
   (∑ i∈s,η i*a i*(t i-a i/2))-(∫ d in (0:ℝ)..D,r d) =
    ∑ i∈s, ∑ j∈s,if η i<η j then η i*a i*a j else 0:=by
 let g (i:ι):=(∑ j∈s,if η i<η j then 0 else η j*a j)/η i
 let t (i:ι):=g i + ∑ j∈s,if η i<η j then a j else 0
 have hg (i) (hi:i∈s):
   η i*g i = ∑ j∈s,if η i<η j then 0 else η j*a j:=
  mul_div_cancel₀ _ (hη i hi).ne'
 have ht (i) (hi:i∈s):
   η i*t i = ∑ j∈s,min (η i) (η j)*a j:=by
  rw [show t i=_ from rfl,mul_add,hg i hi,Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i h; rw [min_eq_left h.le,zero_add]
  · rename_i h; rw [min_eq_right (le_of_not_gt h),mul_zero,add_zero]
 have hag (i) (hi:i∈s):a i≤g i:=by
  apply le_of_mul_le_mul_left _ (hη i hi)
  rw [hg i hi]
  refine le_trans ?_ (Finset.single_le_sum (fun j hj =>
   ite_nonneg (le_refl _) (mul_nonneg (hη j hj).le (ha j hj))) hi)
  rw [ite_eq_right (lt_irrefl _)]
 have hgt (i):g i≤t i:=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun j hj => ite_nonneg (ha j hj) le_rfl))
 have hd' (i) (hi:i∈s):η i*t i≤D:=by
  rw [ht i hi]
  exact le_trans (Finset.sum_le_sum (fun j hj =>
   mul_le_mul_of_nonneg_right (min_le_right ..) (ha j hj))) hd
 let f i:=run (η i) (g i) (a i)
 have hf (i) (hi:i∈s):=run_mem (η:=η i) (t:=g i)
  (H:=a i) (a:=a i) ⟨ha i hi,le_rfl⟩
 refine ⟨fun d => ∑ i∈s,f i d,t,
  fun _ _ h => Finset.sum_le_sum (fun i hi => run_anti (hη i hi) h),
  fun d => ⟨Finset.sum_nonneg (fun i hi => (hf i hi d).1),
   le_trans (Finset.sum_le_sum (fun i hi => (hf i hi d).2)) hh⟩,
  fun i hi => ⟨(hag i hi).trans (hgt i),?_,hd' i hi,?_⟩,?_⟩
 · refine le_trans (le_of_mul_le_mul_left ?_ (hη i hi)) hh
   rw [ht i hi,Finset.mul_sum]
   exact Finset.sum_le_sum (fun j hj =>
    mul_le_mul_of_nonneg_right (min_le_left ..) (ha j hj))
 · intro d h0
   rw [sub_le_comm,le_div_iff₀' (hη i hi),mul_sub,ht i hi,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
   refine le_trans ?_ (width h0 hη ha hg)
   apply Finset.sum_le_sum
   intro j hj
   exact (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_right (min_le_left (η i) (η j)) (hf j hj d).1)).trans
    (le_trans (le_of_eq (mul_sub ..).symm)
     (mul_le_mul_of_nonneg_right (min_le_right ..) (sub_nonneg.mpr (hf j hj d).2)))
 · rw [intervalIntegral.integral_finsetSum (fun i hi =>
    (run_anti (hη i hi)).intervalIntegrable), ← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro i hi
   rw [integral_run (hη i hi) (ha i hi) (hag i hi)
     ((mul_le_mul_of_nonneg_left (hgt i) (hη i hi).le).trans (hd' i hi)),
    ← mul_sub,sub_sub_sub_cancel_right,show t i=_ from rfl, add_sub_cancel_left,Finset.mul_sum]

   apply Finset.sum_congr rfl
   intro j _
   split
   · rfl
   · rw [mul_zero]
lemma deficit {m:ℝ} {P B:ℝ → L} {A:ι → ℝ → L}
  (hη : ∀ i∈s,0<η i) (ha : ∀ i∈s,0≤a i)
  (hh : ∑ i∈s,a i≤H) (hd : ∑ i∈s,η i*a i≤D)
  (j:Grid D P B H m) (g : ∀ i∈s,Grid D P (A i) H m)
  (c : ∀ i∈s,Cross D P (A i) B H (η i)):
  m*(∑ i∈s, ∑ k∈s,if η i<η k then η i*a i*a k else 0) ≤
   (∑ i∈s,size (A i (a i)))-size (s.sup fun i => A i (a i)):=by
 obtain ⟨r,t,hr,hb,ht,he⟩:=polygon hη ha hh hd
 have h (i) (hi:i∈s):a i∈Icc 0 H:=
  ⟨ha i hi,(ht i hi).1.trans (ht i hi).2.1⟩
 rw [← he,mul_sub, ← j.size_shade hr hb]
 let f i:=cap D P (A i) (η i) (t i) (a i)
 refine le_trans ?_ (deficit_mono (f:=f)
  (fun i hi => (g i hi).cap_le_age (h i hi)))
 refine sub_le_sub ?_ (size_mono (Finset.sup_le (fun i hi =>
  ((g i hi).cap_cross j (hη i hi) (ht i hi).2.1 (h i hi) (c i hi)).trans
   (cap_le_shade j hb (ht i hi).2.2.2))))
 rw [Finset.mul_sum]
 exact Finset.sum_le_sum (fun i hi =>
  ((g i hi).size_cap (hη i hi) (h i hi) (ht i hi).1 (ht i hi).2.2.1).symm.le)
end Rest
end CurveBSD.BSD.P2.Tape
end
namespace CurveBSD
open scoped PowerSeries
open Finset
namespace BSD.P4.DiskSeries
variable {K:Type*} [NormedField K]
open Classical in
def size (f:K⟦X⟧) (r:ℝ) (n:ℕ):ℝ:=
 if IsUltrametricDist K then
  (range (n+1)).sup' (by simp) (fun i => ‖f.coeff i‖ * max 0 r^i)
 else ∑ i∈range (n+1), ‖f.coeff i‖ * max 0 r^i
def Bound (f:K⟦X⟧) (r C:ℝ):Prop := ∀ n,size f r n≤C
section size
variable {r s A:ℝ} {i n m:ℕ}
theorem size_arch (hu : ¬ IsUltrametricDist K) (f : K⟦X⟧) (r : ℝ) (n : ℕ) :
    size f r n = ∑ i ∈ range (n+1), ‖f.coeff i‖ * max 0 r ^ i := by
  simp [size, hu]
theorem size_le_nonarch_iff [hu : IsUltrametricDist K] (f : K⟦X⟧) :
    size f r n ≤ A ↔ ∀ i ≤ n, ‖f.coeff i‖ * max 0 r ^ i ≤ A := by
  simp [size, hu, sup'_le_iff]
theorem le_size (f : K⟦X⟧) (r : ℝ) (hi : i ≤ n) :
    ‖f.coeff i‖ * max 0 r ^ i ≤ size f r n := by
  by_cases h : IsUltrametricDist K
  · exact (size_le_nonarch_iff f).mp le_rfl i hi
  rw [size_arch h]
  exact single_le_sum (f := fun i => ‖f.coeff i‖ * max 0 r ^ i)
    (fun _ _ => by positivity) (mem_range.mpr (by omega))
theorem size_le_sum (f : K⟦X⟧) (r : ℝ) (n : ℕ) :
    size f r n ≤ ∑ i ∈ range (n+1), ‖f.coeff i‖ * max 0 r ^ i := by
  by_cases h : IsUltrametricDist K
  · rw [size_le_nonarch_iff]
    intro i hi
    exact single_le_sum (f := fun i => ‖f.coeff i‖ * max 0 r ^ i)
      (fun _ _ => by positivity) (mem_range.mpr (by omega))
  exact (size_arch h ..).le
theorem size_le_smul {f g : K⟦X⟧} (hm : n ≤ m) (hA : 0 ≤ A)
    (h : ∀ i ≤ n, ‖f.coeff i‖ * max 0 r ^ i ≤ A * (‖g.coeff i‖ * max 0 s ^ i)) :
    size f r n ≤ A * size g s m := by
  by_cases hu : IsUltrametricDist K
  · rw [size_le_nonarch_iff]
    exact fun i hi => (h i hi).trans (mul_le_mul_of_nonneg_left (le_size g s (hi.trans hm)) hA)
  rw [size_arch hu g, mul_sum]
  apply (size_le_sum f r n).trans
  exact sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ hm)) (fun _ _ _ => by positivity)
    |>.trans' (sum_le_sum fun i hi => h i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
theorem size_mono (f : K⟦X⟧) (hr : r ≤ s) (hm : n ≤ m) :
  size f r n ≤ size f s m := by
 rw [← one_mul (size f s m)]
 apply size_le_smul hm (by norm_num)
 intro i _
 rw [one_mul]
 gcongr
@[simp] theorem size_neg (f:K⟦X⟧) (r:ℝ) (n:ℕ):size (-f) r n=size f r n:=by
 simp [size]
@[simp] theorem size_C (a:K) (r:ℝ) (n:ℕ):size (PowerSeries.C a) r n = ‖a‖ := by
 apply le_antisymm
 · apply (size_le_sum _ r n).trans
   simp [PowerSeries.coeff_C,apply_ite]
 simpa using le_size (PowerSeries.C a) r (Nat.zero_le n)
@[simp] theorem size_zero (r:ℝ) (n:ℕ):size (0:K⟦X⟧) r n=0:=by
 simpa using size_C (0:K) r n
@[simp] theorem size_one (r:ℝ) (n:ℕ):size (1:K⟦X⟧) r n=1:=by
 simpa using size_C (1:K) r n
variable (f g:K⟦X⟧) (r:ℝ) (n:ℕ)
end size
variable {f g:K⟦X⟧} {r s A B:ℝ}
namespace Bound
end Bound
variable {ι:Type*} {I:Finset ι} {x:ι → K⟦X⟧} {a:ι → ℝ}
end BSD.P4.DiskSeries
end CurveBSD
end
