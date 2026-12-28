import Conjectures.Goldbach.Bsd386Dispersion.Volume054
import Conjectures.Goldbach.Bsd386Dispersion.Volume057
import Conjectures.Goldbach.Bsd386Dispersion.Volume059
import Conjectures.Goldbach.Bsd386Dispersion.Volume063
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Algebra.Module.Pi
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open Filter Topology
universe u
variable {A:Arith.{u}} {X Y:A.C} {S T U:Subobject X}
namespace Depth
variable (d:Depth A)
def redGap (S T:Subobject X):ℝ:=dgap S (T⊔d.onSub S)
lemma redGap_push (f:X ⟶ Y) (S:Subobject X) (V:Subobject Y):
  d.redGap (S.push f) V=d.redGap S (V.pull f):=by
 rw [redGap,redGap,onSub_push,dgap_push,Subobject.pull_sup_push]
lemma redGap_top (T:Subobject X):d.redGap ⊤ T=d.gap ⊤ T:=by
 rw [redGap,onSub_top,dgap_sup_down]
lemma redGap_eq (S T:Subobject X):d.redGap S T=d.gap ⊤ (T.pull S.arrow):=by
 rw [← redGap_top, ← redGap_push,Subobject.push_arrow_top]
lemma redGap_nonneg (S T:Subobject X):0≤d.redGap S T:=by
 rw [redGap_eq]; apply gap_nonneg
lemma redGap_zero (h:S≤T):d.redGap S T=0:=dgap_zero (h.trans le_sup_left)
lemma redGap_le (h:liftCut S≤liftCut T):d.redGap S T≤dgap S T:=
 dgap_mono h le_rfl le_sup_left
lemma redGap_of_paid (h:d.onSub S≤T):d.redGap S T=dgap S T:=by
 rw [redGap,sup_eq_left.mpr h]
lemma redGap_mono {d e:Depth A} (h:d≤e) (S T:Subobject X):
  d.redGap S T≤e.redGap S T:=by
 rw [redGap_eq,redGap_eq]
 exact gap_mono _ _ h
lemma redGap_right (S:Subobject X) (h:T≤U):
  d.redGap S U≤d.redGap S T:=
 dgap_mono (by rw [liftCut_sup,liftCut_onSub]; exact le_sup_right) le_rfl (sup_le_sup h le_rfl)
lemma redGap_sup (S T:Subobject X):d.redGap (S⊔T) T=d.redGap S T:=by
 rw [redGap,onSub_sup,sup_comm (d.onSub S), ← sup_assoc,
  sup_eq_left.mpr (onSub_le _ T),redGap,dgap,sup_assoc, ← sup_assoc T,sup_idem,dgap]
lemma redGap_inf (S T:Subobject X):d.redGap S (S⊓T)=d.redGap S T:=by
 have h:S.pull S.arrow=⊤:=top_le_iff.mp
  (Subobject.push_le_iff_le_pull.mp (Subobject.push_arrow_top S).le)
 rw [redGap_eq,redGap_eq,Subobject.pull_inf,h,top_inf_eq]
lemma redGap_sum {ι:Type*} {s:Finset ι} {f:ι → Depth A}
  (h:(s:Set ι).Pairwise (fun i j => (f i).Coprm (f j))) (S T:Subobject X):
  (∑ i∈s,f i).redGap S T = ∑ i∈s,(f i).redGap S T:=by
 simp only [redGap_eq,gap_sum _ _ h]
lemma dgap_onSub_le (h:liftCut S≤liftCut T):
  dgap (d.onSub S) (d.onSub T)≤dgap S T:=by
 have g:=(dgap_le h).tensor_top d.obj
 rw [Subobject.tensor_top,Subobject.tensor_top,mass_obj,mul_one] at g
 rw [onSub_eq_push_fmap,onSub_eq_push_fmap]
 exact (g.push (d.transition.app X)).le
lemma redGap_balance (S T:Subobject X):
  d.redGap S T+dgap (d.onSub S) T=dgap S T:=by
 rw [redGap,dgap,sup_comm T, ← sup_assoc,sup_eq_left.mpr (d.onSub_le S),dgap,dgap]
 ring
lemma redGap_chain_le (ts:T≤S) (ut:U≤T):
  d.redGap S U≤d.redGap S T+d.redGap T U:=by
 rw [redGap,redGap]
 have key:dgap T (U⊔d.onSub S)≤d.redGap T U:=
  dgap_mono (by rw [liftCut_sup,liftCut_onSub]; exact le_sup_right) le_rfl
   (sup_le_sup le_rfl (d.onSub_mono ts))
 rw [dgap_of_le (sup_le (ut.trans ts) (d.onSub_le _)),
   dgap_of_le (sup_le ts (d.onSub_le _))]
 rw [dgap, ← sup_assoc,sup_eq_left.mpr ut] at key
 linarith
lemma le_redGap_chain (e:Depth A) (ts:T≤S) (ut:U≤T)
  (h:liftCut S≤liftCut U):
  d.redGap S T+e.redGap T U≤(d+e).redGap S U:=by
 have l:liftCut (d.onSub S)≤liftCut T:=by
  rw [liftCut_onSub]; exact h.trans (liftCut_mono ut)
 have image:dgap ((d+e).onSub S) U≤dgap (d.onSub S) T+dgap (e.onSub T) U:=by
  rw [add_onSub]
  refine le_trans (dgap_triangle ?_ ?_) (add_le_add (e.dgap_onSub_le l) le_rfl)
  · rwa [liftCut_onSub,e.liftCut_onSub]
  · rw [liftCut_onSub]
    exact (liftCut_mono ts).trans h
 have total:dgap S U=dgap S T+dgap T U:=by
  rw [dgap_of_le (ut.trans ts),dgap_of_le ts,dgap_of_le ut]
  ring
 linarith [redGap_balance d S T,redGap_balance e T U,redGap_balance (d+e) S U]
end Depth
namespace Shift
variable (v:Shift A)
def localGap (S T:Subobject X):ℝ := ⨆ s,(v s).redGap S T
lemma localGap_push (f:X ⟶ Y) (S:Subobject X) (U:Subobject Y):
  v.localGap (S.push f) U=v.localGap S (U.pull f):=by
 simp only [localGap,Depth.redGap_push]
lemma localGap_zero (h:S≤T):v.localGap S T=0:=by
 simp [localGap,Depth.redGap_zero _ h]
lemma localGap_nonneg (S T:Subobject X):0≤v.localGap S T:=
 Real.iSup_nonneg (fun _ => Depth.redGap_nonneg ..)
lemma localGap_le (h:liftCut S≤liftCut T):v.localGap S T≤dgap S T:=
 ciSup_le (fun s => (v s).redGap_le h)
private lemma redGap_bdd (h:liftCut S≤liftCut T):
  BddAbove (Set.range fun s => (v s).redGap S T):=
 ⟨dgap S T,Set.forall_mem_range.mpr fun s => (v s).redGap_le h⟩
lemma redGap_le_localGap (h:liftCut S≤liftCut T) (s:ℝ):
  (v s).redGap S T≤v.localGap S T:=le_ciSup (v.redGap_bdd h) s
lemma tendsto_localGap (h:liftCut S≤liftCut T):
  Tendsto (fun s => (v s).redGap S T) atTop (𝓝 (v.localGap S T)):=
 tendsto_atTop_ciSup (fun _ _ le => Depth.redGap_mono (v.monotone le) S T) (v.redGap_bdd h)
lemma localGap_right (h:liftCut S≤liftCut T) (tu:T≤U):
  v.localGap S U≤v.localGap S T:=
 ciSup_le (fun s => ((v s).redGap_right S tu).trans (v.redGap_le_localGap h s))
lemma localGap_chain (ts:T≤S) (ut:U≤T) (h:liftCut S≤liftCut U):
  v.localGap S U=v.localGap S T+v.localGap T U:=by
 have h₁:=h.trans (liftCut_mono ut)
 have h₂:=(liftCut_mono ts).trans h
 refine le_antisymm (ciSup_le fun s => ((v s).redGap_chain_le ts ut).trans
  (add_le_add (v.redGap_le_localGap h₁ s) (v.redGap_le_localGap h₂ s))) ?_
 refine le_of_tendsto ((v.tendsto_localGap h₁).add (v.tendsto_localGap h₂)) ?_
 filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
 refine ((v s).le_redGap_chain (v s) ts ut h).trans ?_
 rw [← v.map_add hs hs]
 exact v.redGap_le_localGap h _
lemma localGap_sup (S T:Subobject X):v.localGap (S⊔T) T=v.localGap S T:=by
 simp only [localGap,Depth.redGap_sup]
lemma localGap_inf (S T:Subobject X):v.localGap S (S⊓T)=v.localGap S T:=by
 simp only [localGap,Depth.redGap_inf]
lemma localGap_filtration (ts:T≤S) (h:liftCut S≤liftCut U):
  v.localGap S U=v.localGap S (T⊔U)+v.localGap T U:=by
 have e:(S⊔U)=S⊔(T⊔U):=by rw [← sup_assoc,sup_eq_left.mpr ts]
 rw [← v.localGap_sup S U,v.localGap_chain (sup_le_sup ts le_rfl) le_sup_right
  (by rw [liftCut_sup]; exact sup_le h le_rfl),e,localGap_sup,localGap_sup]
lemma localGap_left (h:liftCut S≤liftCut U) (ts:T≤S):
  v.localGap T U≤v.localGap S U:=by
 rw [v.localGap_filtration ts h]
 exact le_add_of_nonneg_left (v.localGap_nonneg ..)
lemma localGap_triangle (h:liftCut S≤liftCut T) (k:liftCut T≤liftCut U):
  v.localGap S U≤v.localGap S T+v.localGap T U:=by
 have g:liftCut (S⊔T)≤liftCut T:=by rw [liftCut_sup]; exact sup_le h le_rfl
 apply (v.localGap_left (g.trans k) le_sup_left).trans
 rw [v.localGap_filtration le_sup_right (g.trans k), ← v.localGap_sup S T]
 exact add_le_add (v.localGap_right g le_sup_left) le_rfl
lemma localGap_full {s:ℝ} (h:(v s).onSub S≤T):
  v.localGap S T=dgap S T:=by
 have l:liftCut S≤liftCut T:=(v s).liftCut_onSub S ▸ liftCut_mono h
 exact le_antisymm (v.localGap_le l)
  (((v s).redGap_of_paid h).ge.trans (v.redGap_le_localGap l s))
lemma localGap_balance (h:liftCut S≤liftCut T) (s:ℝ):
  v.localGap S T=(v s).redGap S T+v.localGap ((v s).onSub S) T:=by
 rw [v.localGap_filtration ((v s).onSub_le S) h,v.localGap_full (s:=s) le_sup_left,
   sup_comm,Depth.redGap]
lemma localGap_annihilated (h:liftCut S≤liftCut T) (s:ℝ):
  v.localGap ((v s).onSub S) T=0 ↔ v.localGap S T=(v s).redGap S T:=by
 rw [v.localGap_balance h s,add_eq_left]
lemma subquot_torsion (h:liftCut S≤liftCut T):Torsion (T.pull S.arrow).quot:=by
 rw [← liftCut_eq_top,liftCut_pull, ← top_le_iff, ← pushCut_le_iff,
   ← liftCut_top, ← liftCut_push,Subobject.push_arrow_top]
 exact h
lemma liftCut_torsion [Torsion X] (S T:Subobject X):liftCut S≤liftCut T:=by
 rw [(liftCut_eq_bot S).mpr inferInstance]; exact bot_le
end Shift
namespace Arith
variable [Shifts A] (F:Level)
lemma sum_localGap_le (h:liftCut S≤liftCut T) (W:Finset (Place F)):
  ∑ w∈W,(A.shiftAt F w).localGap S T≤dgap S T:=by
 apply le_of_tendsto (tendsto_finsetSum W (fun w _ => (A.shiftAt F w).tendsto_localGap h))
 apply Eventually.of_forall
 intro s
 rw [← Depth.redGap_sum (fun _ _ _ _ ne => A.shiftAt_coprm F ne s s)]
 exact Depth.redGap_le _ h
lemma summable_localGap (h:liftCut S≤liftCut T):
  Summable (fun w => (A.shiftAt F w).localGap S T):=
 summable_of_sum_le (fun _ => Shift.localGap_nonneg ..) (sum_localGap_le F h)
lemma tsum_localGap_le (h:liftCut S≤liftCut T):
  ∑' w,(A.shiftAt F w).localGap S T≤dgap S T:=
 (summable_localGap F h).tsum_le_of_sum_le (sum_localGap_le F h)
variable {F} {P:Pole}
lemma hasSum_redGap (h₀:0≤P) (hp:P.IsPin) (hl:P.AtLevel F) (S T:Subobject X):
  HasSum (fun w => (A.shiftAt F w (P.down F w)).redGap S T)
   ((A.depth P).redGap S T):=by
 let W:=(P.finite_support_down F).toFinset
 have g (w) (hw:w∉W):P.down F w=0:=by simpa [W] using hw
 rw [A.depth_eq_sum h₀ hp hl W g,
   Depth.redGap_sum (fun _ _ _ _ ne => A.shiftAt_coprm F ne _ _)]
 refine hasSum_sum_of_ne_finset_zero (fun w hw => ?_)
 rw [g w hw,Shift.map_zero,Depth.redGap_eq,Depth.zero_gap]
lemma localGap_eq_of_paid (h₀:0≤P) (hp:P.IsPin) (hl:P.AtLevel F)
  (paid:(A.depth P).onSub S≤T) (w:Place F):
  (A.shiftAt F w).localGap S T=(A.shiftAt F w (P.down F w)).redGap S T:=by
 have l:liftCut S≤liftCut T:=(A.depth P).liftCut_onSub S ▸ liftCut_mono paid
 have le (w):=(A.shiftAt F w).redGap_le_localGap l (P.down F w)
 refine le_antisymm (le_of_not_gt (fun gt => ?_)) (le w)
 have lt:=hasSum_lt le gt (hasSum_redGap h₀ hp hl S T) (summable_localGap F l).hasSum
 rw [Depth.redGap_of_paid _ paid] at lt
 exact (tsum_localGap_le F l).not_gt lt
end Arith
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits BSD.SharedCat Filter Topology
variable {A:Arith} {X:A.C} {S B Z:Subobject X}
namespace Shift
variable (v:Shift A) {T:Subobject X}
def Represents (S T K:Subobject X):Prop:=
 K≤S∧liftCut S≤liftCut K ∧ ∀ Z≤S,dgap Z K=v.localGap Z T
private lemma dir_comp {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {f:ℝ → Y} {y:Y} (h:Tendsto f atTop (𝓝 y)) (x:Y):
  Tendsto (fun t ↦ dirDist x (f t)) atTop (𝓝 (dirDist x y)):=
 (continuous_dirDist.tendsto (x,y)).comp ((tendsto_const_nhds (x:=x)).prodMk_nhds h)
private lemma represents_torsion [ChainComplete A] (J:A.C) [Torsion J]:
  ∃ K:Subobject J,v.Represents ⊤ ⊥ K:=by
 have:=torsion_complete J
 let N s:=(v s).down J
 obtain ⟨K,glb,tends⟩ : ∃ K,IsGLB (Set.range N) K∧Tendsto N atTop (𝓝 K):=
  LengthLattice.exists_limit_of_monotone (X:=OrderDual (Subobject J)) (f:=N)
   (fun _ _ h ↦ Depth.down_mono (v.monotone h) _)
 refine ⟨K,le_top,liftCut_torsion .., fun Z _ ↦ ?_⟩
 have tend:Tendsto (fun s ↦ dgap Z (N s)) atTop (𝓝 (dgap Z K)):=by
  simp_rw [dgap_eq_dirDist]
  exact dir_comp tends Z
 have tiny:v.localGap K ⊥≤0:=by
  let g:=v.localGap (⊤:Subobject J) ⊥
  rw [← sub_self g]
  apply ge_of_tendsto' (tendsto_const_nhds.sub (v.tendsto_localGap
   (liftCut_torsion (⊤:Subobject J) ⊥)))
  intro s
  change v.localGap K ⊥≤v.localGap ⊤ ⊥-(v s).redGap (⊤:Subobject J) ⊥
  rw [v.localGap_balance (liftCut_torsion ⊤ ⊥) s,add_sub_cancel_left,
   Depth.onSub_top]
  exact v.localGap_left (liftCut_torsion ..) (glb.1 ⟨s,rfl⟩)
 apply le_antisymm
 · refine le_of_tendsto' tend (fun s ↦ ?_)
   rw [← v.localGap_full ((v s).onSub_le_down _)]
   exact v.localGap_right (liftCut_torsion ..) bot_le
 · exact (v.localGap_triangle (liftCut_torsion Z K) (liftCut_torsion ..)).trans
    ((add_le_add (v.localGap_le (liftCut_torsion ..)) tiny).trans_eq (add_zero _))
private lemma represents_exists [ChainComplete A] (h:liftCut S≤liftCut T):
  ∃ K,v.Represents S T K:=by
 let π:=(T.pull S.arrow).proj
 have:=subquot_torsion h
 obtain ⟨K, -, l,gap⟩:=v.represents_torsion (T.pull S.arrow).quot
 refine ⟨(K.pull π).push S.arrow, ?_, ?_,fun Z hz ↦ ?_⟩
 · exact (Subobject.push_mono _ le_top).trans_eq (Subobject.push_arrow_top _)
 · rw [liftCut_top] at l
   rw [liftCut_push,liftCut_pull,top_le_iff.mp l,pullCut_top,
    ← liftCut_top, ← liftCut_push,Subobject.push_arrow_top]
 · have e:(Z.pull S.arrow).push S.arrow=Z:=by
    rw [Subobject.push_pull, ← Subobject.push_top,Subobject.push_arrow_top,
     inf_eq_right.mpr hz]
   rw [← e,dgap_push_mono, ← dgap_push,gap _ le_top,localGap_push,localGap_push,
    Subobject.pull_proj_bot]
def pick (S T:Subobject X):Subobject X:=
 Classical.epsilon (v.Represents S T)
lemma pick_spec [ChainComplete A] (h:liftCut S≤liftCut T):
  v.Represents S T (v.pick S T):=
 Classical.epsilon_spec (v.represents_exists h)
end Shift
namespace Splitting
variable [Shifts A] {F:Level} {ι:Type*} {s:Finset ι} {w:ι → Place F}
 {T:ι → Subobject X}
def joint (s:Finset ι) (w:ι → Place F) (S:Subobject X) (T:ι → Subobject X):
  Subobject X:=
 S⊓s.inf (fun i ↦ (A.shiftAt F (w i)).pick S (T i))
lemma joint_le:joint s w S T≤S:=inf_le_left
structure Admits (s:Finset ι) (w:ι → Place F) (S:Subobject X)
  (T:ι → Subobject X):Prop where
 inj:Set.InjOn w s
 full : ∀ i∈s,liftCut S≤liftCut (T i)
namespace Admits
variable [ChainComplete A] (h:Admits s w S T)
include h
private lemma upper (hz:Z≤S):
  GapLE Z (joint s w S T) (∑ i∈s,(A.shiftAt F (w i)).localGap Z (T i)):=by
 classical
 induction s using Finset.induction with
 | empty => simpa [joint] using hz
 | @insert i s hi ih =>
   have sub:=Finset.subset_insert i s
   have l:=ih ⟨h.inj.mono sub,fun i hi ↦ h.full i (sub hi)⟩
   obtain ⟨-, e,g⟩:=(A.shiftAt F (w i)).pick_spec (h.full i (Finset.mem_insert_self ..))
   have both:=(dgap_le ((liftCut_mono hz).trans e)).inf l
   rw [inf_idem,g Z hz] at both
   rw [joint,Finset.inf_insert,inf_left_comm,Finset.sum_insert hi]
   exact both
lemma lift:liftCut S≤liftCut (joint s w S T):=(h.upper le_rfl).lift
lemma gap (hz:Z≤S):
  dgap Z (joint s w S T) = ∑ i∈s,(A.shiftAt F (w i)).localGap Z (T i):=by
 classical
 apply le_antisymm (h.upper hz).le
 have lm:=(liftCut_mono hz).trans h.lift
 refine le_trans ?_ (Arith.sum_localGap_le F lm (s.image w))
 rw [Finset.sum_image h.inj]
 refine Finset.sum_le_sum fun i hi ↦ ?_
 have li:=h.full i hi
 have lr:liftCut (joint s w S T)≤liftCut (T i):=(liftCut_mono joint_le).trans li
 have zero:=((A.shiftAt F (w i)).pick_spec li).2.2 (joint s w S T) joint_le
 have le:joint s w S T≤(A.shiftAt F (w i)).pick S (T i):=
  inf_le_right.trans (Finset.inf_le hi)
 rw [dgap_zero le] at zero
 exact ((A.shiftAt F (w i)).localGap_triangle lm lr).trans (by rw [← zero,add_zero])
lemma inside (hz:Z≤S)
  (g : ∀ i∈s,(A.shiftAt F (w i)).localGap Z (T i)=0):
  Z≤joint s w S T:=
 (dgap_nonpos_iff ((liftCut_mono hz).trans h.lift)).mp
  ((h.gap hz).trans (Finset.sum_eq_zero g)).le
lemma eq_joint {K:Subobject X} (le:K≤S) (l:liftCut S≤liftCut K)
  (g : ∀ Z≤S,dgap Z K = ∑ i∈s,(A.shiftAt F (w i)).localGap Z (T i)):
  K=joint s w S T:=by
 apply le_antisymm
 · rw [← dgap_nonpos_iff ((liftCut_mono le).trans h.lift),h.gap le, ← g _ le,dgap_self]
 · rw [← dgap_nonpos_iff ((liftCut_mono joint_le).trans l),g _ joint_le,
    ← h.gap joint_le,dgap_self]
lemma joint_inf (b:B≤S):
  B⊓joint s w S T=joint s w B (fun i ↦ B⊓T i):=by
 have k:Admits s w B (fun i ↦ B⊓T i):=
  ⟨h.inj,fun i hi ↦ by rw [liftCut_inf]; exact le_inf le_rfl ((liftCut_mono b).trans (h.full i hi))⟩
 apply k.eq_joint inf_le_left
 · rw [liftCut_inf]
   exact le_inf le_rfl ((liftCut_mono b).trans h.lift)
 intro Z hz
 rw [← dgap_inf, ← inf_assoc,inf_eq_left.mpr hz,dgap_inf,h.gap (hz.trans b)]
 refine Finset.sum_congr rfl fun i _ ↦ ?_
 symm
 rw [← Shift.localGap_inf, ← inf_assoc,inf_eq_left.mpr hz,Shift.localGap_inf]
lemma joint_sup (b:B≤S):
  B⊔joint s w S T=joint s w S (fun i ↦ B⊔T i):=by
 have k:Admits s w S (fun i ↦ B⊔T i):=
  ⟨h.inj,fun i hi ↦ (h.full i hi).trans (liftCut_mono le_sup_right)⟩
 apply k.eq_joint (sup_le b joint_le) (h.lift.trans (liftCut_mono le_sup_right))
 intro Z hz
 have x:Z⊔B≤S:=sup_le hz b
 have g:dgap Z (B⊔joint s w S T) =
   dgap (Z⊔B) (joint s w S T)-dgap B (joint s w S T):=by
  unfold dgap; rw [sup_assoc]; ring
 rw [g,h.gap x,h.gap b, ← Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun i hi ↦ ?_
 have l:=(liftCut_mono x).trans (h.full i hi)
 rw [Shift.localGap_filtration _ le_sup_right l,add_sub_cancel_right,
  ← Shift.localGap_sup,sup_assoc, ← sup_assoc B,sup_idem,Shift.localGap_sup]
end Admits
lemma joint_congr {U:ι → Subobject X} (e : ∀ i∈s,T i=U i):
  joint s w S T=joint s w S U:=by
 unfold joint
 rw [Finset.inf_congr (f:=fun i ↦ (A.shiftAt F (w i)).pick S (T i))
  (g:=fun i ↦ (A.shiftAt F (w i)).pick S (U i)) rfl (fun i hi ↦ by rw [e i hi])]
lemma joint_exhausted [ChainComplete A] {K:Subobject X} (inj:Set.InjOn w s)
  (l:liftCut S≤liftCut K) (b:K≤S)
  (e : ∑ i∈s,(A.shiftAt F (w i)).localGap S K=dgap S K):
  joint s w S (fun _ ↦ K)=K:=by
 have h:Admits s w S (fun _ ↦ K):=⟨inj,fun _ _ ↦ l⟩
 have le:=h.inside b (fun _ _ ↦ Shift.localGap_zero _ le_rfl)
 have m:=(h.gap le_rfl).trans e
 rw [dgap_of_le joint_le,dgap_of_le b] at m
 refine (eq_of_subdeg_le le ?_ (by linarith)).symm
 exact le_antisymm (liftCut_mono le) ((liftCut_mono joint_le).trans l)
end Splitting
end CurveBSD.BSD.P2.H
end
section
open Filter
namespace CurveBSD.BSD.H.Packet
open Real Filter
private def gap (i j:ℕ):=i*log 3+j*log 2
private lemma exp_gap (i j):exp (gap i j)=3^i*2^j:=by
 rw [gap,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
private lemma unique {i j k l} (h:gap i j=gap k l):i=k:=by
 have e:3^i*2^j=3^k*2^l:=by
  exact_mod_cast show (3:ℝ)^i*2^j=3^k*2^l by rw [← exp_gap,h,exp_gap]
 have d:=congrArg (fun n => n.factorization 3) e
 simpa [Nat.factorization_mul,Nat.factorization_pow,
  Nat.prime_three.factorization,Nat.prime_two.factorization] using d
private lemma near {a x:ℝ} (ha:0<a) (hx:0≤x):
  ∃ n:ℕ,0≤x-n*a∧x-n*a<a:=by
 refine ⟨⌊x/a⌋₊,sub_nonneg.mpr ((le_div_iff₀ ha).mp (Nat.floor_le (by positivity))),?_⟩
 linarith only [(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (x/a))]
private lemma tiny_gap {δ:ℝ} (hd:0<δ):
  ∃ i j k l,0<gap k l-gap i j∧gap k l-gap i j≤δ:=by
 choose a lo hi using fun i:ℕ => near (by positivity:0<log 2)
  (by positivity : 0 ≤ i * log 3)
 let f i:=i*log 3-a i*log 2
 obtain ⟨x,_,φ,hp,t⟩:=isCompact_Icc.tendsto_subseq (x:=f)
  (fun i => ⟨lo i,(hi i).le⟩)
 obtain ⟨n,h⟩:=Metric.cauchySeq_iff.mp t.cauchySeq δ hd
 have d:=h n le_rfl (n+1) (by omega)
 rw [Real.dist_eq,abs_lt] at d
 let i:=φ n
 let k:=φ (n+1)
 have ne:gap i (a k)≠gap k (a i):=
  mt unique (hp (Nat.lt_succ_self n)).ne
 change -δ<f i-f k∧f i-f k<δ at d
 unfold f at d
 rcases lt_or_gt_of_ne ne with l|l <;>
  refine ⟨_,_,_,_,sub_pos.mpr l, ?_⟩ <;>
  unfold gap <;> linarith only [d]
private lemma dense {δ:ℝ} (hd:0<δ) (j0:ℕ):
  ∀ᶠ x : ℝ in atTop, ∃ r s, j0 ≤ s ∧ x ≤ gap r s ∧ gap r s ≤ x+δ := by
 obtain ⟨i,j,k,l,a,b⟩:=tiny_gap hd
 let d:=gap k l-gap i j
 let N := ⌈log 2/d⌉₊
 have nz:log 2≤N*d:=(div_le_iff₀ a).mp (Nat.le_ceil _)
 let base:=N*gap i j+j0*log 2
 filter_upwards [eventually_ge_atTop base] with x hx
 obtain ⟨z,h,g⟩:=near (by positivity:0<log 2) (sub_nonneg.mpr hx)
 obtain ⟨n,u,v⟩:=near (show 0<d from a) h
 have hn:n+1≤N:=by
  exact_mod_cast (show n<N from Nat.cast_lt.mp
   (lt_of_mul_lt_mul_right (lt_of_le_of_lt (sub_nonneg.mp u) (g.trans_le nz)) a.le))
 let r:=(N-(n+1))*i+(n+1)*k
 let s:=(N-(n+1))*j+(n+1)*l+z+j0
 have eq:gap r s=base+z*log 2+(n+1:ℝ)*d:=by
  unfold r s base d gap
  push_cast [hn]
  ring
 refine ⟨r,s,Nat.le_add_left ..,?_,?_⟩ <;>
  linarith only [eq,u,v,show d≤δ from b]
private lemma overshoot {ε:ℝ} (he:0<ε) {P:ℕ → Prop} (h : ∀ᶠ k in atTop,P k):
  ∀ᶠ m:ℕ in atTop, ∃ k r:ℕ,
   P k∧(∃ i:ℕ,k=2^i)∧(∃ j:ℕ,r=3^j) ∧
   (m:ℝ)≤r*k∧(r:ℝ)*k≤(1+ε)*m:=by
 obtain ⟨n,hp⟩:=eventually_atTop.1
  ((tendsto_pow_atTop_atTop_of_one_lt (by decide:1<2)).eventually h)
 filter_upwards [eventually_gt_atTop 0,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
  (dense (log_pos (by linarith:1<1+ε)) n)] with m hm near
 obtain ⟨i,j,p,g,q⟩:=near
 have l:exp (log m)=m:=exp_log (by positivity)
 refine ⟨_,_,hp _ p,⟨_,rfl⟩,⟨i,rfl⟩,?_,?_⟩
 · push_cast
   rw [← exp_gap,← l]
   exact exp_le_exp.mpr g
 · push_cast
   rw [← exp_gap]
   apply (exp_le_exp.mpr q).trans_eq
   rw [exp_add,Function.comp_apply,l,exp_log (by positivity),mul_comm]
private structure Bridge (τ:Dial) (C:ℕ) (R:ℝ) where
 p:Port τ
 t:Port τ
 r:ℕ
 N:ℝ
 v:ℕ
 overhead:ℕ
 ε:ℝ
 power : ∃ i:ℕ,p.m=2^i
 tri : ∃ j:ℕ,r=3^j
 pos:0<ε
 tiny:ε≤τ.η
 low:(t.m:ℝ)≤(r:ℝ)*p.m
 high:(r:ℝ)*p.m≤(1+ε)*t.m
 room:(ε+1/N)*3<τ.η/exp 2000
 base:10000*exp R≤N
 cost:C≤N
 tail:1/N≤τ.η
 ternary:v*log 3+R≤N
 slack:4*N^C≤3^overhead
 source:p.n=3^v
 target:t.n=3^(r*(v+overhead))
 width:t.width≤p.width+10000*τ.η*τ.T
private lemma slack_small (C:ℕ) {x:ℝ} (hx:0<x):
  ∀ᶠ k:ℝ in atTop,slack C (k^2)≤x*k:=by
 filter_upwards [eventually_ge_atTop (10/x),eventually_ge_atTop 1,
  isLittleO_log_id_atTop.bound (by positivity:0<x/(8*(C+1)))] with k hk hk1 f
 have lg:=log_nonneg hk1
 have kp:0≤k:=by linarith
 rw [Real.norm_of_nonneg lg,id_eq,Real.norm_of_nonneg kp,
   div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at f
 rw [slack,log_pow]
 apply (Nat.ceil_lt_add_one (by positivity)).le.trans
 push_cast
 linarith only [lg,f,(div_le_iff₀ hx).mp hk]
private lemma bridge (τ:Dial) (C:ℕ) (R:ℝ):
  ∀ᶠ m in atTop, ∃ b:Bridge τ C R,b.t.m=m:=by
 have d:=τ.η_pos
 let ε:=min τ.η (τ.η/exp 2000/8)
 have he:0<ε:=by unfold ε; positivity
 have tiny:ε≤τ.η:=min_le_left ..
 have sd:Tendsto (fun k:ℕ => (k:ℝ)^2) atTop atTop:=
  (tendsto_pow_atTop (by decide:2≠0)).comp tendsto_natCast_atTop_atTop
 have large (u:ℝ):=sd.eventually (eventually_ge_atTop u)
 have pass:=(large (10000*exp R)).and ((large C).and ((large (1/ε)).and
  (tendsto_natCast_atTop_atTop.eventually ((slack_small C d).and
   ((eventually_ge_atTop τ.T).and (eventually_ge_atTop (τ.T*log 3 + |R|)))))))
 filter_upwards [overshoot he pass,
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop τ.T)] with m app hm
 obtain ⟨k,r,⟨base,cost,prec,sl,hk,top⟩,power,tri,low,high⟩:=app
 obtain ⟨p,t,rfl,pn,rfl,tn,wid⟩:=Port.pair hm hk low
  (high.trans (by gcongr)) sl
 have tail:1/(p.m:ℝ)^2≤ε:=(div_le_iff₀' (pow_pos p.pos _)).mpr ((div_le_iff₀ he).mp prec)
 refine ⟨⟨p,t,r,_,_,_,ε,power,tri,he,tiny,low,high,?_,base,cost,
  tail.trans tiny,?_,slack_width C (pow_pos p.pos _) (by norm_num),pn,tn,wid⟩,rfl⟩
 · linarith only [tail,he,show ε≤τ.η/exp 2000/8 from min_le_right ..]
 · rw [Nat.cast_mul]
   change (p.m:ℝ)*τ.T*_+_≤_
   linarith only [mul_le_mul_of_nonneg_left top p.pos.le,
    le_mul_of_one_le_left (abs_nonneg R) (τ.one.trans hk),le_abs_self R]
variable {τ:Dial} {S:Surface} {C:ℕ} {R:ℝ}
namespace Bridge
variable (b:Bridge τ C R)
private lemma twice:(b.r:ℝ)*b.p.m≤2*b.t.m:=
 b.high.trans (by gcongr; linarith [b.tiny,τ.tiny])
private lemma transport (h:Rig S C R) (w:Wave) (hL:w.L=2000)
  {x y} (room:Room (w.I x) (w.I y) w.L τ.η):
  w.B S b.t.m b.t.n τ.T x ≤
   b.r*w.B S b.p.m b.p.n τ.T y+300000*S.d*b.t.m:=by
 have rp:0<(b.r:ℝ):=by obtain ⟨j,e⟩:=b.tri; rw [e]; positivity
 obtain ⟨mass,len⟩:=(w.mild x).widen (w.mild y) τ.η_pos.le room.left_le room.right_le
 let c:=Sector.full w.e
 have rel:b.p.Relay b.t (w.I y) (w.I x) c c b.r 1:=by
  refine ⟨w.mild y,w.mild x,rp,by norm_num,?_,?_,b.width,?_,?_⟩
  · linarith only [mass,τ.η_pos]
  · linarith only [len,τ.η_pos]
  · rw [Port.vol_full,Port.vol_full,mul_one]
    exact (mul_le_of_le_one_left b.t.pos.le (by linarith [τ.η_pos])).trans b.low
  · rw [Port.vol_full,Port.vol_full]; exact b.twice
 have van:b.t.vol c=b.t.m:=b.t.vol_full w.e
 suffices b.t.bill S w.a τ.T (w.I x) c ≤
   b.r*b.p.bill S w.a τ.T (w.I y) c+300000*S.d*b.t.vol c by
  rw [van] at this
  exact this
 apply rel.transfer S w.pos τ.pos.le le_rfl (by simp)
 have np:0<b.N:=lt_of_lt_of_le (by positivity) b.base
 obtain ⟨l,r⟩:=w.spool room b.p.mp b.t.mp b.pos.le np (by rw [hL]; exact b.room)
  b.low b.high
 let g:Spool C R 3 b.p.m:={
  e:=w.e,m:=b.r,v:=b.v,b:=b.overhead
  I:=w.band b.p.m y,J:=w.band b.t.m x
  N:=b.N,prime:=Or.inr rfl,power:=b.tri,base:=b.base,cost:=b.cost
  ternary:=by intro; simpa using b.ternary
  width:=by simpa using b.slack
  left:=l,right:=r }
 intro q hq
 have slot:b.p.req w.a (w.I y) c=g.slot:=by
  rw [Port.req,b.source]; rfl
 obtain ⟨q',t,ht,en⟩:=h.raise g (slot ▸ hq)
 refine ⟨q',?_,ht,?_⟩
 · rw [Port.req,b.target]
   refine S.restamp t ⟨⟨le_rfl,le_rfl⟩,?_⟩
   change b.t.m≤b.r*b.p.m
   exact_mod_cast b.low
 rw [mul_one,van]
 apply (sub_le_iff_le_add.mp en).trans
 apply add_le_add le_rfl
 change b.r/b.N≤_
 have large:2≤(b.p.m:ℝ):=by linarith [b.p.large,τ.large]
 have count:(b.r:ℝ)≤b.t.m:=by
  linarith only [b.twice,mul_le_mul_of_nonneg_left large rp.le]
 rw [div_eq_mul_one_div,mul_comm]
 exact mul_le_mul (b.tail.trans ((le_mul_of_one_le_right τ.η_pos.le τ.one).trans
  (le_mul_of_one_le_right (mul_nonneg τ.η_pos.le τ.pos.le) S.one_le_d)))
  count rp.le (mul_nonneg (mul_nonneg τ.η_pos.le τ.pos.le) S.pos.le)
end Bridge
section
def waveCost (C : ℕ) := 300000 + 4002 * dyadicCost C
lemma waveCost_pos (C) : 0 < waveCost C := by
 have:=dyadicCost_pos C
 unfold waveCost; positivity
def Port.Smooth (p:Port τ) (S:Surface) (C:ℕ) (R:ℝ):Prop:=
 ∀ w:Wave,w.L=2000 →
    w.total S 1 p.m p.n τ.T ≤ waveCost C * S.d * R * p.m
lemma Rig.smooth (h:Rig S C R) (τ:Dial):
  ∀ᶠ m in atTop, ∃ p:Port τ,p.m=m∧p.Smooth S C R:=by
 filter_upwards [bridge τ C R] with m near
 obtain ⟨b,rfl⟩:=near
 refine ⟨b.t,rfl,fun w hw => ?_⟩
 have mid:w.total S 1 b.t.m b.t.n τ.T ≤
   b.r*w.total S 2 b.p.m b.p.n τ.T+1*(300000*S.d*b.t.m):=by
  refine integral_shift_le (by norm_num)
   (w.integral' S (by constructor <;> norm_num) τ.pos.le b.t.mp b.t.safe)
   (w.integral' S Schedule.two τ.pos.le b.p.mp b.p.safe)
   (w.nonneg S τ.pos.le _ b.p.safe) τ.η_pos.le (by linarith [τ.tiny])
   (Nat.cast_nonneg b.r) ?_
  intro x hx hi
  exact b.transport h w hw (w.next hx τ.η_pos.le (by linarith [τ.tiny]))
 have k:DyadicLimit b.p.m τ.T:=by
  intro x hx hm
  calc
   _≤x^3:=b.p.large.trans hm
   _≤exp x^3:=by gcongr; linarith [add_one_le_exp x]
   _≤_:=by rw [← exp_nat_mul,exp_le_exp]; push_cast; linarith
 have slot:=h.dyadic w b.power b.p.safe τ.pos.le k
 have C0:=dyadicCost_pos C
 have d:=S.pos
 have R0:0<R:=by linarith [h.grain]
 have L:R+w.L≤2001*R:=by linarith [h.grain]
 unfold waveCost
 linear_combination
  mid+(b.r:ℝ)*slot +
  (b.r*dyadicCost C*S.d*b.p.m)*L +
  (dyadicCost C*S.d*(2001*R))*b.twice +
  (300000*S.d*b.t.m)*h.grain
end
end CurveBSD.BSD.H.Packet
end
namespace CurveBSD.BSD.H.Packet
open Real
namespace Port
variable {τ:Dial} (p:Port τ) (S:Surface) {a:ℝ}
lemma intersection (ha:0<a) (e:Axis) {I J V:Band}
  (hi:Mild I) (hj:Mild J) (hv:Mild V)
  (l:I.a≤V.a) (r:V.b≤J.b) (va:V.a=J.a) (vb:V.b=I.b)
  (flank:J.b≤1.95*I.a):
  p.bill S a (τ.T/2) V (.full e) ≤
   p.bill S a τ.T I (.full e)+p.bill S a τ.T J (.full e)+10*S.d*p.m:=by
 let U:Band:=⟨I.a,J.b,I.pos,(l.trans_lt V.lt).trans_le r⟩
 have hu:Mild U:=⟨hi.lower,hj.upper,flank⟩
 have mass:V.mass+U.mass=I.mass+J.mass:=by
  simp only [Band.mass,U,va,vb]; ring
 have len:V.len+U.len=I.len+J.len:=by
  have formula (Z:Band):Z.len=log Z.b-log Z.a:=log_div Z.pos_b.ne' Z.pos.ne'
  simp only [formula,va,vb,U]
  ring
 let c:=Sector.full e
 let σ (Z:Band):=τ.T-Z.mass/S.d
 let ideal (Z:Band):=(p.req a Z c).U S.d
 have pm (Z):S.floor (p.req a Z c) a+σ Z=τ.T:=by
  rw [p.floor S ha]; unfold σ; ring
 have top (Z):σ Z≤τ.T:=sub_le_self _ (div_nonneg Z.mass_pos.le S.pos.le)
 have small {Z} (h:Mild Z):Z.mass/S.d≤4:=
  (div_le_self Z.mass_pos.le S.one_le_d).trans h.mass_le
 have low {Z} (h:Mild Z):τ.T/2≤σ Z:=by
  unfold σ; linarith [small h,τ.large]
 have half:=(half_pos τ.pos).le
 have nn {Z} (h:Mild Z):0≤σ Z:=half.trans (low h)
 have cancel:σ V*ideal V+σ U*ideal U ≤
   σ I*ideal I+σ J*ideal J+8*p.m:=by
  have pos (Z:Band):=mul_nonneg (div_nonneg Z.mass_pos.le S.pos.le) Z.len_pos.le
  have bound {Z} (h:Mild Z):=mul_le_mul (small h) h.len_le Z.len_pos.le (by norm_num)
  simp only [σ,ideal,p.ideal S ha,c,p.vol_full]
  linear_combination (p.m:ℝ)*pos I+(p.m:ℝ)*pos J +
   (p.m:ℝ)*bound hv+(p.m:ℝ)*bound hu -
   (τ.T*p.m)*len-(p.m*S.d*p.width/S.d)*mass
 have input {Z} (h:Mild Z) (ε:ℝ) (he:0<ε):
   ∃ x,S.feasible (p.req a Z c) x ∧
    Φ a τ.T x+σ Z*ideal Z≤p.bill S a τ.T Z c+ε:=by
  obtain ⟨x,hx,b⟩:=S.near_bill (r:=p.req a Z c) a (σ Z) p.safe he
  rw [S.cost_regular hx (p.regular ha h c),pm] at b
  exact ⟨x,hx,b.trans (add_le_add (S.bill_mono ha.le (nn h) (top Z) p.safe) le_rfl)⟩
 have vi:V.sub I:=⟨l,vb.le⟩
 have vj:V.sub J:=⟨va.ge,r⟩
 have mp:=mul_pos p.pos ha
 refine Surface.close (2+a) fun ε he => ?_
 obtain ⟨x,hx,b⟩:=input hi _ he
 obtain ⟨y,hy,g⟩:=input hj _ he
 obtain ⟨w,z,hw,hz,E,A⟩:=S.merge_band hx hy
  (V:=p.band a V) (U:=p.band a U) ((stretch_sub mp).mpr vi)
  ((stretch_sub mp).mpr vj)
  (by simp only [band,stretch_a mp]; exact le_rfl)
  (by simp only [band,stretch_b mp]; exact le_rfl)
  he
 change S.feasible (p.req a U c) z at hz
 have free:=S.cost_nonneg ha.le (nn hu) hz
 rw [S.cost_regular hz (p.regular ha hu c),pm] at free
 have wfee:=p.doubled S (c:=c) ha (nn hv) hv hw
 rw [pm,Sector.share_full,mul_one] at wfee
 have fee:=mul_le_mul_of_nonneg_right ((top V).trans p.large) S.pos.le
 apply (S.bill_mono ha.le half (low hv) p.safe).trans
 apply wfee.trans
 simp only [Φ,ideal,c] at *
 linear_combination cancel+b+g+free+2*fee+a*A-τ.T*E+8*p.m*S.one_le_d
end Port
structure Aspect where
 y:ℝ
 lt:1<y
 le:y≤1.85
def Aspect.target (Y:Aspect):Band:=⟨1,Y.y,one_pos,Y.lt⟩
lemma Aspect.mild (Y:Aspect):Mild Y.target:=by
 constructor <;> simp only [Aspect.target] <;> linarith [Y.le]
def ratio (x:ℝ):=0.5+0.001*max 0 (min x 1)
lemma ratio_eq {x} (h:x∈Set.Icc 0 1):ratio x=0.5+0.001*x:=by
 rw [ratio,min_eq_left h.2,max_eq_right h.1]
lemma ratio_low (x):0.5≤ratio x:=
 le_add_of_nonneg_right (by positivity)
lemma ratio_high (x):ratio x≤0.501:=by
 unfold ratio
 linarith [show max 0 (min x 1)≤1 from max_le zero_le_one (min_le_right ..)]
namespace Dial
variable (τ:Dial)
def lo (x):=ratio x-10*τ.η
def hi (x):=ratio x+10*τ.η
lemma lo_low (x):0.499≤τ.lo x:=by rw [lo]; linarith [ratio_low x,τ.tiny]
lemma lo_hi (x):τ.lo x≤τ.hi x:=by rw [lo,hi]; linarith [τ.η_pos]
lemma hi_low (x):0.5≤τ.hi x:=by rw [hi]; linarith [τ.η_pos,ratio_low x]
lemma hi_high (x):τ.hi x≤0.502:=by rw [hi]; linarith [ratio_high x,τ.tiny]
lemma lo_pos (x):0<τ.lo x:=by linarith [τ.lo_low x]
lemma hi_pos (x):0<τ.hi x:=by linarith [τ.hi_low x]
def source (Y:Aspect) (x:ℝ):Band where
 a:=τ.lo x
 b:=τ.hi x*Y.y
 pos:=τ.lo_pos x
 lt:=(τ.lo_hi x).trans_lt (lt_mul_of_one_lt_right (τ.hi_pos x) Y.lt)
lemma endpoint (Y:Aspect) (x):τ.hi x*Y.y≤0.93:=by
 apply (mul_le_mul (τ.hi_high x) Y.le (by linarith [Y.lt]) (by norm_num)).trans
 norm_num
lemma mild (Y:Aspect) (x):Mild (τ.source Y x):=by
 constructor <;> dsimp only [source] <;> linarith [τ.lo_low x,τ.endpoint Y x]
lemma comparable (Y:Aspect) (x):
  (τ.source Y x).mass≤(1/τ.hi x)*Y.target.mass+10000*τ.η ∧
  (τ.source Y x).len≤Y.target.len+10000*τ.η:=by
 have hp:=τ.hi_pos x
 let I:=stretch (τ.hi x) Y.target
 have left:I.a=τ.hi x:=(stretch_a hp _).trans (mul_one _)
 have right:I.b=τ.hi x*Y.y:=stretch_b hp _
 have mild:Mild I:=by
  constructor <;> simp only [left,right] <;> linarith [τ.hi_low x,τ.endpoint Y x]
 have gap:τ.hi x=τ.lo x+20*τ.η:=by rw [hi,lo]; ring
 have pos:=τ.η_pos
 have h:=mild.widen (τ.mild Y x) (show 0≤20*τ.η by positivity)
  (left.trans gap).le (by rw [right]; exact le_add_of_nonneg_right (by positivity))
 unfold I at h
 rw [stretch_mass hp,stretch_len hp] at h
 rw [div_mul_eq_mul_div,one_mul]
 constructor <;> linarith only [h,pos]
lemma waves (Y:Aspect) (e:Axis) {a} (ha:0<a):
  ∃ f g:Wave,
   f.e=e∧f.a=a∧f.L=2000 ∧
   g.e=e∧g.a=a∧g.L=2000 ∧
   ∀ x∈Set.Icc 0 1,
    let I:=f.I x
    let J:=g.I (1-x)
    let V:=τ.source Y x
    I.a≤V.a∧V.b≤J.b∧V.a=J.a∧V.b=I.b∧J.b≤1.95*I.a:=by
 have L:(1:ℝ)≤2000:=by norm_num
 have fast:1≤0.001*exp 2000:=by linarith [add_one_le_exp 2000]
 let s:=0.001*Y.y
 have sl : 0.001 ≤ s := by unfold s; linarith [Y.lt]
 have su:s≤0.00185:=by unfold s; linarith [Y.le]
 have endpoint:=τ.endpoint Y 0
 have gap:=(τ.lo_low 0).trans_lt (τ.source Y 0).lt
 change _<τ.hi 0*_ at gap
 obtain ⟨f,fe,fa,fl,hf⟩:=Wave.affine e ha L 0.49 (τ.hi 0*Y.y) s (by linarith)
  (fast.trans (mul_le_mul_of_nonneg_right sl (exp_pos _).le))
  (by linarith) (by linarith) (by linarith) (by linarith)
 have a1:=τ.lo_low 1
 have a2:=(τ.lo_hi 1).trans (τ.hi_high 1)
 obtain ⟨g,ge,ga,gl,hg⟩:=Wave.affine e ha L (τ.lo 1) 0.93 0.001 (by norm_num)
  fast (by linarith) (by linarith) (by norm_num) (by linarith)
 refine ⟨f,g,fe,fa,fl,ge,ga,gl,?_⟩
 intro x hx
 have x0:=hx.1
 have x1:=hx.2
 obtain ⟨l,r⟩:=hf x ⟨x0,by linarith⟩
 obtain ⟨b,d⟩:=hg (1-x) ⟨by linarith,by linarith⟩
 dsimp only [source]
 rw [l,r,b,d]
 have sp : 0 ≤ s := by linarith
 refine ⟨?_,?_,?_,?_,?_⟩
 · linarith only [mul_nonneg x0 sp,τ.lo_low x]
 · linarith only [x1,τ.endpoint Y x]
 · rw [lo,lo,ratio_eq hx,ratio_eq ⟨zero_le_one,le_rfl⟩]
   ring
 · rw [hi,hi,ratio_eq hx,ratio_eq ⟨le_rfl,zero_le_one⟩]
   unfold s; ring
 · linarith only [x0,mul_le_of_le_one_left sp x1,su]
end Dial
open MeasureTheory intervalIntegral
def sourceCost (C:ℕ):=waveCost C+waveCost C+10
lemma sourceCost_pos (C):0<sourceCost C:=by
 have:=waveCost_pos C
 unfold sourceCost; positivity
lemma Port.Smooth.majorant {S:Surface} {τ:Dial} {p:Port τ} {C:ℕ} {R:ℝ}
  (h:p.Smooth S C R) (hr:1≤R) (Y:Aspect) (e:Axis) {a} (ha:0<a):
  ∃ M:ℝ → ℝ,IntervalIntegrable M volume 0 1 ∧
   (∫ x in (0:ℝ)..1, M x) ≤ sourceCost C * S.d * R * p.m ∧
   ∀ x∈Set.Icc 0 1,
    p.bill S a (τ.T/2) (τ.source Y x) (.full e)≤M x:=by
 obtain ⟨f,g,fe,fa,fl,ge,ga,gl,w⟩:=τ.waves Y e ha
 let F:=f.B S p.m p.n τ.T
 let G:=g.B S p.m p.n τ.T
 have i (j:Wave):=j.integral' S (l:=1) (by constructor <;> norm_num) τ.pos.le p.mp p.safe
 have iF:IntervalIntegrable F volume 0 1:=i f
 have iG:IntervalIntegrable (fun x => G (1-x)) volume 0 1:=by
  simpa using ((i g).comp_sub_left 1).symm
 refine ⟨fun x => F x+G (1-x)+10*S.d*p.m,
  (iF.add iG).add intervalIntegrable_const, ?_, ?_⟩
 · rw [integral_add (iF.add iG) intervalIntegrable_const,integral_add iF iG,
    integral_comp_sub_left,sub_self,sub_zero,intervalIntegral.integral_const,sub_zero,one_smul]
   change f.total S 1 p.m p.n τ.T+g.total S 1 p.m p.n τ.T+_≤_
   have d:=S.pos
   unfold sourceCost
   linear_combination h f fl+h g gl+(10*S.d*p.m)*hr
 · intro x hx
   obtain ⟨l,r,va,vb,width⟩:=w x hx
   change _≤p.bill S f.a τ.T (f.I x) (.full f.e) +
    p.bill S g.a τ.T (g.I (1-x)) (.full g.e)+_
   rw [fa,ga,fe,ge]
   exact p.intersection S ha e (f.mild _) (g.mild _) (τ.mild Y x) l r va vb width
end CurveBSD.BSD.H.Packet
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology Mat Plane
open scoped Classical ENNReal
variable {I R J K:Type} [CommRing R] [NormedField K] {A B C D:Shape I}
namespace SiteMap
variable (s:SiteMap I R J K)
abbrev view:s.Sample → I:=s.σ∘s.first
abbrev shape (A:Shape I):=A.pull s.view
def mapped (a:Mat A B R):Mat (s.shape A) (s.shape B) K:=
 (s.map a).pull s.first
lemma mapped_one:s.mapped (1:Mat A A R)=1:=by
 rw [mapped,s.map_one]; rfl
lemma mapped_mm (a:Mat A B R) (b:Mat B C R):
  s.mapped ((Mat.mm a b))=(Mat.mm (s.mapped a) (s.mapped b)):=by
 rw [mapped,s.map_mm]; rfl
lemma mapped_tr (a:Mat A B R):
  s.mapped a.tr=(s.mapped a).tr:=rfl
lemma mapped_bidi (a:Mat A B R) (b:Mat C D R):
  s.mapped (bidi a b)=bidi (s.mapped a) (s.mapped b):=
 Mat.map_bidi s.ϕ (a.pull s.view) (b.pull s.view)
lemma good (j:s.Sample) (r:R):(s.hub.p j).logVal (s.ϕ r)≤0:=
 ((s.temp_base _).nonpos_iff (s.temp_pos _)).mpr (s.integral _)
lemma ok (a:Mat A B R):s.hub.OK (s.mapped a):=
 Hub.ok_of_ev (.of_forall fun _ _ _ => s.good ..)
lemma frame (e:Coords A B R):
  s.hub.Frame (s.mapped e.mat) (s.mapped e.inv):=
 ⟨⟨by rw [← s.mapped_mm,e.mat_inv,s.mapped_one],
  by rw [← s.mapped_mm,e.inv_mat,s.mapped_one]⟩,s.ok _,s.ok _⟩
def token (c:ℝ):s.Sample → K:=
 if 0<c then s.hub.cash c
 else if c<0 then (s.hub.cash (-c))⁻¹ else 1
@[simp] theorem token_zero:s.token 0=1:=by simp [token]
lemma token_neg (c):s.token (-c)=(s.token c)⁻¹:=by
 rcases lt_trichotomy 0 c with h|h|h
 · simp [token,h,h.not_gt]
 · subst c; simp
 · simp [token,h,h.not_gt]
lemma pays_token (c):s.hub.Pays (s.token c) (fun _ => c):=by
 unfold token
 split
 · exact s.hub.pays_cash _
 split
 · have h:=(s.hub.pays_cash (-c)).inv
   change s.hub.Pays _ (fun _ => - -c) at h
   simpa using h
 · have:c=0:=by linarith
   subst c
   exact s.hub.pays_one
lemma log_token (c j):(s.hub.p j).logVal (s.token c j) = ↑c:=
 s.pays_token c j
def dial (f:Score A):Mat (s.shape A) (s.shape A) K:=
 fun j => Matrix.diagonal (fun a => s.token (f (s.view j) a) j)
@[simp] theorem tr_dial (f:Score A):(s.dial f).tr=s.dial f:=by
 funext j
 exact Matrix.diagonal_transpose _
lemma mul_dial (f:Score A) {B} (m:Mat B (s.shape A) K) (j b a):
  ((Mat.mm m (s.dial f))) j b a=m j b a*s.token (f (s.view j) a) j:=
 Matrix.mul_diagonal _ _ _ _
lemma dial_mul (f:Score A) {B} (m:Mat (s.shape A) B K) (j a b):
  ((Mat.mm (s.dial f) m)) j a b=s.token (f (s.view j) a) j*m j a b:=
 Matrix.diagonal_mul _ _ _ _
@[simp] theorem dial_zero:s.dial (0:Score A)=1:=by
 apply Mat.ext; intro j a b; simp [dial,Matrix.diagonal_apply,Matrix.one_apply]
lemma dial_concat (f:Score A) (g:Score B):
  s.dial (f.concat g)=bidi (s.dial f) (s.dial g):=by
 apply Mat.ext; intro j x y
 cases x <;> cases y <;> simp [dial,Matrix.diagonal_apply]
 · rename_i x y
   change _=s.dial f j x y
   rw [dial,Matrix.diagonal_apply]
   exact if_congr Sum.inl.inj_iff rfl rfl
 · rfl
 · rfl
 · rename_i x y
   change _=s.dial g j x y
   rw [dial,Matrix.diagonal_apply]
   exact if_congr Sum.inr.inj_iff rfl rfl
lemma dial_cancel (f:Score A):(Mat.mm (s.dial f) (s.dial (-f)))=1:=by
 apply Mat.ext; intro j a b
 rw [mul_dial,Score.neg_apply,token_neg]
 simp only [dial,Matrix.diagonal_apply,Pi.inv_apply,Mat.one_apply,Matrix.one_apply]
 split
 · subst b; exact mul_inv_cancel₀ ((s.pays_token _).ne_zero j)
 · simp
lemma limited_dial (f:Score A):s.hub.Limited (s.dial f):=by
 obtain ⟨c,h⟩:=f.bound
 refine ⟨c,(Hub.bound_iff _).mpr (Hub.ok_of_ev (.of_forall fun j x y => ?_))⟩
 change (s.hub.p j).logVal (s.hub.cash (-c) j*s.dial f j x y)≤0
 rw [dial,Matrix.diagonal_apply]
 split
 · rw [LogVal.map_mul,s.log_token,show (s.hub.p j).logVal (s.hub.cash (-c) j) = ↑(-c) from
    s.hub.pays_cash _ _,
    ← WithBot.coe_add,← WithBot.coe_zero,WithBot.coe_le_coe]
   linarith [(abs_le.mp (h (s.view j) x)).2]
 · simp
lemma basis_dial (f:Score A):s.hub.Basis (s.dial f) (s.dial (-f)):=
 ⟨⟨s.dial_cancel _,by simpa using s.dial_cancel (-f)⟩,s.limited_dial _,s.limited_dial _⟩
def chart (e:Coords A B R) (f:Score B):Plane s.hub (s.shape A):=
 act ((Mat.mm (s.mapped e.mat) (s.dial f))) (base s.hub _)
lemma chart_zero (e:Coords A B R):s.chart e 0=base s.hub (s.shape A):=by
 rw [chart,dial_zero,mm_one,(s.frame e).act_base]
lemma chart_mul (d:Coords A C R) (e:Coords C B R) (f:Score B):
  s.chart (d.mul e) f=act (s.mapped d.mat) (s.chart e f):=by
 rw [chart,chart,Coords.mat_mul,s.mapped_mm,act_act,mm_assoc]
lemma chart_bidi (d:Coords A B R) (e:Coords C D R) (f:Score B) (g:Score D):
  s.chart (d.bidi e) (f.concat g)=(s.chart d f).sum (s.chart e g):=by
 rw [chart,chart,chart,Coords.mat_bidi,mapped_bidi,dial_concat,bidi_mm,← bidi_sum,
  sum_base]
 rfl
lemma chart_opp (e:Coords A B R) (f:Score B)
  {g} (hg:Lot.Fits g (s.shape A)) (a:Axis):
  Opp a g (s.chart e f) (s.chart e.dual (-f)):=by
 have b:=(s.frame e).basis.mm (s.basis_dial f)
 have h:=(Opp.origin (e:=a) (b.symm.fits hg)).basis b
 rwa [tr_mm,tr_dial,← mapped_tr] at h
lemma chart_le {d:Coords A B R} {f:Score B} {e:Coords A C R} {g:Score C}
  (h : s.Carries d f e g) : s.chart d f ≤ s.chart e g := by
 have b:=(s.frame e).basis.mm (s.basis_dial g)
 rw [chart,chart, ← b.symm.act_le,act_act,act_base_le,mm_assoc,
  ← mm_assoc (s.mapped e.inv),← s.mapped_mm]
 apply Hub.ok_of_ev
 filter_upwards [s.outer.eventually h] with i hi c a
 have hm:(s.hub.p i).logVal (s.mapped ((Mat.mm e.inv d.mat)) i c a) ≤
   ↑(g (s.view i) c-f (s.view i) a):=by
  refine ((s.temp_base i.1).le_iff (s.temp_pos i.1)).mpr ?_
  rw [mul_comm]
  exact hi c a
 rw [dial_mul,mul_dial,LogVal.map_mul,LogVal.map_mul,s.log_token,s.log_token,Score.neg_apply]
 refine (add_le_add le_rfl (add_le_add hm le_rfl)).trans ?_
 rw [← WithBot.coe_add (g (s.view i) c-_),sub_add_cancel,← WithBot.coe_add]
 simp
def Reads (x:Scroll (A.pull s.σ) K) (p:Plane s.hub (s.shape A)):Prop:=
 ∃ X:s.Ticket (A.pull s.σ),X.Prints x∧X.plane=p
variable {s} {x y:Scroll (A.pull s.σ) K} {p q:Plane s.hub (s.shape A)}
lemma exists_reads (h:s.Near x) : ∃ p,s.Reads x p:=by
 obtain ⟨_,e⟩:=Setup.Ticket.exists_prints h
 exact ⟨_,_,e,rfl⟩
lemma Reads.congr (h:s.Reads x p) (e : ∀ᶠ j in s.u,x j=y j):s.Reads y p:=by
 obtain ⟨_,hx,rfl⟩:=h
 refine ⟨_,?_,rfl⟩
 filter_upwards [hx,e] with _ a b using a.trans b
lemma Reads.quote (h:s.Reads x p) (k:s.Reads y q) {d} (hd:0<d):
  s.quote y x d=(d:EReal)*ENNReal.log (rate (rev s.e) (s.shape A).card d p q):=by
 obtain ⟨_,hx,rfl⟩:=h
 obtain ⟨_,hy,rfl⟩:=k
 exact hx.quote hy hd
lemma Reads.act (h:s.Reads x p) (a:Mat B A R):
  s.Reads (x.act (s.map a)) (act (s.mapped a) p):=by
 obtain ⟨X,hx,rfl⟩:=h
 exact ⟨_,hx.act _,X.plane_act _⟩
lemma Reads.shift (h:s.Reads x p) (c):
  s.Reads (x.shift (fun j => s.L j*c)) (shift c p):=by
 obtain ⟨X,hx,rfl⟩:=h
 exact ⟨_,hx.shift _,X.plane_shift _⟩
lemma Reads.tensor (h:s.Reads x p) {z:Scroll (B.pull s.σ) K} {r}
  (k:s.Reads z r):s.Reads (A:=A*B) (x.tensor z) (p.ten r):=by
 obtain ⟨X,hx,rfl⟩:=h
 obtain ⟨Y,hz,rfl⟩:=k
 exact ⟨_,hx.tensor hz,X.plane_tensor Y⟩
section
variable (s) (e:Coords A B R) (f:Score B) (hb : ∀ i,0<B.card i)
private abbrev tableLeaf (j):Leaf Base K ((A.pull s.σ) j) where
 col:=B (s.σ j)
 ne:=Fintype.card_pos_iff.mp (hb _)
 L:=Layout.leg 0 (f (s.σ j))
 a:=s.map e.mat j
private abbrev tableTicket:s.Ticket (A.pull s.σ) where
 page:=s.tableLeaf e f hb
 close _ he := .of_forall fun _ =>
  Format.leg_on (subset_tube _ he.le (Set.mem_singleton 0)) _
 cut i:=s.tableLeaf e f hb i.1
 capture j:=by
  have:Finite (s.tableLeaf e f hb j).col:=inferInstanceAs (Finite (B (s.σ j)))
  exact .refl _
 ft:=(s.shape B).finite
 payment i b:=s.token (f (s.view i) b) i
 funded i:=⟨Format.Local.sep (p:=0) (by intro _ _ h; rw [h rfl]),fun _ => s.log_token ..⟩
include hb in
private lemma table_read:s.Reads (s.table e f) (s.chart e f):=by
 let X:=s.tableTicket e f hb
 refine ⟨X,.of_forall (fun j => ?_),?_⟩
 · change Factor.map (s.place j)
    (Factor.of (.leg 0 (fun b => s.L j*f (s.σ j) b)) (s.map e.mat j))=_
   erw [Factor.map_of,Layout.map_leg,s.place_zero] <;> rfl
 let F:Col s.hub (s.shape B):=X.col
 have em:X.mat=(Mat.mm (s.mapped e.mat) (s.dial f)):=by
  apply Mat.ext; intro i a b; exact (s.mul_dial f (s.mapped e.mat) i a b).symm
 have u:F.Free (s.hub.here (s.shape B)) 1:=by
  rw [← Mat.graph_id]
  exact Col.of_inlay (s.hub.here_inlay (s.shape B))
 have v:(s.hub.here (s.shape B)).Free F 1:=by simpa using u.tr
 rw [Setup.Ticket.plane,em,chart,act_base]
 exact le_antisymm (span_le.mpr ⟨_,v,mm_one _⟩) (span_le.mpr ⟨_,u,mm_one _⟩)
lemma reads_table [CharZero R] (ha : ∀ i,0<A.card i):
  s.Reads (s.table e f) (s.chart e f):=
 table_read _ _ _ (fun i => e.card i ▸ ha i)
lemma reads_origin (ha : ∀ i,0<A.card i):
  s.Reads (Scroll.origin (A.pull s.σ)) (base s.hub _):=by
 rw [← table_refl_zero,← s.chart_zero (.refl A R)]
 exact table_read _ _ _ ha
end
private lemma Reads.finite_iff (h:s.Reads x p) (k:s.Reads y q) {d} (hd:0<d):
  s.quote y x d≠⊤ ↔ rate (rev s.e) (s.shape A).card d p q ≠ ∞ := by
 rw [h.quote k hd,EReal.mul_ne_top]
 simp [hd.le,hd.not_ge]
private lemma Reads.zero_iff (h:s.Reads x p) (k:s.Reads y q) {d} (hd:0<d):
  s.quote y x d=0 ↔ rate (rev s.e) (s.shape A).card d p q=1:=by
 rw [h.quote k hd,mul_eq_zero,or_iff_right (by simp [hd.ne']),← ENNReal.log_one]
 exact ENNReal.logHomeomorph.injective.eq_iff
variable (ha : ∀ i,0<A.card i) {g:Lot s.Sample}
variable (hp:0<g.size s.hub (s.shape A))
include ha hp
lemma Reads.opp (h:s.Reads x p) (k:s.Reads y q)
  (hg:g.Fits (s.shape A)) (i:s.Pair y x):
  Opp (rev s.e) g p q:=by
 have o:=s.reads_origin ha
 refine ⟨⟨hg,fun hd => ?_⟩,⟨hg,fun hd => ?_⟩,fun hd => ?_⟩
 · rw [rate_size hd hg hp]
   exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((h.finite_iff o hd).mp (i.right _ hd))
 · rw [rate_rev hd,rate_size hd hg hp]
   exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((o.finite_iff k hd).mp (i.left _ hd))
 · rw [Q,rate_size hd hg hp,(h.zero_iff k hd).mp (i.paired _ hd),mul_one,
    ENNReal.toReal_ofReal hp.le]
lemma Reads.pair (h:s.Reads x p) (k:s.Reads y q)
  (hx:s.Near x) (hy:s.Near y)
  (i:Opp (rev s.e) g p q):s.Pair y x:=by
 have o:=s.reads_origin ha
 refine ⟨hy,hx,fun d hd => (h.zero_iff k hd).mpr ?_,
  fun _ hd => (o.finite_iff k hd).mpr ((Good.origin i.fits).finite_row i.right hd hp),
  fun _ hd => (h.finite_iff o hd).mpr (i.left.finite_row (.origin i.fits) hd hp)⟩
 have e:=i.one hp hd
 unfold Row.R at e
 rw [← ENNReal.ofReal_toReal (i.left.finite_row i.right hd hp),e,ENNReal.ofReal_one]
lemma Reads.aligned (h:s.Reads x p) (hg:g.Fits (s.shape A)) (i:s.Aligned x):
  Aligned (rev s.e) g p:=by
 obtain ⟨_,k⟩:=i
 obtain ⟨_,y⟩:=exists_reads k.near_left
 exact (h.opp ha hp y hg k).aligned
end SiteMap
end CurveBSD.BSD.H.Row
end
namespace CurveBSD.BSD.H.Row
open Flat Mat
open scoped Classical ENNReal
variable {J K I:Type} [Field K] {m:Hub J K}
 {A B C D A' B' C' D':Shape J}
namespace Pulse
variable (r:Pulse m) (F:Col m A) (G:Col m B) (H:Col m C) (L:Col m D)
def oldResidual (x:Mat A B K) (b:Mat C B K) (c:Mat A D K):ℝ:=
 r.val (F.sum H) (G.sum L) (block x c b 0)-r.val H G b-r.val F L c
variable {r}
variable {F G H L}
variable (t:r.Tune I)
namespace Tune
variable {x y:I → Mat A B K}
lemma budget (hx:r.Sound F G x) {a b}
  (ha:H.Free F a) (hb:G.Free L b)
  {z} (h : ∀ i,(Mat.mm a ((Mat.mm (x i) b)))=z i):
  t.price H L z≤t.price F G x:=by
 rw [← funext h]; exact t.mono hx ha hb
lemma add (hx:r.Sound F G x) (hy:r.Sound F G y):
  t.price F G (x+y)≤t.price F G x+t.price F G y:=by
 rw [← t.bidi hx hy]
 exact t.budget (hx.bidi hy) (F.free_one.cols F.free_one) (G.free_one.rows G.free_one) (by simp)
@[simp] theorem zero:t.price F G 0=0:=by
 have h:=t.tri (r.sound_zero F G) F.free_one G.free_one F.free_one G.free_one (by simp)
 simp [← Pi.zero_def] at h
 exact le_antisymm h (t.nonneg ..)
lemma price_smul (hx:r.Sound F G x) {a v} (h:m.Pays a (fun _ => v)):
  t.price F G (a•x)=Real.exp (v/r.d)*t.price F G x:=by
 have hy:=(r.finite_unit.smul h)
 have k:=t.cross hy hx
 rw [val_smul _ _ _ h,val_unit,mul_one] at k
 rw [← k]
 apply le_antisymm
 · refine t.budget (hy.cross hx) (F.free_unitL _) (G.free_unitL _).tr (fun i => ?_)
   rw [← mm_assoc,smul_kron,mm_smul,Reindex.unitL_nat]; simp
 · refine t.budget (hx.smul h) (F.free_unitL _).tr (G.free_unitL _) (fun i => ?_)
   rw [Pi.smul_apply,smul_mm,← Reindex.unitL_nat]
   simp
def residual (t:r.Tune I) (F:Col m A) (G:Col m B) (H:Col m C) (L:Col m D)
  (x:I → Mat A B K) (b:I → Mat C B K) (c:I → Mat A D K):ℝ:=
 t.price (F.sum H) (G.sum L) (fun i => block (x i) (c i) (b i) 0)
  - t.price H G b-t.price F L c
variable {b:I → Mat C B K} {c:I → Mat A D K}
lemma residual_nonneg (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c):
  0≤t.residual F G H L x b c:=by
 have h:=t.tri (hx.block hc hb (r.sound_zero ..))
  (F.free_fst _) (G.free_inr _) (F.free_snd _) (G.free_inl _) (by simp)
 simpa only [residual,sub_nonneg,le_sub_iff_add_le] using (by simpa using h)
lemma residual_zero_le (hb:r.Sound H G b) (hc:r.Sound F L c):
  t.residual F G H L 0 b c≤0:=by
 rw [residual,sub_nonpos,sub_le_iff_le_add,← t.bidi hc hb]
 refine t.budget (hc.bidi hb) (Col.free_one _)
  ((G.free_snd L).rows (G.free_fst L)) (fun i => ?_)
 apply ext_rows <;> apply ext_cols <;> simp
lemma residual_le (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c):
  t.residual F G H L x b c≤t.price F G x:=by
 have k:=t.add ((hx.right (G.free_fst L)).left (F.free_inl H))
  ((r.sound_zero F G (I:=I)).block hc hb (r.sound_zero ..))
 have j:=t.mono hx (F.free_inl H) (G.free_fst L)
 have z:=t.residual_zero_le hb hc
 have e:
   (fun i => block (x i) (c i) (b i) 0) =
   (fun i => (Mat.mm (inl A C K) ((Mat.mm (x i) (fst B D K))))) +
    (fun i => block ((0:I → Mat A B K) i) (c i) (b i) 0):=by
  funext i; apply ext_rows <;> apply ext_cols <;> simp
 simp only [residual,Pi.zero_apply] at z k e ⊢
 rw [e]
 linarith
variable {F':Col m A'} {G':Col m B'} {H':Col m C'} {L':Col m D'}
  {x':I → Mat A' B' K} {b':I → Mat C' B' K} {c':I → Mat A' D' K}
lemma fork (hx:r.Sound F G x) (hx':r.Sound F' G' x')
  {s w u v s' w' u' v'}
  (hs:H.Free F s) (hw:G.Free L w)
  (hu:H'.Free F u) (hv:G.Free L' v)
  (hs':H.Free F' s') (hw':G'.Free L w')
  (hu':H'.Free F' u') (hv':G'.Free L' v')
  {p q} (hp : ∀ i,(Mat.mm s ((Mat.mm (x i) w)))+(Mat.mm s' ((Mat.mm (x' i) w')))=p i)
  (hq : ∀ i,(Mat.mm u ((Mat.mm (x i) v)))+(Mat.mm u' ((Mat.mm (x' i) v')))=q i)
  (hz : ∀ i,(Mat.mm u ((Mat.mm (x i) w)))+(Mat.mm u' ((Mat.mm (x' i) w')))=0):
  t.price H L p+t.price H' L' q≤t.price F G x+t.price F' G' x':=by
 rw [← t.bidi hx hx']
 simpa [hp,hq] using t.tri (hx.bidi hx')
  (hs.cols hs') (hw.rows hw') (hu.cols hu') (hv.rows hv') (by simp [hz])
lemma post (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c)
  (hc':r.Sound F' L' c')
  {p q} (hp:F'.Free F p) (hq:L'.Free L q)
  (e : ∀ i,(Mat.mm p (c i))=(Mat.mm (c' i) q)):
  t.residual F' G H L' (fun i => (Mat.mm p (x i))) b c'≤t.residual F G H L x b c:=by
 unfold residual
 suffices t.price F L c +
   t.price (F'.sum H) (G.sum L') (fun i => block ((Mat.mm p (x i))) (c' i) (b i) 0) ≤
   t.price (F.sum H) (G.sum L) (fun i => block (x i) (c i) (b i) 0) +
    t.price F' L' c' by linarith
 refine t.fork (hx.block hc hb (r.sound_zero ..)) hc'
  (F.free_fst H) (G.free_inr L) (hp.bidi H.free_one)
  ((G.free_inl L).mm (G.free_fst L'))
  (Col.free_zero ..) hq.neg (F'.free_inl H) (G.free_snd L') ?_ ?_ ?_
 · simp
 · intro; apply ext_rows <;> apply ext_cols <;> simp
 · intro; apply ext_rows <;> simp [e]
lemma pre (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c)
  (hb':r.Sound H' G' b')
  {p q} (hp:G.Free G' p) (hq:H.Free H' q)
  (e : ∀ i,(Mat.mm (b i) p)=(Mat.mm q (b' i))):
  t.residual F G' H' L (fun i => (Mat.mm (x i) p)) b' c≤t.residual F G H L x b c:=by
 unfold residual
 suffices
   t.price (F.sum H') (G'.sum L) (fun i => block ((Mat.mm (x i) p)) (c i) (b' i) 0)+t.price H G b ≤
   t.price (F.sum H) (G.sum L) (fun i => block (x i) (c i) (b i) 0) +
    t.price H' G' b' by linarith
 refine t.fork (hx.block hc hb (r.sound_zero ..)) hb'
  ((F.free_inl H').mm (F.free_fst H)) (hp.bidi L.free_one)
  (F.free_snd H) (G.free_inl L)
  (F.free_inr H') (G'.free_fst L) hq.neg (Col.free_zero ..) ?_ ?_ ?_
 · intro; apply ext_rows <;> apply ext_cols <;> simp
 · simp
 · intro; apply ext_cols <;> simp [e]
lemma compress (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c)
  (hb':r.Sound H' G' b') (hc':r.Sound F' L' c')
  {p q u v} (hp:F'.Free F p) (hq:G.Free G' q)
  (hu:H.Free H' u) (hv:L'.Free L v)
  (h : ∀ i,(Mat.mm (b i) q)=(Mat.mm u (b' i))) (g : ∀ i,(Mat.mm p (c i))=(Mat.mm (c' i) v))
  (e : ∀ i,(Mat.mm p ((Mat.mm (x i) q)))=x' i):
  t.residual F' G' H' L' x' b' c'≤t.residual F G H L x b c:=by
 rw [← funext e]
 exact (t.post (hx.right hq) hb' hc hc' hp hv g).trans (t.pre hx hb hc hb' hq hu h)
lemma residual_bidi (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c)
  (hx':r.Sound F' G' x') (hb':r.Sound H' G' b') (hc':r.Sound F' L' c'):
  t.residual (F.sum F') (G.sum G') (H.sum H') (L.sum L')
    (fun i => Mat.bidi (x i) (x' i)) (fun i => Mat.bidi (b i) (b' i))
    (fun i => Mat.bidi (c i) (c' i)) =
   t.residual F G H L x b c+t.residual F' G' H' L' x' b' c':=by
 unfold residual
 rw [t.bidi hb hb',t.bidi hc hc',sub_add_sub_comm,sub_add_sub_comm]
 congr 2
 have k:=hx.block hc hb (r.sound_zero ..)
 have k':=hx'.block hc' hb' (r.sound_zero ..)
 refine Eq.trans ?_ (t.bidi k k')
 apply le_antisymm
 · exact t.budget (k.bidi k') (Col.free_inter ..) (Col.free_inter ..)
    (by simp [inter_block])
 · exact t.budget ((hx.bidi hx').block (hc.bidi hc') (hb.bidi hb') (r.sound_zero ..))
    (Col.free_inter ..) (Col.free_inter ..)
    (fun _ => sandwichBack _ _ inter_inter inter_inter (by simp [inter_block]))
lemma residual_add (hx:r.Sound F G x) (hy:r.Sound F G y)
  (hb:r.Sound H G b) (hc:r.Sound F L c):
  t.residual F G H L (x+y) b c ≤
   t.residual F G H L x b c+t.residual F G H L y b c:=by
 rw [← t.residual_bidi hx hb hc hy hb hc]
 refine t.compress (hx.bidi hy) (hb.bidi hb) (hc.bidi hc) hb hc
  (F.free_one.cols F.free_one) (G.free_one.rows G.free_one)
  (H.free_one.rows H.free_one) (L.free_one.cols L.free_one) ?_ ?_ ?_
 · simp [rows_mm]
 · simp [mm_cols]
 · simp
lemma residual_cross {X:Mat A B K} {U:Mat C B K} {V:Mat A D K}
  (hx:r.FiniteBid F G X) (hb:r.FiniteBid H G U) (hc:r.FiniteBid F L V)
  (hy:r.Sound F' G' x'):
  t.residual (F.prod F') (G.prod G') (H.prod F') (L.prod G')
   (fun i => (Mat.kron X (x' i))) (fun i => (Mat.kron U (x' i))) (fun i => (Mat.kron V (x' i))) =
   r.oldResidual F G H L X U V*t.price F' G' x':=by
 have k:=hx.block hc hb (r.finite_zero ..)
 unfold residual oldResidual
 rw [t.cross hb hy,t.cross hc hy,sub_mul,sub_mul,← t.cross k hy]
 congr 2
 have h i:
   (Mat.mm (splitR _ _ _ K) ((Mat.mm ((Mat.kron (block X V U 0) (x' i))) ((splitR _ _ _ K).tr)))) =
    block ((Mat.kron X (x' i))) ((Mat.kron V (x' i))) ((Mat.kron U (x' i))) 0:=by simp [splitR_block]
 exact (t.budget (k.cross hy) (Col.free_splitR ..) (Col.free_splitR ..).tr h).antisymm
  (t.budget ((hx.cross hy).block (hc.cross hy) (hb.cross hy) (r.sound_zero ..))
   (Col.free_splitR ..).tr (Col.free_splitR ..)
   (fun i => sandwichBack _ _ (splitR_cancel ..) (splitR_cancel ..) (h i)))
end Tune
end Pulse
end CurveBSD.BSD.H.Row
section
open Filter
namespace CurveBSD.BSD.H.Row
open Mat Filter Topology
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {A B C D A' B' C' D':Shape J} {F:Col m A} {G:Col m B}
 {H:Col m C} {L:Col m D}
namespace Col
def Within (F:Col m A) (G:Col m B) (x:Mat A B K) (w:ℝ):Prop:=
 ∀ ⦃a v⦄,m.Pays a (fun _ => v) → v≤w → F.Free G (a•x)
def Bdd (F:Col m A) (G:Col m B) (x:Mat A B K):Prop:=
 ∃ w,F.Within G x w
variable {x y:Mat A B K}
lemma Free.within (h:F.Free G x):F.Within G x 0:=
 fun _ _ ha k => h.smul (ha.small (fun _ => k))
lemma Free.bdd (h:F.Free G x):F.Bdd G x:=⟨_,h.within⟩
namespace Bdd
lemma add (h:F.Bdd G x) (g:F.Bdd G y):F.Bdd G (x+y):=by
 obtain ⟨u,h⟩:=h
 obtain ⟨v,g⟩:=g
 refine ⟨min u v,fun _ _ ha k => ?_⟩
 rw [smul_add]
 obtain ⟨p,q⟩:=le_min_iff.mp k
 exact (h ha p).add (g ha q)
lemma neg (h:F.Bdd G x):F.Bdd G (-x):=by
 obtain ⟨u,h⟩:=h
 exact ⟨u,fun _ _ ha k => by rw [smul_neg]; exact (h ha k).neg⟩
lemma smul (h:F.Bdd G x) {a v} (ha:m.Pays a (fun _ => v)):
  F.Bdd G (a•x):=by
 obtain ⟨u,h⟩:=h
 exact ⟨u-v,fun _ w hb k => by rw [← mul_smul]; exact h (hb.mul ha) (le_sub_iff_add_le.mp k)⟩
lemma wrap (h:F.Bdd G x) {a b} (ha:H.Free F a) (hb:G.Free L b):
  H.Bdd L ((Mat.mm a (Mat.mm x b))):=by
 obtain ⟨w,h⟩:=h
 exact ⟨_,fun _ _ hs k => by rw [← mm_smul, ← smul_mm]; exact ha.mm ((h hs k).mm hb)⟩
lemma after (h:F.Bdd G x) (H:Col m C):
  (H.prod F).Bdd (H.prod G) ((Mat.kron 1 x)):=by
 obtain ⟨w,h⟩:=h
 exact ⟨_,fun _ _ hs k => by rw [← kron_smul]; exact H.free_one.kron (h hs k)⟩
lemma inverse {x:Mat A A K} (h:F.Bdd F x) (k:(Mat.mm x x)=0) (s:ℝ):
  ∃ y,F.Bdd F y∧(Mat.mm (x+m.cash s•1) y)=1∧(Mat.mm y (x+m.cash s•1))=1:=by
 have p:=m.pays_cash s
 have p':m.Pays (m.cash s)⁻¹ (fun _ => -s):=p.inv
 let z:=(m.cash s)⁻¹•x
 have kz:(Mat.mm z z)=0:=by simp [z,k]
 refine ⟨(m.cash s)⁻¹•(-z+1),((h.smul p').neg.add F.free_one.bdd).smul p', ?_⟩
 rw [show x+m.cash s•1=m.cash s•(z+1) by
  rw [smul_add, ← mul_smul,p.mul_inv,one_smul]]
 constructor
 · rw [smul_mm,mm_smul, ← mul_smul,p.mul_inv]; simp [kz]
 · rw [smul_mm,mm_smul, ← mul_smul,p.inv_mul]; simp [kz]
end Bdd
end Col
namespace Pulse.Tune
variable (t:r.Tune I)
def step (t:r.Tune I) (F:Col m A) (G:Col m B) (H:Col m C) (L:Col m D)
  (x:I → Mat A B K) (b:I → Mat C B K) (c:I → Mat A D K) (s:ℝ):=
 t.residual F G H L x (m.cash s•b) (m.cash s•c)
def depth (t:r.Tune I) (F:Col m A) (G:Col m B) (H:Col m C) (L:Col m D)
  (x:I → Mat A B K) (b:I → Mat C B K) (c:I → Mat A D K):=
 ⨅ s,t.step F G H L x b c s
variable {F':Col m A'} {G':Col m B'} {H':Col m C'} {L':Col m D'}
 {x y:I → Mat A B K} {b:I → Mat C B K} {c:I → Mat A D K}
 {x':I → Mat A' B' K} {b':I → Mat C' B' K} {c':I → Mat A' D' K}
lemma step_compress (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c)
  (hb':r.Sound H' G' b') (hc':r.Sound F' L' c')
  {p q u v} (hp:F'.Free F p) (hq:G.Free G' q)
  {l k} (hu:H.Within H' u l) (hv:L'.Within L v k)
  (h : ∀ i,(Mat.mm (b i) q)=(Mat.mm u (b' i))) (g : ∀ i,(Mat.mm p (c i))=(Mat.mm (c' i) v))
  (e : ∀ i,(Mat.mm p ((Mat.mm (x i) q)))=x' i)
  {s s':ℝ} (hl:s-s'≤l) (hk:s-s'≤k):
  t.step F' G' H' L' x' b' c' s'≤t.step F G H L x b c s:=by
 have hcsh:=m.pays_cash s'
 have hm:m.Pays (m.cash s*(m.cash s')⁻¹) (fun _ => s-s'):=(m.pays_cash s).mul hcsh.inv
 refine t.compress hx (hb.cash _) (hc.cash _) (hb'.cash _) (hc'.cash _)
  hp hq (hu hm hl) (hv hm hk) ?_ ?_ e
 · intro i
   rw [Pi.smul_apply,Pi.smul_apply,smul_mm,h,smul_mm,mm_smul,
    ← mul_smul,mul_assoc,hcsh.inv_mul,mul_one]
 · intro i
   rw [Pi.smul_apply,Pi.smul_apply,mm_smul,g,mm_smul,smul_mm,
    ← mul_smul,mul_assoc,hcsh.inv_mul,mul_one]
lemma tendsto_depth (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c):
  Tendsto (t.step F G H L x b c) atTop (𝓝 (t.depth F G H L x b c)):=by
 apply tendsto_atTop_ciInf
 · intro s s' h
   exact t.step_compress hx hb hc hb hc F.free_one G.free_one H.free_one.within L.free_one.within
    (by simp) (by simp) (by simp) (sub_nonpos.mpr h) (sub_nonpos.mpr h)
 · exact ⟨0,Set.forall_mem_range.mpr fun _ => t.residual_nonneg hx (hb.cash _) (hc.cash _)⟩
lemma depth_compress (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c)
  (hb':r.Sound H' G' b') (hc':r.Sound F' L' c')
  {p q u v} (hp:F'.Free F p) (hq:G.Free G' q)
  (hu:H.Bdd H' u) (hv:L'.Bdd L v)
  (h : ∀ i,(Mat.mm (b i) q)=(Mat.mm u (b' i))) (g : ∀ i,(Mat.mm p (c i))=(Mat.mm (c' i) v))
  (e : ∀ i,(Mat.mm p ((Mat.mm (x i) q)))=x' i):
  t.depth F' G' H' L' x' b' c'≤t.depth F G H L x b c:=by
 have hx':r.Sound F' G' x':=by rw [← funext e]; exact (hx.right hq).left hp
 obtain ⟨l,hu⟩:=hu
 obtain ⟨k,hv⟩:=hv
 have ht:Tendsto (fun s => s-min l k) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_id
 refine le_of_tendsto_of_tendsto' ((t.tendsto_depth hx' hb' hc').comp ht)
  (t.tendsto_depth hx hb hc) (fun s => ?_)
 exact t.step_compress hx hb hc hb' hc' hp hq hu hv h g e (by simp) (by simp)
lemma depth_le (hx:r.Sound F G x) (hb:r.Sound H G b) (hc:r.Sound F L c):
  t.depth F G H L x b c≤t.price F G x:=
 le_of_tendsto' (t.tendsto_depth hx hb hc) fun _ => t.residual_le hx (hb.cash _) (hc.cash _)
lemma depth_add (hx:r.Sound F G x) (hy:r.Sound F G y)
  (hb:r.Sound H G b) (hc:r.Sound F L c):
  t.depth F G H L (x+y) b c≤t.depth F G H L x b c+t.depth F G H L y b c:=
 le_of_tendsto_of_tendsto' (t.tendsto_depth (hx.add hy) hb hc)
  ((t.tendsto_depth hx hb hc).add (t.tendsto_depth hy hb hc))
  fun _ => t.residual_add hx hy (hb.cash _) (hc.cash _)
lemma price_neg (hx:r.Sound F G x):t.price F G (-x)=t.price F G x:=by
 apply le_antisymm
 · exact t.budget hx F.free_one.neg G.free_one (by simp)
 · exact t.budget hx.neg F.free_one.neg G.free_one (by simp)
lemma perturb (f:(I → Mat A B K) → ℝ)
  (hf : ∀ ⦃x y⦄,r.Sound F G x → r.Sound F G y → f (x+y)≤f x+t.price F G y)
  (hx:r.Sound F G x) (hy:r.Sound F G y):
  Tendsto (fun s => f (x+m.cash s•y)) atBot (𝓝 (f x)):=by
 have h:Tendsto (fun s => t.price F G (m.cash s•y)) atBot (𝓝 0):=by
  simp_rw [t.price_smul hy (m.pays_cash _)]
  simpa using (Real.tendsto_exp_atBot.comp
   (tendsto_id.atBot_div_const r.pos)).mul_const (t.price F G y)
 rw [tendsto_iff_norm_sub_tendsto_zero]
 refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h
 rw [Real.norm_eq_abs,abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
 exact ⟨hf hx (hy.cash _),by
  simpa [t.price_neg (hy.cash s)] using hf (hx.add (hy.cash s)) (hy.cash s).neg⟩
lemma price_tendsto (hx:r.Sound F G x) (hy:r.Sound F G y):
  Tendsto (fun s => t.price F G (x+m.cash s•y)) atBot (𝓝 (t.price F G x)):=
 t.perturb _ (fun _ _ => t.add) hx hy
lemma depth_tendsto (hx:r.Sound F G x) (hy:r.Sound F G y)
  (hb:r.Sound H G b) (hc:r.Sound F L c):
  Tendsto (fun s => t.depth F G H L (x+m.cash s•y) b c) atBot
   (𝓝 (t.depth F G H L x b c)):=
 t.perturb (fun z => t.depth F G H L z b c) (fun _ _ h g => (t.depth_add h g hb hc).trans
  (add_le_add le_rfl (t.depth_le g hb hc))) hx hy
end Pulse.Tune
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Mat Filter Topology
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
namespace Pulse
structure Pen (r:Pulse m) (I:Type) where
 {A:Shape J}
 {B:Shape J}
 F:Col m A
 G:Col m B
 x:I → Mat A B K
 ok:r.Sound F G x
def Pen.Arrow (X Y:Pen r I) (f:I → Mat Y.A X.B K):Prop:=
 r.Sound Y.F X.G f ∧ ∃ a b,
  Y.F.Bdd X.F a∧Y.G.Bdd X.G b ∧
  (∀ i,(Mat.mm a (X.x i))=f i)∧(∀ i,(Mat.mm (Y.x i) b)=f i)
def Pen.diag (X Y:Pen r I):Pen r I:=
 ⟨_,_,_,X.ok.bidi Y.ok⟩
structure Deal (r:Pulse m) where
 {A:Shape J}
 {B:Shape J}
 {C:Shape J}
 {D:Shape J}
 F:Col m A
 G:Col m B
 N:Col m C
 L:Col m D
 x:Mat A B K
 b:Mat C B K
 c:Mat A D K
 v:ℝ
 hx:r.FiniteBid F G x
 hb:r.FiniteBid N G b
 hc:r.FiniteBid F L c
 limit:Tendsto (fun s => r.oldResidual F G N L x (m.cash s•b) (m.cash s•c))
  atTop (𝓝 v)
namespace Deal
variable (z:Deal r) (t:r.Tune I)
def load (X Y:Pen r I) (f:I → Mat Y.A X.B K):ℝ:=
 t.depth (z.F.prod Y.F) (z.G.prod X.G) (z.N.prod X.F) (z.L.prod Y.G)
  (fun i => (Mat.kron z.x (f i))) (fun i => (Mat.kron z.b (X.x i))) (fun i => (Mat.kron z.c (Y.x i)))
lemma load_id (X:Pen r I):
  z.load t X X X.x=z.v*t.price X.F X.G X.x:=by
 refine tendsto_nhds_unique
  (t.tendsto_depth (z.hx.cross X.ok) (z.hb.cross X.ok) (z.hc.cross X.ok))
  ((z.limit.mul_const _).congr ?_)
 intro s
 rw [← t.residual_cross z.hx (z.hb.cash _) (z.hc.cash _) X.ok]
 simp only [Tune.step,smul_kron]; rfl
variable {X Y X' Y':Pen r I} {f:I → Mat Y.A X.B K} {f':I → Mat Y'.A X'.B K}
lemma compress (hf:r.Sound Y.F X.G f)
  {p q u v}
  (hp:Y'.F.Free Y.F p) (hq:X.G.Free X'.G q)
  (hu:X.F.Bdd X'.F u) (hv:Y'.G.Bdd Y.G v)
  (h : ∀ i,(Mat.mm (X.x i) q)=(Mat.mm u (X'.x i))) (g : ∀ i,(Mat.mm p (Y.x i))=(Mat.mm (Y'.x i) v))
  (e : ∀ i,(Mat.mm p ((Mat.mm (f i) q)))=f' i):
  z.load t X' Y' f'≤z.load t X Y f:=by
 exact t.depth_compress (z.hx.cross hf) (z.hb.cross X.ok) (z.hc.cross Y.ok)
  (z.hb.cross X'.ok) (z.hc.cross Y'.ok)
  (z.F.free_one.kron hp) (z.G.free_one.kron hq) (hu.after _) (hv.after _)
  (by simp [kron_mm,h]) (by simp [kron_mm,g]) (by simp [kron_mm,e])
lemma iso (hf:X.Arrow Y f)
  {u v} (hu:X.F.Bdd Y.F u) (hv:X.G.Bdd Y.G v)
  (h : ∀ i,X.x i=(Mat.mm u (f i)))
  (g : ∀ i,Y.x i=(Mat.mm (f i) v)):
  z.load t X Y f=z.v*t.price Y.F X.G f:=by
 obtain ⟨hs,a,b,ha,hb,h₁,h₂⟩:=hf
 let Z:r.Pen I:=⟨_,_,_,hs⟩
 refine Eq.trans ?_ (z.load_id t Z)
 exact le_antisymm
  (z.compress t Z.ok Y.F.free_one X.G.free_one ha hb
   (by simpa [Z] using fun i => (h₁ i).symm)
   (by simpa [Z] using fun i => (h₂ i).symm) (by simp [Z]))
  (z.compress t hs Y.F.free_one X.G.free_one hu hv
   (by simpa [Z]) (by simpa [Z]) (by simp [Z]))
lemma nilpotent {f:I → Mat X.A X.B K} (hf:r.Sound X.F X.G f)
  {a b} (ha:X.F.Bdd X.F a) (hb:X.G.Bdd X.G b)
  (h₁ : ∀ i,(Mat.mm a (X.x i))=f i) (h₂ : ∀ i,(Mat.mm (X.x i) b)=f i)
  (aa:(Mat.mm a a)=0) (bb:(Mat.mm b b)=0):
  z.load t X X f=z.v*t.price X.F X.G f:=by
 have k:Tendsto (fun s => z.load t X X (f+m.cash s•X.x))
   atBot (𝓝 (z.load t X X f)):=by
  refine (t.depth_tendsto (z.hx.cross hf) (z.hx.cross X.ok)
   (z.hb.cross X.ok) (z.hc.cross X.ok)).congr ?_
  intro s; simp only [load,Pi.add_apply,Pi.smul_apply,kron_add,kron_smul]; rfl
 refine tendsto_nhds_unique ?_ ((t.price_tendsto hf X.ok).const_mul _)
 apply k.congr
 intro s
 obtain ⟨_,hu,_,hua⟩:=ha.inverse aa s
 obtain ⟨_,hv,hbv,_⟩:=hb.inverse bb s
 have p i:(Mat.mm (a+m.cash s•1) (X.x i))=(f+m.cash s•X.x) i:=by simp [h₁]
 have q i:(Mat.mm (X.x i) (b+m.cash s•1))=(f+m.cash s•X.x) i:=by simp [h₂]
 exact z.iso t
  ⟨hf.add (X.ok.cash _),_,_,
   ha.add (X.F.free_one.bdd.smul (m.pays_cash _)),
   hb.add (X.G.free_one.bdd.smul (m.pays_cash _)),p,q⟩ hu hv
  (fun i => by rw [← p, ← mm_assoc,hua,one_mm])
  (fun i => by rw [← q,mm_assoc,hbv,mm_one])
lemma arrow (hf:X.Arrow Y f):
  z.load t X Y f=z.v*t.price Y.F X.G f:=by
 obtain ⟨hs,a,b,ha,hb,h₁,h₂⟩:=hf
 let Z:=X.diag Y
 let g (i):Mat Z.A Z.B K:=(Mat.mm (inr _ _ _) ((Mat.mm (f i) (fst _ _ _))))
 have hi:=X.F.free_inr Y.F
 have hp:=X.G.free_fst Y.G
 have hj:=X.F.free_snd Y.F
 have hq:=X.G.free_inl Y.G
 have hjq i:(Mat.mm (snd _ _ _) ((Mat.mm (g i) (inl _ _ _))))=f i:=by simp [g,Z,Pen.diag]
 have hg:r.Sound Z.F Z.G g:=(hs.right hp).left hi
 rw [show t.price Y.F X.G f=t.price Z.F Z.G g from
  le_antisymm (t.budget hg hj hq hjq) (t.mono hs hi hp)]
 have k:z.load t X Y f=z.load t Z Z g:=le_antisymm
  (z.compress t hg hj hq (X.F.free_inl _).bdd (X.G.free_snd _).bdd
   (by simp [Z,Pen.diag]) (by simp [Z,Pen.diag]) hjq)
  (z.compress t hs hi hp (X.F.free_fst _).bdd (X.G.free_inr _).bdd
   (by simp [Z,Pen.diag]) (by simp [Z,Pen.diag]) (fun _ => rfl))
 rw [k]
 refine z.nilpotent t hg (ha.wrap hi (X.F.free_fst _)) (hb.wrap (X.G.free_inr _) hp)
  ?_ ?_ (by simp [Z,Pen.diag]; rfl) (by simp [Z,Pen.diag]; rfl)
 · simp [g,Z,Pen.diag, ← h₁]
 · simp [g,Z,Pen.diag, ← h₂]
end Deal
end Pulse
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open P2.H SharedCat
open CategoryTheory CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
universe u
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G] [TensorExact G]
  [Length.Complete G] [Length.Multiplicative G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive] [F.Braided]
  {s:Scheme D F}
instance (m:s.Model):MonoidalCategory m.arith.C:=m.arith.iMonoidalCategoryC
instance (m:s.Model):SymmetricCategory m.arith.C:=m.arith.iSymmetricCategoryC
instance (m:s.Model):m.arith.η.Braided:=m.arith.iBraided
private lemma modelLiftAdd (A:Arith):A.η.Additive:=inferInstance
instance (m:s.Model):m.arith.η.Additive:=modelLiftAdd m.arith
namespace Scheme.Model
variable (m:s.Model)
section Shear
variable {X Y:R} (x:D.Mark X) (y:D.Mark Y)
omit [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R] [Length G]
  [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G] [TensorExact G] [Length.Complete G]
  [Length.Multiplicative G] [F.Braided] in
private lemma hom_ext {Z:G} {f g:F.obj (X ⊞ Y) ⟶ Z}
  (h:F.map biprod.inl ≫ f=F.map biprod.inl ≫ g)
  (k:F.map biprod.inr ≫ f=F.map biprod.inr ≫ g):
  f=g:=by
 rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← biprod.total,
  F.map_add,F.map_comp,F.map_comp]
 simp only [Preadditive.add_comp,Category.assoc,h,k]
lemma generic_fst:
  m.arith.η.map ((m.addIso x y).inv ≫ biprod.fst)=F.map biprod.fst:=by
 refine hom_ext ?_ ?_
 · rw [← F.map_comp, ← m.generic_inl x y, ← m.arith.η.map_comp]
   simp <;> exact m.category.id _
 · rw [← F.map_comp, ← m.generic_inr x y, ← m.arith.η.map_comp]
   simp <;> exact m.arith.η.map_zero (m.obj y) (m.obj x)
lemma lift_of_shear (f:Y ⟶ X)
  (h:D.Structural (D.add x y) (D.add x y) (Biprod.unipotentLower f)):
  ∃ g:m.obj y ⟶ m.obj x,m.arith.η.map g=F.map f:=by
 obtain ⟨e,he⟩:=m.structural h
 refine ⟨(biprod.inr ≫ (m.addIso x y).hom) ≫ e.hom ≫ ((m.addIso x y).inv ≫ biprod.fst), ?_⟩
 rw [m.arith.η.map_comp,m.generic_inr,m.arith.η.map_comp,he,m.generic_fst,
  ← F.map_comp, ← F.map_comp]
 simp [Biprod.unipotentLower]
end Shear
end Scheme.Model
variable {C:Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
structure Decoration.Pattern (D:Decoration R) (ι:C ⥤ R) [ι.Braided] where
 mark (X:C):D.Mark (ι.obj X)
 shear {X Y:C} (f:Y ⟶ X):
  D.Structural (D.add (mark X) (mark Y)) (D.add (mark X) (mark Y))
   (Biprod.unipotentLower (ι.map f))
 tensor (X Y:C):D.Structural (D.mul (mark X) (mark Y)) (mark (X ⊗ Y)) (μIso ι X Y)
 unit:D.Structural D.one (mark (𝟙_ C)) (εIso ι)
namespace Scheme.Model
variable (m:s.Model) {ι:C ⥤ R} [ι.Braided] (p:D.Pattern ι)
abbrev functor:C ⥤ m.arith.C where
 obj X:=m.obj (p.mark X)
 map f:=(m.lift_of_shear _ _ _ (p.shear f)).choose
 map_id X:=generic_map_injective (by
  rw [(m.lift_of_shear _ _ _ (p.shear (𝟙 X))).choose_spec,m.arith.η.map_id,ι.map_id,F.map_id])
 map_comp f g:=generic_map_injective (by
  rw [m.arith.η.map_comp,(m.lift_of_shear _ _ _ (p.shear f)).choose_spec,
   (m.lift_of_shear _ _ _ (p.shear g)).choose_spec,
   (m.lift_of_shear _ _ _ (p.shear (f ≫ g))).choose_spec,ι.map_comp,F.map_comp])
lemma generic_map {X Y:C} (f:X ⟶ Y):
  m.arith.η.map ((m.functor p).map f)=F.map (ι.map f):=
 (m.lift_of_shear _ _ _ (p.shear f)).choose_spec
instance bundle_functor (X:C):Bundle ((m.functor p).obj X):=
 m.bundle_obj _
instance [Preadditive C] [ι.Additive]:(m.functor p).Additive where
 map_add {X Y} f g:=generic_map_injective (by
  rw [generic_map,m.arith.η.map_add,generic_map,generic_map,ι.map_add,F.map_add])
lemma lift_of_tensor {X Y Z:R} (x:D.Mark X) (y:D.Mark Y) (z:D.Mark Z)
  {i:X ⊗ Y ≅ Z} (h:D.Structural (D.mul x y) z i):
  ∃ e:m.obj x ⊗ m.obj y ≅ m.obj z,
   μ m.arith.η _ _ ≫ m.arith.η.map e.hom=μ F X Y ≫ F.map i.hom:=by
 obtain ⟨e,he⟩:=m.structural h
 refine ⟨m.mulIso x y ≪≫ e, ?_⟩
 rw [Iso.trans_hom,Functor.map_comp,he, ← Category.assoc,m.generic_mulIso]
private def unitCmp:𝟙_ _ ≅ (m.functor p).obj (𝟙_ _):=
 m.oneIso ≪≫ (m.structural p.unit).choose
private def tensorCmp (X Y:C):
  (m.functor p).obj X ⊗ (m.functor p).obj Y ≅ (m.functor p).obj (X ⊗ Y):=
 (m.lift_of_tensor _ _ _ (p.tensor X Y)).choose
private lemma generic_map' {X Y:C} (f:X ⟶ Y):
  m.arith.η.map ((m.functor p).map f)=(ι ⋙ F).map f:=m.generic_map p f
private lemma unit_cmp:
  ε m.arith.η ≫ m.arith.η.map (m.unitCmp p).hom=ε (ι ⋙ F):=by
 rw [unitCmp,Iso.trans_hom,Functor.map_comp,(m.structural p.unit).choose_spec,
  ← Category.assoc,generic_oneIso]
 rfl
private lemma tensor_cmp (X Y:C):
  μ m.arith.η _ _ ≫ m.arith.η.map (m.tensorCmp p X Y).hom=μ (ι ⋙ F) X Y:=
 (m.lift_of_tensor _ _ _ (p.tensor X Y)).choose_spec
private lemma tensor_cmp_assoc (X Y:C)
  {BXZ} (BXw:_ ⟶ BXZ):
  μ m.arith.η _ _ ≫ m.arith.η.map (m.tensorCmp p X Y).hom ≫ BXw=μ (ι ⋙ F) X Y ≫ BXw:=by
 apply BX.Follow.one
 apply tensor_cmp <;> assumption
private abbrev monoidal:(m.functor p).Monoidal:=Functor.CoreMonoidal.toMonoidal {
 εIso:=m.unitCmp p
 μIso:=m.tensorCmp p
 μIso_hom_natural_left {X Y} f X':=by
  apply generic_map_injective
  rw [m.arith.η.map_comp,m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
   ← μ_natural_left_assoc,tensor_cmp,tensor_cmp_assoc]
  rw [generic_map',generic_map']
  exact μ_natural_left (ι ⋙ F) f X'
 μIso_hom_natural_right {X Y} X' f:=by
  apply generic_map_injective
  rw [m.arith.η.map_comp,m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
   ← μ_natural_right_assoc,tensor_cmp,tensor_cmp_assoc]
  rw [generic_map',generic_map']
  exact μ_natural_right (ι ⋙ F) X' f
 associativity X Y Z:=by
  apply generic_map_injective
  rw [m.arith.η.map_comp,m.arith.η.map_comp,m.arith.η.map_comp,m.arith.η.map_comp,
   ← cancel_epi (μ m.arith.η _ _), ← cancel_epi (μ m.arith.η _ _ ▷ _),
   Functor.LaxMonoidal.associativity_assoc m.arith.η, ← μ_natural_left_assoc,
   ← μ_natural_right_assoc, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
   tensor_cmp,tensor_cmp_assoc,tensor_cmp,tensor_cmp]
  rw [generic_map']
  exact Functor.LaxMonoidal.associativity (ι ⋙ F) X Y Z
 left_unitality X:=by
  apply generic_map_injective
  rw [m.arith.η.map_comp,m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
   ← cancel_epi (ε m.arith.η ▷ _),
   ← Functor.LaxMonoidal.left_unitality m.arith.η, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc,
   unit_cmp,tensor_cmp_assoc]
  rw [generic_map']
  exact Functor.LaxMonoidal.left_unitality (ι ⋙ F) X
 right_unitality X:=by
  apply generic_map_injective
  rw [m.arith.η.map_comp,m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
   ← cancel_epi (_ ◁ ε m.arith.η),
   ← Functor.LaxMonoidal.right_unitality m.arith.η, ← μ_natural_right_assoc,
   ← MonoidalCategory.whiskerLeft_comp_assoc,unit_cmp,tensor_cmp_assoc]
  rw [generic_map']
  exact Functor.LaxMonoidal.right_unitality (ι ⋙ F) X
}
instance:(m.functor p).Braided where
 toMonoidal:=m.monoidal p
 braided X Y:=by
  change (m.tensorCmp p X Y).hom ≫ _=_ ≫ (m.tensorCmp p Y X).hom
  apply generic_map_injective
  rw [m.arith.η.map_comp,m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
   tensor_cmp_assoc,Functor.LaxBraided.braided_assoc,tensor_cmp,generic_map']
  exact Functor.LaxBraided.braided (F:=ι ⋙ F) X Y
lemma generic_ε:
  ε m.arith.η ≫ m.arith.η.map (ε (m.functor p))=ε F ≫ F.map (ε ι):=
 m.unit_cmp p
lemma generic_μ (X Y:C):
  μ m.arith.η _ _ ≫ m.arith.η.map (μ (m.functor p) X Y) =
   μ F (ι.obj X) (ι.obj Y) ≫ F.map (μ ι X Y):=
 m.tensor_cmp p X Y
end Scheme.Model
end CurveBSD.BSD.H.Bundles
end
namespace CurveBSD.BSD.H.Packet.Sector
open MeasureTheory Set
open scoped RealInnerProductSpace
local instance:SFinite (Lam:Measure ℝ):=by rw [Lam_real]; infer_instance
lemma share_slab {e z:Axis} (hz:⟪e.val,z.val⟫=0) (l r:ℝ):
  (slab e z l r).share=SlopeLaw.law.real (Icc l r):=by
 let I:Band:=default
 apply mul_left_cancel₀ I.len_pos.ne'
 rw [← share_formula,axis_slab]
 let f (q):=(horizontal e q,horizontal z q / |horizontal e q|)
 have eq:(slab e z l r).region∩horizontal e ⁻¹' I.range =
   f ⁻¹' (I.range ×ˢ Icc l r):=by
  ext q
  simp only [mem_inter_iff,mem_slab,mem_preimage,mem_prod,f]
  rw [and_comm]
  apply and_congr_right
  intro h
  rw [and_iff_right (I.pos.trans h.1),abs_of_pos (I.pos.trans h.1)]
 have M:=(SlopeLaw.horizontal_mp hz).restrict_preimage
  (show MeasurableSet (I.range ×ˢ Icc l r) from measurableSet_Ioo.prod measurableSet_Icc)
 rw [eq]
 change (∫ q in _,(f q).1 ∂Lam)=_
 rw [← integral_map M.measurable.aemeasurable measurable_fst.aestronglyMeasurable,
  M.map_eq, ← Measure.prod_restrict]
 rw [integral_fun_fst (fun x:ℝ => x),integral_lam_len]
 simp [mul_comm]
lemma share_slab_le {e z:Axis} (hz:⟪e.val,z.val⟫=0) {l r:ℝ} (lr:l≤r):
  (slab e z l r).share≤(r-l)/2:=by
 rw [share_slab hz]
 exact SlopeLaw.mass_le lr
lemma share_slab_ge {e z:Axis} (hz:⟪e.val,z.val⟫=0)
  {l r:ℝ} (lr:l≤r) (hl : -1≤l) (hr:r≤1):
  (r-l)/16≤(slab e z l r).share:=by
 rw [share_slab hz,SlopeLaw.mass measurableSet_Icc]
 calc
  _ = ∫ _ in Icc l r,(1:ℝ)/16:=by
   rw [setIntegral_const,Real.volume_real_Icc_of_le lr,smul_eq_mul]
   ring
  _≤_:=by
   apply setIntegral_mono_on (continuous_const.integrableOn_Icc)
    SlopeLaw.density_integrable.integrableOn measurableSet_Icc
   intro x hx
   have h:=SlopeLaw.root_pos x
   unfold SlopeLaw.density
   apply one_div_le_one_div_of_le (by positivity)
   have:SlopeLaw.root x≤2:=by
    nlinarith [hl.trans hx.1,hx.2.trans hr,SlopeLaw.root_sq x]
   refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le this _) (by norm_num)) ?_
   norm_num
end CurveBSD.BSD.H.Packet.Sector
section
universe w v u v' u'
open CategoryTheory
open CategoryTheory
namespace CurveBSD
namespace CategoryTheory
open CategoryTheory
open CategoryTheory Limits
variable {I:Type w}
variable {K:Type*} [Semiring K]
section
variable {A:I → Type*} [∀ i,Category* (A i)] [∀ i,Preadditive (A i)]
 [∀ i,Linear K (A i)]
instance Pi.linear:Linear K (∀ i,A i) where
 homModule X Y:=inferInstanceAs (Module K (∀ i,X i ⟶ Y i))
 smul_comp _ _ _ r f g:=funext fun i => Linear.smul_comp _ _ _ r (f i) (g i)
 comp_smul _ _ _ f r g:=funext fun i => Linear.comp_smul _ _ _ (f i) r (g i)
instance (i:I):(Pi.eval A i).Linear K where
 map_smul _ _:=rfl
instance {E:Type*} [Category* E] [Preadditive E] [CategoryTheory.Linear K E]
  (H : ∀ i,E ⥤ A i) [∀ i,(H i).Linear K]:(Functor.pi' H).Linear K where
 map_smul f r:=funext fun i => (H i).map_smul r f
instance {B:I → Type*} [∀ i,Category* (B i)] [∀ i,Preadditive (B i)]
  [∀ i,Linear K (B i)]
  (H : ∀ i,A i ⥤ B i) [∀ i,(H i).Linear K]:(Functor.pi H).Linear K where
 map_smul f r:=funext fun i => (H i).map_smul r (f i)
instance {J:Type*} (f:J → I):(Pi.comap A f).Linear K where
 map_smul _ _:=rfl
end
section
variable {A B E:Type*}
variable [Category* A] [Preadditive A] [CategoryTheory.Linear K A]
variable [Category* B] [Preadditive B] [CategoryTheory.Linear K B]
variable [Category* E] [Preadditive E] [CategoryTheory.Linear K E]
variable (K)
lemma Functor.linear_comp_iff_of_faithful (F:A ⥤ B) (G:B ⥤ E)
  [G.Linear K] [G.Faithful]:
  (F ⋙ G).Linear K ↔ F.Linear K:=by
 refine ⟨fun _ => ⟨fun f r => G.map_injective ?_⟩,fun _ => inferInstance⟩
 rw [G.map_smul]
 exact (F ⋙ G).map_smul r f
lemma Functor.linear_comp_iff_of_essSurj (F:A ⥤ B) (G:B ⥤ E)
  [F.Linear K] [F.EssSurj]:
  (F ⋙ G).Linear K ↔ G.Linear K:=by
 refine ⟨fun _ => ?_,fun _ => inferInstance⟩
 rw [Functor.linear_iff]
 intro X r
 let e:=F.objObjPreimageIso X
 rw [← cancel_epi (G.map e.hom), ← G.map_comp]
 have w:e.hom ≫ (r•𝟙 _)=F.map (r•𝟙 _) ≫ e.hom:=by simp
 have q:G.map (F.map (r•𝟙 (F.objPreimage X)))=r•𝟙 _:=by
  change (F ⋙ G).map _=_
  rw [(F ⋙ G).map_smul,(F ⋙ G).map_id]
  rfl
 rw [w,G.map_comp,q]
 simp
instance (P:ObjectProperty B) (F:A ⥤ B) [F.Linear K] (h : ∀ X,P (F.obj X)):
  (P.lift F h).Linear K:=
 (Functor.linear_comp_iff_of_faithful K _ P.ι).mp (show F.Linear K from inferInstance)
end
end CategoryTheory
namespace BSD.SharedCat.Transport
open CategoryTheory CategoryTheory Limits
variable {I:Type w} {C:I → Type u} {D:Type u'}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable {K:Type*} [Semiring K]
class IsLinear (R:Transport C D) (K:Type*) [Semiring K]
  [∀ i,Linear K (C i)] [Linear K D]:Prop where
 linear:R.F.Linear K
variable {R:Transport C D}
instance [∀ i,Linear ℚ (C i)] [Linear ℚ D]:R.IsLinear ℚ:=
 ⟨inferInstance⟩
variable [∀ i,Linear K (C i)] [Linear K D]
instance {E:Type*} [Category* E] [Abelian E] [Linear K E]
  [R.IsLinear K] (F:D ⥤ E) [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [F.Linear K]:(R.post F).IsLinear K:=by
 have:=IsLinear.linear (R:=R) (K:=K)
 exact ⟨inferInstanceAs ((R.F ⋙ F).Linear K)⟩
instance (F:(∀ i,C i) ⥤ D) [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [F.Linear K]:(total F).IsLinear K:=
 ⟨inferInstanceAs (((⊤:ObjectProperty (∀ i,C i)).ι ⋙ F).Linear K)⟩
instance (i:I) (F:C i ⥤ D) [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [F.Linear K]:(eval i F).IsLinear K:=by
 unfold eval
 infer_instance
namespace Rep
variable [R.IsLinear K]
variable {X Y : ∀ i,C i} {A B:D}
variable {x:R.Rep X A} {y:R.Rep Y B}
end Rep
end BSD.SharedCat.Transport
end CurveBSD
end
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
section
noncomputable section
open CategoryTheory CategoryTheory Limits Category MonoidalCategory
namespace BSD.H.Bundles.Cyl
open SharedCat
universe u
variable {P A:Type u}
 [SmallCategory P] [Preadditive P] [HasFiniteLimits P]
 [MonoidalCategory P] [SymmetricCategory P] [MonoidalPreadditive P]
 [SmallCategory A] [Abelian A] [Length A]
structure Hull (F:P ⥤ A) where
 G:Type u
 [cat:SmallCategory G]
 [abelian:Abelian G]
 [monoidal:MonoidalCategory G]
 [symmetric:SymmetricCategory G]
 [rightExact:TensorRightExact G]
 [length:Length G]
 j:P ⥤ G
 [additive:j.Additive]
 [braided:j.Braided]
 spans:Regular.Spans j
 π:G ⥤ A
 [additiveπ:π.Additive]
 [lex:PreservesFiniteLimits π]
 [rex:PreservesFiniteColimits π]
 len_π:π.LenPres
 val:j ⋙ π ≅ F
namespace Hull
noncomputable instance projection2522L59p1:BsdAux.TypeOf (@cat) := @cat
noncomputable instance projection2522L59p2:BsdAux.TypeOf (@abelian) := @abelian
noncomputable instance projection2522L59p3:BsdAux.TypeOf (@monoidal) := @monoidal
noncomputable instance projection2522L59p4:BsdAux.TypeOf (@symmetric) := @symmetric
noncomputable instance projection2522L59p5:BsdAux.TypeOf (@rightExact) := @rightExact
noncomputable instance projection2522L59p6:BsdAux.TypeOf (@length) := @length
noncomputable instance projection2522L59p7:BsdAux.TypeOf (@additive) := @additive
noncomputable instance projection2522L59p8:BsdAux.TypeOf (@braided) := @braided
noncomputable instance projection2522L59p9:BsdAux.TypeOf (@additiveπ) := @additiveπ
noncomputable instance projection2522L59p10:BsdAux.TypeOf (@lex) := @lex
noncomputable instance projection2522L59p11:BsdAux.TypeOf (@rex) := @rex
instance {F:P ⥤ A} (H:Hull F):H.π.Faithful:=H.len_π.faithful
end Hull
end BSD.H.Bundles.Cyl
end
end
open CategoryTheory CategoryTheory Limits Category MonoidalCategory
namespace BSD.H.Bundles.Cyl
open SharedCat
universe u
variable {P A G:Type u}
 [SmallCategory P] [Preadditive P] [HasFiniteLimits P]
 [MonoidalCategory P] [SymmetricCategory P] [MonoidalPreadditive P]
 [SmallCategory A] [Abelian A] [Length A]
 [SmallCategory G] [Abelian G]
 {F:P ⥤ A} [F.Additive] [PreservesFiniteLimits F] [F.Faithful]
namespace Hull
omit [PreservesFiniteLimits F] in
private lemma finish (h:Regular.TensorCondition F)
  (j:P ⥤ G) [j.Additive] [PreservesFiniteLimits j] (hs:Regular.Spans j)
  (π:G ⥤ A) [PreservesFiniteLimits π] [PreservesFiniteColimits π] [π.Faithful]
  (e:j ⋙ π ≅ F):Nonempty (Hull F):=by
 have:j.Faithful:=by
  constructor
  intro X Y f g w
  apply F.map_injective
  rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, ← e.hom.naturality]
  simp only [Functor.comp_map,w]
 have iff (s:ShortComplex P):
   (s.map F).ShortExact ↔ (s.map j).ShortExact:=
  (ShortComplex.shortExact_iff_of_iso (s.mapNatIso e.symm)).trans
   (ShortExact.shortExact_map_iff π (S:=s.map j))
 obtain ⟨⟨_,_,_,_⟩⟩:=Regular.exists_tensor j hs fun X s hs ↦
  (iff _).mp (h X s ((iff s).mpr hs))
 let:Length G:=
  .ofLen (Length.chosen.precomp π) (Length.chosen.faithful_precomp π Length.faithful)
 exact ⟨{
  G:=G
  j:=j
  spans:=hs
  π:=π
  additiveπ:=π.additive_of_preserves_binary_products
  len_π:=fun _ ↦ rfl
  val:=e
 }⟩
open Localization.Construction
omit [PreservesFiniteLimits F] in
private lemma finish_fp (h:Regular.TensorCondition F)
  (j:P ⥤ G) [j.Additive] [PreservesFiniteLimits j] [j.Full]
  (gen : ∀ X:G, ∃ (Y:P) (p:j.obj Y ⟶ X),Epi p)
  (π:G ⥤ A) [PreservesFiniteLimits π] [PreservesFiniteColimits π]
  (e:j ⋙ π ≅ F):Nonempty (Hull F):=by
 let Q:=π.kernel.isoModSerre.Q
 have t:=Serre.inverts_of_kills π.kernel π (fun _ ↦ id)
 have:=Serre.lift_faithful π π.kernel t (fun _ ↦ id)
 have:PreservesFiniteLimits (j ⋙ Q):=comp_preservesFiniteLimits ..
 refine finish h (j ⋙ Q) ?_ (lift π t) ?_
 · intro X Y f
   induction X using Serre.ind π.kernel with
   | obj X =>
     obtain ⟨Z,r,g,hr,hg⟩:=Serre.exists_roof π.kernel f
     obtain ⟨W,p,hp⟩:=gen Z
     obtain ⟨b,hb⟩:=j.map_surjective (p ≫ g)
     have:IsIso (Q.map r):=π.kernel.isoModSerre.Q_inverts r hr
     refine ⟨W,Q.map p ≫ Q.map r,b,inferInstanceAs (Epi (Q.map p ≫ Q.map r)), ?_⟩
     change _=Q.map (j.map b)
     rw [hb,assoc,hg,Q.map_comp]
 · exact eqToIso (by change j ⋙ π.kernel.isoModSerre.Q ⋙ lift π t=_; rw [fac]) ≪≫ e
lemma exists_of (h:Regular.TensorCondition F):
  Nonempty (Hull F):=
 have:HasFiniteBiproducts P := .of_hasFiniteProducts
 finish_fp h (FP.y P) (fun X ↦ ⟨_,FP.π X,inferInstance⟩) (FP.extend F) (FP.extendIso _)
end Hull
end BSD.H.Bundles.Cyl
end CurveBSD
end
noncomputable section
namespace CurveBSD
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
variable [LinearOrder ι] [Fintype ι]
structure Venue [LinearOrder ι] (r:Round ι) (I:P2.Primary.Ink ι) (X:Type)
  [CompleteLattice X] [MetricSpace X] [LengthLattice X] where
 g:P2.Primary.Layout I X
 good:g.Good r.W
 tint:Finset I.Color
 tint_eq:r.tint=I.frac tint
 paint (i:ι):Option (Label r i) → I.Paint i
 inj {c} (hc:c∈tint) (i:ι):Function.Injective (fun l ↦ paint i l c)
structure Frame (I:P2.Primary.Ink ι) where
 B:FreqBox
 P:I.Pattern
 lo:WithBot ι → ℝ
 hi:WithBot ι → ℝ
structure Chord (X:Type) where
 base:X
 tip:X
structure Slab (I:P2.Primary.Ink ι) (X:Type) extends Chord X where
 frame:Frame I
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (V:Venue r I X)
namespace Chord
def len (C:Chord X):ℝ:=size C.tip-size C.base
def Within (C D:Chord X):Prop:=D.base≤C.base∧C.tip≤D.tip
def Apart (C D:Chord X):Prop:=C.tip≤D.base∨D.tip≤C.base
end Chord
namespace Frame
variable (F:Frame I)
def roof (F:Frame I) (V:Venue r I X):=
 V.g.jacket V.tint F.B F.P F.hi
def edge (i:WithBot ι):WithBot ι → ℝ:=
 Function.update F.hi i (F.lo i)
def lower (F:Frame I) (V:Venue r I X) (i):=
 V.g.jacket V.tint F.B F.P (F.edge i)
def rim (F:Frame I) (V:Venue r I X) := ⨆ i,F.lower V i
def vol (F:Frame I) (V:Venue r I X):=
 size (V.g.pad V.tint F.B) * ∏ i,(F.hi i-F.lo i)
structure Good (F:Frame I) (V:Venue r I X):Prop where
 usable:F.B.μ≤r.W
 nonneg:0≤F.lo
 le:F.lo≤F.hi
 one:F.hi≤1
def Blank (i:WithBot ι):Prop:=F.lo i=0∧F.hi i=1
def full (B:FreqBox) (P:I.Pattern):Frame I:=⟨B,P,0,1⟩
def slice (i:WithBot ι) (l u:ℝ):Frame I:=
 { F with lo:=Function.update F.lo i l,hi:=Function.update F.hi i u }
def step (F:Frame I) (V:Venue r I X) (i:ι) (a:Option (Label r i)) (l u:ℝ):Frame I:=
 { F.slice i l u with P:=Function.update F.P i (V.paint i a) }
variable {F V}
lemma full_good {B:FreqBox} {P:I.Pattern} (h:B.μ≤r.W):(full B P).Good V:=
 ⟨h,le_rfl,fun _ ↦ zero_le_one,le_rfl⟩
lemma full_vol (V:Venue r I X) (B P):(full B P).vol V=size (V.g.pad V.tint B):=by
 simp [vol,full]
lemma Good.high (hF:F.Good V):Cube F.hi:=⟨hF.nonneg.trans hF.le,hF.one⟩
lemma Good.edge_le (hF:F.Good V) (i):F.edge i≤F.hi:=by
 intro j; rw [edge]
 obtain rfl|h:=eq_or_ne j i
 · rw [Function.update_self]; exact hF.le _
 · rw [Function.update_of_ne h]
lemma Good.edge (hF:F.Good V) (i):Cube (F.edge i):=by
 refine ⟨?_,(hF.edge_le i).trans hF.one⟩
 intro j; rw [Frame.edge]
 obtain rfl|h:=eq_or_ne j i
 · rw [Function.update_self]; exact hF.nonneg _
 · rw [Function.update_of_ne h]; exact hF.high.1 _
lemma lower_le_rim (F:Frame I) (V:Venue r I X) (i):F.lower V i≤F.rim V:=
 le_iSup _ _
lemma Good.rim_le (hF:F.Good V):F.rim V≤F.roof V:=
 iSup_le fun i ↦ V.good.jacket_le (by rfl) le_rfl hF.usable (hF.edge i).1
  (hF.edge_le i) hF.one (by simp)
lemma Good.lower_zero (hF:F.Good V) {i} (hi:F.lo i=0):F.lower V i=⊥:=by
 symm
 apply eq_of_le_of_size_eq bot_le
 rw [size_bot,lower,V.good.jacket_size V.tint hF.usable F.P (hF.edge i),
  prod_eq_zero (mem_univ i) (by simp [Frame.edge,hi]),mul_zero]
lemma Good.slice (hF:F.Good V) (i) {l u:ℝ}
  (hl:0≤l) (h:l≤u) (hu:u≤1):(F.slice i l u).Good V:=by
 refine ⟨hF.usable,?_,?_,?_⟩
 · intro j; simp only [Frame.slice]; obtain rfl|h':=eq_or_ne j i
   · rw [Function.update_self]; exact hl
   · rw [Function.update_of_ne h']; exact hF.nonneg _
 · intro j; simp only [Frame.slice]; obtain rfl|h':=eq_or_ne j i
   · simp only [Function.update_self]; exact h
   · simp only [Function.update_of_ne h']; exact hF.le _
 · intro j; simp only [Frame.slice]; obtain rfl|h':=eq_or_ne j i
   · rw [Function.update_self]; exact hu
   · rw [Function.update_of_ne h']; exact hF.one _
lemma prod_change {α:Type} [Fintype α] {f g:α → ℝ} (i:α)
  (hi:g i=1) (h : ∀ j,j≠i → f j=g j):
  ∏ j,f j=(∏ j,g j)*f i:=by
 rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ g (mem_univ i),
  hi,mul_one]
 congr 1
 exact prod_congr rfl (fun j hj ↦ h j (mem_erase.mp hj).1)
lemma slice_vol {i} (hb:F.Blank i) (V:Venue r I X) (l u):
  (F.slice i l u).vol V=F.vol V*(u-l):=by
 simp only [vol,slice]
 rw [prod_change (g:=fun j ↦ F.hi j-F.lo j) i (by simp [hb.1,hb.2])
  (fun j h ↦ by simp only [Function.update_of_ne h])]
 rw [Function.update_self,Function.update_self,mul_assoc]
lemma Good.step (hF:F.Good V) (i a) {l u:ℝ}
  (hl:0≤l) (h:l≤u) (hu:u≤1):(F.step V i a l u).Good V:=by
 have hs:=hF.slice i hl h hu
 exact ⟨hs.usable,hs.nonneg,hs.le,hs.one⟩
lemma step_vol {i:ι} (hb:F.Blank i) (V:Venue r I X) (a l u):
  (F.step V i a l u).vol V=F.vol V*(u-l):=slice_vol hb V l u
def cut (F:Frame I) (V:Venue r I X) (i:ι) (a:Option (Label r i)) (u:ℝ):=
 (F.step V i a 0 u).roof V
lemma step_roof (F:Frame I) (V:Venue r I X) (i a l u):
  (F.step V i a l u).roof V=F.cut V i a u:=rfl
lemma step_lower (F:Frame I) (V:Venue r I X) (i a l u):
  (F.step V i a l u).lower V i=F.cut V i a l:=by
 simp [lower,step,edge,slice,cut,roof]
namespace Good
variable (hF:F.Good V) {i:ι}
include hF
lemma cut_le (hb:F.Blank i) (a) {u} (hu:u∈Set.Icc (0:ℝ) 1):
  F.cut V i a u≤F.roof V:=by
 apply V.good.jacket_le (by rfl) le_rfl hF.usable
  (hF.step i a le_rfl hu.1 hu.2).high.1 _ hF.one
 · intro c _ j hj
   have:j≠i:=fun e ↦ hj.ne (e ▸ hb.2)
   simp only [Frame.step,Function.update_of_ne this]
 · intro j; simp only [Frame.step,Frame.slice]; obtain rfl|h:=eq_or_ne j (i:WithBot ι)
   · rw [Function.update_self,hb.2]; exact hu.2
   · rw [Function.update_of_ne h]
lemma cut_mono (i a) {u v} (hu:0≤u) (h:u≤v) (hv:v≤1):
  F.cut V i a u≤F.cut V i a v:=
 V.good.jacket_le (by rfl) le_rfl hF.usable
  (hF.step i a le_rfl hu (h.trans hv)).high.1 (Function.update_mono h)
  (hF.step i a le_rfl (hu.trans h) hv).one (by intro; intros; rfl)
lemma cut_size (hb:F.Blank i) (a) {u} (hu:u∈Set.Icc (0:ℝ) 1):
  size (F.cut V i a u)=size (F.roof V)*u:=by
 have hs:=hF.step i a le_rfl hu.1 hu.2
 rw [cut,roof,roof,
  V.good.jacket_size V.tint hs.usable _ hs.high,
  V.good.jacket_size V.tint hF.usable _ hF.high]
 simp only [Frame.step,Frame.slice]
 rw [prod_change (i:WithBot ι) hb.2 (fun j h ↦ Function.update_of_ne h ..),
  Function.update_self,mul_assoc]
lemma cut_zero (i a):F.cut V i a 0=⊥:=by
 rw [← F.step_lower V i a 0 0]
 exact (hF.step i a le_rfl le_rfl zero_le_one).lower_zero (Function.update_self ..)
lemma rim_step (hb:F.Blank i) (a) {l u}
  (hl:0≤l) (h:l≤u) (hu:u≤1):
  (F.step V i a l u).rim V≤F.rim V⊔F.cut V i a l:=by
 apply iSup_le; intro j
 obtain rfl|ne:=eq_or_ne j (i:WithBot ι)
 · rw [step_lower]; exact le_sup_right
 apply le_trans _ ((F.lower_le_rim V j).trans le_sup_left)
 have top:F.edge j i=1:=by rw [Frame.edge,Function.update_of_ne ne.symm,hb.2]
 apply V.good.jacket_le (by rfl) le_rfl hF.usable
  ((hF.step i a hl h hu).edge j).1 _ (hF.edge j).2
 · intro c _ k hk
   have:k≠i:=fun e ↦ hk.ne (e ▸ top)
   simp only [Frame.step,Function.update_of_ne this]
 · intro k; simp only [Frame.step,Frame.edge,Frame.slice]
   obtain rfl | h1:=eq_or_ne k j
   · simp only [Function.update_self,Function.update_of_ne ne,le_refl]
   rw [Function.update_of_ne h1,Function.update_of_ne h1]
   obtain rfl | h2:=eq_or_ne k (i:WithBot ι)
   · rw [Function.update_self,hb.2]; exact hu
   rw [Function.update_of_ne h2]
end Good
end Frame
def dummy:FreqBox:=⟨0,1/2,1,by norm_num,by norm_num,by norm_num⟩
namespace Slab
def root (V:Venue r I X):Slab I X where
 base:=⊥
 tip:=⊤
 frame:=Frame.full dummy (fun i ↦ V.paint i none)
structure Good (S:Slab I X) (V:Venue r I X):Prop where
 frame:S.frame.Good V
 rim:S.frame.rim V≤S.base
 tip:S.tip=S.base⊔S.frame.roof V
 len:S.len=S.frame.vol V
variable {V} {S:Slab I X}
lemma Good.le (h:S.Good V):S.base≤S.tip:=by
 rw [h.tip]
 exact le_sup_left
lemma Good.project (h:S.Good V) (x) (hx:x≤S.frame.roof V):
  x≤S.tip:=by
 rw [h.tip]
 exact le_trans hx le_sup_right
end Slab
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
def charge (f:Score X) (x:X):=(f.restrict x).trace
lemma charge_const (a:ℝ) (x:X):charge (Score.const a) x=a*size x:=
 Score.deg_const ..
lemma charge_bot (f:Score X):charge f ⊥=0:=Score.deg_bot ..
lemma charge_top (f:Score X):charge f ⊤=f.trace:=Score.deg_top ..
structure UnitCost (f:Score X):Prop where
 nonneg:0≤f
 one:f≤Score.const 1
variable {f g:Score X}
namespace UnitCost
omit [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
lemma bounded (h:UnitCost f):f.Bounded:=⟨0,1,h.nonneg,h.one⟩
lemma mono (h:UnitCost f):Monotone (charge f):=by
 intro a b le
 have q:=Score.deg_delta_mono (Score.L1.const 0) h.bounded.l1 h.nonneg le
 rw [Score.deg_const,Score.deg_const,zero_mul,zero_mul,sub_zero] at q
 exact sub_nonneg.mp q
lemma delta (h:UnitCost f) {a b} (le:a≤b):
  charge f b - charge f a ≤ size b - size a := by
 have q:=Score.deg_delta_mono h.bounded.l1 (Score.L1.const 1) h.one le
 rw [Score.deg_const,Score.deg_const,one_mul,one_mul] at q
 exact q
lemma super (h:UnitCost f) (a b:X):
  charge f a+charge f b≤charge f (a⊓b)+charge f (a⊔b):=
 Score.deg_supermodular h.bounded.l1 ..
lemma square (h:UnitCost f) {a b c d}
  (hab:a≤b) (hac:a≤c) (hd:d=b⊔c)
  (len:size d-size c=size b-size a):
  charge f b-charge f a≤charge f d-charge f c:=by
 subst d
 have e:a=b⊓c:=
  eq_of_le_of_size_eq (le_inf hab hac) (by linarith [LengthLattice.isSize.modular b c])
 subst a
 linarith [h.super b c]
end UnitCost
namespace Chord
def value (C:Chord X) (f:Score X):=
 (charge f C.tip-charge f C.base)/C.len
variable {C:Chord X}
lemma value_const (len:0<C.len) (a):C.value (Score.const a)=a:=by
 rw [value,charge_const,charge_const,div_eq_iff len.ne',← mul_sub]
 rfl
lemma value_mono (hl:C.base≤C.tip) (hf:f.Bounded) (hg:g.Bounded) (le:f≤g):
  C.value f≤C.value g:=
 div_le_div_of_nonneg_right (Score.deg_delta_mono hf.l1 hg.l1 le hl)
  (sub_nonneg.mpr (size_mono hl))
lemma value_shift (len:0<C.len) (hf:f.Bounded) (a:ℝ):
  C.value (f.shift a)=C.value f+a:=by
 have e (x):charge (f.shift a) x=charge f x+a*size x:=
  Score.deg_shift hf.l1 ..
 rw [value,e,e,value]
 field_simp; unfold Chord.len; ring
lemma value_scale (C:Chord X) (f:Score X) {a} (ha:0≤a):
  C.value (f.scale a)=a*C.value f:=by
 have e (x):charge (f.scale a) x=a*charge f x:=Score.deg_scale f ha _
 rw [value,e,e,← mul_sub,mul_div_assoc,value]
lemma value_mul (len:0<C.len) (f:Score X):
  C.value f*C.len=charge f C.tip-charge f C.base:=
 div_mul_cancel₀ _ len.ne'
lemma le_value (hl:C.base≤C.tip) (len:0<C.len) (hf:f.Bounded) {a}
  (h:C.tip≤C.base⊔f.level a):a≤C.value f:=by
 have:Fact (C.base≤C.tip):=⟨hl⟩
 have lo:Score.const a≤f.grade C.base C.tip:=by
  rw [Score.const_le_iff,Score.level_grade]
  exact Subtype.ext (by rw [Score.coe_gradeMap,sup_comm,← sup_inf_assoc_of_le _ hl,
   inf_eq_right.mpr h]; rfl)
 have x:=Score.trace_mono (Score.L1.const _) (hf.l1.grade _ _) lo
 rw [Score.trace_const,size_Icc,← Score.deg_sub hf.l1] at x
 exact (le_div_iff₀ len).mpr x
lemma value_bounds (hl:C.base≤C.tip) (len:0<C.len) (h:UnitCost f):
  C.value f∈Set.Icc 0 1:=
 ⟨div_nonneg (sub_nonneg.mpr (h.mono hl)) len.le,(div_le_one len).mpr (h.delta hl)⟩
end Chord
open MeasureTheory
variable {α:Type}
private lemma intervals (F:Finset α) (l r:α → ℝ) {a b:ℝ} (h:a≤b)
  (hl : ∀ i∈F,a≤l i∧l i≤r i∧r i≤b)
  (hd:(F:Set α).Pairwise (fun i j ↦ r i≤l j∨r j≤l i)):
  ∑ i∈F,(r i-l i)≤b-a:=by
 have sub:(⋃ i∈F,Set.Ioc (l i) (r i))⊆Set.Ioc a b:=
  Set.iUnion₂_subset fun i m ↦ Set.Ioc_subset_Ioc (hl i m).1 (hl i m).2.2
 have sep:(F:Set α).PairwiseDisjoint (fun i ↦ Set.Ioc (l i) (r i)):=by
  intro i mi j mj ne
  apply Set.disjoint_left.mpr; intro x hx hy
  rcases hd mi mj ne with le | le
  · exact hy.1.not_ge (hx.2.trans le)
  · exact hx.1.not_ge (hy.2.trans le)
 have v {x y:ℝ} (e:x≤y):volume.real (Set.Ioc x y)=y-x:=by
  rw [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr e)]
 rw [← v h]
 refine le_trans ?_ (measureReal_mono sub (by simp))
 rw [measureReal_biUnion_finset sep (fun _ _ ↦ measurableSet_Ioc) (by simp)]
 exact le_of_eq (sum_congr rfl (fun i m ↦ (v (hl i m).2.1).symm))
lemma UnitCost.sum_le (hf:UnitCost f) (F:Finset α) (c:α → Chord X)
  {a b} (h:a≤b)
  (within : ∀ i∈F,a≤(c i).base∧(c i).base≤(c i).tip∧(c i).tip≤b)
  (len : ∀ i∈F,0<(c i).len)
  (apart:(F:Set α).Pairwise (fun i j ↦ (c i).Apart (c j))):
  ∑ i∈F,((c i).value f*(c i).len)≤charge f b-charge f a:=by
 rw [sum_congr rfl (fun i m ↦ Chord.value_mul (len i m) f)]
 refine intervals F (fun i ↦ charge f (c i).base) (fun i ↦ charge f (c i).tip)
  (hf.mono h) ?_ ?_
 · intro i m
   obtain ⟨x,y,z⟩:=within i m
   exact ⟨hf.mono x,hf.mono y,hf.mono z⟩
 exact fun _ mi _ mj ne ↦ Or.imp (fun h ↦ hf.mono h) (fun h ↦ hf.mono h) (apart mi mj ne)
end BSD.H.Restrict.Geo
end CurveBSD
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
variable {R:Type} [CommRing R]
namespace Sch
local instance:IsZariskiLocalAtSource (@Smooth:MorphismProperty Scheme.{0}):=
 HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth)
local instance:MorphismProperty.RespectsIso (@Smooth:MorphismProperty Scheme.{0}):=
 MorphismProperty.IsStableUnderBaseChange.respectsIso
variable {X:Sch R}
namespace Arg
def Covers (p:X.Arg):Prop:=
 ∀ a:X.Arg, ∃ (r:X.Arg) (i:a ⟶ r),i.FF∧Nonempty (p ⟶ r)
abbrev Covers.ctx {p:X.Arg} (hp:p.Covers):Ctx X where
 obj a:=p ⟶ a
 map i j:=j ≫ i
 map_id _:=rfl
 map_map _ _ _:=rfl
 cover:=hp
lemma Covers.ff {p q:X.Arg} (hp:p.Covers) {i:p ⟶ q} (hi:i.FF):q.Covers:=by
 intro a
 obtain ⟨r,b,hb,⟨c⟩⟩:=hp a
 obtain ⟨s,d,e,he,_⟩:=ff_square hi c
 exact ⟨s,b ≫ e,ff_comp hb he,⟨d⟩⟩
lemma covers_of_epi {p:X.Arg} (h:FpqcEpi (X.ofPt p.x)):p.Covers:=by
 intro a
 obtain ⟨_,_,i,hi,b,e⟩:=h a.x
 exact ⟨_,a.underHom (.of i),hi,⟨⟨⟨b.val,b.property⟩,e⟩⟩⟩
lemma exists_covers (X:Sch R) [QuasiCompact X.scheme.hom] : ∃ p:X.Arg,p.Covers:=by
 have:=QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
 letI:IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth:MorphismProperty Scheme.{0}):=
  @HasRingHomProperty.instIsZariskiLocalAtSource _ RingHom.Smooth inferInstance
 obtain ⟨A,p,h,k⟩:=LocalLift.refine_affine (@Smooth)
  (𝟙 X.scheme.left) inferInstance (.inl inferInstance)
 rw [Category.comp_id] at h k
 obtain ⟨a,x,e⟩:=X.exists_probe p
 rw [← e] at h k
 have:=(prop_probe_iff (@Smooth) x).mp h
 have:=(prop_probe_iff (@Surjective) x).mp k
 exact ⟨.of x,covers_of_epi (fpqcEpi_smooth _)⟩
end Arg
lemma PtPullback.aff_of_sep [IsSeparated X.scheme.hom]
  {Y Z W:Sch R} [Y.Aff] [Z.Aff]
  {p:W ⟶ Y} {q:W ⟶ Z} {u:Y ⟶ X} {v:Z ⟶ X}
  (h:PtPullback p q u v):W.Aff:=by
 have:=Aff.scheme (X:=Y)
 have:=Aff.scheme (X:=Z)
 have:IsAffineHom q.scheme.left:=
  MorphismProperty.of_isPullback (P := @IsAffineHom) h.scheme
   (IsAffineHom.of_comp _ X.scheme.hom)
 exact ⟨isAffine_of_isAffineHom q.scheme.left⟩
structure SingleCover (X:Sch R) where
 p:X.Arg
 q:X.Arg
 i:p ⟶ q
 j:p ⟶ q
 covers:p.Covers
 overlap {r:X.Arg} (a b:p ⟶ r) : ∃ k:q ⟶ r,i ≫ k=a∧j ≫ k=b
namespace SingleCover
lemma exists_ctx [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom] (C:Ctx X):
  ∃ H:SingleCover X,Nonempty (C H.p):=by
 obtain ⟨p₀,h₀⟩:=Arg.exists_covers X
 obtain ⟨p,k,hk,hp⟩:=C.cover p₀
 let f:=X.ofPt p.x
 let V:=fiberProd f f
 have:V.Aff:=(fiberSquare f f).aff_of_sep
 let z:=V.gpt
 let q:=Arg.of (f.app _ z.val.1)
 let i:p ⟶ q:=Arg.hom _ z.val.1.property rfl
 let j:p ⟶ q:=Arg.hom _ z.val.2.property z.property.symm
 refine ⟨⟨p,q,i,j,h₀.ff hk,?_⟩,hp⟩
 intro r a b
 let w:V.pt r.ι:=
  ⟨(⟨a.φ,a.base.w⟩,⟨b.φ,b.base.w⟩),a.comm.trans b.comm.symm⟩
 have e₁:(V.eval w).comp i.φ=a.φ:=
  congrArg (fun t => t.val.1.val) (map_eval_gpt w)
 have e₂:(V.eval w).comp j.φ=b.φ:=
  congrArg (fun t => t.val.2.val) (map_eval_gpt w)
 exact ⟨Arg.factor i a _ e₁,Arg.hom_ext e₁,Arg.hom_ext e₂⟩
lemma nonempty (X:Sch R) [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]:
  Nonempty (SingleCover X):=
 (exists_ctx (.unit X)).nonempty
variable (H:SingleCover X)
variable {L:LineBundle X}
lemma section_desc {v:L.modAt H.p} (e:L.transport H.i v=L.transport H.j v):
  ∃ s:L.Section,s.atArg H.p=v:=by
 obtain ⟨s,h⟩:=H.covers.ctx.section_desc (fun _ a => L.transport a v)
  (fun i a => L.transport_transport a i v)
  (fun _ a b => by
   obtain ⟨k,rfl,rfl⟩:=H.overlap a b
   rw [← L.transport_transport, ← L.transport_transport,e])
 exact ⟨s,(h _ (𝟙 H.p)).trans (L.transport_id v)⟩
lemma isFrame {s:L.Section} (h:(L.modAt H.p).IsFrame (s.atArg H.p)):s.IsFrame:=
 H.covers.ctx.isFrame s fun _ i => by
  rw [← s.transport i]
  exact (L.transport i).isFrame h
lemma trivial {v:(L.modAt H.p).Frame}
  (e:(L.transport H.i).frame v=(L.transport H.j).frame v):
  L.cl=0:=by
 obtain ⟨s,r⟩:=H.section_desc (v:=v.val) (congrArg LineMod.Frame.val e)
 exact (H.isFrame (s:=s) (by rw [r]; exact v.spans)).trivialize.cl
lemma func_desc {x:H.p} (e:H.i.φ x=H.j.φ x) : ∃ f:X.Func,H.p.eval f=x:=by
 obtain ⟨f,h⟩:=H.covers.ctx.func_desc (fun _ a => Arg.Hom.φ a x)
  (fun _ _ => rfl) (fun _ a b => by
   obtain ⟨k,rfl,rfl⟩:=H.overlap a b
   exact congrArg k.φ e)
 exact ⟨f,h _ (𝟙 H.p)⟩
end SingleCover
end Sch
open TensorProduct
abbrev Test.algebra (S:Test R):Algebra R S:=S.ι.toAlgebra
noncomputable local instance projection459L160p1:BsdAux.TypeOf (@Test.algebra) := @Test.algebra
variable {S T:Test R}
namespace Test
def Hom.alg (i:S ⟶ T):S →ₐ[R] T:=
 { i.φ with commutes':=DFunLike.congr_fun i.w }
abbrev tensor (S U:Test R):Test S:=of (algebraMap S (S ⊗[R] U))
def includeRight (S U:Test R):U ⟶ S.under (S.tensor U):=
 ⟨Algebra.TensorProduct.includeRight.toRingHom,
  RingHom.ext fun x => (Algebra.TensorProduct.includeRight (A:=S) (B:=U)).commutes x⟩
lemma exists_tensorLift {U:Test R} {V:Test S} (i:U ⟶ S.under V):
  ∃ j:S.tensor U ⟶ V,S.includeRight U ≫ S.underMap j=i:=by
 let f:=Algebra.TensorProduct.lift (S.underHom V).alg i.alg (fun _ _ => Commute.all ..)
 have h (x:S) (y:U):f (x ⊗ₜ[R] y)=V.ι x*i.φ y:=by
  unfold f
  rw [Algebra.TensorProduct.lift_tmul]
  rfl
 have e:f.toRingHom.comp (S.tensor U).ι=V.ι:=RingHom.ext fun x => (h x 1).trans (by simp)
 exact ⟨⟨f.toRingHom,e⟩,hom_ext (RingHom.ext fun y => (h 1 y).trans (by simp))⟩
end Test
namespace Sch
variable {X:Sch R}
namespace Arg
variable {p q:X.Arg}
abbrev bc (p:X.Arg) (S:Test R):(X.bc S.ι).Arg:=
 ⟨S.tensor p.S,X.mapT (S.includeRight p.S) p.x⟩
def includeRight (p:X.Arg) (S:Test R):p ⟶ (p.bc S).unbc S.ι:=
 ⟨S.includeRight p.S,rfl⟩
variable {a:(X.bc S.ι).Arg}
lemma exists_bc_lift (i:p ⟶ a.unbc S.ι):
  ∃ j:p.bc S ⟶ a,p.includeRight S ≫ j.unbc=i:=by
 obtain ⟨j,e⟩:=Test.exists_tensorLift (S:=S) (V:=a.S) i.base
 refine ⟨⟨j,?_⟩,hom_ext (congrArg Test.Hom.φ e)⟩
 change X.mapT (S.underMap j) (X.mapT _ _)=_
 rw [X.mapT_mapT,e]
 exact i.comm
lemma bc_ext {i j:p.bc S ⟶ a}
  (e:p.includeRight S ≫ i.unbc=p.includeRight S ≫ j.unbc):
  i=j:=hom_ext (Algebra.TensorProduct.ringHom_ext (i.base.w.trans j.base.w.symm)
   (congrArg Hom.φ e))
def Hom.bc (i:p ⟶ q) (S:Test R):p.bc S ⟶ q.bc S:=
 (exists_bc_lift (i ≫ q.includeRight S)).choose
lemma includeRight_bc (i:p ⟶ q):
  p.includeRight S ≫ (i.bc S).unbc=i ≫ q.includeRight S:=
 (exists_bc_lift _).choose_spec
lemma bc_tmul (i:p ⟶ q) (x:S) (y:p):
  (i.bc S).φ (x ⊗ₜ[R] y)=x ⊗ₜ[R] (i.φ y):=by
 have e : ∀ (p:X.Arg) (y:p),
   x ⊗ₜ[R] y=(p.bc S).ι x*(p.includeRight S).φ y:=by
  intro t y
  change _=(x ⊗ₜ[R] 1)*(1 ⊗ₜ[R] y)
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
 rw [e,e,map_mul]
 exact congrArg₂ (· * ·) (DFunLike.congr_fun (i.bc S).base.w x)
  (congrArg (fun j => Hom.φ j y) (includeRight_bc i))
lemma Covers.bc (hp:p.Covers) (S:Test R):(p.bc S).Covers:=by
 intro a
 obtain ⟨T,h,⟨i⟩⟩:=hp.ctx.cover_under (a.unbc S.ι)
 obtain ⟨j,_⟩:=exists_bc_lift (a:=a.under T) i
 exact ⟨_,a.underHom T,h,⟨j⟩⟩
lemma bc_factor {i:p ⟶ q} {k:q.bc S ⟶ a} {v:p.bc S ⟶ a}
  (h:i ≫ q.includeRight S ≫ k.unbc=p.includeRight S ≫ v.unbc):
  i.bc S ≫ k=v:=bc_ext <| (congrArg (· ≫ k.unbc) (includeRight_bc i)).trans h
end Arg
abbrev SingleCover.bc (H:SingleCover X) (S:Test R):
  SingleCover (X.bc S.ι) where
 p:=H.p.bc S
 q:=H.q.bc S
 i:=H.i.bc S
 j:=H.j.bc S
 covers:=H.covers.bc S
 overlap a b:=by
  obtain ⟨k,e,d⟩:=H.overlap (H.p.includeRight S ≫ a.unbc)
   (H.p.includeRight S ≫ b.unbc)
  obtain ⟨l,rfl⟩:=Arg.exists_bc_lift k
  exact ⟨l,Arg.bc_factor e,Arg.bc_factor d⟩
end Sch
end CurveBSD.BSD.Common
end
section
namespace CurveBSD.BSD.P2
namespace Canvas
variable {ι:Type} (P:ι → Pencil) (d:ι → ℕ)
def mon (m:Frame P d):MMon P:=fun j => (m j).1
@[simp] theorem mon_apply (m:Frame P d) (i):mon P d m i=(m i).1:=rfl
lemma mon_injective:Function.Injective (mon P d):=
 fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
@[simp] theorem weight_mon (m):MMon.weight P (mon P d m)=d:=
 funext fun i => (m i).2
def restrict:Sec P →ₗ[Qbar] (Frame P d → Qbar) where
 toFun s m:=s.coeff (mon P d m)
 map_add' _ _:=funext fun _ => by simp
 map_smul' _ _:=funext fun _ => by simp
@[simp] theorem restrict_apply (s m):
  restrict P d s m=s.coeff (mon P d m):=rfl
variable [Fintype ι] [DecidableEq ι]
def inflate:(Frame P d → Qbar) →ₗ[Qbar] Sec P where
 toFun z := ∑ m,z m•Sec.ofMon P (mon P d m)
 map_add' _ _:=by simp [add_smul,Finset.sum_add_distrib]
 map_smul' _ _:=by simp [Finset.smul_sum,smul_smul]
lemma inflate_def (z):
  inflate P d z = ∑ m,z m•Sec.ofMon P (mon P d m):=rfl
@[simp] theorem coeff_inflate (z m):
  (inflate P d z).coeff (mon P d m)=z m:=by
 classical
 simp [inflate_def,Finsupp.single_apply,(mon_injective P d).eq_iff]
@[simp] theorem restrict_inflate (z):restrict P d (inflate P d z)=z:=
 funext fun _ => coeff_inflate ..
omit [Fintype ι] in
lemma vanish_iff (i b r z):
  Vanish P d i b r z ↔
   ∀ m:Frame P d,((P i).taylor b (d i) r).mulVec
    (fun u => z (Function.update m i u))=0:=by
 unfold Vanish
 rename_i dec
 rw [Subsingleton.elim dec (fun _ _ => Classical.propDecidable _)]
end CurveBSD.BSD.P2.Canvas
end
section
open Filter
namespace CurveBSD.BSD.P2
open SharedCat Filter Topology
variable {L K:Type*}
variable [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
structure IsEnlargement (φ:L → K):Prop where
 bot:φ ⊥=⊥
 inf : ∀ x y,φ (x⊓y)=φ x⊓φ y
 sup : ∀ x y,φ (x⊔y)=φ x⊔φ y
 continuous:Continuous φ
variable {φ:L → K}
namespace IsEnlargement
omit [LengthLattice L] [LengthLattice K] [CompleteSpace L] [CompleteSpace K] in
lemma mono (h:IsEnlargement φ):Monotone φ:=Monotone.of_map_inf h.inf
omit [LengthLattice K] [CompleteSpace K] in
lemma identity:IsEnlargement (id:K → K):=
 ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,continuous_id⟩
end IsEnlargement
namespace Score
structure Overrun (x:Score K) (X:ℕ → Score K):Prop where
 li:x.L1
 ls : ∀ n,(X n).L1
 dominates : ∀ᶠ n in atTop,x≤X n
 area:Tendsto (fun n => x.d₁ (X n)) atTop (𝓝 0)
variable {x y:Score K} {X Y:ℕ → Score K}
namespace Overrun
lemma shift (h:Overrun x X) (b:ℝ):
  Overrun (x.shift b) (fun n => (X n).shift b) where
 li:=h.li.shift _
 ls n:=(h.ls n).shift _
 dominates:=h.dominates.mono fun _ h => shift_mono h le_rfl
 area:=h.area.congr fun n => (d₁_shift h.li (h.ls n) b).symm
lemma scale (h:Overrun x X) {b} (hb:0<b):
  Overrun (x.scale b) (fun n => (X n).scale b) where
 li:=h.li.scale _
 ls n:=(h.ls n).scale _
 dominates:=h.dominates.mono fun _ h => scale_mono _ h
 area:=by
  simpa only [d₁_scale h.li (h.ls _) hb.le,mul_zero] using h.area.const_mul b
lemma sup_const (h:Overrun x X) (a:ℝ):
  Overrun (x⊔const a) (fun n => X n⊔const a) where
 li:=h.li.sup (Bounded.const a).l1
 ls n:=(h.ls n).sup (Bounded.const a).l1
 dominates:=h.dominates.mono fun _ h => sup_le_sup h le_rfl
 area:=squeeze_zero (fun _ => d₁_nonneg _ _)
  (fun n => d₁_sup h.li (h.ls n) (Bounded.const a).l1) h.area
lemma inf (h:Overrun x X) (k:Overrun y Y):
  Overrun (x⊓y) (fun n => X n⊓Y n) where
 li:=h.li.inf k.li
 ls n:=(h.ls n).inf (k.ls n)
 dominates:=(h.dominates.and k.dominates).mono fun _ p => inf_le_inf p.1 p.2
 area:=by
  have ht:=h.area.add k.area
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => d₁_nonneg _ _) (fun n => ?_) ht
  apply (d₁_triangle (h.li.inf k.li) ((h.ls n).inf k.li) ((h.ls n).inf (k.ls n))).trans
  apply add_le_add (d₁_inf h.li (h.ls n) k.li)
  rw [inf_comm (X n) y,inf_comm (X n) (Y n)]
  exact d₁_inf k.li (k.ls n) (h.ls n)
lemma add (h:Overrun x X) (k:Overrun y Y):
  Overrun (x+y) (fun n => X n+Y n) where
 li:=h.li.add k.li
 ls n:=(h.ls n).add (k.ls n)
 dominates:=(h.dominates.and k.dominates).mono fun _ p => add_mono p.1 p.2
 area:=by
  have ht:=h.area.add k.area
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => d₁_nonneg _ _) (fun n => ?_) ht
  apply (d₁_triangle (h.li.add k.li) ((h.ls n).add k.li) ((h.ls n).add (k.ls n))).trans
  apply add_le_add (d₁_add h.li (h.ls n) k.li)
  rw [add_comm (X n) y,add_comm (X n) (Y n)]
  exact d₁_add k.li (k.ls n) (h.ls n)
open MeasureTheory
lemma tendsto (h:Overrun x X) (t):
  Tendsto (fun n => (X n).level t) atTop (𝓝 (x.level t)):=by
 apply tendsto_of_subseq_tendsto
 intro u hu
 have ig n:=integrable_gap h.li (h.ls n)
 have hm:TendstoInMeasure volume
   (fun n s => dist (x.level s) ((X (u n)).level s)) atTop 0:=by
  apply tendstoInMeasure_of_tendsto_eLpNorm (g:=0) one_ne_zero
  simpa only [sub_zero,eLpNorm_one_eq_lintegral_enorm (ig _).aestronglyMeasurable,
   ← ofReal_integral_norm_eq_lintegral_enorm (ig _),Real.norm_of_nonneg dist_nonneg,
   ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal (h.area.comp hu)
 obtain ⟨v,hv,hae⟩:=hm.exists_seq_tendsto_ae
 refine ⟨v,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
 obtain ⟨r,hr,close⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp
  (Metric.tendsto_nhds.mp (x.tendsto_level_left t) _ (half_pos hε))
 have : ∃ᵐ s ∂volume,s∈Set.Ioo r t:=
  frequently_ae_iff.mpr (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr hr)).ne'
 obtain ⟨s,hs,ht⟩:=(this.and_eventually hae).exists
 filter_upwards [(hu.comp hv.tendsto_atTop).eventually h.dominates,
  ht.eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
 change x≤X (u (v n)) at hn
 have st:=(X (u (v n))).antitone hs.2.le
 have near:dist ((X (u (v n))).level s) (x.level t)<ε:=by
  apply (dist_triangle _ (x.level s) _).trans_lt
  rw [dist_comm _ (x.level s)]
  exact add_halves ε ▸ add_lt_add hn' (close hs)
 rw [dist_eq_size_sub ((hn t).trans st)] at near
 rw [dist_eq_size_sub (hn t)]
 exact (sub_le_sub_right (size_mono st) _).trans_lt near
end Overrun
def Floors (φ:L → K) (f:Score L) (a:ℝ) (x:Score K):Prop:=
 ∀ t,x.level t=φ (f.level t)⊔(const a).level t
variable {f g:Score L} {a c M:ℝ}
namespace Floors
omit [MetricSpace L] [MetricSpace K] [LengthLattice L] [LengthLattice K]
  [CompleteSpace L] [CompleteSpace K] in
lemma level (h:Floors φ f a x) {t} (h':a<t):
  x.level t=φ (f.level t):=by rw [h,level_const,ite_eq_right h'.not_ge,sup_bot_eq]
omit [MetricSpace L] [MetricSpace K] [LengthLattice L] [LengthLattice K]
  [CompleteSpace L] [CompleteSpace K] in
lemma shift (h:Floors φ f (a-c) x):Floors φ (f.shift c) a (x.shift c):=by
 intro t
 simp only [level_shift,h (t-c),level_const,sub_le_sub_iff_right]
omit [MetricSpace L] [MetricSpace K] [LengthLattice L] [LengthLattice K]
  [CompleteSpace L] [CompleteSpace K] in
lemma scale (h:Floors φ f (a/c) x) (hc:0<c):
  Floors φ (f.scale c) a (x.scale c):=by
 intro t
 simp only [level_scale _ hc,h (t/c),level_const,div_le_div_iff_of_pos_right hc]
lemma inf (i:IsEnlargement φ) (h:Floors φ f a x) (k:Floors φ g a y):
  Floors φ (f⊓g) a (x⊓y):=by
 intro t
 rw [level_inf,level_inf,h,k,level_const,i.inf]
 split <;> simp
lemma add (i:IsEnlargement φ) (h:Floors φ f c x) (k:Floors φ g c y)
  (hc:c+M<a) (hx:x≤const M) (hy:y≤const M):
  Floors φ (f+g) a ((x+y)⊔const a):=by
 intro t
 rw [level_sup,level_const]
 split
 · simp
 rw [sup_bot_eq,sup_bot_eq]
 apply le_antisymm
 · apply ge_of_tendsto ((i.continuous.tendsto _).comp ((f+g).tendsto_level_left t))
   have ht:a<t:=lt_of_not_ge ‹_›
   filter_upwards [Ioo_mem_nhdsLT ht] with s hs
   change _≤φ ((f+g).level s)
   refine ((x+y).level_le_strict hs.2).trans (strict_add_le_iff.mpr fun u v huv => ?_)
   have hsa:=hs.1
   rcases le_or_gt u c with hu|hu
   · apply inf_le_right.trans ((hy v).trans _)
     rw [level_const,ite_eq_right (by linarith)]
     exact bot_le
   rcases le_or_gt v c with hv|hv
   · apply inf_le_left.trans ((hx u).trans _)
     rw [level_const,ite_eq_right (by linarith)]
     exact bot_le
   rw [h.level hu,k.level hv, ← i.inf]
   exact i.mono (inf_le_level_add huv.le)
 · apply le_level_add_iff.mpr
   intro u v huv
   rw [h,k]
   refine (i.mono (level_add_le_sup huv.le)).trans ?_
   rw [i.sup]
   exact sup_le_sup le_sup_left le_sup_left
end Floors
structure Masked (φ:L → K) (f:Score L) (F:ℕ → Score K):Prop where
 upper : ∃ M, ∀ n,F n≤const M
 agrees : ∀ a, ∃ x X,Floors φ f a x∧(∀ n,Floors id (F n) a (X n))∧Overrun x X
namespace Masked
variable {F G:ℕ → Score K}
section
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L]
lemma tendsto (h:Masked φ f F) (t):
  Tendsto (fun n => (F n).level t) atTop (𝓝 (φ (f.level t))):=by
 obtain ⟨a,ha⟩:=exists_lt t
 obtain ⟨_,_,hx,hX,r⟩:=h.agrees a
 rw [← hx.level ha]
 exact (r.tendsto t).congr fun n => (hX n).level ha
lemma shift (h:Masked φ f F) (c):
  Masked φ (f.shift c) (fun n => (F n).shift c) where
 upper:=by
  obtain ⟨b,hb⟩:=h.upper
  exact ⟨_,fun n => (shift_mono (hb n) le_rfl).trans (shift_const ..).le⟩
 agrees a:=by
  obtain ⟨_,_,hx,hX,r⟩:=h.agrees (a-c)
  exact ⟨_,_,hx.shift,fun n => (hX n).shift,r.shift c⟩
lemma scale (h:Masked φ f F) (hc:0<c):
  Masked φ (f.scale c) (fun n => (F n).scale c) where
 upper:=by
  obtain ⟨b,hb⟩:=h.upper
  exact ⟨_,fun n => (scale_mono _ (hb n)).trans (scale_const hc.le b).le⟩
 agrees a:=by
  obtain ⟨_,_,hx,hX,r⟩:=h.agrees (a/c)
  exact ⟨_,_,hx.scale hc,fun n => (hX n).scale hc,r.scale hc⟩
end
lemma inf (i:IsEnlargement φ) (h:Masked φ f F) (k:Masked φ g G):
  Masked φ (f⊓g) (fun n => F n⊓G n) where
 upper:=by
  obtain ⟨b,hb⟩:=h.upper
  exact ⟨_,fun n => inf_le_left.trans (hb n)⟩
 agrees a:=by
  obtain ⟨_,_,hx,hX,r⟩:=h.agrees a
  obtain ⟨_,_,hy,hY,s⟩:=k.agrees a
  exact ⟨_,_,hx.inf i hy,fun n => (hX n).inf .identity (hY n),r.inf s⟩
lemma add (i:IsEnlargement φ) (h:Masked φ f F) (k:Masked φ g G):
  Masked φ (f+g) (fun n => F n+G n):=by
 obtain ⟨m,hf⟩:=h.upper
 obtain ⟨m',hg⟩:=k.upper
 refine ⟨⟨_,fun n => (add_mono (hf n) (hg n)).trans (const_add_const ..).le⟩,fun a => ?_⟩
 let M:=max m m'
 obtain ⟨c,hc⟩:=exists_lt (min M (a-M))
 obtain ⟨hcM,hc'⟩:=lt_min_iff.mp hc
 have hp:=lt_sub_iff_add_lt.mp hc'
 obtain ⟨x,X,hx,hX,r⟩:=h.agrees c
 obtain ⟨y,Y,hy,hY,s⟩:=k.agrees c
 have ux n:X n≤const M:=fun t => by
  rw [hX]
  exact sup_le ((hf n).trans (const_mono (le_max_left ..)) t) (const_mono hcM.le t)
 have uy n:Y n≤const M:=fun t => by
  rw [hY]
  exact sup_le ((hg n).trans (const_mono (le_max_right ..)) t) (const_mono hcM.le t)
 obtain ⟨n,ex,ey⟩:=(r.dominates.and s.dominates).exists
 exact ⟨_,_,hx.add i hy hp (ex.trans (ux n)) (ey.trans (uy n)),
  fun k => (hX k).add .identity (hY k) hp (ux k) (uy k),(r.add s).sup_const _⟩
end Masked
lemma Floors.exists_of (i:IsEnlargement φ) (f:Score L) (a:ℝ):
  ∃ x,Floors φ f a x:=by
 refine ⟨ofValid _ (valid_of_limits
  ((i.mono.comp_antitone f.antitone).sup (const a).antitone) ?_ ?_ ?_),fun _ => rfl⟩
 · exact fun t => ((i.continuous.tendsto _).comp (f.tendsto_level_left t)).sup_nhds
    ((const a).tendsto_level_left t)
 · simpa using! ((i.continuous.tendsto _).comp f.tendsto_level_atBot).sup_nhds
    (const a).tendsto_level_atBot
 · simpa [i.bot] using! ((i.continuous.tendsto _).comp f.tendsto_level_atTop).sup_nhds
    (const a).tendsto_level_atTop
open MeasureTheory
lemma Overrun.of_tendsto (low:const a≤x)
  (lo : ∀ n,const a≤X n) (hi : ∀ n,X n≤const M)
  (dom : ∀ᶠ n in atTop,x≤X n)
  (lim : ∀ t,Tendsto (fun n => (X n).level t) atTop (𝓝 (x.level t))):
  Overrun x X:=by
 obtain ⟨n,hn⟩:=dom.exists
 have high:=hn.trans (hi n)
 have ix:=Bounded.l1 ⟨_,_,low,high⟩
 have iX k:=Bounded.l1 ⟨_,_,lo k,hi k⟩
 refine ⟨ix,iX,dom,?_⟩
 unfold d₁
 rw [← integral_zero (α:=ℝ) ℝ (μ:=volume)]
 apply tendsto_integral_of_dominated_convergence _
  (fun k => (integrable_gap ix (iX k)).aestronglyMeasurable)
  (integrable_gap (L:=K) (Bounded.const M).l1 (Bounded.const a).l1)
 · refine fun k => .of_forall fun t => ?_
   rw [Real.norm_of_nonneg dist_nonneg,LengthLattice.dist_eq,
    dist_eq_size_sub (low.trans high t)]
   exact sub_le_sub (size_mono (sup_le (high t) (hi k t))) (size_mono (le_inf (low t) (lo k t)))
 · exact .of_forall fun t =>
    dist_self (x.level t) ▸ tendsto_const_nhds.dist (lim t)
lemma Masked.of_level {F:ℕ → Score K} (i:IsEnlargement φ)
  (upper : ∀ n,F n≤const M)
  (dom : ∀ᶠ n in atTop, ∀ t,φ (f.level t)≤(F n).level t)
  (lim : ∀ t,Tendsto (fun n => (F n).level t) atTop (𝓝 (φ (f.level t)))):
  Masked φ f F:=by
 refine ⟨⟨_,upper⟩,fun a => ?_⟩
 obtain ⟨x,hx⟩:=Floors.exists_of i f a
 refine ⟨x,fun n => F n⊔const a,hx,fun n t => level_sup .., ?_⟩
 apply Overrun.of_tendsto (a:=a) (M:=max M a)
 · exact fun t => by rw [hx]; exact le_sup_right
 · exact fun _ => le_sup_right
 · exact fun n => sup_le ((upper n).trans (const_mono (le_max_left ..)))
    (const_mono (le_max_right ..))
 · exact dom.mono fun n h t => by rw [hx,level_sup]; exact sup_le_sup (h t) le_rfl
 · intro t
   rw [hx]
   simp only [level_sup]
   exact (lim t).sup_nhds tendsto_const_nhds
end Score
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2
open SharedCat Filter Topology
variable {α β:Type*} {L K:Type*}
variable [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
variable {φ:L → K}
namespace Score
def ramp (Z:Score K) (n:ℕ):=
 (Z.scale (((n:ℝ)+1)^2)).shift (n+1)
omit [MetricSpace K] [LengthLattice K] [CompleteSpace K] in
lemma level_ramp (Z:Score K) (n:ℕ) (t):
  (Z.ramp n).level t=Z.level ((t-(n+1))/(n+1)^2):=by
 rw [ramp,level_shift,level_scale _ (by positivity)]
lemma tendsto_ramp (Z:Score K) (t:ℝ):
  Tendsto (fun n => (Z.ramp n).level t) atTop (𝓝 (Z.level 0)):=by
 have hn:Tendsto (fun n:ℕ => (t-(n+1))/(n+1)^2) atTop (𝓝[<] (0:ℝ)):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h:Tendsto (fun n:ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0):=
     tendsto_one_div_add_atTop_nhds_zero_nat
    convert ((h.pow 2).const_mul t).sub h using 1
    · ext n
      field_simp
    · simp
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n h
    change (t-(n+1))/(n+1)^2<0
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
 simp only [level_ramp]
 exact (Z.tendsto_level_left 0).comp hn
lemma masked_inf_ramp (h:IsEnlargement φ)
  {Z:Score K} (hz:Z.level 0=φ ⊤) {f:Score L} {g:Score K}
  (hl : ∀ t,g.level t⊓φ ⊤=φ (f.level t)) (hb:g.Bounded):
  Masked φ f (fun n => g⊓Z.ramp n):=by
 obtain ⟨_,b,-,hb⟩:=hb
 apply Masked.of_level h (fun _ => inf_le_left.trans hb)
 · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with n hn
   intro t
   rcases le_or_gt t b with ht|ht
   · rw [level_inf,level_ramp, ← hl, ← hz]
     exact inf_le_inf le_rfl (Z.antitone (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)))
   · rw [← hl]
     refine inf_le_left.trans ((hb t).trans ?_)
     rw [level_const,ite_eq_right ht.not_ge]
     exact bot_le
 · intro t
   rw [← hl, ← hz]
   exact tendsto_const_nhds.inf_nhds (Z.tendsto_ramp t)
lemma masked_const_inf_ramp (h:IsEnlargement φ)
  {Z:Score K} (hz:Z.level 0=φ ⊤) (b:ℝ):
  Masked φ (const b) (fun n => const b⊓Z.ramp n):=by
 refine masked_inf_ramp h hz ?_ (.const _)
 intro t
 rw [level_const,level_const]; split <;> simp [h.bot]
end Score
namespace Term
def ramp (Z:Term β) (n:ℕ):Term β:=
 (Z.scale (((n:ℝ)+1)^2)).shift (n+1)
@[simp] lemma vars_ramp (Z:Term β) (n:ℕ):(ramp Z n).vars=Z.vars:=rfl
def maskWith (Z:Term β) (k:α → Term β):Term α → ℕ → Term β
 | atom a,n => (k a).inf (Z.ramp n)
 | const c,n => (const c).inf (Z.ramp n)
 | shift e c,n => (Z.maskWith k e n).shift c
 | scale e c,n =>
    let b:=(Z.maskWith k e n).scale c
    if 0<c then b else b.inf (Z.ramp n)
 | inf e f,n => (Z.maskWith k e n).inf (Z.maskWith k f n)
 | add e f,n => (Z.maskWith k e n).add (Z.maskWith k f n)
variable {v:α → Score L}
lemma masked_maskWith (e:Term α) (h:IsEnlargement φ)
  {w:β → Score K} {Z:Term β} (hz:(Z.eval w).level 0=φ ⊤)
  {k:α → Term β} (hb : ∀ a∈e.vars,((k a).eval w).Bounded)
  (hk : ∀ a∈e.vars, ∀ t,((k a).eval w).level t⊓φ ⊤=φ ((v a).level t)):
  Score.Masked φ (e.eval v) (fun n => (Z.maskWith k e n).eval w):=by
 induction e with
 | atom a => exact Score.masked_inf_ramp h hz (hk a (by simp)) (hb a (by simp))
 | const c => exact Score.masked_const_inf_ramp h hz c
 | shift e c ih => exact (ih hb hk).shift c
 | scale e c ih =>
   rcases lt_or_ge 0 c with hc|hc
   · simp only [maskWith,ite_eq_left hc]
     exact (ih hb hk).scale hc
   · simp only [maskWith,ite_eq_right hc.not_gt,eval,Score.scale_of_nonpos _ hc]
     exact Score.masked_const_inf_ramp h hz 0
 | inf e f ih jh =>
   exact .inf h (ih (fun a ha => hb a (by simp [ha])) (fun a ha => hk a (by simp [ha])))
    (jh (fun a ha => hb a (by simp [ha])) (fun a ha => hk a (by simp [ha])))
 | add e f ih jh =>
   exact .add h (ih (fun a ha => hb a (by simp [ha])) (fun a ha => hk a (by simp [ha])))
    (jh (fun a ha => hb a (by simp [ha])) (fun a ha => hk a (by simp [ha])))
end Term
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD
open Set Filter
namespace BSD.P2
open SharedCat
variable {I:Type*}
variable {X:I → Type*}
 [∀ i,CompleteLattice (X i)] [∀ i,MetricSpace (X i)] [∀ i,LengthLattice (X i)]
variable {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
structure RoomMerge (u:Filter I) (φ:(∀ i,X i) → Y):Prop where
 inf (x y):φ (fun i => x i⊓y i)=φ x⊓φ y
 sup (x y):φ (fun i => x i⊔y i)=φ x⊔φ y
 size_eq (x) {r}:(∀ᶠ i in u,size (x i)=r) → size (φ x)=r
 congr {x y}:(∀ᶠ i in u,x i=y i) → φ x=φ y
namespace RoomMerge
variable {u:Filter I} {φ:(∀ i,X i) → Y}
lemma bot (h:RoomMerge u φ):φ (fun _ => ⊥)=⊥:=
 size_eq_zero.mp (h.size_eq _ (Eventually.of_forall fun _ => size_bot))
lemma le (h:RoomMerge u φ) {x y} (hle : ∀ᶠ i in u,x i≤y i):φ x≤φ y:=by
 rw [← inf_eq_left, ← h.inf]
 exact h.congr (hle.mono (fun _ => inf_eq_left.mpr))
lemma mono (h:RoomMerge u φ):Monotone φ:=
 fun _ _ hle => h.le (Eventually.of_forall hle)
def initial (h:RoomMerge u φ) (K) (x : ∀ i,Iic (K i)):Iic (φ K):=
 ⟨φ (fun i => x i),h.mono (fun i => (x i).2)⟩
lemma interval (h:RoomMerge u φ) (K):RoomMerge u (h.initial K) where
 inf _ _:=Subtype.ext (h.inf _ _)
 sup _ _:=Subtype.ext (h.sup _ _)
 size_eq x _ h':=h.size_eq (fun i => x i) h'
 congr h':=Subtype.ext (h.congr (h'.mono fun _ => congrArg Subtype.val))
variable [∀ i,CompleteSpace (X i)] [CompleteSpace Y]
variable {M:Type*}
open Score
lemma exists_scores [u.NeBot] (h:RoomMerge u φ) (ht:φ (fun _ => ⊤)=⊤)
  (f : ∀ i,M → Score (X i)) (r:Term M → ℝ → ℝ)
  (hr : ∀ e, ∀ᶠ i in u, ∀ a,size ((e.eval (f i)).level a)=r e a):
  ∃ g:M → Score Y, ∀ (e:Term M) a,
   (e.eval g).level a=φ (fun i => (e.eval (f i)).level a):=by
 have htop : ∀ᶠ i in u,size (⊤:Y)=size (⊤:X i):=by
  have h₀ : ∀ᶠ i in u,size (⊤:X i)=r (.const 0) 0:=by
   filter_upwards [hr (.const 0)] with i hi
   simpa using hi 0
  filter_upwards [h₀] with i hi
  rw [hi, ← ht,h.size_eq _ h₀]
 have val (e:Term M):Score.Valid (fun a => φ (fun i => (e.eval (f i)).level a)):=by
  obtain ⟨i,hi,it⟩:=((hr e).and htop).exists
  refine valid_of_rank_match ?_ (e.eval (f i)) ?_ it
  · exact fun _ _ ha => h.mono (fun i => (e.eval (f i)).antitone ha)
  · intro a
    rw [hi]
    exact h.size_eq _ ((hr e).mono (fun _ hm => hm a))
 let G e:=Score.ofValid _ (val e)
 let g m:=G (.atom m)
 refine ⟨g,fun e => ?_⟩
 induction e with
 | atom => exact fun _ => rfl
 | const c =>
   intro a
   by_cases hac:a≤c <;> simp [hac,ht,h.bot]
 | shift e c ih => simp [ih]
 | scale e c ih =>
   rcases le_or_gt c 0 with hc|hc
   · intro a
     by_cases ha:a≤0 <;> simp [scale_of_nonpos _ hc,ha,ht,h.bot]
   · simp [level_scale _ hc,ih]
 | inf e d ih jh =>
   intro a
   rw [Term.eval,level_inf,ih,jh]
   exact (h.inf _ _).symm
 | add e d ih jh =>
   have hi:e.eval g+d.eval g=G (e.add d):=by
    rw [add_eq_iff']
    intro a b
    rw [ih,jh,← h.inf,← h.sup]
    exact ⟨h.mono (fun i => inf_le_level_add le_rfl),
     h.mono (fun i => level_add_le_sup le_rfl)⟩
   rw [Term.eval,hi]
   exact fun _ => rfl
lemma law_of_scores [u.NeBot] (h:RoomMerge u φ)
  {K : ∀ i,X i} {r:Term M → ℝ → ℝ}
  (f : ∀ i,M → Score (Iic (K i)))
  (hr : ∀ e, ∀ᶠ i in u, ∀ a,size ((e.eval (f i)).level a)=r e a):
  Law r (φ K) (fun m a => φ (fun i => ((f i m).level a:X i))):=by
 obtain ⟨g,hg⟩:=(h.interval K).exists_scores rfl f r hr
 refine ⟨g,fun m a => congrArg Subtype.val (hg (.atom m) a),fun e a => ?_⟩
 rw [hg]
 exact (h.interval K).size_eq _ ((hr e).mono (fun _ hi => hi a))
lemma law [u.NeBot] (h:RoomMerge u φ)
  {K : ∀ i,X i} {d : ∀ i,M → ℝ → X i} {r:Term M → ℝ → ℝ}
  (hl : ∀ᶠ i in u,Law r (K i) (d i)):
  Law r (φ K) (fun m a => φ (fun i => d i m a)):=by
 classical
 let f i:=if hi:Law r (K i) (d i) then hi.scores else fun _ => 0
 have he:(fun m a => φ (fun i => d i m a)) =
   fun m a => φ (fun i => ((f i m).level a:X i)):=by
  funext m a
  apply h.congr
  filter_upwards [hl] with i hi
  rw [show f i=_ from dite_eq_left hi,hi.level]
 rw [he]
 apply h.law_of_scores
 intro e
 filter_upwards [hl] with i hi
 rw [show f i=_ from dite_eq_left hi]
 exact hi.size_eval e
end RoomMerge
variable {ι:Type} {P:ι → Pencil}
def Table.merge (φ:(∀ i,X i) → Y) (t : ∀ i,Table P (X i)):Table P Y where
 cut Q:=φ (fun i => (t i).cut Q)
 jet j x a:=φ (fun i => (t i).jet j x a)
namespace RoomMerge
variable {u:Filter I} {φ:(∀ i,X i) → Y}
lemma raw (h:RoomMerge u φ) (t : ∀ i,Table P (X i)) (Q:Pole):
  (Table.merge φ t).raw Q=fun m a => φ (fun i => (t i).raw Q m a):=by
 funext m a
 cases m
 · simp only [Table.raw]
   split_ifs <;> first | rfl | exact h.bot.symm
 · exact (h.inf _ _).symm
variable [∀ i,CompleteSpace (X i)] [CompleteSpace Y]
lemma models [u.NeBot] (h:RoomMerge u φ)
  {t : ∀ i,Table P (X i)} {r:ℝ → Term (Marker P) → ℝ → ℝ} {w:ℝ}
  (ht : ∀ᶠ i in u,(t i).Models r w):
  (Table.merge φ t).Models r w where
 sup ha hb:=
  (h.congr (ht.mono (fun _ hi => hi.sup ha hb))).trans (h.inf _ _)
 size_eq ha:=h.size_eq _ (ht.mono (fun _ hi => hi.size_eq ha))
 jet_le i x a:=h.le (ht.mono (fun _ hi => hi.jet_le i x a))
 law ha:=by rw [h.raw]; exact h.law (ht.mono (fun _ hi => hi.law ha))
end RoomMerge
end BSD.P2
end CurveBSD
end
end
