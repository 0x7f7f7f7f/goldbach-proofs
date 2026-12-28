import Conjectures.Goldbach.Bsd386Dispersion.Volume097
import Conjectures.Goldbach.Bsd386Dispersion.Volume098
import Conjectures.Goldbach.Bsd386Dispersion.Volume099
import Conjectures.Goldbach.Bsd386Dispersion.Volume100
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.BaseChange
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Probe
open H SharedCat
variable {A:Arith}
open Film Tape.K10.Far
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F:Level} {z:TimeAxis} {a b:ℝ} {m:Mesh}
variable (r:Nat.Primes)
namespace Pass
variable (U V:Pass F m z a b)
variable (P:Block F 1) (Q:Block F z)
def cells:=U.credit⊓V.credit
def fixed:=min (U.radix r P Q) (V.radix r P Q)
def fee (i):=min (U.cross P Q i) (V.cross P Q i)
lemma fixed_nn:0≤U.fixed r V P Q:=le_min (radix_nonneg ..) (radix_nonneg ..)
lemma fee_nn (i):0≤U.fee V P Q i:=le_min (cross_nonneg ..) (cross_nonneg ..)
def length (i:Index F) (δ:ℝ):=((m.stripe i).len-2*δ)/F.degree
def bill (δ:ℝ):=
 U.fixed r V P Q +
  ∑ i∈(U.cells V).supp,U.fee V P Q i*length (m:=m) i δ
def mark (δ:ℝ):=
 min U.claim V.claim +
  ∑ i∈(U.cells V).supp,(U.cells V).h i*length (m:=m) i δ
lemma limit (L:Block.Flight F 1) (R:Block.Flight F z) (δ):
  Tendsto (fun j => U.bill r V (L.b j.2) (R.b j.1) δ) trials (𝓝 (U.mark V δ)):=by
 unfold bill mark
 refine Tendsto.add ((U.radix_limit r L R).min (V.radix_limit r L R)) ?_
 exact tendsto_finsetSum _ fun i _ =>
  ((U.cross_limit L R i).min (V.cross_limit L R i)).mul_const _
lemma final_mark:
  Tendsto (U.mark V) (𝓝[>] 0)
   (𝓝 (min U.claim V.claim+(U.cells V).prof.mu)):=by
 have c:Continuous (U.mark V):=by unfold mark length; fun_prop
 have h:=c.continuousWithinAt (s:=Set.Ioi 0) (x:=0)
 unfold ContinuousWithinAt at h
 rwa [show U.mark V 0=min U.claim V.claim+(U.cells V).prof.mu by
  simp [mark,length,Step.mu_prof,Stripe.κ]] at h
variable {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d)
variable (A) in
def depth (n:ℝ):=
 A.shiftP r (U.fixed r V P Q) +
  ∑ i∈(U.cells V).supp,(inset hd hm i).depth A (U.fee V P Q i) n
omit [H.Good A] in
lemma cost:
  Tendsto (fun n => (U.depth A r V P Q hd hm n).cost) atTop (𝓝 (U.bill r V P Q δ)):=by
 simp only [depth,Depth.cost_add,Depth.cost_sum,Shift.cost_apply _ (U.fixed_nn ..),
  Arith.shiftP,Arith.weight_shiftBase,one_mul,bill]
 refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)
 have l:=(inset hd hm i).tendsto_cost A (U.fee_nn V P Q i)
 rwa [Stripe.κ,inset_len] at l
variable
 (lp : ∀ i,(inset hd hm i).Sends (based m 1 i) P.stripe)
 (lq : ∀ i,(inset hd hm i).Sends (based m z i) Q.stripe)
include lp lq
lemma falls (X:Pass F m z a b) (f:U.fixed r V P Q≤X.radix r P Q)
  (g : ∀ i,U.fee V P Q i≤X.cross P Q i):
  ∀ᶠ n in atTop,(X.S T r n).push (eval T a b P Q)≤(U.depth A r V P Q hd hm n).down _:=by
 let c:=(U.cells V).supp
 filter_upwards [
  c.eventually_all.mpr (fun i _ => X.cross_fall T r P Q (lp i) (lq i) (g i)),
  c.eventually_all.mpr (fun i _ => (inset hd hm i).sectors_avoid r)] with n h avoid
 rw [depth,Depth.Coprm.down_inf,Depth.down_finset_sum]
 · exact le_inf (X.radix_fall T r P Q f n) (Finset.le_inf h)
 · intro i _ j _ h
   apply Stripe.depth_coprm A
   exact (lp i).disjoint (lp j) (by rw [based_one,based_one]; exact m.disjoint h)
 · exact Depth.coprm_sum_right fun i hi => (Stripe.depth_coprm_p _ A r (avoid i hi) _ _).symm
omit lp lq
def leak (D:Cut (T.obj a ⊗ T.obj b)):=
 dirDist (U.cut T r 1⊔V.cut T r 1) D
include lp lq
lemma trial (D:Cut (T.obj a ⊗ T.obj b)) (hD:Clear D)
  (price : ∀ Z,Rational Z → Z≤pullCut (eval T a b P Q) ⊥ →
   cutDeg Z+P.p.nu*dirDist Z D≤0):
  P.p.nu*U.leak T r V D ≤
   (P.m*Q.m)*(P.p.nu+(a+z.R*b-U.bill r V P Q δ)⁺ + P.error T a+Q.error T b):=by
 have rk (n):dirDist (liftCut (U.S T r n)⊔liftCut (V.S T r n)) D=U.leak T r V D:=by
  rw [U.lift T,V.lift T]
  exact ((U.orbit T r).sup (V.orbit T r)).dirDist (T.orbit_clear F hD) (low n)
 refine (charge_lim _ D P.nu_pos price (a+z.R*b) (U.cost r V P Q hd hm) rk
  (U.cheap T r) (V.cheap T r)
  (U.falls T r V P Q hd hm lp lq U (min_le_left ..) (fun _ => min_le_left ..))
  (U.falls T r V P Q hd hm lp lq V (min_le_right ..) (fun _ => min_le_right ..))).trans ?_
 have:=tensorSlope_good A
 refine (add_le_add_right (deviation_tensor_le (P.M T a) (Q.M T b) ..) _).trans_eq ?_
 rw [mass_tensor,P.rank T,Q.rank T,Block.error,Block.error,TimeType.one_R,one_mul]
 field_simp [P.m_pos.ne',Q.m_pos.ne']
 ring
end Pass
end BSD.P2.Edges.Probe
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Probe
open H SharedCat
variable {A:Arith}
open Film Tape.K10.Far
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F:Level} {z:TimeAxis} {a b:ℝ} {m:Mesh}
variable (r:Nat.Primes)
namespace Block.Flight
def test (F:Level):Block.Flight F 1:=⟨fun i => ⟨FreqBox.testBox 0 i⟩,FreqBox.testBox_thin 0⟩
lemma enlarge (N:Flight F z) : ∃ R:Flight F z,
  Tendsto (fun n => (R.b n).m/(N.b n).m) atTop (𝓝 1) ∧
  ∀ᶠ n in atTop,(N.b n).p.StrictlyInside (R.b n).p:=by
 obtain ⟨C,h,p,e⟩:=N.thin.enlarge
 refine ⟨⟨fun i => ⟨C i⟩,h⟩,?_,?_⟩
 · simpa [Block.m,Block.p,FreqBox.mu_pulse,div_div_div_cancel_right₀
    (Nat.cast_ne_zero (R:=ℝ) |>.mpr F.degree_pos.ne')] using p
 · filter_upwards [e] with n hn
   exact FreqBox.strictlyInside_pulse _ _ hn.1 hn.2.1 hn.2.2
end Block.Flight
lemma Block.lsc (P:Block F z):P.p.Lsc:=FreqBox.lsc_pulse ..
lemma Block.level (P:Block F z):P.p.AtLevel F:=FreqBox.atLevel_pulse ..
namespace Pass
lemma price (L:Block.Flight F 1) (R N:Block.Flight F z)
  (inside : ∀ᶠ n in atTop,(N.b n).p.StrictlyInside (R.b n).p):
  ∀ᶠ j in trials, ∀ Z,Rational Z → Z≤pullCut (eval T a b (L.b j.2) (R.b j.1)) ⊥ →
   cutDeg Z+(L.b j.2).p.nu*dirDist Z (T.diag a b (N.b j.1).p)≤0:=by
 rw [trials,eventually_curry_iff]
 filter_upwards [inside] with n hn
 obtain ⟨δ,hd,g⟩:=T.diag_compare (R.b n).lsc (N.b n).lsc
  (R.b n).level (N.b n).level hn
 filter_upwards [L.thin.within_pulse F hd] with j hj Z h le
 rw [eval,pullCut_tensor_bot,Block.pull T,Block.pull T] at le
 exact ((g (L.b j).lsc (L.b j).level hj a b).2 Z h le).trans (cutDeg_nonpos _)
variable (U V:Pass F m z a b) (ha:0<a) (hb:0<b)
variable (N:Block.Flight F z)
include ha hb in
lemma fixed_bound {δ : ℝ} (hd : 0 < δ) (hm : 2*δ < m.d)
  {t:ℝ} (ht:(a+z.R*b-U.mark V δ)⁺ < t):
  ∀ᶠ n in atTop,U.leak T r V (T.diag a b (N.b n).p)/(N.b n).m≤t:=by
 obtain ⟨R,ratio,inside⟩:=N.enlarge
 let L:=Block.Flight.test F
 let w:=a+z.R*b
 let rhs (j:ℕ×ℕ):=
  ((R.b j.1).m/(N.b j.1).m) *
   ((L.b j.2).p.nu+(w-U.bill r V (L.b j.2) (R.b j.1) δ)⁺ +
    (L.b j.2).error T a+(R.b j.1).error T b) /
   ((L.b j.2).p.nu/(L.b j.2).m)
 have lim:Tendsto rhs trials (𝓝 (w-U.mark V δ)⁺):=by
  have s:=L.ratio
  rw [TimeType.one_R] at s
  have p:=((U.limit r V L R δ).const_sub w).max (tendsto_const_nhds (x:=0))
  have q:=(L.nu.comp trials_snd).add p
  have e:=q.add ((L.error T r ha).comp trials_snd)
  simpa only [zero_add,add_zero,one_mul,div_one] using!
   ((ratio.comp trials_fst).mul (e.add ((R.error T r hb).comp trials_fst))).div
    (s.comp trials_snd) one_ne_zero
 suffices ∀ᶠ j in trials,U.leak T r V (T.diag a b (N.b j.1).p)/(N.b j.1).m≤t by
  simpa only [trials,eventually_curry_iff,eventually_const] using this
 filter_upwards [lim.eventually (ge_mem_nhds ht),price T (a:=a) (b:=b) L R N inside,
  trials_snd.eventually (L.sends hd hm),trials_fst.eventually (R.sends hd hm)]
  with j hi price sp sq
 apply le_trans _ hi
 have pay:=U.trial T r V _ _ hd hm sp sq _
  (T.clear_diag a b (N.b j.1).lsc.nonneg) price
 unfold rhs
 rw [le_div_iff₀' (div_pos (Block.nu_pos _) (Block.m_pos _)),
  div_mul_div_comm,div_le_iff₀ (mul_pos (Block.m_pos _) (Block.m_pos _))]
 refine pay.trans_eq ?_
 field_simp [(N.b j.1).m_pos.ne']
 rfl
def total:=min U.claim V.claim+(U.credit.prof⊓V.credit.prof).mu
lemma total_le:U.total V≤a+z.R*b:=by
 rw [total,add_comm]
 exact (add_le_add (Profile.mu_mono inf_le_left) (min_le_left ..)).trans U.bound
include ha hb in
lemma seam {t:ℝ} (ht:a+z.R*b-U.total V<t):
  ∀ᶠ n in atTop,U.leak T r V (T.diag a b (N.b n).p)/(N.b n).m≤t:=by
 have l:Tendsto (U.mark V) (𝓝[>] 0) (𝓝 (U.total V)):=by
  simpa [total,cells] using U.final_mark V
 obtain ⟨δ,g,h,k⟩:=(((l.const_sub (a+z.R*b)).eventually (gt_mem_nhds ht)).and
  ((show ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and
   (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos m.pos))))).exists
 exact U.fixed_bound T r V ha hb N h (by linarith only [k])
  (max_lt g ((sub_nonneg.mpr (U.total_le V)).trans_lt ht))
end Pass
end BSD.P2.Edges.Probe
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat Stage Film Probe
variable {A:Arith} [Shifts A] [H.Good A]
namespace Reduction
section
variable {T:Tape A} [T.Good] {F:Level} {r:Nat.Primes}
variable {z:TimeAxis} {a b:ℝ}
private lemma factors : ∃ c:ℕ → ℝ,(∀ k,0≤c k)∧(∀ k,c k<1) ∧
  Tendsto c atTop (𝓝 1):=by
 refine ⟨fun k => 1-(Mesh.test k).d,
  fun k => sub_nonneg.mpr ((Mesh.test k).le.trans (by norm_num)),
  fun k => sub_lt_self _ (Mesh.test k).pos,?_⟩
 simpa using Mesh.tendsto_test.const_sub 1
variable {U:(stage T F r).Claim a} {h:Modulator} {d:ℕ → ℝ}
private structure Minor (z:TimeAxis) (U:(stage T F r).Claim a) (h:Modulator) where
 ax (k:ℕ):Axis F (Mesh.test k) z a
 convergence:Tendsto (fun k => (ax k).drop) atTop (𝓝 (a-U.width))
 le k:(ax k).step.prof≤U.f.left z⁻¹
 mass:Tendsto (fun k => (ax k).step.prof.mu) atTop (𝓝 U.f.mu)
 contains k : ∀ᶠ n in atTop,pr (U.call h n)≤(ax k).cut T r 1
private lemma call_le (n) {m:Mesh} {B:Axis F m z a}
  (hf:B.step.prof≤(h.r n•U.f).left z⁻¹)
  (hw:U.x n≤B.x):
  pr (U.call h n)≤B.cut T r 1:=by
 have g:B.f≤h.r n•U.f:=by
  intro x
  simpa [Axis.f] using hf (z⁻¹*x)
 rw [Claim.call,Stage.pre_slot _ (smul_nonneg (h.nonneg n) U.phase.nonneg),
  Axis.cut,Profile.right_one]
 change T.kernel a (h.r n•U.f)⊓pushCut (T.radix r (U.x n) a) ⊤≤_
 refine inf_le_inf (T.kernel_antitone _ B.phase.nonneg g) ?_
 rw [← T.radix_comp r hw B.le,pushCut_comp]
 exact pushCut_mono _ le_top
private lemma minor (ha:0<a) (i:U.Active h d) (pos : ∀ n,0≤d n)
  (z:TimeAxis):Nonempty (Minor z U h):=by
 have hx:U.width≤a:=le_of_tendsto' U.lim U.hx
 have hx':U.f.mu≤U.width:=by
  apply sub_nonneg.mp
  exact ge_of_tendsto (U.ylim h) (i.mono fun n e => (pos n).trans e)
 obtain ⟨c,hc,lt,lim⟩:=factors
 obtain ⟨p,l,f,le,eq⟩:=(U.phase.left z⁻¹).exists_lower
 have mu:p.mu=U.f.mu:=by
  rw [← Profile.mu_left U.f z⁻¹]
  exact MeasureTheory.integral_congr_ae eq
 change p.AtLevel F at f
 let q k:=l.toBasic.inner F (Mesh.test k)
 have rise:p.Rises (fun k => (q k).prof):=l.rises_inner f Mesh.tendsto_test
 let ax (k):Axis F (Mesh.test k) z a:={
  step:=(q k).scale (hc k)
  x:=a-c k*(a-U.width)
  le:=sub_le_self _ (mul_nonneg (hc k) (sub_nonneg.mpr hx))
  room:=by
   rw [Step.scale_prof,Profile.mu_smul]
   refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((Profile.mu_mono (rise.le k)).trans (mu.le.trans hx')) (hc k)) ?_
   linarith only [mul_lt_mul_of_pos_right (lt k) ha] }
 have less k s (hs : c k ≤ s) : (ax k).step.prof ≤ (s • U.f).left z⁻¹ := by
  simp only [ax,Step.scale_prof,Profile.left_smul]
  exact (smul_le_smul_of_nonneg_right hs (rise.nn k)).trans
   (smul_le_smul_of_nonneg_left ((rise.le k).trans le) ((hc k).trans hs))
 refine ⟨⟨ax,?_,fun k => by simpa using less k _ (lt k).le,?_,fun k => ?_⟩⟩
 · simpa [ax,Axis.drop] using lim.mul_const (a-U.width)
 · simpa [ax,mu] using lim.mul rise.mu
 · have later : ∀ᶠ n in atTop,U.x n≤(ax k).x:=by
    rcases hx.eq_or_lt with h|h
    · exact .of_forall fun n => by simpa [ax,h] using U.hx n
    · exact U.lim.eventually (ge_mem_nhds (by
       dsimp [ax]
       linarith only [mul_lt_mul_of_pos_right (lt k) (sub_pos.mpr h)]))
   filter_upwards [later,h.lim.eventually (le_mem_nhds (lt k))] with n nw nc
   exact call_le n (less _ _ nc) nw
variable {U':(stage T F r).Claim a} {V V':(stage T F r).Claim b}
private def sheet (x:Minor 1 U h) (y:Minor z V h) (k):Pass F (Mesh.test k) z a b:=⟨x.ax k,y.ax k⟩
omit [H.Good A] in
private lemma contains (x:Minor 1 U h) (y:Minor z V h) (k):
  ∀ᶠ n in atTop,
   pr ((plus (U.call h n) (V.call h n)))≤(sheet x y k).cut T r 1:=by
 filter_upwards [x.contains k,y.contains k] with n l r
 exact tensorCut_mono l r
omit [H.Good A] in
private lemma low (x:Minor 1 U h) (y:Minor z V h) (k):
  (sheet x y k).credit.prof≤combine z U.f V.f:=by
 simp only [Pass.credit,Step.add_prof,Step.scale_prof,sheet]
 exact add_le_add (by simpa using x.le k)
  (smul_le_smul_of_nonneg_left (y.le k) z.R_pos.le)
omit [H.Good A] in
private lemma credit (x:Minor 1 U h) (y:Minor z V h):
  Tendsto (fun k => (sheet x y k).credit.prof.mu) atTop (𝓝 (combine z U.f V.f).mu):=by
 simp only [Pass.credit,Step.add_prof,Step.scale_prof,sheet,Profile.mu_add,Profile.mu_smul,
  mu_combine]
 exact x.mass.add (y.mass.const_mul z.R)
omit [H.Good A] in
private lemma drop (x:Minor 1 U h) (y:Minor z V h):
  Tendsto (fun k => (sheet x y k).claim) atTop
   (𝓝 (a+z.R*b-(U.room+z.R*V.room)-(combine z U.f V.f).mu)):=by
 rw [mu_combine,Claim.room,Claim.room,show
   a+z.R*b-(U.width-U.f.mu+z.R*(V.width-V.f.mu))-(U.f.mu+z.R*V.f.mu)
   = a-U.width+z.R*(b-V.width) by ring]
 exact x.convergence.add (y.convergence.const_mul _)
omit [H.Good A] in
private lemma pair (x:Minor 1 U h) (y:Minor z V h) (x':Minor 1 U' h) (y':Minor z V' h)
  (e:combine z U.f V.f=combine z U'.f V'.f)
  (er:U.room+z.R*V.room=U'.room+z.R*V'.room):
  Tendsto (fun k => a+z.R*b-(sheet x y k).total (sheet x' y' k))
   atTop (𝓝 (U.room+z.R*V.room)):=by
 have d:=(drop x y).min (drop x' y')
 rw [← er,← e,min_self] at d
 suffices Tendsto (fun k => ((sheet x y k).credit.prof⊓(sheet x' y' k).credit.prof).mu)
   atTop (𝓝 (combine z U.f V.f).mu) by
  simpa only [Pass.total,sub_add_cancel,sub_sub_cancel] using
   (d.add this).const_sub (a+z.R*b)
 have g:=((credit x y).add (credit x' y')).sub_const (combine z U.f V.f).mu
 rw [← e,add_sub_cancel_right] at g
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le g (credit x y) (fun k => ?_)
  (fun _ => Profile.mu_mono inf_le_left)
 rw [sub_le_iff_le_add, ← Profile.mu_add, ← inf_add_sup,Profile.mu_add]
 exact add_le_add le_rfl (Profile.mu_mono (sup_le (low x y k) (by rw [e]; exact low x' y' k)))
end
lemma compares (T:Tape A) [T.Good] (F:Level) (r:Nat.Primes):
  (stage T F r).Compares:=by
 intro z N a b ha hb h U U' V V' hu hv hu' hv' e g t ht
 have pos n:=mul_nonneg z.R_pos.le (N.m.pos n).le
 obtain ⟨x⟩:=minor ha hu pos 1
 obtain ⟨x'⟩:=minor ha hu' pos 1
 obtain ⟨y⟩:=minor hb hv (fun n => (N.m.pos n).le) z
 obtain ⟨y'⟩:=minor hb hv' (fun n => (N.m.pos n).le) z
 obtain ⟨k,hk⟩:=((pair x y x' y' e g).eventually (gt_mem_nhds ht)).exists
 let flight:Block.Flight F z:=⟨fun n => ⟨N.B n⟩,N.thin⟩
 filter_upwards [Pass.seam T r (sheet x y k) (sheet x' y' k) ha hb flight hk,
  contains x y k,contains x' y' k] with n hn i j
 rw [dirDist_pr]
 exact (div_le_div_of_nonneg_right (dirDist_mono_left (sup_le_sup i j) _) (N.m.pos n).le).trans hn
end Reduction
end BSD.P2.Edges.Opp
end CurveBSD
end
end
namespace CurveBSD.BSD.P2.Edges.Opp
variable {A:H.Arith} [H.Shifts A] [H.Good A] (T:Tape A) [T.Good]
lemma compare (F:Level) (r:Nat.Primes):(stage T F r).Compares:=by
 exact Reduction.compares T F r
end CurveBSD.BSD.P2.Edges.Opp
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
lemma AV.exists_biext_ample {K:Type} [Field K] (A:AV K):
  ∃ P:Biext A.toGS A.toGS,(P.diagonal (𝟙 _)).IsAmpleClosed:=by
 exact AV.exists_biext_ample_saw A.seeSaw
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory AlgebraicGeometry
open Polynomial
namespace BSD.Common.Intersection
variable {K:Type} [Field K]
namespace Embedding
lemma nonempty (A:GS K) [A.IsAV]:Nonempty (Embedding A):=by
 obtain ⟨P,n,-,m,s,h⟩:=AV.exists_biext_ample ⟨A,inferInstance⟩
 exact ⟨⟨P,n,m,s,h⟩⟩
variable {A B:GS K} [AlgebraicGeometry.IsIntegral A.scheme.left]
variable (A)
abbrev generic:=(A.space.eta:A.pts A.space.ff)
variable {A}
lemma full (e:Embedding A):(e.system (generic A)).Full:=by
 let L:=IntermediateField.adjoin K (e.system (generic A)).ratios
 obtain ⟨b,h⟩:=e.descends (generic A) L (IntermediateField.subset_adjoin _ _)
 have hs:A.space.support b=genericPoint _:=by
  rw [←A.space.support_eta, ←Sch.support_map (X:=A.space) L.val.toRingHom L.val.comp_algebraMap b]
  exact congrArg _ h
 have gen:A.space.Generic b:=by
  intro x
  rw [Subsingleton.elim x (IsLocalRing.closedPoint L)]
  exact hs
 obtain ⟨i,rfl⟩:=gen.exists_mapPts_eta
 have eq:L.val.comp i = .id K A.space.ff:=by
  apply A.space.eta_inj'
  rw [←Sch.mapPts_mapPts,Sch.mapPts_id]
  exact h
 refine top_unique (fun x _=> ?_)
 have hx:(i x:A.space.ff)=x:=DFunLike.congr_fun eq x
 rw [←hx]
 exact (i x).prop
lemma exists_trans_ratio [IsAlgClosed K] [IsSeparated B.scheme.hom]
  (e:Embedding B) {u:A ⟶ B} (hu:u≠0):
  ∃ x∈(e.system (u.onPts _ (generic A))).ratios,Transcendental K x:=by
 by_contra! hn
 let L:IntermediateField K A.space.ff:=⊥
 obtain ⟨b,h⟩:=e.descends (u.onPts _ (generic A)) L (fun x hx =>
  (show IsAlgebraic K x from not_not.mp (hn x hx)).isIntegral.mem_intermediateField_of_minpoly_splits
   ((IsAlgClosed.splits _).map _))
 let j:=(IntermediateField.botEquiv K A.space.ff).toAlgHom
 let c:=B.mapPts j b
 have hc:B.mapPts (Algebra.ofId K A.space.ff) c=u.onPts _ (generic A):=by
  rw [←h]
  unfold c
  rw [GS.mapPts_mapPts]
  congr 2
  ext x
  obtain ⟨y,e⟩:=x.prop
  have ey:algebraMap K L y=x:=Subtype.ext e
  rw [←ey,AlgHom.commutes,AlgHom.commutes]
 let v:A.space ⟶ B.space:={
  app i _:=B.map i rfl c
  naturality i h x:=(B.map_map_eq h _).symm
 }
 have eq:v=u.space:=Sch.hom_ext_eta hc
 have ec:c=0:=by
  have w:=congrArg (fun v=> v.onPts K (0:A.pts K)) eq
  change B.map (.id K) _ c=u.onPts K 0 at w
  rwa [B.map_id,map_zero] at w
 apply hu
 refine GS.hom_ext (fun i x=> ?_)
 change u.space.app i x=(0:B.pt i)
 rw [←eq]
 change B.map _ _ c=0
 rw [ec,map_zero]
end Embedding
lemma avIntegral (A:GS K) [A.IsAV]:AlgebraicGeometry.IsIntegral A.scheme.left:=
 GeometricallyIntegral.isIntegral_of_subsingleton A.scheme.hom
noncomputable local instance projection491L108p1:BsdAux.TypeOf (@avIntegral) := @avIntegral
namespace Embedding
variable {A B:GS K} [A.IsAV] [B.IsAV]
lemma trdim_ff (A:GS K) [A.IsAV]:trdim K A.space.ff=A.dim:=by
 rw [trdim,A.space.dim_eq_trdeg.2,Cardinal.toNat_natCast]
section
variable (e:Embedding B) (U:LinSys K A.space.ff)
def height (u:A ⟶ B):ℕ:=
 U.degree (e.system (u.onPts _ (generic A)))
lemma height_para (u v:A ⟶ B):
  e.height U (u+v)+e.height U (u-v)=2*(e.height U u+e.height U v):=
 e.degree_para U _ _
lemma height_pos [IsAlgClosed K] (h:U.Full) {u:A ⟶ B} (hu:u≠0):
  0<e.height U u:=
 let ⟨_,hx,ht⟩:=e.exists_trans_ratio hu
 h.degree_pos hx ht
end
private lemma exists_positive_quad_ac (A B:GS K) [A.IsAV] [B.IsAV] [IsAlgClosed K]:
  ∃ q:(A ⟶ B) → ℕ,
   (∀ f g,q (f+g)+q (f-g)=2*(q f+q g))∧(∀ f,f≠0 → 0<q f):=by
 obtain ⟨e⟩:=nonempty B
 obtain ⟨s⟩:=nonempty A
 exact ⟨e.height (s.system (generic A)),e.height_para _,fun _=> e.height_pos _ s.full⟩
lemma exists_positive_quad (A B:GS K) [A.IsAV] [B.IsAV]:
  ∃ q:(A ⟶ B) → ℕ,
   (∀ f g,q (f+g)+q (f-g)=2*(q f+q g))∧(∀ f,f≠0 → 0<q f):=by
 let i:=algebraMap K (AlgebraicClosure K)
 obtain ⟨q,h,p⟩:=exists_positive_quad_ac (A.bc i) (B.bc i)
 exact ⟨fun f=> q (f.bc i),fun f g=> h (f.bc i) (g.bc i),
  fun f u=> p _ (fun v=> u (GS.bc_injective_ff (ff_field i) v))⟩
section Volume
private lemma vol_map (u:A ⟶ B) [IsDominant u.space.scheme.left] (h:A.dim≤B.dim)
  {C:GS K} (e:Embedding C) (c:C.pts B.space.ff):
  (e.system (C.mapPts u.space.ffMap c)).vol =
   u.space.genericDegree*(e.system c).vol:=by
 let:=u.space.ffMap.toRingHom.toAlgebra
 have:IsScalarTower K B.space.ff A.space.ff:=
  .of_algebraMap_eq' u.space.ffMap.comp_algebraMap.symm
 have:Module.Finite B.space.ff A.space.ff:=u.space.ffMap_finite_of_dim h
 exact e.vol_system_map A.space.ff c
variable (e:Embedding A)
def deg (u:End A):ℚ:=
 (e.system (u.asHom.onPts _ (generic A))).vol/(e.system (generic A)).vol
lemma deg_one:e.deg 1=1:=
 div_self e.full.vol_pos.ne'
lemma deg_mul_aux (u v:End A) [IsDominant u.asHom.space.scheme.left]:
  e.deg (v*u)=e.deg v*u.asHom.space.genericDegree:=by
 unfold deg
 change (e.system (v.asHom.onPts _ (u.asHom.onPts _ (generic A)))).vol/_=_
 have eq:A.mapPts u.asHom.space.ffMap (generic A)=u.asHom.onPts _ (generic A):=
  u.asHom.space.map_ffMap
 rw [←eq,v.asHom.onPts_mapPts,vol_map u.asHom le_rfl]
 ring
lemma deg_eq (u:End A) [IsDominant u.asHom.space.scheme.left]:
  e.deg u=u.asHom.space.genericDegree:=by
 simpa only [one_mul,e.deg_one] using e.deg_mul_aux u 1
lemma deg_mul (u v:End A) [IsDominant u.asHom.space.scheme.left]:
  e.deg (v*u)=e.deg v*e.deg u:=by rw [e.deg_mul_aux,e.deg_eq u]
lemma deg_neg (u:End A):e.deg (-u)=e.deg u:=by
 unfold deg
 rw [←e.vol_neg (u.asHom.onPts _ (generic A))]
 rfl
lemma deg_nsmul (n:ℕ):
  e.deg (n•(1:End A))=(n:ℚ)^(2*A.dim):=by
 rw [deg,div_eq_iff e.full.vol_pos.ne', ←trdim_ff A, ←e.vol_nsmul]
 rfl
lemma deg_intCast (m:ℤ):e.deg m=(m:ℚ)^(2*A.dim):=by
 cases m with
 | ofNat n=> simpa only [nsmul_one,Int.ofNat_eq_natCast,Int.cast_natCast] using e.deg_nsmul n
 | negSucc n =>
   rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,Int.cast_neg,Int.cast_neg,e.deg_neg,
    (even_two_mul _).neg_pow]
   simpa only [nsmul_one,Int.cast_natCast] using e.deg_nsmul (n+1)
lemma genericDegree_nsmul (A:GS K) [A.IsAV] (n:ℕ)
  [h:IsDominant (n•(𝟙 A:A ⟶ A)).space.scheme.left]:
  (n•(𝟙 A:A ⟶ A)).space.genericDegree=n^(2*A.dim):=by
 obtain ⟨e⟩:=nonempty A
 have:IsDominant (n•(1:End A)).asHom.space.scheme.left:=h
 have eq:=e.deg_eq (n•(1:End A))
 rw [e.deg_nsmul] at eq
 exact_mod_cast eq.symm
lemma exists_poly (u:End A):
  ∃ P:ℚ[X],P.Monic∧P.natDegree=2*A.dim ∧
   ∀ t:ℤ,P.eval (t:ℚ)=e.deg (t-u):=by
 have pv:=e.poly_vol (-(u.asHom.onPts _ (generic A))) (generic A)
 rw [trdim_ff] at pv
 obtain ⟨P,hP,c,v⟩:=pv
 let Q:=P*C (e.system (generic A)).vol⁻¹
 have le:Q.natDegree≤2*A.dim:=natDegree_mul_le.trans (by simpa)
 have top:Q.coeff (2*A.dim)=1:=by
  unfold Q
  rw [coeff_mul_C,c,mul_inv_cancel₀ e.full.vol_pos.ne']
 refine ⟨Q,monic_of_natDegree_le_of_coeff_eq_one _ le top,
  natDegree_eq_of_le_of_coeff_ne_zero le (top.symm ▸ one_ne_zero),fun t=> ?_⟩
 unfold Q
 rw [eval_mul,eval_C, ←v,deg,div_eq_mul_inv,
  ←zsmul_one (R:=End A),sub_eq_add_neg,add_comm]
 rfl
end Volume
section Finite
variable [Finite K] (e:Embedding A)
omit [A.IsAV] in
lemma coord_frob {F:Type} [Field F] (i:K →+* F) (a:A.pt i):
  ∃ r:Fˣ, ∀ j,e.coord (A.frob.app i a) j=r*e.coord a j^Nat.card K:=by
 have h:=e.coord_map (a:=a) (b:=A.frob.app i a) (qfrob i) (qfrob_comp i) rfl
 simp only [qfrob_apply] at h
 exact ⟨_,h⟩
lemma degree_frob:e.deg (.of A.frob)=(Nat.card K:ℚ)^A.dim:=by
 obtain ⟨r,h⟩:=e.coord_frob _ (generic A)
 rw [deg,div_eq_iff e.full.vol_pos.ne', ←trdim_ff A, ←LinSys.vol_pow]
 apply LinSys.vol_eq_of_cl
 rw [map_pow]
 exact e.cl_of_coord _ _ r _ h
local instance {L:Type} [Field L] (i:K →+* L):
  AlgebraicGeometry.IsIntegral (A.bc i).space.scheme.left:=avIntegral (A.bc i)
local instance {L:Type} [Field L] (i:K →+* L):
  LocallyOfFiniteType (A.bc i).space.scheme.hom:=by
 haveI:IsProper (A.bc i).scheme.hom:=(@GS.IsAV.onModel L _ (A.bc i) _ (A.bc i).model).2.1
 exact inferInstanceAs (LocallyOfFiniteType (A.bc i).scheme.hom)
lemma height_frob {L:Type} [Field L] (i:K →+* L) (f:End A)
  (U:LinSys L (A.bc i).space.ff):
  (e.bc i).height U ((f.asHom ≫ A.frob).bc i) =
   Nat.card K * (e.bc i).height U (f.asHom.bc i):=by
 rw [height,height, ←LinSys.degree_pow]
 apply LinSys.degree_eq_of_cl
 rw [map_pow]
 obtain ⟨r,h⟩:=e.coord_frob ((algebraMap L _).comp i)
  ((f.asHom.bc i).onPts _ (generic (A.bc i)))
 exact (e.bc i).cl_of_coord _ _ r _ h
lemma exists_height_frob (A:GS K) [A.IsAV]:
  ∃ q:End A → ℕ,
   (∀ f g,q (f+g)+q (f-g)=2*(q f+q g)) ∧
   (∀ f,f≠0 → 0<q f) ∧
   ∀ f,q (.of (f.asHom ≫ A.frob))=Nat.card K * q f:=by
 let i:=algebraMap K (AlgebraicClosure K)
 obtain ⟨e⟩:=nonempty A
 let s:=e.bc i
 let U:=s.system (generic (A.bc i))
 refine ⟨fun f=> s.height U (f.asHom.bc i),fun f g=> s.height_para U (f.asHom.bc i) (g.asHom.bc i),?_,
  fun f=> e.height_frob i f U⟩
 intro f h
 exact s.height_pos U s.full (fun g=> h (End.ext (GS.bc_injective_ff (ff_field i) g)))
end Finite
end Embedding
end BSD.Common.Intersection
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory AlgebraicGeometry
namespace BSD.Common.GS
variable {K:Type} [Field K]
lemma genericDegree_nsmul (A:GS K) [A.IsAV]
  [AlgebraicGeometry.IsIntegral A.scheme.left]
  (n:ℕ) [IsDominant (n•(𝟙 A:A ⟶ A)).space.scheme.left]:
  (n•(𝟙 A:A ⟶ A)).space.genericDegree=n^(2*A.dim):=by
 exact Intersection.Embedding.genericDegree_nsmul A n
lemma exists_positive_quad (A B:GS K) [A.IsAV] [B.IsAV]:
  ∃ q:(A ⟶ B) → ℕ,
   (∀ f g,q (f+g)+q (f-g)=2*(q f+q g))∧(∀ f,f≠0 → 0<q f):=by
 exact Intersection.Embedding.exists_positive_quad A B
end BSD.Common.GS
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace GS.HomFiniteImpl
section Descent
variable {M:Type*} [AddCommGroup M] (q:M → ℕ)
  (hq : ∀ x y,q (x+y)+q (x-y)=2*(q x+q y))
  (hp : ∀ x,x≠0 → 0<q x)
include hq
lemma q_zero:q 0=0:=by
 have:=hq 0 0
 rw [zero_add,sub_zero] at this
 omega
lemma q_nsmul (n:ℕ) (x:M):q (n•x)=n^2*q x:=by
 induction n using Nat.twoStepInduction with
 | zero => simp [q_zero q hq]
 | one => simp
 | more n h₀ h₁ =>
   have e:=hq ((n+1)•x) x
   rw [h₁,show (n+1)•x-x=n•x from by rw [succ_nsmul,add_sub_cancel_right],
    h₀, ← succ_nsmul] at e
   exact Nat.add_right_cancel (e.trans (by ring))
include hp
lemma torsion_free:IsAddTorsionFree M:=by
 constructor
 intro n hn x y _ e
 rw [← sub_eq_zero]
 by_contra h
 have ep:0<q (n•(x-y)):=(q_nsmul q hq n _).symm ▸
  Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hn) _) (hp _ h)
 change n•x=n•y at e
 rw [smul_sub,e,sub_self,q_zero q hq] at ep
 exact Nat.lt_irrefl _ ep
lemma drop {n:ℕ} (hn:2<n) {x y z:M} (hx:x≠0)
  (hy:q y≤q x) (hz:n•z=x-y):q z<q x:=by
 by_contra! h
 have et:2*(q x+q y)<q (x-y):=by
  rw [← hz,q_nsmul q hq]
  calc 2*(q x+q y)
   _≤4*q x:=by omega
   _<n^2*q x:=Nat.mul_lt_mul_of_pos_right (by nlinarith only [hn]) (hp _ hx)
   _≤n^2*q z:=Nat.mul_le_mul_left _ h
 rw [← hq] at et
 omega
lemma moduleFinite {n:ℕ} (hn:2<n) (s:Set M) (hs:s.Finite)
  (h : ∀ u, ∃ t∈s, ∃ v,n•v=u-t):Module.Finite ℤ M:=by
 classical
 have repr (t:s) : ∃ y w,n•w=y-(t:M) ∧
   ∀ u v,n•v=u-(t:M) → q y≤q u:=by
  have h : ∃ d, ∃ y w,n•w=y-(t:M)∧q y=d:=
   ⟨_,t,0,by simp,rfl⟩
  obtain ⟨y,w,hw,hy⟩:=Nat.find_spec h
  exact ⟨y,w,hw,fun u v e ↦ hy.trans_le (Nat.find_min' h ⟨u,v,e,rfl⟩)⟩
 choose y w hw hy using repr
 let P:=Submodule.span ℤ (Set.range y)
 have hall : ∀ x,x∈P:=fun x ↦ (measure q).wf.induction x <| by
  intro u ih
  by_cases hu:u=0
  · rw [hu]; exact P.zero_mem
  obtain ⟨t,ht,v,hv⟩:=h u
  let i:s:=⟨t,ht⟩
  have e:n•(v-w i)=u-y i:=by
   rw [smul_sub,hv,hw]
   change u-t-(y i-t)=_
   abel
  rw [← eq_sub_iff_add_eq.mp e]
  exact P.add_mem (nsmul_mem (ih _ (drop q hq hp hn hu (hy i u v hv) e)) _)
   (Submodule.subset_span ⟨i,rfl⟩)
 have:=hs.fintype
 have e:P=⊤:=top_unique (fun x _ ↦ hall x)
 exact ⟨e ▸ (show P.FG from Submodule.fg_span (Set.finite_range _))⟩
end Descent
variable {K:Type} [Field K] (G H:GS K) [G.IsAV] [H.IsAV]
lemma hom_isAddTorsionFree:IsAddTorsionFree (G ⟶ H):=by
 obtain ⟨q,hq,hp⟩:=exists_positive_quad G H
 exact torsion_free q hq hp
lemma hom_finite:Module.Finite ℤ (G ⟶ H):=by
 obtain ⟨q,hq,hp⟩:=exists_positive_quad G H
 obtain ⟨n,hn,hn'⟩ : ∃ n:ℕ,2<n∧(n:K)≠0:=by
  by_cases h:((3:ℕ):K)=0
  · exact ⟨3+1,by decide,by rw [Nat.cast_add,h,zero_add,Nat.cast_one]; exact one_ne_zero⟩
  · exact ⟨3,by decide,h⟩
 obtain ⟨s,hs,h⟩:=hom_mod_finite G H hn'
 exact moduleFinite q hq hp hn s hs h
end GS.HomFiniteImpl
end BSD.Common
end CurveBSD
end
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common.GS
variable {K:Type} [Field K]
lemma hom_finite (G H:GS K) [G.IsAV] [H.IsAV]:
  Module.Finite ℤ (G ⟶ H):=by
 exact HomFiniteImpl.hom_finite G H
lemma hom_isAddTorsionFree (G H:GS K) [G.IsAV] [H.IsAV]:
  IsAddTorsionFree (G ⟶ H):=by
 exact HomFiniteImpl.hom_isAddTorsionFree G H
noncomputable instance projection494L29p1:BsdAux.TypeOf (@hom_finite) := @hom_finite
noncomputable instance projection494L29p2:BsdAux.TypeOf (@hom_isAddTorsionFree) := @hom_isAddTorsionFree
end BSD.Common.GS
end CurveBSD
end
noncomputable section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace GS
variable {K L M:Type} [Field K] [Field L] [Field M] {n:ℕ}
lemma IsAV.of_proper {G H:GS K} [G.IsSmooth] [G.GeomConnected] [H.IsAV]
  (u:G ⟶ H) (hu:IsProper u.scheme.left):G.IsAV:=
 have:IsProper G.scheme.hom:=by rw [← Over.w u.scheme]; infer_instance
 G.isAV_of_proper
private lemma finiteHeight_aux (A:GS K) [A.IsAV] [PerfectField K]:
  A.FiniteHeight:=by
 refine FiniteHeight.iff.mpr fun n hn ↦ .of_ker ?_ le_rfl
 apply finiteFree_ker_of_no_subgroup
 intro X _ _ _ i hi e
 have:=IsAV.of_proper i inferInstance
 rw [Preadditive.comp_nsmul,Category.comp_id] at e
 exact (nsmul_eq_zero_iff_right hn.ne').mp e
lemma IsAV.finiteHeight (A:GS K) [A.IsAV]:A.FiniteHeight:=
 FiniteHeight.of_bc (a:=algebraMap K (AlgebraicClosure K)) (finiteHeight_aux _)
lemma IsSemiAV.finiteHeight (G:GS K) [h:G.IsSemiAV]:G.FiniteHeight:=by
 obtain ⟨X,Y,i,p,_,e⟩:=h.exists_extension
 exact e.fpqc.finiteHeight (IsTorus.finiteHeight X) (IsAV.finiteHeight Y.toGS)
section Semi
variable (G H:GS K) [G.IsSemiAV] [H.IsSemiAV]
lemma finiteHeight:G.FiniteHeight:=IsSemiAV.finiteHeight G
variable {G H}
lemma NatHom.IsIsogeny.isFiniteIsogeny {u:G ⟶ H} (h:u.IsIsogeny):
  u.IsFiniteIsogeny:=
 h.finiteIsogeny G.finiteHeight H.finiteHeight
end Semi
lemma finOrder_tors (A:GS K) [A.IsAV] (hn:0<n):
  (A.tors n).finOrder=n^(2*A.dim):=
 have:=A.integral_of_smooth_conn
 have h:=A.finiteHeight.finiteIsogeny hn
 have:=h.dominant
 h.genericDegree.symm.trans (genericDegree_nsmul A n)
namespace TorsionImpl
private lemma cast_ne (f:K →+* L) (n:ℕ) [NeZero (n:L)]:(n:K)≠0:=
 fun e ↦ NeZero.ne (n:L) (by rw [← map_natCast f,e,map_zero])
lemma finite_pt (G:GS K) [G.FiniteType] (f:K →+* L) [Finite L]:
  Finite (G.pt f):=by
 infer_instance
lemma finite_ntors (G:GS K) [G.FiniteType] [G.IsSmooth]
  (f:K →+* L) (n:ℕ) [NeZero (n:L)]:
  Finite (ntors (G.pt f) n):=by
 have:=G.finiteFree_tors (cast_ne f n)
 exact (G.tors n).pt_finite f
lemma surjective_nsmul (G:GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
  (f:K →+* L) [IsAlgClosed L] (n:ℕ) [NeZero (n:L)]:
  Function.Surjective (fun x:G.pt f => n•x):=by
 exact (G.nsmul_finiteIsogeny (cast_ne f n)).surjective_app f
lemma bijective_ntors_map (G:GS K) [G.FiniteType] [G.IsSmooth]
  [IsAlgClosed L] {f:K →+* L} {g:K →+* M}
  (i:L →+* M) (h:i.comp f=g) (n:ℕ) [NeZero (n:L)]:
  Function.Bijective (ntors.map n (G.map i h)):=by
 have:=G.finiteFree_tors (cast_ne f n)
 exact (G.tors n).map_bijective_ac i h
lemma card_ntors (G:GS K) [G.IsAV]
  (f:K →+* L) [IsAlgClosed L] (n:ℕ) [NeZero (n:L)]:
  Nat.card (ntors (G.pt f) n)=n^(2*G.dim):=by
 have hn:=cast_ne f n
 have hn':0<n:=Nat.pos_of_ne_zero (fun e ↦ hn (by rw [e,Nat.cast_zero]))
 have:=G.integral_of_smooth_conn
 have:=G.nsmul_etale n (isUnit_iff_ne_zero.mpr hn)
 exact ((G.nsmul_finiteIsogeny hn).card_ker_eq f).trans (G.finOrder_tors hn')
end TorsionImpl
end GS
end BSD.Common
end CurveBSD
end
namespace CurveBSD.BSD.Common.GS
variable {K L M:Type} [Field K] [Field L] [Field M]
lemma finite_pt (G:GS K) [G.FiniteType] (f:K →+* L) [Finite L]:
  Finite (G.pt f):=by
 exact TorsionImpl.finite_pt G f
lemma finite_ntors (G:GS K) [G.FiniteType] [G.IsSmooth]
  (f:K →+* L) (n:ℕ) [NeZero (n:L)]:
  Finite (ntors (G.pt f) n):=by
 exact TorsionImpl.finite_ntors G f n
lemma surjective_nsmul (G:GS K) [G.FiniteType] [G.IsSmooth] [G.GeomConnected]
  (f:K →+* L) [IsAlgClosed L] (n:ℕ) [NeZero (n:L)]:
  Function.Surjective (fun x:G.pt f => n•x):=by
 exact TorsionImpl.surjective_nsmul G f n
lemma bijective_ntors_map (G:GS K) [G.FiniteType] [G.IsSmooth]
  [IsAlgClosed L] {f:K →+* L} {g:K →+* M}
  (i:L →+* M) (h:i.comp f=g) (n:ℕ) [NeZero (n:L)]:
  Function.Bijective (ntors.map n (G.map i h)):=by
 exact TorsionImpl.bijective_ntors_map G i h n
lemma card_ntors (G:GS K) [G.IsAV]
  (f:K →+* L) [IsAlgClosed L] (n:ℕ) [NeZero (n:L)]:
  Nat.card (ntors (G.pt f) n)=n^(2*G.dim):=by
 exact TorsionImpl.card_ntors G f n
end CurveBSD.BSD.Common.GS
noncomputable section
namespace CurveBSD.BSD.Common.GS
variable {K:Type} [Field K]
instance {L:Type} [Field L] (G:GS K) [G.FiniteType] [G.IsSmooth]
  (a:K →+* L) (n:ℕ) [NeZero (n:K)]:Finite (ntors (G.pt a) n):=
 letI:=a.toAlgebra
 have:=NeZero.of_faithfulSMul K L n
 G.finite_ntors a n
variable (G:GS K) (p:Nat.Primes) [NeZero (p.val:K)]
section
variable [G.FiniteType] [G.IsSmooth]
lemma finrank_Vp_eq:
  Module.finrank ℚ_[p] (G.Vp p)=Module.finrank ℤ_[p] (G.Tp p):=
 Module.finrank_baseChange
lemma surjective_nsmul_ac [G.GeomConnected]:
  Function.Surjective (fun x:G.pts (AlgebraicClosure K) => p.val•x):=
 have:=NeZero.of_faithfulSMul K (AlgebraicClosure K) p.val
 G.surjective_nsmul _ _
end
variable [G.IsAV]
lemma finrank_Tp:Module.finrank ℤ_[p] (G.Tp p)=2*G.dim:=
 have:=NeZero.of_faithfulSMul K (AlgebraicClosure K) p.val
 Tate.finrank_of_card (G.surjective_nsmul_ac p) _ (G.card_ntors _ _)
lemma finrank_Vp:Module.finrank ℚ_[p] (G.Vp p)=2*G.dim:=
 (G.finrank_Vp_eq p).trans (G.finrank_Tp p)
end CurveBSD.BSD.Common.GS
section
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory Function
namespace BSD.Common
section PadicIndex
open Submodule
variable {p:Nat.Primes}
lemma associated_card_padic {x:ℤ_[p]} (hx:x≠0):
  Associated x (Nat.card (ℤ_[p] ⧸ Ideal.span {x})):=by
 have h:Associated x ((↑p.val:ℤ_[p])^x.valuation):=
  Associated.symm ⟨PadicInt.unitCoeff hx,by rw [mul_comm, ← PadicInt.unitCoeff_spec hx]⟩
 rw [Ideal.span_singleton_eq_span_singleton.mpr h, ← PadicInt.ker_toZModPow,
  Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).toEquiv,
  Nat.card_zmod,Nat.cast_pow]
 exact h
lemma associated_det_card_padic {M:Type*} [AddCommGroup M] [Module ℤ_[p] M]
  [Module.Finite ℤ_[p] M] [Module.Free ℤ_[p] M]
  (f:Module.End ℤ_[p] M) (hf:Injective f):
  Associated (LinearMap.det f) (Nat.card (M ⧸ LinearMap.range f)):=by
 let N:=LinearMap.range f
 let e:M ≃ₗ[ℤ_[p]] N := .ofInjective f hf
 have h:=e.finrank_eq.symm
 let b:=Module.finBasis ℤ_[p] M
 let t:=smithNormalFormTopBasis b h
 let s:=smithNormalFormBotBasis b h
 have hs:N.subtype∘s=fun i => smithNormalFormCoeffs b h i•t i:=
  funext (smithNormalFormBotBasis_def b h)
 refine (LinearMap.associated_det_comp_equiv N.subtype e (t.equiv s (.refl _))).trans ?_
 rw [← Module.Basis.det_comp_basis,hs,AlternatingMap.map_smul_univ,t.det_self,smul_eq_mul,
  mul_one,Nat.card_congr (N.quotientEquivPiSpan b h).toEquiv,Nat.card_pi,Nat.cast_prod]
 exact Associated.prod _ _ _ fun _ _ => associated_card_padic (smithNormalFormCoeffs_ne_zero b h _)
end PadicIndex
namespace Tate
variable {A B:Type*} [AddCommGroup A] [AddCommGroup B] {p:Nat.Primes}
lemma card_quotient_dvd_card_ker
  (f:A →+ B) (hf:Injective (map (p:=p) f))
  (g:Tate p B →ₗ[ℤ_[p]] Tate p A) {r:ℤ_[p]} (hr:r≠0)
  (h:map f ∘ₗ g=r•LinearMap.id):
  Nat.card (Tate p B ⧸ LinearMap.range (map f))∣Nat.card f.ker:=by
 let m:=r.valuation
 let q:ℕ:=p.val^m
 let u:=PadicInt.unitCoeff hr
 let j:Tate p B →ₗ[ℤ_[p]] Tate p A:=(↑(u⁻¹):ℤ_[p])•g
 have fj (x):map f (j x)=q•x:=by
  change map f ((↑(u⁻¹):ℤ_[p])•g x)=_
  rw [map_smul, ← LinearMap.comp_apply,h,LinearMap.smul_apply,LinearMap.id_apply,
   ← mul_smul,show (↑(u⁻¹):ℤ_[p])*r=q by
    rw [Units.inv_mul_eq_iff_eq_mul]; simp only [q,Nat.cast_pow]
    exact PadicInt.unitCoeff_spec hr,Nat.cast_smul_eq_nsmul]
 have jf (y):j (map f y)=q•y:=hf (by rw [fj,map_nsmul])
 let k:Tate p B →+ f.ker:={
  toFun x:=⟨j x m,by
   rw [AddMonoidHom.mem_ker, ← map_apply,fj,nsmul_apply]
   exact x.pow_smul m⟩
  map_zero':=by ext; simp
  map_add' _ _:=by ext; simp
 }
 have ji:Injective j:=by
  have nq:(↑q:ℤ_[p])≠0:=Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero)
  intro x y e
  refine smul_right_injective _ nq ?_
  dsimp only
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul, ← fj,e,fj]
 have hk:(LinearMap.range (map (p:=p) f)).toAddSubgroup=k.ker:=by
  ext x
  rw [AddMonoidHom.mem_ker,Subtype.ext_iff]
  change (∃ y,map f y=x) ↔ j x m=0
  rw [apply_eq_zero_iff]
  exact exists_congr fun y => by rw [← jf,ji.eq_iff]
 change Nat.card (Tate p B ⧸ (LinearMap.range (map f)).toAddSubgroup) ∣ _
 rw [hk,Nat.card_congr (QuotientAddGroup.quotientKerEquivRange k).toEquiv]
 exact k.range.card_addSubgroup_dvd_card
end Tate
namespace GS.NatHom.IsIsogeny
variable {K:Type} [Field K] {G H:GS K} (p:Nat.Primes)
lemma card_quotient_dvd {f:G ⟶ H} (hf:f.IsIsogeny):
  Nat.card (H.Tp p ⧸ LinearMap.range (f.onTp p)) ∣
   Nat.card (f.app (algebraMap K (AlgebraicClosure K))).ker:=by
 have hi:=hf.injective_onTp p
 obtain ⟨n,hn,g,-,e⟩:=hf
 refine Tate.card_quotient_dvd_card_ker _ hi (g.onTp p)
  (Nat.cast_ne_zero.mpr hn.ne') ?_
 change f.onTp p ∘ₗ _=_
 rw [← onTp_comp,e,onTp_nsmul,onTp_id,Nat.cast_smul_eq_nsmul]
lemma norm_det_ge [G.IsSmooth] [G.FiniteType] [NeZero (p.val:K)]
  {f:G ⟶ G} (hf:f.IsIsogeny)
  {d:ℕ} (hd:Nat.card (f.app (algebraMap K (AlgebraicClosure K))).ker∣d):
  ‖(d:ℚ_[p])‖ ≤ ‖LinearMap.det (f.onVp p)‖ := by
 obtain ⟨c,hc⟩:=(associated_det_card_padic _ (hf.injective_onTp p)).dvd.trans
  (Nat.cast_dvd_cast ((hf.card_quotient_dvd p).trans hd))
 rw [onVp,LinearMap.det_baseChange, ← map_natCast (algebraMap ℤ_[p] ℚ_[p]),hc,
  map_mul,norm_mul]
 exact mul_le_of_le_one_right (norm_nonneg _) c.norm_le_one
end GS.NatHom.IsIsogeny
namespace GS
open Polynomial Filter
variable {K:Type} [Field K] {A:GS K}
lemma isIsogeny_of_int {x y:End A} {m:ℤ} (hm:m≠0)
  (h:x*y=m) (g:y*x=m):x.asHom.IsIsogeny:=by
 lift m*m to ℕ using mul_self_nonneg _ with n hn
 have e:(m:End A)*m=n:=by rw [← Int.cast_mul, ← hn,Int.cast_natCast]
 refine ⟨n,by exact_mod_cast ((mul_self_pos.mpr hm).trans_eq hn.symm),
  (y*(m:End A)).asHom, ?_, ?_⟩
 · exact congrArg End.asHom (show y*m*x=n•(1:End A) by
    rw [mul_assoc,Int.cast_commute, ← mul_assoc,g,e,nsmul_one])
 · exact congrArg End.asHom (show x*(y*m)=n•(1:End A) by
    rw [← mul_assoc,h,e,nsmul_one])
lemma isIsogeny_sub_of_annihilator {x:End A} {P:ℤ[X]} (hx:aeval x P=0)
  (m:ℤ) (hm:P.eval m≠0):((m:End A)-x).asHom.IsIsogeny:=by
 obtain ⟨Q,e⟩:X-C m∣P-C (P.eval m):=dvd_iff_isRoot.mpr (by simp)
 have eq:(C m-X)*Q=C (P.eval m)-P:=by rw [← neg_sub X,neg_mul, ← e]; ring
 have h:=congrArg (aeval x) eq
 rw [mul_comm] at eq
 have g:=congrArg (aeval x) eq
 simp only [map_mul,map_sub,aeval_X,aeval_C,algebraMap_int_eq,Int.coe_castRingHom,
  hx,sub_zero] at h g
 exact isIsogeny_of_int hm h g
lemma eventually_isIsogeny [A.IsAV] (x:End A):
  ∀ᶠ m:ℤ in cofinite,((m:End A)-x).asHom.IsIsogeny:=by
 have:Module.Finite ℤ (A ⟶ A):=A.hom_finite A
 have:Module.Finite ℤ (End A):=
  Module.Finite.of_surjective (End.addEquiv (X:=A)).symm.toIntLinearEquiv.toLinearMap
   (End.addEquiv (X:=A)).symm.surjective
 obtain ⟨P,hP,h⟩:IsIntegral ℤ x := .of_finite _ _
 have : ∀ᶠ m:ℤ in cofinite,m∉P.roots:=
  P.roots.finite_toSet.eventually_cofinite_notMem
 filter_upwards [this] with m hm
 exact isIsogeny_sub_of_annihilator h _ (mt (mem_roots hP.ne_zero).mpr hm)
structure AVDegree (A:GS K) extends DegreeLaw (End A) ℚ (2*A.dim) where
 deg_isogeny (x:End A):x.asHom.IsIsogeny → deg x=Module.finrank K (ker x.asHom).Func
 dvd_isogeny (x:End A):x.asHom.IsIsogeny →
  Nat.card (x.asHom.app (algebraMap K (AlgebraicClosure K))).ker∣Module.finrank K (ker x.asHom).Func
structure IsRealization {p:Nat.Primes} {V:Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ:End A →+* Module.End ℚ_[p] V):Prop where
 finrank:Module.finrank ℚ_[p] V=2*A.dim
 norm_le (x:End A):x.asHom.IsIsogeny →
  ‖(Module.finrank K (ker x.asHom).Func:ℚ_[p])‖ ≤ ‖LinearMap.det (ρ x)‖
variable [A.IsAV]
lemma AVDegree.isRealization_Vp (d:AVDegree A) (p:Nat.Primes) [NeZero (p.val:K)]:
  IsRealization (A:=A) (onVpEnd p):=
 ⟨finrank_Vp A p,fun x h => h.norm_det_ge p (d.dvd_isogeny x h)⟩
namespace IsRealization
variable (d:AVDegree A) {p:Nat.Primes} {V:Type*} [AddCommGroup V]
 [Module ℚ_[p] V] [Module.Finite ℚ_[p] V] {ρ:End A →+* Module.End ℚ_[p] V}
 (h:IsRealization ρ)
include h
private lemma bound (x:End A):
  ∀ᶠ m:ℤ in cofinite,
   ‖(d.map (algebraMap ℚ ℚ_[p])).deg (m-x)‖ ≤
   ‖(DegreeLaw.det ρ h.finrank).deg (m-x)‖ := by
 filter_upwards [eventually_isIsogeny x] with m hm
 change ‖algebraMap ℚ ℚ_[p] (d.deg (m-x))‖ ≤ _
 rw [d.deg_isogeny _ hm,map_natCast]
 exact h.norm_le _ hm
lemma det (x:End A):LinearMap.det (ρ x)=algebraMap ℚ ℚ_[p] (d.deg x):=
 (DegreeLaw.deg_eq _ _ (bound d h) x).symm
end IsRealization
end GS
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Polynomial
open scoped ComplexConjugate
namespace BSD.Common.GS
variable {k:Type} [Field k] [Finite k]
abbrev arith (A:GS k):End A := .of A.frob
structure AVWeil (A:GS k) extends AVDegree A where
 ann:ℤ[X]
 monic_ann:ann.Monic
 sep:(ann.map (algebraMap ℤ ℚ)).Separable
 pure : ∀ z:ℂ,aeval z ann=0 → z*conj z=Nat.card k
 annihilate:aeval A.arith ann=0
 deg_arith:deg A.arith=(Nat.card k:ℚ)^A.dim
 deg_lang:deg (.of A.lang)=Nat.card (A.pts k)
namespace AVWeil
variable {A:GS k} (d:AVWeil A)
lemma ne_zero:aeval (0:ℂ) d.ann≠0:=fun h =>
 (Nat.cast_ne_zero.mpr Nat.card_pos.ne') ((d.pure _ h).symm.trans (zero_mul _))
include d in
lemma exists_quasi : ∃ m:ℕ,m≠0 ∧ ∃ b:End A,A.arith*b=m:=by
 have ne:d.ann.eval 0≠0:=fun h => d.ne_zero (by
  rw [← map_zero (algebraMap ℤ ℂ),aeval_algebraMap_apply]
  exact congrArg _ h)
 have iso:=isIsogeny_sub_of_annihilator d.annihilate 0 ne
 rw [Int.cast_zero,zero_sub] at iso
 obtain ⟨m,hm,b,-,e⟩:=iso
 refine ⟨m,hm.ne',-(End.of b),?_⟩
 have eq : -A.arith*End.of b=m•(1:End A):=End.ext e
 rwa [neg_mul,neg_mul_eq_mul_neg,nsmul_one] at eq
def m:ℕ:=d.exists_quasi.choose
section Realization
variable [A.IsAV] {p:Nat.Primes} {V:Type*} [AddCommGroup V] [Module ℚ_[p] V]
 [Module.Finite ℚ_[p] V] {ρ:End A →+* Module.End ℚ_[p] V} (g:IsRealization ρ)
 {φ:Module.End ℚ_[p] V} (h:φ*ρ A.arith=1)
include g h
end Realization
end AVWeil
end BSD.Common.GS
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory AlgebraicGeometry Polynomial
open scoped ComplexConjugate
namespace BSD.Common.GS
open Intersection
variable {k:Type} [Field k] [Finite k]
noncomputable local instance projection703L31p1:BsdAux.TypeOf (@Intersection.avIntegral) := @Intersection.avIntegral
structure AVCalculation (A:GS k) [A.IsAV]:Prop where
 dominant (f:End A):f.asHom.IsIsogeny → IsDominant f.asHom.space.scheme.left
 degree (f:End A) (h:f.asHom.IsIsogeny):
  letI:=dominant f h
  f.asHom.space.genericDegree=Module.finrank k (ker f.asHom).Func
 dvd (f:End A) (h:f.asHom.IsIsogeny):
  Nat.card (f.asHom.app (algebraMap k (AlgebraicClosure k))).ker∣Module.finrank k (ker f.asHom).Func
 lang:A.lang.IsIsogeny
 langCount:Module.finrank k (ker A.lang).Func=Nat.card (A.pts k)
namespace AVCalculation
variable (A:GS k) [A.IsAV]
lemma purity:
  ∃ P:ℤ[X],P.Monic∧(P.map (algebraMap ℤ ℚ)).Separable ∧
   aeval A.arith P=0 ∧
   ∀ z:ℂ,aeval z P=0 → z*conj z=Nat.card k:=by
 have:Module.Finite ℤ (A ⟶ A):=hom_finite A A
 have:IsAddTorsionFree (A ⟶ A):=hom_isAddTorsionFree A A
 have:HasUniqueDiv (A ⟶ A):=IsAddTorsionFree.hasUniqueDiv
 have:Module.Free ℤ (A ⟶ A):=Module.free_of_finite_type_torsion_free'
 have:Module.Finite ℤ (End A):=
  Module.Finite.of_surjective (End.addEquiv (X:=A)).symm.toIntLinearEquiv.toLinearMap
   (End.addEquiv (X:=A)).symm.surjective
 have:Module.Free ℤ (End A):=Module.Free.of_equiv (End.addEquiv (X:=A)).symm.toIntLinearEquiv
 obtain ⟨q,para,pos,sim⟩:=Embedding.exists_height_frob A
 obtain ⟨P,m,s,h,p⟩:=Similarity.annihilator (Algebra.lmul ℤ _ A.arith)
  (Nat.card k) Nat.card_pos.ne' q para pos sim
 rw [aeval_algHom_apply,map_eq_zero_iff _ Algebra.lmul_injective] at h
 exact ⟨P,m,s,h,p⟩
variable {A}
lemma result (c:AVCalculation A):Nonempty (AVWeil A):=by
 obtain ⟨e⟩:=Embedding.nonempty A
 choose P m n val using e.exists_poly
 obtain ⟨a,mon,sep,h,p⟩:=purity A
 have deg_iso (f:End A) (hf:f.asHom.IsIsogeny):
   e.deg f=Module.finrank k (ker f.asHom).Func:=by
  have:=c.dominant f hf
  exact (e.deg_eq f).trans (congrArg Nat.cast (c.degree f hf))
 exact ⟨{
  deg:=e.deg
  poly:=P
  monic:=m
  natDegree:=n
  eval:=val
  cast:=e.deg_intCast
  mul:=fun x => by
   filter_upwards [eventually_isIsogeny x] with t ht y
   have:=c.dominant _ ht
   exact e.deg_mul _ _
  deg_isogeny:=deg_iso
  dvd_isogeny:=c.dvd
  ann:=a
  monic_ann:=mon
  sep:=sep
  pure:=p
  annihilate:=h
  deg_arith:=e.degree_frob
  deg_lang:=(deg_iso (.of A.lang) c.lang).trans (congrArg Nat.cast c.langCount)
 }⟩
end AVCalculation
variable (G:GS k) [G.IsSmooth] [G.FiniteType] [G.GeomConnected]
lemma isFiniteIsogeny_lang:G.lang.IsFiniteIsogeny:=by
 apply NatHom.IsFiniteIsogeny.of_ker_pt (algebraMap k (AlgebraicClosure k)) _ le_rfl
 have:Finite (G.pts k):=G.finite_pt _
 change Finite ((G.frob-𝟙 G).onPts (AlgebraicClosure k)).ker
 rw [G.ker_lang]
 exact Set.finite_range _ |>.to_subtype
lemma isIsogeny_lang_impl:G.lang.IsIsogeny:=G.isFiniteIsogeny_lang.isIsogeny
lemma avCalculation_of (A:GS k) [A.IsAV]
  (fin : ∀ f:End A,f.asHom.IsIsogeny → f.asHom.IsFiniteIsogeny):AVCalculation A where
 dominant f h:=(fin f h).dominant
 degree f h:=by
  have:=(fin f h).dominant
  exact (fin f h).genericDegree
 dvd f h:=by
  obtain ⟨_,e⟩:=(fin f h).card_ker_mul (algebraMap k (AlgebraicClosure k)) (ringExpChar k)
  exact ⟨_,e.symm⟩
 lang:=A.isIsogeny_lang_impl
 langCount:=by
  have:=A.isFiniteIsogeny_lang.finiteFree
  exact A.finrank_ker_lang
lemma avCalculation (A:GS k) [A.IsAV]:AVCalculation A:=by
 exact avCalculation_of A (fun _ hf => hf.isFiniteIsogeny)
end BSD.Common.GS
end CurveBSD
end
namespace CurveBSD.BSD.Common.GS
variable {k:Type} [Field k] [Finite k]
lemma nonempty_avWeil (A:GS k) [A.IsAV]:Nonempty (AVWeil A):=by
 exact (avCalculation A).result
end CurveBSD.BSD.Common.GS
end
section
open Filter
namespace CurveBSD
noncomputable section
open Set
namespace BSD.H.Restrict
namespace Microscope
open SharedCat P2 P2.Score
section
variable {L:Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
 {f:Score L}
def clip (a b:ℝ) (f:Score L):=(f⊔const a)⊓const b
lemma clip_bounds {a b} (h:a≤b) (f:Score L):
  const a≤clip a b f∧clip a b f≤const b:=
 ⟨le_inf le_sup_right (const_mono h),inf_le_right⟩
lemma clip_eq {a b} (h:const a≤f∧f≤const b):clip a b f=f:=by
 rw [clip,sup_eq_left.mpr h.1,inf_eq_left.mpr h.2]
def lossAt (a:ℝ) (f:Score L) := -(f.shift (-a)⊓0).trace
lemma loss_zero (f:Score L):lossAt 0 f = -(f⊓0).trace:=by simp [lossAt]
lemma clip_deg_diff (hf:f.L1) (a b) {x y:L} (h:x≤y):
  ((clip a b f).deg y-(clip a b f).deg x)-(f.deg y-f.deg x)≤lossAt a f:=by
 have hk:=hf.sup (.const a)
 unfold clip lossAt
 have h₁:=deg_delta_mono (hk.inf (.const b)) hk inf_le_left h
 have h₂:=deg_mono hf hk le_sup_left x
 have h₃:=deg_sub_le hf hk le_sup_left y
 have h₄:=trace_sup_add_inf hf (.const a)
 rw [trace_const] at h₄
 have he:f.shift (-a)⊓0=(f⊓const a).shift (-a):=by
  simp [shift_inf,zero_eq]
 rw [he,trace_shift (hf.inf (.const a))]
 linarith only [h₁,h₂,h₃,h₄]
lemma deg_restrict (f:Score L) {x} (y:Iic x):(f.restrict x).deg y=f.deg y:=by
 unfold deg trace
 congr 1
 apply law_eq_iff_level.mpr
 intro t
 simp [size_Iic,inf_assoc,inf_eq_right.mpr y.2]
lemma trace_support (hf:f.L1) (hz:0≤f) {x} (hx:f.strict 0≤x):
  f.trace=(f.restrict x).trace:=by
 rw [←deg_top, ←deg,deg_layer hf,deg_layer hf]
 congr 1
 funext t
 by_cases ht:t≤0
 · simp [ht,level_top_of_le hz ht]
 · simp [ht,inf_eq_left.mpr ((f.level_le_strict (not_le.mp ht)).trans hx)]
end
end Microscope
namespace Lens
open SharedCat P2 P2.Score Microscope
variable {L:Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
 (P:Lens L) {B:ℝ}
lemma sample_deg (f:Score L) (x):
  (P.sample f).deg x=f.deg x/P.Δ:=by
 rw [sample,zoom,deg_restrict,deg_scale _ (inv_pos.mpr P.Δ_pos).le,div_eq_inv_mul]
lemma sample_min (f:Score L) (t):
  P.sample (f⊓const (t*P.Δ))=P.sample f⊓const t:=by
 rw [sample,zoom,scale_inf,scale_const (inv_pos.mpr P.Δ_pos).le,
  mul_comm t,inv_mul_cancel_left₀ P.Δ_pos.ne',restrict_inf]
 simp [sample,zoom,Score.restrict]
lemma sample_level (f:Score L) (t):
  ((P.sample f).level t:L)=f.level (t*P.Δ)⊓P.C:=by
 rw [sample,zoom,level_restrict,coe_restrictMap,
  level_scale _ (inv_pos.mpr P.Δ_pos),div_inv_eq_mul]
lemma raw_trace (f:Score L):
  (P.sample f).trace=f.deg P.C/P.Δ:=
 (deg_top _).symm.trans (P.sample_deg f ⊤)
private lemma sample_clamp (hB:0≤B) (z:Score L):
  P.sample (Body.clamp (B*P.Δ) P.C z)=clip 0 B (P.sample z):=by
 refine ext fun t=> ?_
 rw [clip,level_inf,level_sup,level_const,level_const]
 by_cases ht:t≤0
 · simp [ht,ht.trans hB]
   apply Subtype.ext
   rw [sample_level,level_top_of_le (Body.clamp_nonneg _ _ _) (mul_nonpos_of_nonpos_of_nonneg ht P.Δ_pos.le)]
   simp
 rw [ite_eq_right ht,sup_bot_eq]
 have hs : ¬ t*P.Δ≤0:=(mul_pos (not_le.mp ht) P.Δ_pos).not_ge
 split <;> rename_i hb <;> apply Subtype.ext
 all_goals
  rw [sample_level,Body.clamp,level_inf,level_sup,level_zero,
   scale_ind_level (mul_nonneg hB P.Δ_pos.le)]
  simp [hs,mul_le_mul_iff_left₀ P.Δ_pos,hb,sample_level]
variable {V:Type} {wt:V → ℝ} (A:Body L wt)
lemma vol_lamp (v:V) (hB:0≤B) (z:Score L):
  H2.vol (A.lamp v (B*P.Δ) P.C z)/P.Δ=(clip 0 B (P.sample z)).trace:=by
 have h:=mul_nonneg hB P.Δ_pos.le
 have k:=Body.clamp_l2 h P.C z
 have s:(Body.clamp (B*P.Δ) P.C z).strict 0≤P.C:=
  ((le_scale_ind_iff h ..).mp (show Body.clamp (B*P.Δ) P.C z≤_ from inf_le_right)).2
 rw [←P.sample_clamp hB,P.raw_trace,Body.lamp,A.vol_spec v k,
  trace_support k.l1 (Body.clamp_nonneg _ _ _) s]
 rfl
lemma red_level (v:V) (hB:0≤B) (z:Score L) {t:ℝ} (ht:0≤t):
  A.red v (t*P.Δ) ((clip 0 B (P.sample z)).level t)≤A.lamp v (B*P.Δ) P.C z:=by
 rw [←P.sample_clamp hB,sample_level]
 exact A.red_le_spec v (mul_nonneg ht P.Δ_pos.le)
  (Body.clamp_l2 (mul_nonneg hB P.Δ_pos.le) _ _) (Body.clamp_nonneg _ _ _) inf_le_left
variable (s:Finset V)
def fee (B) (z d) (x:P.Piece):=
 (∑ v∈s,wt v*A.oil v (B*P.Δ) P.C z d x)/P.Δ
private lemma loss_raw (z):
  lossAt 0 (P.sample z)=(-(z⊓0).deg P.C)/P.Δ:=by
 have h:P.sample z⊓0=P.sample (z⊓0):=by
  simpa [zero_eq] using (P.sample_min z 0).symm
 rw [loss_zero,h,P.raw_trace,neg_div]
variable {z d f:Score L}
lemma fee_diff (hB:0≤B) (hz:z.L2) (hd:d.L2)
  (he : ∀ v∈s,A.spec v z=A.spec v d) {x y:P.Piece} (hxy:x≤y):
  (P.fee A s B z d y-P.fee A s B z d x) -
   (A.charge s y z/P.Δ-A.charge s x z/P.Δ) ≤
   (∑ v∈s,wt v)*(lossAt 0 (P.sample z)+lossAt 0 (P.sample d)):=by
 rw [loss_raw,loss_raw,←add_div,←mul_div_assoc,fee,fee,←sub_div,←sub_div,←sub_div]
 refine div_le_div_of_nonneg_right ?_ P.Δ_pos.le
 simp only [Body.charge, ←Finset.sum_sub_distrib, ←mul_sub,Finset.sum_mul]
 exact Finset.sum_le_sum fun v hv=> mul_le_mul_of_nonneg_left
  (A.oil_cost v hxy y.2 (mul_nonneg hB P.Δ_pos.le) hz hd (he v hv))
  (A.ar.wt_pos v).le
private lemma bare (hf:f.L2) (z) (t) {y:Iic P.C} {r:ℝ}
  (hy:A.cost y≤((r*P.Δ:ℝ):WithTop ℝ)):
  let x:=y⊓(P.sample (A.solve s f z)).level t
  ∃ e:ℝ,x≤y∧A.cost x≤((e*P.Δ:ℝ):WithTop ℝ) ∧
   e-((P.sample f).deg x+A.charge s x z/P.Δ)+t*size x ≤
    r-((P.sample f).deg y+A.charge s y z/P.Δ) +
     (P.sample (A.solve s f z)⊓const t).deg y:=by
 intro x
 have hx:=A.master s (z:=z) hf (t*P.Δ) y
 have hx':=hx.trans (add_le_add hy le_rfl)
 rw [←WithTop.coe_add] at hx'
 have ex:(x:L)=(y:L)⊓(A.solve s f z).level (t*P.Δ):=by
  unfold x
  rw [Iic.coe_inf,P.sample_level,inf_left_comm,inf_eq_left.mpr y.2,inf_comm]
 rw [←ex] at hx'
 obtain ⟨e,he,heq⟩ : ∃ e:ℝ,A.cost x≤((e*P.Δ:ℝ):WithTop ℝ) ∧
   e=(r*P.Δ+((f.deg x+A.charge s x z)-(f.deg y+A.charge s y z) -
    t*P.Δ*size x+(A.solve s f z⊓const (t*P.Δ)).deg y))/P.Δ:=
  ⟨_,by rw [div_mul_cancel₀ _ P.Δ_pos.ne']; exact hx',rfl⟩
 refine ⟨e,inf_le_left,he,?_⟩
 rw [heq, ←P.sample_min,P.sample_deg,P.sample_deg,P.sample_deg]
 apply le_of_eq
 have h:=P.Δ_pos
 field_simp
 ring
lemma master (hf:f.L2) (hz:z.L2) (hB:0≤B)
  (hd₂:d.L2) (he : ∀ v∈s,A.spec v z=A.spec v d) (a b p t)
  {y:Iic P.C} {r:ℝ}
  (hy:A.cost y≤((r*P.Δ:ℝ):WithTop ℝ)):
  let x:=y⊓(P.sample (A.solve s f z)).level t
  ∃ e:ℝ,A.cost x≤((e*P.Δ:ℝ):WithTop ℝ) ∧
   e-((clip a b (P.sample f)).deg x+P.fee A s B z d x)+t*size x ≤
    r-((clip a b (P.sample f)).deg y+P.fee A s B z d y) +
     (clip p t (P.sample (A.solve s f z))).deg y +
     lossAt a (P.sample f)+(∑ v∈s,wt v)*(lossAt 0 (P.sample z)+lossAt 0 (P.sample d)):=by
 dsimp only
 obtain ⟨e,hxy,hx,h⟩:=P.bare A s hf z t hy
 have hq:(P.sample (A.solve s f z)).L1:=((A.solve_l1 ..).scale _).restrict _
 have hg:(P.sample f).L1:=(hf.l1.scale _).restrict _
 have hd:(P.sample (A.solve s f z)⊓const t).deg y ≤
   (clip p t (P.sample (A.solve s f z))).deg y:=
  deg_mono (hq.inf (.const _)) ((hq.sup (.const _)).inf (.const _))
   (inf_le_inf le_sup_left le_rfl) y
 exact ⟨e,hx,by linarith only [h,hd,P.fee_diff A s hB hz hd₂ he hxy,clip_deg_diff hg a b hxy]⟩
end Lens
end BSD.H.Restrict
end
noncomputable section
open Set Filter Filter Topology
namespace BSD.H.Restrict
open SharedCat P2
open H2 hiding score mass
namespace Lens
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
 {V:Type} {wt:V → ℝ} (P:Lens Y) (A:Body Y wt)
instance (v d x):Fact (0≤A.red v d x):=⟨A.red_nonneg ..⟩
abbrev Window (D:ℝ) := ∀ v,Icc (0:A.L v) (A.red v (D*P.Δ) P.C)
variable (s:Finset V) {D:ℝ}
def valn (x:P.Window A D):=
 P.w*((∑ v∈s,wt v*vol (x v:A.L v))/P.Δ)
lemma valn_bot:P.valn A s (⊥:P.Window A D)=0:=by
 simp [valn]
lemma valn_mono:Monotone (P.valn A s (D:=D)):=
 fun _ _ h=> mul_le_mul_of_nonneg_left
  (div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ =>
   mul_le_mul_of_nonneg_left (vol_mono (h v)) (A.ar.wt_pos v).le) P.Δ_pos.le) P.w_pos.le
lemma valn_eq (x y:P.Window A D):
  P.valn A s (x⊓y)+P.valn A s (x⊔y)=P.valn A s x+P.valn A s y:=by
 simp only [valn, ←mul_add, ←add_div, ←Finset.sum_add_distrib,Pi.inf_apply,Pi.sup_apply,
  Icc.coe_inf,Icc.coe_sup,vol_modular]
variable {a b:ℝ}
def ray (h:a∈Icc 0 D) (x:P.Piece):P.Window A D:=fun v =>
 ⟨A.red v (a*P.Δ) x,A.red_nonneg ..,
  (A.red_mono _ _ x.2).trans
   (A.red_duration _ (mul_le_mul_of_nonneg_right h.2 P.Δ_pos.le) _)⟩
lemma valn_ray (h:a∈Icc 0 D) (x):
  P.valn A s (P.ray A h x)=(∑ v∈s,wt v)*a*(P.w*size x):=by
 simp only [valn,ray,A.vol_red _ (mul_nonneg h.1 P.Δ_pos.le), ←Finset.sum_mul,size_Iic]
 field_simp [P.Δ_pos.ne']
lemma valn_top (h:0≤D):
  P.valn A s (⊤:P.Window A D)=(∑ v∈s,wt v)*D*P.rank:=
 P.valn_ray A s ⟨h,le_rfl⟩ ⊤
lemma ray_crop (ha:a∈Icc 0 D) (hb:b∈Icc 0 D) (hab:a≤b) (x):
  P.ray A hb x⊓P.ray A ha ⊤=P.ray A ha x:=by
 funext v
 refine Subtype.ext ?_
 change A.red v _ x⊓A.red v _ P.C=A.red v _ x
 have e:=A.red_crop v (mul_nonneg ha.1 P.Δ_pos.le)
  (mul_le_mul_of_nonneg_right hab P.Δ_pos.le)
 rw [←e, ←e x, ←inf_assoc,inf_eq_left.mpr (A.red_mono _ _ x.2)]
end Lens
namespace Microscope
structure Orbit (u:Ultrafilter ℕ) {V:ℕ → Type} (wt : ∀ n,V n → ℝ) where
 s : ∀ n,Finset (V n)
 ω:ℝ
 weight:Tendsto (fun n=> ∑ v∈s n,wt n v) ↑u (𝓝 ω)
variable {u:Ultrafilter ℕ} {π:Plate u}
 {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)]
 {V:ℕ → Type} {wt : ∀ n,V n → ℝ}
 {M:Microscope Y π} (F:M.Film)
 (B : ∀ n,Body (Y n) (wt n)) (S:Orbit u wt)
structure Zone (_:M.Film) (B : ∀ n,Body (Y n) (wt n)) (S:Orbit u wt) (D:ℝ)
  extends Pool π.v (fun i=> (M.row i).valn (B (π.n i)) (S.s (π.n i)) (D:=D)) where
 dur:0≤D
variable {D:ℝ}
lemma Film.zone (hD:0≤D):Nonempty (Zone F B S D):=by
 have h:=((S.weight.comp π.tendsto).mul_const D).mul F.mass
 refine Nonempty.map (fun P=> ⟨P,hD⟩) (pool (π.tendsto.mono_right F.cofinal)
  (B:=S.ω*D*size (⊤:F.T)+1) ?_ (fun i=> (M.row i).valn_bot ..) (fun i=> (M.row i).valn_mono _ _)
  (fun i=> (M.row i).valn_eq _ _))
 simp_rw [Lens.valn_top _ _ _ hD]
 exact h.eventually (ge_mem_nhds (lt_add_one _))
namespace Zone
variable {F B S} (Z:Zone F B S D) {a:ℝ}
abbrev rayRep (_:Zone F B S D) (h:a∈Icc 0 D) (x : ∀ i,M.Piece i) (i):=
 (M.row i).ray (B (π.n i)) h (x i)
lemma size_ray (h:a∈Icc 0 D) (x):
  size (Z.q (Z.rayRep h x))=S.ω*a*size (F.q x):=
 tendsto_nhds_unique (Z.size_limit _)
  ((((S.weight.comp π.tendsto).mul_const a).mul (F.size_limit x)).congr
   fun i=> ((M.row i).valn_ray ..).symm)
lemma mono_ray (h:a∈Icc 0 D) {x y} (hxy:F.q x≤F.q y):
  Z.q (Z.rayRep h x)≤Z.q (Z.rayRep h y):=by
 have k:Monotone (fun x=> Z.q (Z.rayRep h x)):=
  fun _ _ hk=> OrderHomClass.mono Z.q (fun i v=> (B _).red_mono _ _ (hk i))
 have eq:Z.q (Z.rayRep h (x⊓y))=Z.q (Z.rayRep h x):=by
  apply eq_of_le_of_size_le (k inf_le_left)
  rw [size_ray,size_ray,InfHomClass.map_inf,inf_eq_left.mpr hxy]
 rw [←eq]
 exact k inf_le_right
def ray (a:ℝ) (x:F.T):=
 if h:a∈Icc 0 D then Z.q (Z.rayRep h (F.surj x).choose) else ⊥
lemma ray_q (h:a∈Icc 0 D) (x):
  Z.ray a (F.q x)=Z.q (Z.rayRep h x):=by
 rw [ray,dite_eq_left h]
 exact le_antisymm (Z.mono_ray h (F.surj _).choose_spec.le)
  (Z.mono_ray h (F.surj _).choose_spec.ge)
def mesh:Mesh F.T Z.T S.ω D where
 r:=Z.ray
 mass:=ge_of_tendsto' S.weight fun n=> Finset.sum_nonneg fun v _=> ((B n).ar.wt_pos v).le
 dur:=Z.dur
 mono h x y hxy:=by
  obtain ⟨x,rfl⟩:=F.surj x
  obtain ⟨y,rfl⟩:=F.surj y
  rw [Z.ray_q h,Z.ray_q h]; exact Z.mono_ray h hxy
 size_r h x:=by
  obtain ⟨x,rfl⟩:=F.surj x
  rw [Z.ray_q h,Z.size_ray]
 crop ha hab hb x:=by
  obtain ⟨x,rfl⟩:=F.surj x
  rw [←TopHomClass.map_top F.q,Z.ray_q ⟨ha.trans hab,hb⟩,
   Z.ray_q ⟨ha,hab.trans hb⟩,Z.ray_q ⟨ha,hab.trans hb⟩,
   ←InfHomClass.map_inf]
  exact congrArg Z.q (funext fun i=> (M.row i).ray_crop _ _ _ hab (x i))
lemma red (h:a∈Icc 0 D) (x):
  Z.mesh.r a (F.q x)=Z.q (Z.rayRep h x):=Z.ray_q h x
variable [∀ n,CompleteSpace (Y n)]
def lampRep (_:Zone F B S D) (h:a∈Icc 0 D)
  (z : ∀ i,Score (Y (π.n i))) (i):(M.row i).Window (B (π.n i)) D:=fun v =>
 have hn:=mul_nonneg h.1 (M.row i).Δ_pos.le
 ⟨(B _).lamp v (a*(M.row i).Δ) (M.row i).C (z i),
  (B _).lamp_nonneg v hn _ _,
  ((B _).lamp_le v hn _ _).trans
   ((B _).red_duration _ (mul_le_mul_of_nonneg_right h.2 (M.row i).Δ_pos.le) _)⟩
lemma valn_lamp (h:a∈Icc 0 D) (z) (i):
  (M.row i).valn (B (π.n i)) (S.s (π.n i)) (Z.lampRep h z i) =
   (∑ v∈S.s (π.n i),wt _ v) *
    ((M.row i).w*(clip 0 a ((M.row i).sample (z i))).trace):=by
 rw [Lens.valn,Finset.sum_div,mul_left_comm _ (M.row i).w,Finset.sum_mul]
 simp only [lampRep,mul_div_assoc,(M.row i).vol_lamp _ _ h.1]
open Score
structure Shine (F:M.Film) (z : ∀ i,Score (Y (π.n i))) (f:Score F.T):Prop where
 tracks:Tracks F.q (fun i=> (M.row i).sample (z i)) f
 l1:f.L1
 nonneg:0≤f
variable {z d : ∀ i,Score (Y (π.n i))} {f g:Score F.T}
lemma gen (hz:Shine F z f) (h:a∈Icc 0 D):
  Z.mesh.gen a f=Z.q (Z.lampRep h z):=by
 apply eq_of_le_of_size_le
 · refine iSup₂_le fun t ht=> ?_
   have h':t∈Icc 0 D:=⟨ht.1.le,ht.2.trans h.2⟩
   let x i:=(clip 0 a ((M.row i).sample (z i))).level t
   have hx:f.strict t≤F.q x:=by
    refine (hz.tracks.strict_le t).trans (OrderHomClass.mono F.q fun i =>
     (strict_le_level ..).trans ?_)
    unfold x
    rw [clip,level_inf,level_sup,level_const,level_const,ite_eq_right ht.1.not_ge,ite_eq_left ht.2]
    simp
   refine (Z.mesh.mono h' hx).trans ?_
   rw [Z.red h']
   exact OrderHomClass.mono Z.q fun i v =>
    (M.row i).red_level _ v h.1 (z i) h'.1
 · rw [Z.mesh.size_gen h hz.nonneg hz.l1]
   suffices Tendsto (fun i=> (M.row i).w*(clip 0 a ((M.row i).sample (z i))).trace)
     ↑π.v (𝓝 (f⊓const a).trace) by
    exact (tendsto_nhds_unique (Z.size_limit _)
     (((S.weight.comp π.tendsto).mul this).congr fun i=> (Z.valn_lamp ..).symm)).le
   have ht:=(hz.tracks.sup (.const 0)).inf (.const a)
   rw [sup_eq_left.mpr (show const 0≤f from hz.nonneg)] at ht
   exact F.trace_limit ht (fun _=> clip_bounds h.1 _)
lemma fee (hz:Shine F z f) (hd:Shine F d g) (h:a∈Icc 0 D) (x):
  Tendsto (fun i=> (M.row i).w *
   (M.row i).fee (B (π.n i)) (S.s (π.n i)) a (z i) (d i) (x i)) ↑π.v
   (𝓝 (size (Z.mesh.r a (F.q x)⊓(Z.mesh.gen a f⊔Z.mesh.gen a g)))):=by
 rw [Z.red h,Z.gen hz h,Z.gen hd h, ←SupHomClass.map_sup, ←InfHomClass.map_inf]
 refine (Z.size_limit _).congr fun i=> ?_
 simp only [Lens.fee,(B _).oil_vol _ (mul_nonneg h.1 (M.row i).Δ_pos.le)]
 rfl
variable {D':ℝ} (Z':Zone F B S D')
lemma diff (hz:Shine F z f) (h:a∈Icc 0 D) (h':a∈Icc 0 D') (k x):
  Z.mesh.diff a k x f=Z'.mesh.diff a k x f:=by
 have e y:size (Z.mesh.r a y⊓Z.mesh.gen a f) =
   size (Z'.mesh.r a y⊓Z'.mesh.gen a f):=by
  obtain ⟨y,rfl⟩:=F.surj y
  simpa using tendsto_nhds_unique (Z.fee hz hz h y) (Z'.fee hz hz h' y)
 rw [Mesh.diff,Mesh.diff,e,e]
end Zone
end Microscope
end BSD.H.Restrict
end
end CurveBSD
end
section
open Filter
namespace CurveBSD
noncomputable section
open Set Filter Filter Topology
namespace BSD.H.Restrict.Microscope
open SharedCat P2 P2.Score P2.Primary
section
variable {u:Ultrafilter ℕ} {π:Plate u}
variable {Y:ℕ → Type}
def Tally (M:Microscope Y π) (f:π.I → ℝ) (a:ℝ):=
 Tendsto ((fun i=> (M.row i).w*f i)) ↑π.v (𝓝 a)
namespace Tally
variable {M:Microscope Y π} {f g:π.I → ℝ} {a b:ℝ}
lemma add (hf:M.Tally f a) (hg:M.Tally g b):
  M.Tally (fun i=> f i+g i) (a+b):=
 (Tendsto.add hf hg).congr fun _=> (mul_add _ _ _).symm
lemma sub (hf:M.Tally f a) (hg:M.Tally g b):
  M.Tally (fun i=> f i-g i) (a-b):=
 (Tendsto.sub hf hg).congr fun _=> (mul_sub _ _ _).symm
lemma mul (hf:M.Tally f a) (c):
  M.Tally (fun i=> c*f i) (c*a):=
 (Tendsto.const_mul c hf).congr fun _=> by dsimp only; rw [mul_left_comm]
lemma mul_row (hf:M.Tally f a) {c:π.I → ℝ} (hc:Tendsto c ↑π.v (𝓝 b)):
  M.Tally (fun i=> c i*f i) (b*a):=
 (Tendsto.mul hc hf).congr fun _=> by dsimp only; rw [mul_left_comm]
lemma plus_bound (hf:M.Tally f a)
  (hg : ∀ c,b<c → ∀ᶠ n in π.v,(M.row n).w*g n<c)
  {r:π.I → ℝ} (hr : ∀ i,r i≤g i+f i):
  ∀ c,b+a<c → ∀ᶠ n in π.v,(M.row n).w*r n<c:=by
 intro c hc
 obtain ⟨d,hd,hd'⟩:=exists_between (lt_sub_iff_add_lt.mpr hc)
 have ha:=lt_sub_comm.mp hd'
 filter_upwards [hg d hd,Tendsto.eventually hf (gt_mem_nhds ha)] with n hg' hf'
 refine (mul_le_mul_of_nonneg_left (hr _) (M.row n).w_pos.le).trans_lt ?_
 rw [mul_add]
 exact (add_lt_add hg' hf').trans_eq (add_sub_cancel ..)
end Tally
end
namespace Frame
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
variable {V:ℕ → Type} {wt : ∀ n,V n → ℝ}
 {A : ∀ n,Body (X n) (wt n)} {B : ∀ n,Body (Y n) (wt n)}
 {u:Ultrafilter ℕ} {π:Plate u} {M:Microscope Y π}
variable {G : ∀ n,Score (X n) → Score (Y n)}
section
variable {k : ∀ n,Y n → WithTop ℝ} (F:M.Frame G k) {a b:ℝ}
lemma tally_size (x):M.Tally (fun i=> size (x i)) (size (F.q x)):=F.size_limit x
lemma tally_deg {p : ∀ i,Score (M.Piece i)} {q}
  (ht:Tracks F.q p q) (hb:Box p a b) (x):
  M.Tally (fun i=> (p i).deg (x i)) (q.deg (F.q x)):=by
 exact (ht.restrict x).tendsto_linear_trace (eval M)
  (.of_forall (eval_mono M))
  (fun y=> F.size_limit (fun i=> y i))
  (fun i=> ⟨restrict_low (hb i).1 _,restrict_high (hb i).2 _⟩)
variable {f : ∀ n,Score (X n)}
lemma tally_loss (hab:a≤b) (hf:Box f a b):
  M.Tally (fun i=> lossAt a (F.raw f i)) 0:=
 F.loss_limit hab hf
lemma tracks_clip (hf:Uniform u f) (a b):
  Tracks F.q (fun i=> clip a b (F.raw f i)) (clip a b (F.record f)):=
 ((F.tracks hf).sup (.const a)).inf (.const b)
lemma tracks_box (hf:Box f a b):
  Tracks F.q (fun i=> clip a b (F.raw f i)) (F.record f):=by
 have ht:=F.tracks_clip hf.uniform a b
 rwa [clip_eq (F.bounds hf)] at ht
lemma tracks_min (hf:Uniform u f) (ha:const a≤F.record f) (t):
  Tracks F.q (fun i=> clip a t (F.raw f i)) (F.record f⊓const t):=by
 have ht:=F.tracks_clip hf a t
 unfold clip at ht
 rwa [sup_eq_left.mpr ha] at ht
private lemma aggregate {y d} (hy:F.Good k y d) (t:ℝ)
  (q g:F.T → ℝ) (Q R : ∀ i,M.Piece i → ℝ) (s v:π.I → ℝ)
  (hq : ∀ x,M.Tally (fun i=> Q i (x i)) (q (F.q x)))
  (hg : ∀ x,M.Tally (fun i=> R i (x i)) (g (F.q x)))
  (hs:M.Tally s 0) (hv:M.Tally v 0)
  {p : ∀ i,Score (M.Piece i)} {r₀} (hp:Tracks F.q p r₀)
  (h : ∀ i (b:M.Piece i) (r:ℝ),k (π.n i) b≤((r*(M.row i).Δ:ℝ):WithTop ℝ) →
   let a:=b⊓(p i).level t
   ∃ (e:ℝ),k (π.n i) a≤((e*(M.row i).Δ:ℝ):WithTop ℝ) ∧
    e-Q i a+t*size a≤r-Q i b+R i b+s i+v i):
  ∃ x e,y⊓r₀.strict t≤x∧x≤y⊓r₀.level t ∧
   F.Good k x e∧e-q x+t*size x≤d-q y+g y:=by
 obtain ⟨y,rfl,r,hk,hr⟩:=hy
 let x:=y⊓fun i=> (p i).level t
 choose l hc hl using fun i=> h i _ _ (hk i)
 have ht:=(((((hq x).sub (hq y)).sub ((F.tally_size x).mul t)).add (hg y)).add hs).add hv
 have hb:=ht.plus_bound hr (r:=l) (fun i=> by simp only [x,Pi.inf_apply]; linarith only [hl i])
 refine ⟨_,_,?_,?_,⟨x,rfl,l,hc,hb⟩,by linarith only⟩
 · unfold x
   rw [InfHomClass.map_inf]
   exact inf_le_inf le_rfl ((hp.strict_le t).trans
    (OrderHomClass.mono F.q fun _=> strict_le_level ..))
 · unfold x
   rw [InfHomClass.map_inf]
   exact inf_le_inf le_rfl (hp.le_level t)
end
variable {S:Orbit u wt} {b:ℝ}
variable {f p z d : ∀ n,Score (X n)}
section
variable (F:M.Frame G (fun n=> (B n).cost))
 (Z:Zone F.toFilm B S b)
lemma shines (hz:Box z 0 b):
  Zone.Shine F.toFilm (fun i=> G (π.n i) (z (π.n i))) (F.record z):=
 ⟨F.tracks hz.uniform,(F.bounded hz.uniform).l1,(F.bounds hz).1⟩
abbrev value (w:Z.T):Potential F where
 nonneg n:=(B n).cost_nonneg
 j y:=size (Z.mesh.r b y⊓w)
 bot:=by rw [Z.mesh.bot ⟨Z.dur,le_rfl⟩,bot_inf_eq,size_bot]
 L:=S.ω*b
 lip y z:=by
  refine le_trans ?_ (Z.mesh.dist_le ⟨Z.dur,le_rfl⟩ y z)
  exact (size_sub_le_dist ..).trans (dist_inf_right_le ..)
abbrev lamp (z : ∀ n,Score (X n)):=Z.mesh.gen b (F.record z)
abbrev valOf (z : ∀ n,Score (X n)):=F.value Z (F.lamp Z z)
lemma val_top (w:Z.T):(F.value Z w).j ⊤=size w:=by
 have h:Z.mesh.r b ⊤=⊤:=by
  rw [←TopHomClass.map_top F.q,Z.red ⟨Z.dur,le_rfl⟩]
  exact TopHomClass.map_top Z.q
 change size _=_
 rw [h,top_inf_eq]
lemma lamp_size (hz:Box z 0 b):
  size (F.lamp Z z)=S.ω*(F.record z).trace:=by
 rw [lamp,Z.mesh.size_gen ⟨Z.dur,le_rfl⟩ (F.bounds hz).1
  (F.bounded hz.uniform).l1,inf_eq_left.mpr (F.bounds hz).2]
lemma valOf_top (hz:Box z 0 b):
  (F.valOf Z z).j ⊤=S.ω*(F.record z).trace:=
 (F.val_top Z _).trans (F.lamp_size Z hz)
lemma master_pair (hz:Box z 0 b) (hd:Box d 0 b)
  (he : ∀ n v,v∈S.s n →
   (B n).spec v (G n (z n))=(B n).spec v (G n (d n)))
  {a c} (hac:a≤c) (hf:Box f a c) (hp:Uniform u p)
  (hr : ∀ n,G n (p n)=(B n).solve (S.s n) (G n (f n)) (G n (z n))):
  (F.value Z (F.lamp Z z⊔F.lamp Z d)).Master (F.record f) (F.record p):=by
 obtain ⟨r,_,lo,_⟩:=F.bounded hp
 intro y e hy t
 let a₀:=min r t
 have ht:=F.tracks_min hp ((const_mono (min_le_left r t)).trans lo) t
 have loss:=((F.tally_loss Z.dur hz).add (F.tally_loss Z.dur hd)).mul_row
  (S.weight.comp π.tendsto)
 rw [add_zero,mul_zero] at loss
 refine F.aggregate hy t
  (fun x=> (F.record f).deg x+size (Z.mesh.r b x⊓(F.lamp Z z⊔F.lamp Z d)))
  (fun x=> (F.record p⊓const t).deg x)
  (fun i x=> (clip a c (F.raw f i)).deg x +
   (M.row i).fee (B _) (S.s _) b (G _ (z (π.n i))) (G _ (d (π.n i))) x)
  (fun i x=> (clip a₀ t (F.raw p i)).deg x) _ _
  (fun x=> (F.tally_deg (F.tracks_box hf) (fun _=> clip_bounds hac _) x).add
   (Z.fee (F.shines hz) (F.shines hd) ⟨Z.dur,le_rfl⟩ x))
  (F.tally_deg ht (fun _=> clip_bounds (min_le_right r t) _))
  (F.tally_loss hac hf) loss (F.tracks hp) ?_
 intro i x v hv
 simp only [raw,hr]
 exact (M.row i).master (B _) (S.s _)
  (F.lift.l2 _ (hf.bounded _)) (F.lift.l2 _ (hz.bounded _)) Z.dur
  (F.lift.l2 _ (hd.bounded _)) (he _) a c a₀ t hv
lemma master (hz:Box z 0 b)
  {a c} (hac:a≤c) (hf:Box f a c) (hp:Uniform u p)
  (hr : ∀ n,G n (p n)=(B n).solve (S.s n) (G n (f n)) (G n (z n))):
  (F.valOf Z z).Master (F.record f) (F.record p):=by
 have h:=F.master_pair Z hz hz (fun _ _ _=> rfl) hac hf hp hr
 rw [sup_idem] at h
 exact h
end
variable {T : ∀ n,Twin (A n) (B n)}
 (D:Base u (fun n=> (A n).cost))
 (F:M.Frame (fun n=> (T n).G) (fun n=> (B n).cost))
 (Y₁:Zone D.toFilm A S b) (Y₂:Zone F.toFilm B S b)
lemma solve (hz:Box z 0 b)
  {a c} (hf:Box f a c)
  (he : ∀ n,p n=(A n).solve (S.s n) (f n) (z n)):
  Uniform u p∧(D.record p).trace=(D.record f).trace+(D.valOf Y₁ z).j ⊤:=by
 have hp:Uniform u p:=by
  refine ⟨a,c+(S.ω+1)*b,?_⟩
  filter_upwards [S.weight.eventually (ge_mem_nhds (lt_add_one S.ω))] with n hn
  rw [he]
  obtain ⟨hl,hu⟩:=(A n).solve_bounds (S.s n) Y₁.dur (hf n).1 (hf n).2
   (hz n).1 (hz n).2
  exact ⟨hl,hu.trans (const_mono (add_le_add le_rfl
   (mul_le_mul_of_nonneg_right hn Y₁.dur)))⟩
 refine ⟨hp,?_⟩
 rw [D.valOf_top Y₁ hz]
 apply tendsto_nhds_unique (D.cut_trace hp)
 refine ((D.cut_trace hf.uniform).add (S.weight.mul (D.cut_trace hz.uniform))).congr
  (fun n=> ?_)
 rw [he,(A n).solve_trace _ (hf.bounded n).l2 (hz.bounded n).l2]
lemma coupled (hz:Box z 0 b) (ag:Agrees D F z):
  Coupled (D.valOf Y₁ z) (F.valOf Y₂ z) where
 top:=by rw [D.valOf_top Y₁ hz,F.valOf_top Y₂ hz,ag.trace]
 response f _ ha hf:=by
  let p n:=(A n).solve (S.s n) (f n) (z n)
  obtain ⟨hp,he⟩:=D.solve Y₁ hz (p:=p) hf fun _=> rfl
  have hac:=(neg_nonpos.mpr ha).trans ha
  refine ⟨p,hp,he.le,
   D.master Y₁ hz hac hf hp (fun _=> rfl),
   F.master Y₂ hz hac hf hp ?_⟩
  exact fun n=> ((T n).solve_G (S.s n) (hf.bounded n) (hz.bounded n)).symm
lemma transfer_heights:Heights D F:=by
 let S:Orbit u wt:=⟨fun _=> ∅, 0,by simp⟩
 have h:Box (X:=X) (fun _=> 0) 0 0:=Box.const le_rfl le_rfl
 obtain ⟨Y₁⟩:=D.zone _ S le_rfl
 obtain ⟨Y₂⟩:=F.zone _ S le_rfl
 exact (coupled D F Y₁ Y₂ h .zero).heights (mul_zero _) (mul_zero _)
structure FiniteMatch (x:D.T) (y:F.T):Prop where
 agree:Match D F x y
 finite : ∃ c,D.Good (fun n=> (A n).cost) x c
def Trial (f:Score D.T) (g:Score F.T):Prop:=
 ∃ z r,0≤r∧Box z 0 r∧Agrees D F z∧D.record z=f∧F.record z=g
variable {D F}
variable {k x:D.T} {K y:F.T}
lemma charge (hz:Box z 0 b) (ag:Agrees D F z)
  (hx:FiniteMatch D F x y):
  size (Y₁.mesh.r b x⊓Y₁.mesh.gen b (D.record z)) =
   size (Y₂.mesh.r b y⊓Y₂.mesh.gen b (F.record z)):=
 let ⟨_,h⟩:=hx.finite
 (coupled D F Y₁ Y₂ hz ag).charge (transfer_heights D F) hx.agree h
lemma charge_diff (hk:FiniteMatch D F k K) (hx:FiniteMatch D F x y)
  (hl:k≤x) (hL:K≤y)
  {f:Score D.T} {g:Score F.T} (ht:Trial D F f g)
  (hf:f.strict b≤k) (hg:g.strict b≤K):
  Y₁.mesh.diff b k x f=Y₂.mesh.diff b K y g:=by
 obtain ⟨z,c,_,hz,ag,rfl,rfl⟩:=ht
 let r:=max b c
 have hr:b≤r:=le_max_left ..
 have hp:=Y₁.dur.trans hr
 obtain ⟨Z₁⟩:=D.zone A S hp
 obtain ⟨Z₂⟩:=F.zone B S hp
 have hz':Box z 0 r:=hz.mono le_rfl (le_max_right ..)
 rw [Y₁.diff Z₁ (D.shines hz) ⟨Y₁.dur,le_rfl⟩ ⟨Y₁.dur,hr⟩,
  Y₂.diff Z₂ (F.shines hz) ⟨Y₂.dur,le_rfl⟩ ⟨Y₂.dur,hr⟩,
  ←Z₁.mesh.diff_trim Y₁.dur hr le_rfl hl hf,
  ←Z₂.mesh.diff_trim Y₂.dur hr le_rfl hL hg,
  Mesh.diff,Mesh.diff,charge Z₁ Z₂ hz' ag hk,charge Z₁ Z₂ hz' ag hx]
private lemma endBoost {T:Type} [CompleteLattice T] [MetricSpace T]
  [LengthLattice T] [CompleteSpace T] (hb:0≤b)
  {f g:Score T} (hf:f≤const b) {a} (ha:0<a):
  (g.scale a⊔f).strict b≤g.strict 0:=by
 rw [strict_sup,strict_scale _ ha]
 refine sup_le (g.antitone_strict (div_nonneg hb ha.le)) (iSup₂_le fun t ht=> ?_)
 rw [level_bot_of_lt hf ht]; exact bot_le
lemma charge_net (hk:FiniteMatch D F k K) (hx:FiniteMatch D F x y)
  (hl:k≤x) (hL:K≤y)
  {f g:Score D.T} {f' g':Score F.T}
  (hf:f≤const b) (hf':f'≤const b)
  (hg:g.strict 0=k) (hg':g'.strict 0=K)
  (ht : ∀ a,0<a → Trial D F (g.scale a⊔f) (g'.scale a⊔f')):
  Y₁.mesh.net b k x f=Y₂.mesh.net b K y f':=by
 apply tendsto_nhds_unique _ (Y₂.mesh.boost ⟨Y₂.dur,le_rfl⟩ hL hg' f')
 refine (Y₁.mesh.boost ⟨Y₁.dur,le_rfl⟩ hl hg f).congr fun n=> ?_
 have hn:0<(n:ℝ)+1:=by positivity
 exact charge_diff Y₁ Y₂ hk hx hl hL (ht _ hn)
  ((endBoost Y₁.dur hf hn).trans hg.le) ((endBoost Y₂.dur hf' hn).trans hg'.le)
end Frame
end BSD.H.Restrict.Microscope
end
noncomputable section
open Set Filter Filter Topology
namespace BSD.H.Restrict
open SharedCat P2 P2.Score P2.Primary
section
variable {X Y:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
 {V:Type} {wt:V → ℝ} {A:Body X wt} {B:Body Y wt}
lemma Twin.spec_G (T:Twin A B) {z d} {v} (he:A.spec v z=A.spec v d):
  B.spec v (T.G z)=B.spec v (T.G d):=by
 rw [←dist_eq_zero,Body.spec,Body.spec,T.point_G,T.point_G,T.loc]
 exact dist_eq_zero.mpr he
lemma Body.solve_zero [CompleteSpace X] {z d:Score X} (hd:d.L2)
  (hh:A.h (A.point d)=0) (s:Finset V) (he : ∀ v∈s,A.spec v z=A.spec v d):
  A.solve s 0 z=d.scale (∑ v∈s,wt v):=by
 have e:A.mini s (A.point 0) (A.point z) =
   H2.prox (H2.aug wt A.R A.h s (fun v=> A.R v (A.point d))):=by
  unfold Body.mini; congr 1
  funext x
  unfold Body.spec at he
  rw [A.point_zero,H2.expense,(show CAT.pair x 0=0 by simp),neg_zero,WithTop.coe_zero,add_zero,
   H2.aug,H2.aug,H2.Jsum,H2.Jsum]
  congr 3
  exact Finset.sum_congr rfl fun v hv=> by rw [he v hv]
 rw [Body.solve,e,A.ar.prox_geom s hh,A.score_scale,A.score_point hd]
end
namespace Microscope.Frame
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
variable {V:ℕ → Type} {wt : ∀ n,V n → ℝ}
 {A : ∀ n,Body (X n) (wt n)} {B : ∀ n,Body (Y n) (wt n)}
 {u:Ultrafilter ℕ} {π:Plate u} {M:Microscope Y π}
variable {T : ∀ n,Twin (A n) (B n)}
 {D:Base u (fun n=> (A n).cost)}
 {F:M.Frame (fun n=> (T n).G) (fun n=> (B n).cost)}
 {S:Orbit u wt} {z d : ∀ n,Score (X n)} {b:ℝ}
lemma law_lamp (hω:0<S.ω) (Z:Zone F.toFilm B S b)
  (hz:Box z 0 b) (hd:Box d 0 b) (h:F.lamp Z z=F.lamp Z d):
  (F.record z).law=(F.record d).law:=by
 have f:=F.bounds hz
 have g:=F.bounds hd
 have hf:=(F.bounded hz.uniform).l1
 have hg:=(F.bounded hd.uniform).l1
 have he:(F.record z).trace=(F.record d).trace:=by
  rw [←mul_right_inj' hω.ne', ←F.lamp_size Z hz, ←F.lamp_size Z hd,h]
 refine law_eq_of_nonneg_call hf hg rfl f.1 g.1 fun t ht=> ?_
 rcases le_total b t with k|k
 · rw [call_high (f.2.trans (const_mono k)),call_high (g.2.trans (const_mono k))]
 rw [call_via_inf hf,call_via_inf hg,he]
 congr 1
 rw [←mul_right_inj' hω.ne', ←Z.mesh.size_gen ⟨ht,k⟩ f.1 hf,
  ←Z.mesh.size_gen ⟨ht,k⟩ g.1 hg,
  ←Z.mesh.gen_crop ht k le_rfl, ←Z.mesh.gen_crop ht k le_rfl]
 unfold lamp at h
 rw [h]
private lemma boxed (hω:0<S.ω) (hb:0≤b)
  (hw : ∀ᶠ n in u, ∑ v∈S.s n,wt n v=S.ω)
  (ag:Agrees D F z) (hz:Box z 0 b) (hd:Box d 0 b)
  (hh : ∀ n,(A n).h ((A n).point (d n))=0)
  (he : ∀ n v,v∈S.s n → (A n).spec v (z n)=(A n).spec v (d n)):
  (F.record z).law=(F.record d).law:=by
 let p n:=(A n).solve (S.s n) 0 (z n)
 obtain ⟨Y⟩:=D.zone A S hb
 obtain ⟨Z⟩:=F.zone B S hb
 have h0:Box (X:=X) (fun _=> 0) 0 0:=Box.const le_rfl le_rfl
 obtain ⟨hp,ht⟩:=D.solve Y hz (p:=p) h0 (fun _=> rfl)
 rw [D.record_zero,D.valOf_top Y hz,ag.trace,trace_zero,zero_add,
  ←F.lamp_size Z hz] at ht
 have m:=F.master_pair Z hz hd
  (fun n v hv=> (T n).spec_G (he n v hv))
  le_rfl h0 hp (fun n=> ((T n).solve_G (S.s n) (h0.bounded n) (hz.bounded n)).symm)
 have h:=m.full (F.bounded hp)
 rw [F.record_zero,trace_zero,zero_add,F.val_top] at h
 apply law_lamp hω Z hz hd
 apply Eq.trans (eq_of_le_of_size_le le_sup_left
  (h.trans ((trace_le D F hp).trans ht.le)))
 symm
 apply eq_of_le_of_size_le le_sup_right
 have eq : ∀ᶠ n in u,p n=(d n).scale S.ω:=
  hw.mono fun n hn=> by
   rw [←hn]; exact Body.solve_zero (hd.bounded n).l2 (hh n) _ (he n)
 refine h.trans ?_
 rw [F.record_congr eq,F.record_scale hd.uniform,trace_scale _ hω.le,F.lamp_size Z hd]
lemma recognition (hω:0<S.ω) (hb:0≤b)
  (hw : ∀ᶠ n in u, ∑ v∈S.s n,wt n v=S.ω)
  (ag:Agrees D F z)
  (h : ∀ᶠ n in u,
   (0≤z n∧z n≤const b)∧(0≤d n∧d n≤const b) ∧
   (A n).h ((A n).point (d n))=0 ∧
   ∀ v∈S.s n,(A n).spec v (z n)=(A n).spec v (d n)):
  (F.record z).law=(F.record d).law:=by
 classical
 obtain ⟨P,hP,k⟩:=h.exists_mem
 let z' n:=if n∈P then z n else 0
 let d' n:=if n∈P then d n else 0
 have hz : ∀ᶠ n in u,z n=z' n:=
  (eventually_mem_set.mpr hP).mono fun _ hn=> (ite_eq_left hn).symm
 have hd : ∀ᶠ n in u,d n=d' n:=
  (eventually_mem_set.mpr hP).mono fun _ hn=> (ite_eq_left hn).symm
 rw [F.record_congr hz,F.record_congr hd]
 refine boxed hω hb hw (ag.congr hz) ?_ ?_ ?_ ?_
 · intro n; unfold z'; split
   · exact (k n ‹_›).1
   · exact ⟨le_rfl,const_mono hb⟩
 · intro n; unfold d'; split
   · exact (k n ‹_›).2.1
   · exact ⟨le_rfl,const_mono hb⟩
 · intro n; unfold d'; split
   · exact (k n ‹_›).2.2.1
   · rw [Body.point_zero,(A n).ar.zero]
 · intro n v hv; unfold z' d'; split
   · exact (k n ‹_›).2.2.2 v hv
   · rfl
end Microscope.Frame
end BSD.H.Restrict
end
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.H.Restrict.Round.Ready
open Real Finset
variable {ι:Type} [Fintype ι] {r:Round ι} (hr:r.Ready) (s:Stage r)
include hr
lemma L_T : r.L ≤ s.T := hr.L_N'.trans (hr.N_T s)
lemma q_advance : s.q ≤ s.advance := by
 rw [Stage.advance]
 exact ((le_mul_of_one_le_right (hr.q_pos s).le hr.one_le_L).trans (hr.q_prize s)).trans
  (le_mul_of_one_le_right ((mul_pos (hr.q_pos s) hr.L_pos).le.trans (hr.q_prize s))
   (one_le_prod₀ (fun i _ => hr.K_one s i)))
lemma prize_power : s.prize ≤ s.q * s.T^4 := by
 rw [Stage.prize]
 apply (mul_le_mul_of_nonneg_left (hr.purse_le s) (Nat.cast_nonneg r.k)).trans
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have:(0:ℝ)<r.k:=by exact_mod_cast r.k_pos
 have:(0:ℝ)<r.M:=by exact_mod_cast r.M_pos
 have:=hr.q_pos s
 have a:=hr.M_hi s
 have b:=hr.k_L
 have c:=hr.N_T s
 have d:=hr.L_N
 have e:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d e ⊢
 linarith only [a,b,c,d,e]
lemma advance_power : s.advance ≤ s.q * s.T^(4+3*r.D) := by
 have dim:Fintype.card (WithBot ι)=r.D:=by
  change Fintype.card (Option ι)=_
  simp [Round.D,Nat.card_eq_fintype_card]
 rw [Stage.advance,pow_add,← mul_assoc,pow_mul,← dim,← card_univ,← prod_const]
 refine mul_le_mul (hr.prize_power s) (prod_le_prod₀ ?_ ?_) ?_
  (mul_nonneg (hr.q_pos s).le (pow_nonneg (hr.T_pos s).le _))
 · exact fun i _ => (hr.K_pos s i).le
 · exact fun i _ => hr.K_cube s i
 · exact prod_nonneg fun i _ => (hr.K_pos s i).le
lemma zoom_rate:
  s.Δ^2/s.T^2*(r.N:ℝ)^(r.D+3)∈Set.Icc (1/r.L^2) (r.L^(r.D+8)):=by
 rw [Stage.Δ]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 obtain ⟨l,u⟩:=hr.Λ_rate s
 constructor
 · have a:=hr.W_lo
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
   have l:=Real.log_le_log (by with_reducible_and_instances positivity) l
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a l ⊢
   linear_combination a+l
 · have a:=hr.W_hi
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
   have u:=Real.log_le_log (by with_reducible_and_instances positivity) u
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a u ⊢
   linear_combination a+u
lemma zoom_le : s.Δ ≤ s.T := by
 have a:r.L^(r.D+8)≤(r.N:ℝ)^(r.D+3):=
  (pow_le_pow_right₀ hr.one_le_L
   (by omega:r.D+8≤100*(r.D+3))).trans
   (by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hr.L_pos.le _) hr.L_N _)
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have h:=(hr.zoom_rate s).2.trans a
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have h:=Real.log_le_log (by with_reducible_and_instances positivity) h
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at h ⊢
 linear_combination h/2
lemma zoom_one : 1 ≤ s.Δ := by
 rw [Stage.Δ]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have a:=hr.W_lo
 have b:=hr.Λ_ten s
 have c:=hr.L_N'
 have d:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d ⊢
 linear_combination a/2+b+c/2+19*d/2
lemma midnight_power:r.overhead*s.T^(4+3*r.D)*r.tiny*s.Δ≤exp (-2*s.T^2):=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 have:=r.tiny_pos
 rw [Round.overhead,Real.rpow_natCast, ← log_le_log_iff (by positivity) (exp_pos _),
  log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
  log_mul (by positivity) (by positivity),log_pow,log_pow,hr.log_tiny s,log_exp]
 push_cast
 have a:=(log_le_self hr.L_pos.le).trans (hr.L_T s)
 have b:=log_le_self (hr.T_pos s).le
 have c:=(log_le_self (hr.Δ_pos s).le).trans (hr.zoom_le s)
 have d : (r.D:ℝ)+1 ≤ s.T := by linarith only [hr.D_up,hr.L_T s]
 have e:=hr.T_one s
 have f : 39 ≤ s.T := (by norm_num : (39:ℝ) ≤ 1000).trans (hr.thousand_T s)
 linear_combination (32*((r.D:ℝ)+1))*a+(4+3*(r.D:ℝ))*b+c+35*s.T*d+2*s.T*e+s.T^2*f
lemma midnight_est {c:ℝ} (hc:0≤c)
  (h:(c+1)*(s.q*r.L)≤r.overhead*s.advance):
  c*r.tiny*s.Δ≤exp (-2*s.T^2):=by
 refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ r.tiny_pos.le)
  (hr.Δ_pos s).le).trans (hr.midnight_power s)
 rw [← mul_le_mul_iff_left₀ (hr.q_pos s)]
 apply (mul_le_mul (le_add_of_nonneg_right zero_le_one)
  (le_mul_of_one_le_right (hr.q_pos s).le hr.one_le_L)
  (hr.q_pos s).le (add_nonneg hc zero_le_one)).trans
 rw [mul_assoc,mul_comm _ s.q]
 exact h.trans (mul_le_mul_of_nonneg_left (hr.advance_power s)
  (zero_le_one.trans hr.overhead_one))
lemma midnight_small : exp (-2*s.T^2) ≤ s.advance / r.N := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.toOk.positiveStage s
 apply le_trans _ (div_le_div_of_nonneg_right (hr.q_advance s) hr.N_pos.le)
 rw [← log_le_log_iff (exp_pos _) (div_pos (hr.q_pos s) hr.N_pos),log_exp,
  log_div (hr.q_pos s).ne' hr.N_pos.ne',hr.log_q]
 have t : 2*s.T ≤ s.T^2 := by
  rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hr.thousand_T s])
   (hr.T_pos s).le
 linarith only [log_le_self (hr.T_pos s).le,log_le_self hr.N_pos.le,hr.N_T s,t,sq_nonneg s.T]
end Round.Ready
namespace Move
open Real SharedCat P2 Primary Finset Cascade
variable {ι:Type} [Fintype ι] [LinearOrder ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable {I:P2.Primary.Ink ι} {g:P2.Primary.Layout I X} {w:Showcase I}
def start (G:Score X → Score Y) (C:Stage r → ℝ → Y) (s:Stage r)
  (f:Score X):Profile where
 m z:=size (C s z)/s.advance
 gap t z:=dirDist (C s z) ((s.zoom G f).level t)/s.advance
def basicSlope (ι:Type):P2.Primary.Axis ι → ℝ:=
 WithBot.recBotCoe (bandRate (1/2)*(1/2))⁻¹ (fun _=> 1)
structure Focus (r:Round ι) (g:P2.Primary.Layout I X) (w:Showcase I)
  (G:Score X → Score Y) (h:Y → WithTop ℝ) (C:Stage r → ℝ → Y)
  (path:Stage r → Blob I → Finset (P2.Primary.Axis ι) → Profile):Prop
  extends r.Ready where
 nested s:Antitone (C s)
 cost s z:h (C s z) ≤ ↑(exp (-2*s.T^2))
 search:r.Search G C
 loss_bound (s:Stage r) (z:ℝ) : |z| ≤ log r.L → ∀ {f:Score X} {a},
  -(r.N:ℝ)≤a → Score.const a≤f → f≤Score.const r.N →
  ∫ x,(max (a-x) 0)^2 ∂((s.zoom G f).restrict (C s z)).law≤r.ε*s.advance
 first s a:path s a univ=start G C s (g.simplex a)
 move s a:Visit r w a → Profile.Run r.ε (log r.L) (slope r a) (path s a)
 basic : ∃ a,Visit r w a∧slope r a=basicSlope ι
namespace Court
variable {V:Type} {e:Effects X V} {η:ℝ}
variable (hp:Court r g w e η)
variable {G:Score X → Score Y} {h:Y → WithTop ℝ}
omit [CompleteSpace X] in
include hp in
lemma visitor : ∃ a,Visit r w a∧slope r a=basicSlope ι:=by
 choose p hl using hp.good.tests
 let B:=FreqBox.ofLen 0 (1/2) r.W (by norm_num) (by norm_num) hp.W_pos
 have len:B.len=1/2:=FreqBox.ofLen_len ..
 have vol:B.μ=r.W*(1/2):=by rw [FreqBox.μ,len]; rfl
 have hh:B.μ≤r.W:=by rw [vol]; linarith only [hp.W_pos]
 let a:=Blob.mk B univ p 1
 have h:OpenBand r w a:=by
  refine ⟨⟨hh,fun _=> zero_le_one⟩,⟨hp.good.all,hl⟩, ?_,hp.floor_W,
   hp.floor_small.trans ((show (1000:ℝ)⁻¹≤1/2 by norm_num).trans len.ge)⟩
  change |(0:ℝ)| ≤ _
  exact le_trans (by norm_num) hp.range_big
 refine ⟨a,⟨h,(I.frac_univ.symm ▸ zero_lt_one:0<I.frac univ),
  fun _=> hp.floor_small.trans (by norm_num [a]),fun _=> hp.one_le_L⟩,?_⟩
 unfold slope yieldBand
 simp only [a,len,I.frac_univ,vol,mul_one,mul_div_cancel_left₀ _ hp.W_pos.ne']
 rfl
lemma focus (ht : ∀ s:Stage r,Trusted s e G)
  (he : ∀ s,hp.Endgame s G)
  (hs:r.Search G (fun s=> hp.cut s G))
  (hl : ∀ (s:Stage r) (f:Score X),(s.zoom G f).L2)
  (A : ∀ s:Stage r,Ledger s e G 1)
  (hA : ∀ s x,(A s).finite x → h x≤(((A s).cost x*s.Δ:ℝ):WithTop ℝ)):
  Focus r g w G h (fun s=> hp.cut s G) (fun s=> hp.path s G):=by
 refine ⟨hp.toReady,fun s=> (hp.bank s _).join_anti s G hp.toReady,
  ?_,hs,?_,?_,fun s _ v=> hp.route s (he s) (ht s) v,hp.visitor⟩
 · intro s z
   have b:=hp.bank_good s univ
   obtain ⟨fin,c⟩:=(A s).cheap_join b (by
    simpa only [one_mul] using fun F hF=> hp.midnight s (F:=F) hF) z
   refine (hA s _ fin).trans (WithTop.coe_le_coe.mpr
    ((mul_le_mul_of_nonneg_right c (hp.Δ_pos s).le).trans ?_))
   apply hp.midnight_est s (by positivity)
   rw [←Bank.reserve, ←hp.target_start]
   exact b.card
 · intro s z hz f a an af bf
   rw [←hp.target_start]
   exact (hp.bank_good s univ).loss hp.toReady (ht s).tails hz an af bf (hl s f)
 · intro s a
   rw [path,ite_eq_left (mem_univ _),Move.start, ←hp.target_start]
   rfl
end Court
namespace Focus
variable {G:Score X → Score Y} {h:Y → WithTop ℝ} {C:Stage r → ℝ → Y}
  {path:Stage r → Blob I → Finset (P2.Primary.Axis ι) → Profile}
  (hf:Focus r g w G h C path) (s:Stage r)
def lens (hf:Focus r g w G h C path) (s:Stage r) (z:ℝ):Lens Y where
 w:=r.W/(decay z*s.advance)
 w_pos:=div_pos hf.W_pos (mul_pos (decay_pos _) (hf.advance_pos s))
 C:=C s z
 Δ:=s.Δ
 Δ_pos:=hf.Δ_pos s
lemma rank_factored (z):
  (hf.lens s z).rank=r.W/decay z*(size (C s z)/s.advance):=by
 simp only [Lens.rank,lens,div_eq_mul_inv,mul_inv_rev]; ring
lemma budget (f:Score X) {t:ℝ} (ht:0≤t) (ht':t<1) (z:ℝ):
  (start G C s f).budget r.W t z =
   decay z*((hf.lens s z).w *
    ((((hf.lens s z).sample (G f))⊔Score.const 0)⊓Score.const 1).call t):=by
 have b:((((hf.lens s z).sample (G f))⊔Score.const 0)⊓Score.const 1).Bounded:=
  ⟨0,1,le_inf le_sup_right (Score.const_mono zero_le_one),inf_le_right⟩
 rw [Score.call_interval b.l1 inf_le_right, ←mul_assoc,
  ←intervalIntegral.integral_const_mul]
 apply intervalIntegral.integral_congr_uIoo
 rw [Set.uIoo_of_lt ht']
 intro a ha
 dsimp only [start]
 have ha0:=ht.trans_lt ha.1
 have ha1:=ha.2.le
 rw [Score.level_inf,Score.level_sup]
 simp [ha1,not_le.mpr ha0]
 change _=decay z*(r.W/(decay z*s.advance)) *
  size (((s.zoom G f).restrict (C s z)).level a)
 rw [←sub_div,dirDist,sub_sub_cancel,inf_comm,Score.level_restrict,size_Iic,
  mul_comm (decay z) s.advance, ←div_div,mul_div_cancel₀ _ (decay_pos z).ne']
 rw [←mul_div_assoc,mul_div_right_comm]; rfl
include hf in
lemma lower (z) (hz : |z| ≤ log r.L):
  (1-r.searchErr)*decay z ≤ size (C s z)/s.advance := by
 rw [←le_div_iff₀ (decay_pos _),div_div,mul_comm s.advance]
 exact hf.search.rank_lb s hz
include hf in
lemma weighted_bound (z) {x y:ℝ} (h:x≤y*s.advance):
  (hf.lens s z).w*x≤(r.W/decay z)*y:=by
 simp only [lens, ←div_div]
 apply (mul_le_mul_of_nonneg_left h (div_nonneg (div_nonneg hf.W_pos.le (decay_nn _))
  (hf.advance_pos s).le)).trans
 rw [mul_comm y, ←mul_assoc,div_mul_cancel₀ _ (hf.advance_pos s).ne']
lemma loss {f:Score X} {a:ℝ} (ha : -(r.N:ℝ)≤a)
  (lo:Score.const a≤f) (hi:f≤Score.const r.N) {z} (hz : |z| ≤ log r.L):
  (hf.lens s z).loss (G f) a∈Set.Icc 0 ((r.W/decay z)*r.ε):=
 ⟨mul_nonneg (hf.lens s z).w_pos.le (MeasureTheory.integral_nonneg (fun _=> sq_nonneg _)),
  hf.weighted_bound s z (hf.loss_bound s z hz ha lo hi)⟩
lemma cross_eq (f g:Score Y) (a t b z:ℝ):
  b*(hf.lens s z).rank-(hf.lens s z).cross f g a t b =
   r.W*s.deficit (C s) f g a t b z:=by
 rw [Lens.rank,Lens.cross,mul_left_comm, ←mul_sub]
 rw [Stage.deficit, ←mul_div_assoc,mul_div_right_comm]
 rfl
open scoped BigOperators
lemma cross {f g:Score X} {a t b:ℝ} (ha:a≤t) (hb:t≤b)
  (f':Score.const a≤f∧f≤Score.const b) (g':Score.const a≤g∧g≤Score.const b):
  ∃ fee:Stage r → ℝ,(∀ s,0≤fee s)∧𝔼 s,fee s≤r.searchErr ∧
   ∀ s z, |z| ≤ log r.L →
    (hf.lens s z).cross (G f) (G g) a t b≤(f⊔g).trace +
     (b*((hf.lens s z).rank-r.W)+r.W*((1+|a|+|b|)*fee s)):=by
 obtain ⟨p,n,m,c⟩:=hf.search.cross_lb ha hb f' g'
 refine ⟨p,n,m,fun s z hz=> ?_⟩
 have h:=mul_le_mul_of_nonneg_left (c s hz) hf.W_pos.le
 rw [←hf.cross_eq,mul_sub,mul_sub,mul_div_cancel₀ _ hf.W_pos.ne'] at h
 linear_combination h
end Focus
end CurveBSD.BSD.H.Restrict.Move
section
open Filter
namespace CurveBSD.BSD.H.Restrict.Move
open Real Filter SharedCat P2 Primary Cascade
open scoped Topology
variable {ι:Type} {W:ℝ} {r:ℕ → Round ι}
structure Pace (r:ℕ → Round ι) (W:ℝ):Prop where
 w (n):(r n).W=W
 N (n):(r n).N=n
 k:Tendsto (fun n=> (r n).k) atTop atTop
namespace Pace
variable (hr:Pace r W)
include hr
lemma const_ε (a:ℝ):Tendsto (fun n=> a*(r n).ε) atTop (𝓝 0):=by
 rw [←mul_zero a]
 exact (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hr.k)).const_mul _
omit hr in
lemma fee_eq (s:Round ι):
  s.fee=1/(1000*s.L^(32*(s.D+1)+1)):=by
 rw [Round.fee,Round.δ,Round.overhead,Real.rpow_natCast,pow_succ,div_div]
 ring
lemma Lpos : ∀ᶠ n in atTop,0<(r n).L:=by
 simp only [Round.L,hr.N]
 exact (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)
lemma log_bound {c d:ℝ} (hc:0<c) (hd:0<d) (k:ℕ):
  ∀ᶠ n in atTop,c*(r n).L^k≤(n:ℝ)^d:=by
 have h:=(isLittleO_log_rpow_rpow_atTop k hd).bound (inv_pos.mpr hc)
 filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
 rw [Round.L,hr.N]
 rw [rpow_natCast,Real.norm_eq_abs,Real.norm_eq_abs,
  abs_of_nonneg (by positivity:0≤(n:ℝ)^d)] at hn
 exact (le_inv_mul_iff₀ hc).mp ((le_abs_self _).trans hn)
lemma rel {δ:ℝ} (hd:0<δ):
  ∀ᶠ n in atTop,Showcase.rel (r n).N δ≤(r n).fee/4:=by
 filter_upwards [hr.Lpos,hr.log_bound (by norm_num:(0:ℝ)<4*1000) hd
  (32*((r 0).D+1)+1)] with n hl hn
 rw [Showcase.rel,hr.N,rpow_neg (by positivity),←one_div,fee_eq,div_div]
 apply one_div_le_one_div_of_le (by positivity)
 rw [mul_comm _ 4, ←mul_assoc]
 exact hn
lemma ready [Fintype ι] : ∀ᶠ n in atTop,(r n).Ok → (r n).Ready:=by
 filter_upwards [hr.Lpos,(hr.const_ε (1000*(r 0).D)).eventually (ge_mem_nhds zero_lt_one),
  hr.log_bound (by norm_num:(0:ℝ)<1000^2) (by norm_num:(0:ℝ)<1/2)
   ((32*((r 0).D+1)+1)*2)] with n hl hd hn
 intro hok
 refine ⟨hok,hd,?_⟩
 rw [hr.N,sqrt_eq_rpow,fee_eq,div_pow,one_pow,mul_pow,←pow_mul]
 exact one_div_le_one_div_of_le (by positivity) hn
end Pace
variable [Fintype ι]
variable {I : ℕ → P2.Primary.Ink ι} {s : ∀ n, Showcase (I n)}
lemma visits (hr:Pace r W)
  {a : ∀ n,Blob (I n)} {B:FreqBox} {k:ι → ℝ} {m:ℝ}
  (hk : ∀ i, 0 < k i) (hm : 0 < m)
  (ha : ∀ᶠ n in atTop,(s n).Test (a n)∧(a n).OK W∧(a n).B=B ∧
   (a n).k=k∧(I n).frac (a n).tint=m):
  ∀ᶠ n in atTop,Visit (r n) (s n) (a n):=by
 have small (x:ℝ) (h:0<x) : ∀ᶠ n in atTop,1/((r n).N:ℝ)≤x:=by
  simp_rw [hr.N]
  exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds h)
 have big (x:ℝ) : ∀ᶠ n in atTop,x≤(r n).L:=by
  simp_rw [Round.L,hr.N]
  exact (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop x)
 have band:Tendsto (fun n=> Showcase.range ι (r n).N) atTop atTop:=by
  simp_rw [hr.N,Showcase.range]
  exact (tendsto_pow_atTop (by unfold dimAxes; positivity)).comp tendsto_natCast_atTop_atTop
 filter_upwards [ha,small B.h B.pos,small B.len B.len_pos,band.eventually (eventually_ge_atTop |B.x|),
  eventually_all.mpr (fun i=> small _ (hk i)),eventually_all.mpr (fun i=> big (k i))]
  with n ha hh hl hb lo hi
 obtain ⟨ht,h,rfl,rfl,rfl⟩:=ha
 exact ⟨⟨(hr.w n).symm ▸ h,ht,hb,hh,hl⟩,hm,lo,hi⟩
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
variable {g : ∀ n,P2.Primary.Layout (I n) (X n)}
variable {G : ∀ n,Score (X n) → Score (Y n)} {h : ∀ n,Y n → WithTop ℝ}
variable {u:Ultrafilter ℕ}
variable [LinearOrder ι]
section
variable (r W g s G h u)
structure Scope where
 pace:Pace r W
 early:ℕ
 C (n:Set.Ici early):Stage (r n) → ℝ → Y n
 path (n:Set.Ici early):Stage (r n) → Blob (I n) → Finset (P2.Primary.Axis ι) → Profile
 good (n:Set.Ici early):Focus (r n) (g n) (s n) (G n) (h n) (C n) (path n)
 cofinal : ↑u≤(atTop:Filter ℕ)
 base:Ultrafilter (Set.Ici early)
 down:Tendsto (fun n:Set.Ici early=> n.val) base u
 deck:Deck base (fun n=> Stage (r n))
 raw (n:Set.Ici early) x:0≤h n x
end
namespace Scope
lemma make (hr:Pace r W) (hu : ↑u≤(atTop:Filter ℕ))
  (rows : ∀ᶠ n in atTop, ∃ C path,Focus (r n) (g n) (s n) (G n) (h n) C path)
  (nn : ∀ n x,0≤h n x):
  Nonempty (Scope W r s g G h u):=by
 obtain ⟨N,hN⟩:=eventually_atTop.mp rows
 choose C path good using (fun i:Set.Ici N=> hN _ i.2)
 let b:=u.comap (Subtype.val_injective (p:=(· ∈ Set.Ici N)))
  (by rw [Subtype.range_val]; exact hu (eventually_ge_atTop _))
 obtain ⟨d⟩:=Deck.exists_lift b (fun n=> Stage (r n))
 exact ⟨hr,N,C,path,good,hu,b,tendsto_comap,d,fun n=> nn n⟩
variable (p:Scope W r s g G h u)
abbrev Pair:=Σ n:Set.Ici p.early,Stage (r n)
abbrev n (i:p.Pair):=i.1.val
abbrev v:=p.deck.v
abbrev cut (i:p.Pair):=p.C i.1 i.2
abbrev plate:Plate u where
 I:=p.Pair
 n:=p.n
 v:=p.v
 tendsto:=p.down.comp p.deck.base
lemma index:Tendsto p.n p.v atTop:=
 p.plate.tendsto.mono_right p.cofinal
def scope (z:ℝ):Microscope Y p.plate where
 row i:=(p.good i.1).lens i.2 z
include p in
lemma W_pos:0<W:=by
 rw [←p.pace.w p.early]
 exact (p.good ⟨_,Set.self_mem_Ici⟩).W_pos
lemma big:Tendsto (fun i=> ((r (p.n i)).N:ℝ)) p.v atTop:=by
 simp_rw [p.pace.N]
 exact tendsto_natCast_atTop_atTop.comp p.index
lemma log_big:Tendsto (fun i=> (r (p.n i)).L) p.v atTop:=
 tendsto_log_atTop.comp p.big
lemma range:Profile.RangeOK p.v (fun i=> (r (p.n i)).ε)
  (fun i=> log (r (p.n i)).L):=by
 have h:=(p.pace.const_ε 1).comp p.index
 exact ⟨by simpa [Function.comp_def] using h,tendsto_log_atTop.comp p.log_big⟩
lemma window (z) : ∀ᶠ i in p.v, |z| ≤ log (r (p.n i)).L:=
 p.range.large.eventually (eventually_ge_atTop _)
section
variable (a : ∀ n:Set.Ici p.early,Blob (I n))
def initial (i:p.Pair):=
 start (G (p.n i)) (p.C i.1) i.2 ((g (p.n i)).simplex (a i.1))
def along (S) (i:p.Pair):=p.path i.1 i.2 (a i.1) S
lemma along_initial:p.along a Finset.univ=p.initial a:=
 funext fun i=> (p.good i.1).first i.2 _
variable (d:P2.Primary.Axis ι → ℝ)
 (ha : ∀ᶠ n:Set.Ici p.early in p.base,Visit (r n) (s n) (a n)∧slope (r n) (a n)=d)
include ha
lemma matches_path {S} (up:Profile.Upper S):
  Profile.Matched p.v d S (p.along a S):=by
 refine Profile.matching p.range ?_ ?_ up
 · filter_upwards [p.deck.base.eventually ha] with i hi
   rw [←hi.2]
   exact (p.good i.1).move i.2 _ hi.1
 · rw [p.along_initial]
   intro z c hc
   have e:=(((Round.tendsto_searchErr p.pace.k).comp p.index).const_sub 1).mul_const (decay z)
   rw [sub_zero,one_mul] at e
   filter_upwards [p.window z,e.eventually (le_mem_nhds hc)] with i hi lo
   exact lo.trans ((p.good i.1).lower i.2 z hi)
lemma matched:Profile.Matched p.v d Finset.univ (p.initial a):=by
 rw [←p.along_initial]
 exact p.matches_path a d ha (fun _ _ _ _=> Finset.mem_univ _)
end
lemma rank (z:ℝ):
  Tendsto (fun i=> size (p.cut i z)/i.2.advance) p.v (𝓝 (decay z)):=by
 choose a v using (fun n=> (p.good n).basic)
 exact (p.matched a (basicSlope ι) (.of_forall v)).rank z
def rawCost (z:ℝ) (i:p.Pair):=(h _ (p.cut i z)).untopD 0
lemma raw_eq (z) (i):h _ (p.cut i z) = ↑(p.rawCost z i):=by
 have l:=((p.good i.1).cost i.2 z).trans_lt (WithTop.coe_lt_top _)
 unfold rawCost
 cases e:h _ (p.cut i z)
 · exact (l.ne e).elim
 · rfl
lemma raw_nonneg (z i):0≤p.rawCost z i:=by
 rw [←WithTop.coe_le_coe, ←p.raw_eq,WithTop.coe_zero]
 exact p.raw _ _
lemma raw_small (z i) : p.rawCost z i ≤ i.2.advance / (r i.1).N := by
 apply le_trans _ ((p.good i.1).midnight_small i.2)
 rw [←WithTop.coe_le_coe, ←p.raw_eq]
 exact (p.good i.1).cost _ _
lemma cost_lim (z):Tendsto (fun i=> p.rawCost z i/i.2.advance) p.v (𝓝 0):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
  ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop p.big)
  (fun i=> div_nonneg (p.raw_nonneg ..) ((p.good i.1).advance_pos i.2).le) (fun i=> ?_)
 rw [div_le_iff₀ ((p.good i.1).advance_pos i.2),div_mul_eq_mul_div,one_mul]
 exact p.raw_small ..
lemma rank_lens (z):
  Tendsto (fun i=> ((p.scope z).row i).rank) p.v (𝓝 W):=by
 have lim:=(p.rank z).const_mul (W/decay z)
 rw [div_mul_cancel₀ _ (decay_pos _).ne'] at lim
 refine lim.congr (fun i=> ?_)
 simpa only [scope,p.pace.w] using ((p.good i.1).rank_factored i.2 z).symm
lemma sharp (z):(p.scope z).Sharp W G h:=by
 refine ⟨p.rank_lens z, ?_, ?_, ?_⟩
 · refine ⟨p.rawCost z,fun i=> ?_,fun d hd=> ?_⟩
   · change h _ (p.cut i z)≤_
     rw [p.raw_eq,WithTop.coe_le_coe]
     exact le_mul_of_one_le_right (p.raw_nonneg ..) ((p.good i.1).zoom_one i.2)
   · have lim:=(p.cost_lim z).const_mul (W/decay z)
     rw [mul_zero] at lim
     apply (lim.eventually (gt_mem_nhds hd)).mono
     intro i hi
     apply lt_of_eq_of_lt _ hi
     change (r _).W/_*_=_
     rw [p.pace.w, ←div_div, ←mul_div_assoc,mul_div_right_comm]
 · intro f a b _ box
   have lim:=p.range.small.const_mul (W/decay z)
   rw [mul_zero] at lim
   have bound : ∀ᶠ i in p.v,((p.scope z).row i).loss (G _ (f _)) a∈Set.Icc 0
     (W/decay z*(r (p.n i)).ε):=by
    filter_upwards [p.window z,p.big.eventually (eventually_ge_atTop (-a)),
     p.big.eventually (eventually_ge_atTop b)] with i k lo hi
    simpa only [scope,p.pace.w] using (p.good i.1).loss i.2 (neg_le.mp lo) (box _).1
     ((box _).2.trans (Score.const_mono hi)) k
   exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (bound.mono fun _ h=> h.1) (bound.mono fun _ h=> h.2)
 · intro f g a t b ha hb boxf boxg d hd
   choose fee nn mean est using fun n=> (p.good n).cross ha hb (boxf n) (boxg n)
   have van:=p.deck.vanish (fun i=> fee i.1 i.2) (fun i=> nn _ _) (by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
     ((Round.tendsto_searchErr p.pace.k).comp (p.down.mono_right p.cofinal))
     (fun _=> Finset.expect_nonneg (fun _ _=> nn _ _)) mean)
   have lim:=(((p.rank_lens z).sub_const W).const_mul b).add
    ((van.const_mul (1+|a|+|b|)).const_mul W)
   simp only [sub_self,mul_zero,add_zero] at lim
   filter_upwards [p.window z,lim.eventually (ge_mem_nhds hd)] with i hz hi
   apply (est i.1 i.2 z hz).trans
   rw [p.pace.w]
   exact add_le_add le_rfl hi
open Finset
omit [LinearOrder ι] in
private lemma integrate {d:P2.Primary.Axis ι → ℝ} (hd:1≤d ⊥) {t} (ht:t≤1):
  (∫ u in t..1,simplexVol (fun i:ι=> d i) u)/d ⊥ ≤
   ∫ u in t..1,Box.vol univ d u:=by
 let e:P2.Primary.Axis ι → ℝ:=WithBot.recBotCoe 1 (fun i=> d i)
 have a:Antitone (simplexVol (fun i:ι=> e i)):=by
  rw [←funext (Box.simplex (d:=e) rfl)]
  exact Box.anti _ _
 rw [←intervalIntegral.integral_div]
 exact intervalIntegral.integral_mono_on ht (a.intervalIntegrable.div_const _)
  (Box.anti _ _).intervalIntegrable (fun _ _=> Box.simplex_le hd _)
lemma weak (R:ℝ → Relay X u)
  (seen : ∀ z,(R z).Sees (p.scope z) G):
  WeakReaches (fun z=> (R z).tr) g s W:=by
 intro a B k hk m hm ha t ht ht'
 let d:P2.Primary.Axis ι → ℝ:=WithBot.recBotCoe (bandRate B.len*(B.μ/W*m))⁻¹ k
 have vis : ∀ᶠ n:Set.Ici p.early in p.base,
   Visit (r n) (s n) (a n)∧slope (r n) (a n)=d:=by
  have D:=p.down.mono_right p.cofinal
  filter_upwards [D.eventually ha,D.eventually (visits p.pace hk hm ha)] with n hn v
  exact ⟨v,by unfold slope; rw [yieldBand,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,p.pace.w]⟩
 have match':=p.matched _ _ vis
 have hd:1≤d ⊥:=by
  obtain ⟨n,v,e⟩:=vis.exists
  rw [←e]
  exact v.band_one (p.good n).toReady
 let f n:=(g n).simplex (a n)
 let c z:=decay z*((R z).tr.send (fun n=> (f n).op)).op.call t
 obtain ⟨fd,low⟩:=match'.coverage p.W_pos.le ht' (c:=c) (by
  intro z
  have h:=(seen z f 0 1 zero_le_one (fun n=> ⟨(g n).simplex_nonneg _,
   (g n).simplex_le_one _⟩) t).const_mul (decay z)
  refine h.congr (fun i=> ?_)
  have b:=(p.good i.1).budget i.2 (f i.1) ht ht' z
  rw [p.pace.w] at b
  exact b.symm)
 refine ⟨fd,fun z=> ?_⟩
 have card:dimAxes ι=(univ:Finset (P2.Primary.Axis ι)).card:=by
  rw [card_univ]
  change _=Fintype.card (Option ι)
  simp [dimAxes,Nat.card_eq_fintype_card]
 rw [card]
 apply le_trans _ (low z)
 rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
 apply le_trans _ (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (integrate hd ht'.le) (decay_nn z)) p.W_pos.le)
 change _≤W*(decay z*((∫ u in t..1,simplexVol k u) /
  (bandRate B.len*(B.μ/W*m))⁻¹))
 apply le_of_eq
 have:=p.W_pos
 rw [div_inv_eq_mul]
 field_simp
private lemma ll_unique {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L]
  (a b:LengthLattice L):a=b:=by
 obtain ⟨x,h,d⟩:=a; obtain ⟨y,i,e⟩:=b
 have:x=y:=funext fun z=> by simpa [h.bot,i.bot] using (d z ⊥).symm.trans (e z ⊥)
 cases this; rfl
lemma reach (hm : ∀ n,size (⊤:X n)=W) (hg : ∀ᶠ n in atTop,(g n).Good W)
  (R:ℝ → Relay X u) (seen : ∀ z,(R z).Sees (p.scope z) G):
  ∀ z,Reaches (R z).tr g s W:=by
 apply (p.weak R seen).reaches p.cofinal
 · intro n
   rw [size_dual]; simp [hm]
 · filter_upwards [hg] with n hn
   exact (congrArg (fun len=> @Layout.Good _ _ _ (g n) _ _ _ len W)
    (ll_unique _ _)).mp hn
end Scope
end CurveBSD.BSD.H.Restrict.Move
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count CountCat SharedCat
namespace Collision
section
variable {B C I:Type} [Fintype B]
private def tab (l:C → B → Qbar) (m:B → C):Matrix B B Qbar:=
 Matrix.of fun r b ↦ l (m b) r
private lemma recover {l:C → B → Qbar} (hl:Function.Injective l)
  {m m':B → C} {v:B → Qbar} {b} (hv:v b≠0)
  (hm : ∀ j,j≠b → m j=m' j)
  (he:(tab l m).mulVec v=(tab l m').mulVec v):
  m=m':=by
 funext i
 by_cases h:i=b; swap
 · exact hm i h
 subst i
 apply hl
 funext r
 apply mul_right_cancel₀ hv
 rw [← sub_eq_zero]
 calc
  _ = ∑ i,(l (m i) r*v i-l (m' i) r*v i):=by
   rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
   intro j _ h
   rw [hm _ h,sub_self]
  _=0:=by rw [Finset.sum_sub_distrib,sub_eq_zero]; exact congrFun he r
private lemma counting [Finite C] [Nonempty C] [Finite I]
  {l:C → B → Qbar} (hl:Function.Injective l)
  (p:(B → C) → I) (v:I → B → Qbar) (hv : ∀ m,v (p m)≠0)
  (z:(B → C) → B → Qbar) (hz : ∀ m,z m=(tab l m).mulVec (v (p m))):
  Nat.card C≤Nat.card I*(Set.range z).ncard:=by
 choose w hw using fun i:Set.range p ↦ show ∃ b,v i b≠0 from by
  obtain ⟨_,m,rfl⟩:=i
  exact Function.ne_iff.mp (hv m)
 let b m:=w (Set.rangeFactorization p m)
 apply le_of_mul_le_mul_left _ (show 0<Nat.card (B → C) from Nat.card_pos)
 rw [← Nat.card_coe_set_eq, ← Nat.card_prod, ← Nat.card_prod, ← Nat.card_prod]
 refine Nat.card_le_card_of_injective (fun (m,c) ↦
  (Function.update m (b m) c,p m,Set.rangeFactorization z m)) ?_
 rintro ⟨m,c⟩ ⟨m',c'⟩ e
 obtain ⟨e,u⟩:=Prod.mk.inj e
 obtain ⟨ep,ez⟩:=Prod.mk.inj u
 have eb:b m=b m':=congrArg w (Subtype.ext ep)
 rw [← eb] at e
 congr
 · refine recover hl (hw (Set.rangeFactorization p m)) ?_ ?_
   · intro j hj
     change j≠b m at hj
     simpa [hj] using congrFun e j
   · have he:z m=z m':=congrArg Subtype.val ez
     rw [hz,hz, ← ep] at he
     exact he
 · simpa using congrFun e (b m)
end
variable {σ:Scale}
private structure Game (σ:Scale) where
 F:Level
 a:Coords σ
 s:ℝ
 h:ℝ
 U:Subobject (wire F a h)
 gap:2*len (wire F a s)+size U<len (wire F a (h-s))
namespace Game
variable (g:Game σ)
private abbrev C:=wire g.F g.a (g.h-g.s)
private abbrev X:=wire g.F g.a g.s
private abbrev M:Index:=@Index.mk (fun n ↦ g.a n → g.C.index n) (fun n ↦ @Pi.instFintype (g.a n) (fun _ ↦ g.C.index n) (Classical.decEq _) (g.a.toIndex.fintype n) (fun _ ↦ g.C.index.fintype n))
private abbrev I:Index:=@Index.mk (fun n ↦ g.M n×g.X.index n) (fun n ↦ @instFintypeProd _ _ (g.M.fintype n) (g.X.index.fintype n))
private abbrev liftAll (t:ℝ):Lists (wire g.F g.a t) g.a:=
 roomLift g.a g.F (t•Pole.H)
private lemma bound (t:ℝ):BB σ g.F (t•Pole.H) (g.liftAll t):=
 roomDecode_bound (I:=(wire g.F g.a t).index) (valH _) (fun _ ↦ id)
private abbrev roll (n) (m:g.M n):=tab (g.liftAll (g.h-g.s) n) m
private lemma allowed (m : ∀ n,g.M n):
  Allowed σ g.F (g.h-g.s) (fun n ↦ g.roll n (m n)):=by
 constructor
 · have hr:=Bound.reindex (J:=fun n ↦ g.a n×g.a n) (g.bound (g.h-g.s))
    (fun n ij ↦ (m n ij.2,ij.1))
   exact hr
 refine .of_forall fun n i j ↦ ?_
 change IsIntegral ℤ (roomLift g.a g.F ((g.h-g.s)•Pole.H) n (m n j) i)
 rw [roomLift_uniform _ _ _ (by simp)]
 exact Proof.decode_integral _
private abbrev output:Lists g.I g.a:=
 fun n i ↦ (g.roll n i.1).mulVec (g.liftAll g.s n i.2)
private lemma box:BB σ g.F (g.h•Pole.H) g.output:=by
 let J n:=(g.I n×g.a n)×g.a n
 have hc:=Bound.reindex (J:=J) (g.bound (g.h-g.s))
  (fun _ z ↦ (z.1.1.1 z.2,z.1.2))
 have hx:=Bound.reindex (J:=J) (g.bound g.s)
  (fun _ z ↦ (z.1.1.2,z.2))
 have hy:=(hc.mul hx).sum_inner g.a.slow
 rw [← add_smul,sub_add_cancel] at hy
 exact hy
private abbrev shadow (J:Index) (f : ∀ n,J n → g.I n):Lists J g.a:=
 fun n j ↦ g.output n (f n j)
private def Reports (q : ∀ n,g.I n → g.U.quot n):Prop:=
 ∀ (J:Index) (f : ∀ n,J n → g.I n),
  CountCat.app J g.U.proj
   (roomRead g.a g.F (g.h•Pole.H) J (g.shadow J f)) =
   Reduced.mk σ J _ (fun n j ↦ q n (f n j))
private lemma reports : ∃ q,g.Reports q:=by
 obtain ⟨q,h⟩:=Reduced.mk_surj (CountCat.app g.I g.U.proj
  (roomRead g.a g.F (g.h•Pole.H) g.I g.output))
 refine ⟨q,fun J f ↦ ?_⟩
 rw [← Reduced.reindex_mk (I:=g.I) f q,h,naturality,reindex_roomRead (valH _) g.box]
variable {q : ∀ n,g.I n → g.U.quot n}
private lemma cost_le (hq:g.Reports q) {J:Index} {f k : ∀ n,J n → g.I n}
  (h : ∀ᶠ n in σ.f, ∀ i,q n (f n i)=q n (k n i)):
  Count.cost σ (g.shadow J f-g.shadow J k)≤ENNReal.ofReal (size g.U):=by
 have hb (i):BB σ g.F (g.h•Pole.H) (g.shadow J i):=g.box.reindex i
 rw [← charge_roomRead (valH _) ((hb f).sub (hb k))]
 apply In.charge_le
 rw [in_iff_proj,roomRead_sub (valH _) (hb f) (hb k),map_sub,hq,hq]
 rw [sub_eq_zero,Reduced.mk_eq_mk]
 refine (cost_congr ?_).trans (cost_zero σ)
 filter_upwards [h] with n hn
 funext i
 exact sub_eq_zero.mpr (hn i)
private lemma no_losses (hq:g.Reports q) {x y : ∀ n,g.M n → g.X n}
  (h : ∀ᶠ n in σ.f, ∀ m,q n (m,x n m)=q n (m,y n m)∧x n m≠y n m):False:=by
 let f (n) (m):g.I n:=(m,x n m)
 let k (n) (m):g.I n:=(m,y n m)
 let z:=g.shadow g.M f-g.shadow g.M k
 have hz:Count.cost σ z≤_:=
  g.cost_le hq (f:=f) (k:=k) (h.mono fun _ hn m ↦ (hn m).1)
 have hc : ∀ᶠ n in σ.f,Nat.card (g.C n)≤Nat.card (g.X n)*Nat.card (g.X n) *
   (Set.range (z n)).ncard:=by
  filter_upwards [h] with n hn
  rw [← Nat.card_prod]
  have hi (t):Function.Injective (g.liftAll t n):=roomLift_injective ..
  refine counting (hi (g.h-g.s)) (fun m ↦ (x n m,y n m))
   (fun i ↦ g.liftAll g.s n i.1-g.liftAll g.s n i.2) ?_ (z n) ?_
  · exact fun m ↦ sub_ne_zero.mpr ((hi _).ne (hn m).2)
  · intro m
    rw [Matrix.mulVec_sub]
    rfl
 have hr:g.C.weight≤g.X.weight+g.X.weight+ENNReal.ofReal (size g.U):=
  (rate_mono hc).trans ((rate_mul_le ..).trans (add_le_add (rate_mul_le ..) hz))
 have hh:=len_nonneg g.X
 have hh':=add_nonneg hh hh
 rw [weight_eq,weight_eq, ← ENNReal.ofReal_add hh hh,
  ← ENNReal.ofReal_add hh' (size_nonneg _),
  ENNReal.ofReal_le_ofReal_iff (add_nonneg hh' (size_nonneg _)), ← two_mul] at hr
 exact g.gap.not_ge hr
private lemma win (hq:g.Reports q):
  ∃ m : ∀ n,g.M n, ∀ᶠ n in σ.f,Function.Injective (fun i ↦ q n (m n,i)):=by
 let s:={n | ∃ m,Function.Injective (fun i ↦ q n (m,i))}
 rcases σ.u.mem_or_compl_mem s with h | h
 · have hem (n):Nonempty (g.M n):=⟨fun _ ↦ (0:g.C n)⟩
   choose! m hm using fun n (hn:n∈s) ↦
    show ∃ m,Function.Injective (fun i ↦ q n (m,i)) from hn
   exact ⟨m,(show ∀ᶠ n in σ.f,n∈s from h).mono hm⟩
 · have h' (n) (hn:n∉s) : ∀ m, ∃ x y:g.X n,q n (m,x)=q n (m,y)∧x≠y:=by
    simp [s,Function.Injective] at hn
    exact hn
   choose! x y hxy using h'
   exact (g.no_losses hq ((show ∀ᶠ n in σ.f,n∉s from h).mono hxy)).elim
private lemma dodge:
  ∃ N:Mat g.a g.a,Allowed σ g.F (g.h-g.s) N ∧
   size (imageSubobject (feed g.F g.s g.h N))=len g.X ∧
   imageSubobject (feed g.F g.s g.h N)⊓g.U=⊥:=by
 obtain ⟨q,hq⟩:=g.reports
 obtain ⟨m,hm⟩:=g.win hq
 let N:=fun n ↦ g.roll n (m n)
 refine ⟨N,g.allowed m,?_⟩
 let V:=imageSubobject (feed g.F g.s g.h N)
 have hb:BB σ g.F (g.s•Pole.H) (I:=g.X.index) (g.liftAll g.s):=g.bound _
 have hx:In (roomRead _ _ _ g.X.index (g.shadow g.X.index (fun n i ↦ (m n,i)))) V:=by
  apply in_image.mpr
  exact ⟨_,roomMap_read (valH _) (valH _) (g.allowed m).mb hb⟩
 have hh:=(hx.app g.U.proj).charge_le
 rw [hq,Reduced.charge_mk] at hh
 have hlo : len g.X ≤ size (V.push g.U.proj) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (size_nonneg _), ← weight_eq]
  refine le_trans (rate_mono ?_) hh
  exact hm.mono fun _ h ↦ (Set.ncard_range_of_injective h).symm.le
 have hi:size V≤len g.X:=by
  unfold V
  rw [← push_top]
  exact (size_push_le ..).trans (size_top _).le
 refine ⟨le_antisymm hi (hlo.trans (size_push_le ..)),size_eq_zero.mp ?_⟩
 have he:=size_inf_add_size_push g.U.proj V
 rw [← pull_bot,pull_proj_bot] at he
 exact le_antisymm (by linarith only [he,hi,hlo]) (size_nonneg _)
end Game
lemma evade {F:Level} {a:Coords σ} {s h:ℝ} {U:Subobject (wire F a h)}
  (gap:2*len (wire F a s)+size U<len (wire F a (h-s))):
  ∃ N:Mat a a,Allowed σ F (h-s) N ∧
   size (imageSubobject (feed F s h N))=len (wire F a s) ∧
   imageSubobject (feed F s h N)⊓U=⊥:=
 Game.dodge ⟨F,a,s,h,U,gap⟩
end BSD.P2.Primary.Collision
end CurveBSD
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open Filter Topology
namespace BSD.P2.Primary
open SharedCat
section
variable {X Y:Type*} [CompleteLattice X] [CompleteLattice Y]
 [MetricSpace X] [MetricSpace Y] [LengthLattice X] [LengthLattice Y]
structure Compares (s:Set (X×Y)):Prop where
 bot:⊥∈s
 top:⊤∈s
 inf {x y}:x∈s → y∈s → x⊓y∈s
 sup {x y}:x∈s → y∈s → x⊔y∈s
 eq {x}:x∈s → size x.1=size x.2
namespace Compares
variable {s:Set (X×Y)} (c:Compares s)
include c
lemma extend:Compares (closure s) where
 bot:=subset_closure c.bot
 top:=subset_closure c.top
 inf hx hy:=by
  apply map_mem_closure (f:=fun z:(X×Y)×(X×Y) ↦ z.1⊓z.2) (s:=s ×ˢ s) (x:=(_,_))
   ((continuous_fst.fst.inf continuous_snd.fst).prodMk
    (continuous_fst.snd.inf continuous_snd.snd))
  · rw [closure_prod_eq]; exact ⟨hx,hy⟩
  · exact fun _ h ↦ c.inf h.1 h.2
 sup hx hy:=by
  apply map_mem_closure (f:=fun z:(X×Y)×(X×Y) ↦ z.1⊔z.2) (s:=s ×ˢ s) (x:=(_,_))
   ((continuous_fst.fst.sup continuous_snd.fst).prodMk
    (continuous_fst.snd.sup continuous_snd.snd))
  · rw [closure_prod_eq]; exact ⟨hx,hy⟩
  · exact fun _ h ↦ c.sup h.1 h.2
 eq hx:=(isClosed_eq (continuous_size.comp continuous_fst)
  (continuous_size.comp continuous_snd)).closure_subset
   (closure_mono (fun _ h ↦ c.eq h) hx)
lemma isometry:
  Isometry (fun z:s ↦ z.1.1)∧Isometry (fun z:s ↦ z.1.2):=by
 have e (z w:s):dist z.1.1 w.1.1=dist z.1.2 w.1.2:=by
  rw [LengthLattice.dist_eq,LengthLattice.dist_eq]
  exact congrArg₂ _ (c.eq (c.sup z.2 w.2)) (c.eq (c.inf z.2 w.2))
 constructor <;> apply Isometry.of_dist_eq <;>
  intro z w <;> rw [Subtype.dist_eq,Prod.dist_eq,e z w,max_self]
variable [CompleteSpace X] [CompleteSpace Y]
lemma finish
  (hit : ∀ v:Y, ∃ z∈s,
   v⊓z.2=⊥∧size z.2=(size (⊤:Y)-size v)/4)
  {z} (hz:z∈closure s):
  ∃ w∈closure s,z⊓w=⊥∧z⊔w=⊤:=by
 choose g gm ga gb using hit
 let f:ℕ → X×Y:=Nat.rec ⊥ (fun _ u ↦ u⊔g (z.2⊔u.2))
 have hf:Monotone f:=monotone_nat_of_le_succ fun _ ↦ le_sup_left
 have fm (n):f n∈s:=by
  induction n with
  | zero => exact c.bot
  | succ _ ih => exact c.sup ih (gm _)
 have dis (n):z.2⊓(f n).2=⊥:=by
  induction n with
  | zero => change z.2⊓⊥=⊥; rw [inf_bot_eq]
  | succ n ih =>
    let v:=z.2⊔(f n).2
    have i:v⊓((f n).2⊔(g v).2)=(f n).2:=by
     rw [inf_comm,sup_inf_assoc_of_le _ (show (f n).2≤v from le_sup_right),
      inf_comm,ga,sup_bot_eq]
    change z.2⊓((f n).2⊔(g v).2)=_
    have e:z.2⊓v=z.2:=inf_eq_left.mpr le_sup_left
    rw [← e,inf_assoc,i]
    exact ih
 obtain ⟨x,_,hx⟩:=LengthLattice.exists_limit_of_monotone
  (f:=fun n ↦ (f n).1) (fun _ _ h ↦ (hf h).1)
 obtain ⟨y,_,hy⟩:=LengthLattice.exists_limit_of_monotone
  (f:=fun n ↦ (f n).2) (fun _ _ h ↦ (hf h).2)
 have hy₁:z.2⊓y=⊥:=
  tendsto_nhds_unique (((continuous_const.inf continuous_id).tendsto _).comp hy)
   (tendsto_const_nhds.congr fun n ↦ (dis n).symm)
 have hy₂:z.2⊔y=⊤:=by
  have t:Tendsto (fun n ↦ size (z.2⊔(f n).2)) atTop (𝓝 (size (z.2⊔y))):=
   ((continuous_size.comp (continuous_const.sup continuous_id)).tendsto _).comp hy
  have e:size (z.2⊔y)=size (z.2⊔y)+(size (⊤:Y)-size (z.2⊔y))/4:=by
   refine tendsto_nhds_unique (t.comp (tendsto_add_atTop_nat 1))
    ((t.add ((t.const_sub _).div_const 4)).congr fun n ↦ ?_)
   change _=size (z.2⊔((f n).2⊔_))
   rw [← sup_assoc, ← gb, ← size_inf_add_size_sup,ga,size_bot,zero_add]
  exact eq_of_le_of_size_eq le_top (by linarith only [e])
 have mem:(x,y)∈closure s:=
  isClosed_closure.mem_of_tendsto (hx.prodMk_nhds hy) (.of_forall fun n ↦ subset_closure (fm n))
 have eq {a b:X×Y} (ha:a∈closure s) (hb:b∈closure s)
   (h:a.2=b.2):a=b:=
  congrArg Subtype.val (c.extend.isometry.2.injective (a₁:=⟨a,ha⟩) (a₂:=⟨b,hb⟩) h)
 exact ⟨_,mem,eq (c.extend.inf hz mem) c.extend.bot hy₁,
  eq (c.extend.sup hz mem) c.extend.top hy₂⟩
end Compares
end
open CategoryTheory CategoryTheory Limits Subobject CurveBSD.BSD.P2.Count
variable {σ:Scale} {F:Level} {a:Coords σ}
namespace Formula
def literal (φ:Formula F a) (v:ℝ):Subobject (wire F a v):=
 (φ.test.wireK v).push (feed F v v φ.f)
lemma fmap_literal (φ:Formula F a) (w:World σ F) (v:ℝ):
  (φ.literal v).fmap w.inc=φ.read w v 0:=by
 rw [literal,fmap_push,read,base,World.anchor_zero,inf_top_eq]
 rfl
end Formula
namespace World
def pp (w:World σ F) (p:Pole) {u:ℝ} {Z:w.C} (f:w.tape a u ⟶ Z) (b:Subobject Z):
  Set (Set.Iic b×Subobject (wire F a (u-p.width))):=
 {z | ∃ φ:Formula F a,z.1.val=(φ.read w u p).push f∧z.2=φ.literal _}
variable {w:World σ F} {Z:w.C} {b:Subobject Z}
 {p:Pole} {u:ℝ} {f:w.tape a u ⟶ Z}
lemma mem_pp {z} (φ:Formula F a)
  (hl:z.1.val=(φ.read w u p).push f)
  (hr:z.2.fmap w.inc=φ.read w (u-p.width) 0):
  z∈w.pp p f b:=by
 refine ⟨φ,hl,?_⟩
 exact w.lenPres.isometry_fmap.injective (hr.trans (φ.fmap_literal _ _).symm)
variable [w.Good] [Mono f] (hp:Mark F p) (hu:p.width≤u)
 (hb:(w.anchor a u p).push f=b)
include hp hu hb
lemma compares_pp:Compares (w.pp p f b):=by
 have h₁:=(Pole.width_nonneg hp.nn).trans hu
 have h₂:=sub_nonneg.mpr hu
 constructor
 · refine mem_pp (Formula.zero ..) ?_ ?_
   · rw [Formula.read_zero,push_bot]; rfl
   · rw [Formula.read_zero]; exact fmap_bot _
 · refine mem_pp (Formula.all ..) ?_ ?_
   · rw [Formula.read_all,hb]; rfl
   · rw [Formula.read_all,anchor_zero]; exact fmap_top _
 · rintro ⟨x,_⟩ ⟨y,_⟩ ⟨φ,hx,rfl⟩ ⟨ψ,hy,rfl⟩
   refine mem_pp (φ.meet ψ) ?_ ?_
   · change x.val⊓y.val=_
     rw [Formula.read_meet _ _ _ h₁,push_inf]
     exact congrArg₂ _ hx hy
   · rw [Prod.snd_inf,fmap_inf,Formula.read_meet _ _ _ h₂]
     simp [Formula.fmap_literal]
 · rintro ⟨x,_⟩ ⟨y,_⟩ ⟨φ,hx,rfl⟩ ⟨ψ,hy,rfl⟩
   refine mem_pp (φ.join ψ) ?_ ?_
   · change x.val⊔y.val=_
     rw [Formula.read_join _ _ _ h₁,push_sup]
     exact congrArg₂ _ hx hy
   · rw [Prod.snd_sup,fmap_sup,Formula.read_join _ _ _ h₂]
     simp [Formula.fmap_literal]
 · rintro z ⟨φ,hx,hy⟩
   change size z.1.val=_
   rw [hx,size_push_of_mono,φ.size_eq _ hp hu]
   rw [hy, ← Formula.fmap_literal,w.lenPres.size_fmap]
omit [Mono f] in
lemma represents (φ:Formula F a):
  ∃ x:Set.Iic b,x.val=(φ.read w u p).push f ∧
   (x,φ.literal _)∈w.pp p f b:=by
 have h₁:=(Pole.width_nonneg hp.nn).trans hu
 have le:(φ.read w u p).push f≤b:=hb ▸ push_mono _ (φ.read_le w h₁)
 exact ⟨⟨_,le⟩,rfl,φ,rfl,rfl⟩
lemma complements_pp {z} (hz:z∈closure (w.pp p f b)):
  ∃ t∈closure (w.pp p f b),z⊓t=⊥∧z⊔t=⊤:=by
 refine (compares_pp hp hu hb).finish ?_ hz
 let v:=u-p.width
 have hv:0≤v:=sub_nonneg.mpr hu
 intro U
 rw [size_top]
 change ∃ z∈w.pp p f b,U⊓z.2=⊥∧size z.2=(len (wire F a v)-size U)/4
 rcases (size_le_len U).eq_or_lt with e | lt
 · refine ⟨_,(compares_pp hp hu hb).bot, ?_, ?_⟩ <;> simp [e,v]
 rw [len_wire,posPart_of_nonneg hv]
 have small:size U<cap F a*v:=
  lt.trans_eq ((len_wire ..).trans (by rw [posPart_of_nonneg hv]))
 have nonneg:=size_nonneg U
 have pos:0<cap F a:=pos_of_mul_pos_left (nonneg.trans_lt small) hv
 let s:=((cap F a*v-size U)/4)/cap F a
 have hs : 0 ≤ s := div_nonneg (by linarith) pos.le
 have es:cap F a*s=(cap F a*v-size U)/4:=mul_div_cancel₀ _ pos.ne'
 have hd:0≤v-s:=by
  refine nonneg_of_mul_nonneg_right ?_ pos
  linarith
 have gap:2*len (wire F a s)+size U<len (wire F a (v-s)):=by
  rw [len_wire,len_wire,posPart_of_nonneg hd,posPart_of_nonneg hs]
  linarith
 obtain ⟨M,hM,he,hdis⟩:=Collision.evade gap
 obtain ⟨φ,hφ⟩:=Formula.exists_image w hd hM
 obtain ⟨x,_,hx⟩:=represents hp hu hb φ
 have lit:φ.literal v=imageSubobject (feed F s v M):=by
  apply w.lenPres.isometry_fmap.injective
  rw [φ.fmap_literal,hφ s v rfl hv,anchor_zero,push_top,fmap_image]
  rfl
 rw [lit] at hx
 rw [len_wire,posPart_of_nonneg hs,es] at he
 exact ⟨_,hx,(inf_comm ..).trans hdis,he⟩
end BSD.P2.Primary.World
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
abbrev Tuple (p:Problem ι) := ∀ i,(p.P i).Point
def value (p:Problem ι) (i:ι) (x:(p.P i).Point):=p.a i*(p.P i).ht x
def total (p:Problem ι) (X:Tuple p):=p.W + ∑ i,value p i (X i)
namespace Agenda
variable {p:Problem ι} (A:Agenda p)
def rate (u:ℝ) (X:Tuple p) (i:ι):=Adapt.rate (X i) (p.a i) (A.C i) u
def tag (X:Tuple p):Sticker:=
 insert A.L.spark (univ.biUnion fun i ↦ (p.P i).stamp (X i))
end Agenda
omit [Fintype ι] in
lemma aper (p:Problem ι) (i:ι):(0:ℝ)<p.a i:=by exact_mod_cast p.a_pos i
omit [Fintype ι] in
lemma value_nn (p:Problem ι) (i x):0≤value p i x:=
 mul_nonneg (aper p i).le ((p.P i).ht_nonneg' x)
variable (p:Problem ι)
lemma W_le_total (X):p.W≤total p X:=
 le_add_of_nonneg_right (sum_nonneg fun i _ ↦ value_nn p i (X i))
lemma total_pos (X):0<total p X:=p.W_pos.trans_le (W_le_total ..)
lemma total_le {X Y:Tuple p} (i) (e : ∀ j,j≠i → X j=Y j):
  total p X≤total p Y+value p i (X i):=by
 simp only [total, ← add_sum_erase _ _ (mem_univ i)]
 have eq : ∑ j∈univ.erase i,value p j (X j) = ∑ j∈univ.erase i,value p j (Y j):=
  sum_congr rfl fun j hj ↦ by rw [e j (mem_erase.mp hj).1]
 rw [eq]
 linarith only [value_nn p i (Y i)]
private def kappa (i:ι):=p.W⁻¹+(p.a i:ℝ)⁻¹
omit [Fintype ι] in
private lemma kappa_nn (i:ι):0≤kappa p i:= add_nonneg (inv_nonneg.mpr p.W_pos.le) (inv_nonneg.mpr (aper p i).le)

private lemma ht_bound (X) (i):1+(p.P i).ht (X i)≤kappa p i*total p X:=by
 rw [kappa,add_mul]
 refine add_le_add ((le_inv_mul_iff₀ p.W_pos).mpr (by rw [mul_one]; exact W_le_total ..))
  ((le_inv_mul_iff₀ (aper p i)).mpr ?_)
 exact (single_le_sum (fun j _ ↦ value_nn p j (X j)) (mem_univ i)).trans
  (le_add_of_nonneg_left p.W_pos.le)
lemma price_nn (t:Sticker) (k:ℕ):0≤t.price k:=by
 unfold Sticker.price
 have:=sum_nonneg (s:=t) fun x _ ↦ hgt_nonneg x
 positivity
namespace Agenda
variable {p} (A:Agenda p)
lemma rate_nn {u:ℝ} (hu:0≤u) (X):0≤A.rate u X:=
 fun i ↦ Adapt.rate_nonneg (p.a_pos i).le (A.cpos i).le hu
lemma rate_bound : ∃ C:ℝ,0≤C ∧ ∀ u,0≤u → ∀ X,
  p.W + ∑ i,A.rate u X i≤(1+u*C)*total p X:=by
 refine ⟨∑ i,A.C i*kappa p i,
  sum_nonneg fun i _ ↦ mul_nonneg (A.cpos i).le (kappa_nn ..),fun u hu X ↦ ?_⟩
 rw [add_mul,one_mul,mul_sum,sum_mul,total,add_assoc, ← sum_add_distrib]
 apply add_le_add le_rfl
 refine sum_le_sum fun i _ ↦ ?_
 unfold rate Adapt.rate
 rw [← mul_assoc u,mul_assoc (u*A.C i)]
 exact add_le_add le_rfl
  (mul_le_mul_of_nonneg_left (ht_bound p X i) (mul_nonneg hu (A.cpos i).le))
lemma spark_mem (X):A.L.spark∈A.tag X:=mem_insert_self ..
lemma stamp_le (X) (i):(p.P i).stamp (X i)⊆A.tag X:=
 fun _ hx ↦ mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ i,hx⟩)
lemma valid (X) {F} (hf:A.L≤F) (b : ∀ i,(p.P i).Based (X i) F):
  (A.tag X).Valid F:=by
 refine ⟨fun x hx ↦ ?_,A.L,A.L.spark_le
  (IntermediateField.subset_adjoin ℚ _ (A.spark_mem X))⟩
 rcases mem_insert.mp hx with rfl|hx
 · exact Level.le_iff.mp hf A.L.spark_mem
 obtain ⟨i,_,hx⟩:=mem_biUnion.mp hx
 exact ((p.P i).stamped _).mp (b i) x hx
lemma tag_card (X):(A.tag X).card≤(∑ i,((p.P i).deg+2))+1:=
 (card_insert_le ..).trans (Nat.add_le_add_right (card_biUnion_le.trans
  (sum_le_sum fun i _ ↦ (p.P i).stamp_card _)) _)
lemma tag_degree (X) {M:ℕ} (h : ∀ i,((p.P i).stamp (X i)).degree≤M):
  (A.tag X).degree≤M^Fintype.card ι*Sticker.degree {A.L.spark}:=by
 rw [tag, ← card_univ]
 generalize (univ:Finset ι)=s
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
    rw [biUnion_insert, ← union_insert,card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact (Sticker.degree_union ..).trans (Nat.mul_le_mul (h i) ih)
lemma tag_height : ∃ C:ℝ,0≤C ∧ ∀ X,1 + ∑ z∈A.tag X,hgt z≤C*total p X:=by
 have cost i:0≤(p.P i).inkCost*kappa p i:=
  mul_nonneg (p.P i).inkCost_pos.le (kappa_nn ..)
 let spark:=hgt A.L.spark/p.W
 have sp : 0 ≤ spark := div_nonneg (hgt_nonneg _) p.W_pos.le
 let K:=spark + ∑ i,(p.P i).inkCost*kappa p i
 have le:spark≤K:=le_add_of_nonneg_right (sum_nonneg fun i _ ↦ cost i)
 have nn:=sp.trans le
 have w:=p.W_pos
 refine ⟨p.W⁻¹+(((∑ i,((p.P i).deg+2))+1:ℕ):ℝ)*K,by positivity,fun X ↦ ?_⟩
 rw [add_mul,mul_assoc]
 refine add_le_add ((le_inv_mul_iff₀ w).mpr (by rw [mul_one]; exact W_le_total ..)) ?_
 have t:=(total_pos p X).le
 refine (sum_le_card_nsmul _ _ (K * total p X) (fun z hz ↦ ?_)).trans ?_
 swap
 · rw [nsmul_eq_mul]
   gcongr
   exact A.tag_card X
 rcases mem_insert.mp hz with rfl | hz
 · have eq:spark*p.W=hgt A.L.spark:=div_mul_cancel₀ _ w.ne'
   exact eq.ge.trans (mul_le_mul le (W_le_total ..) w.le nn)
 obtain ⟨i,_,hz⟩:=mem_biUnion.mp hz
 have le':(p.P i).inkCost*kappa p i≤K:=
  (single_le_sum (fun j _ ↦ cost j) (mem_univ i)).trans (le_add_of_nonneg_left sp)
 refine le_trans ((p.P i).stamp_height _ hz)
  (le_trans ?_ (mul_le_mul_of_nonneg_right le' t))
 rw [mul_assoc]
 exact mul_le_mul_of_nonneg_left (ht_bound p X i) (p.P i).inkCost_pos.le
lemma price_bound : ∃ C:ℝ,0≤C ∧ ∀ X, ∀ M:ℕ,0<M →
  (∀ i,((p.P i).stamp (X i)).degree≤M) →
  (A.tag X).price A.k≤(C*(M:ℝ)^priceExp ι A.k)*total p X:=by
 obtain ⟨C,nn,h⟩:=A.tag_height
 let K:=2+Sticker.degree {A.L.spark}+((∑ i,((p.P i).deg+2))+1)
 refine ⟨(K:ℝ)^A.k*C,by positivity,fun X M pos deg ↦ ?_⟩
 have b:2+(A.tag X).degree+(A.tag X).card≤M^Fintype.card ι*K:=by
  unfold K
  have mp:=Nat.one_le_pow (Fintype.card ι) M pos
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ mp) (A.tag_degree X deg))
   ((A.tag_card X).trans (Nat.le_mul_of_pos_left _ mp))
 calc
  _≤((M:ℝ)^Fintype.card ι*K)^A.k*(C*total p X):=by
    have nonneg:=sum_nonneg (s:=A.tag X) fun z _ ↦ hgt_nonneg z
    unfold Sticker.price
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast b) _)
     (h X) (by positivity) (by positivity)
  _=_:=by rw [mul_pow,priceExp,pow_mul]; ring
end Agenda
end CurveBSD.BSD.P2.Primary.Prepare
end
end
