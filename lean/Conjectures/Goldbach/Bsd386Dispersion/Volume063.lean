import Conjectures.Goldbach.Bsd386Dispersion.Volume051
import Conjectures.Goldbach.Bsd386Dispersion.Volume052
import Conjectures.Goldbach.Bsd386Dispersion.Volume053
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Algebra.Field.ZMod
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P1
namespace Interpolation
open Filter Real
variable {a b D δ:ℝ} {m:ℝ → ℕ} {J:Type*} {M:ℕ}
private lemma shift_cancel {E:Type*} (u:ℝ) (f:J → ℝ → E):
  shift u (shift (-u) f)=f:=by ext; simp [shift]
namespace Boxes
variable (c:Boxes a b m M)
private def V (n:ℤ) (f:J → ℝ → ℂ) (j:J):=
 c.cluster n (laplace (f j))
private def lift (n:ℤ) (f:J → ℝ → ℂ) (j:J):=
 inverse (c.V n f j)
private def edgeCost (a:ℝ) (l:ℕ):=
 2^l*(2/(a-a/2)*3^l)
private lemma edgeCost_pos (ha:0<a) (l:ℕ):0<edgeCost a l:=by
 have:0<a-a/2:=by linarith
 unfold edgeCost; positivity
private def liftCost (b:ℝ) (k:ℕ):=StripGaussian.cost b k*clusterCost b
private lemma liftCost_pos (b:ℝ) (k:ℕ):0<liftCost b k:=
 mul_pos (StripGaussian.cost_pos ..) clusterCost_pos
variable {f:J → ℝ → ℂ} (n:ℤ)
private lemma analytic_box (hf:HasDecay a f) (j:J):
  AnalyticOnNhd ℂ (laplace (f j)) (c.box n):=
 fun _ hz => (hf.laplaceAt ((c.re_box n hz).trans_lt (half_lt_self c.pos)) j).analyticAt
private def values (f:J → ℝ → ℂ):=
 {r | r=0 ∨ ∃ j, ∃ z∈c.edge n,r = ‖laplace (f j) z‖}
private def peak (f:J → ℝ → ℂ):=sSup (c.values n f)
private lemma rapid (hf:HasDecay a f) (l:ℕ) {r:ℝ} (hr:r∈c.values n f):
  r≤(edgeCost a l*decayNorm a l f)/W n^l:=by
 rcases hr with rfl | ⟨j,z,hz,rfl⟩
 · have:=decayNorm_nonneg a l f
   have:=edgeCost_pos c.pos l
   positivity
 have hw:W n≤2*(2+‖z‖):=calc
  _≤2*W z.im:=W_close (by rw [abs_sub_comm]; exact c.im_edge n hz)
  _≤_:=by unfold W; gcongr; exact Complex.abs_im_le_norm z
 rw [le_div_iff₀' (by positivity)]
 refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (W_pos _).le hw l) (norm_nonneg _)).trans ?_
 rw [mul_pow,mul_assoc,edgeCost,mul_assoc]
 exact mul_le_mul_of_nonneg_left
  (hf.laplace_rapid (half_lt_self c.pos) (c.re_edge n hz) l j) (by positivity)
private lemma le_peak (hf:HasDecay a f) {r:ℝ} (hr:r∈c.values n f):r≤c.peak n f:=
 le_csSup ⟨_,fun _ => c.rapid n hf 0⟩ hr
private lemma peak_nonneg (hf:HasDecay a f):0≤c.peak n f:=c.le_peak n hf (.inl rfl)
private lemma peak_le {r:ℝ} (h : ∀ s∈c.values n f,s≤r):c.peak n f≤r:=
 csSup_le ⟨0,.inl rfl⟩ h
private lemma peak_rapid (hf:HasDecay a f) (l:ℕ):
  c.peak n f≤(edgeCost a l*decayNorm a l f)/W n^l:=
 c.peak_le n (fun _ => c.rapid n hf l)
private lemma peak_shift (hf:HasDecay a f) (t:ℝ):
  c.peak n (shift (-t) f)≤exp (a*|t|)*c.peak n f:=by
 apply c.peak_le
 rintro r (rfl|⟨j,z,hz,rfl⟩)
 · exact mul_nonneg (exp_pos _).le (c.peak_nonneg n hf)
 unfold shift
 rw [laplace_shift,norm_mul,Complex.norm_exp]
 refine mul_le_mul (exp_le_exp.mpr ?_) (c.le_peak n hf (.inr ⟨j,z,hz,rfl⟩))
  (norm_nonneg _) (exp_pos _).le
 rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
 refine (le_abs_self _).trans ?_
 rw [abs_mul,abs_neg]
 exact mul_le_mul_of_nonneg_right ((c.re_edge n hz).trans (half_lt_self c.pos).le) (abs_nonneg _)
private def amplitude (f:J → ℝ → ℂ):=clusterCost b*W n^M*c.peak n f
private lemma amplitude_nonneg (hf:HasDecay a f):0≤c.amplitude n f:=
 mul_nonneg (mul_nonneg clusterCost_pos.le (by positivity)) (c.peak_nonneg n hf)
variable (hm:LogSparse m D)
include hm
private lemma gaussian (hf:HasDecay a f) (j:J):
  StripGaussian b n (c.amplitude n f) (c.V n f j):=
 ⟨c.b_pos,c.amplitude_nonneg n hf,fun _ hz =>
  c.cluster_analytic n hm (c.analytic_box n hf j) (hz.trans_lt (lt_add_one b)),
  fun _ hz => c.norm_cluster n hm hz (fun z hz => c.le_peak n hf (.inr ⟨j,z,hz,rfl⟩))⟩
private lemma lift_decay (hf:HasDecay a f):HasDecay b (c.lift n f):=
 (StripGaussian.decay_and_norm (c.amplitude_nonneg n hf) (c.gaussian n hm hf)).1
private lemma lift_norm (hf:HasDecay a f) (k:ℕ):
  decayNorm b k (c.lift n f)≤liftCost b k*W n^(M+k)*c.peak n f:=by
 refine ((StripGaussian.decay_and_norm (c.amplitude_nonneg n hf)
  (c.gaussian n hm hf)).2 k).trans_eq ?_
 rw [pow_add]
 unfold liftCost amplitude
 ring
private lemma lift_jet (hf : HasDecay a f) (y : ℝ) (k : ℕ) (hk : k < m y) :
  (iy y∈c.inside n → jetC (c.lift n f) y k=jetC f y k) ∧
  (iy y∉c.inside n → jetC (c.lift n f) y k=0):=by
 have he (j:J):jetC (c.lift n f) y k j =
   iteratedDeriv k (c.V n f j) (iy y):=
  (c.gaussian n hm hf j).jet (iy_ok c.b_pos y) k
 have ha (j:J):=(c.gaussian n hm hf j).analytic _ (iy_ok c.b_pos y).le
 constructor
 · intro hy
   funext j
   rw [he]
   have hf':=(hf.laplaceAt (iy_ok c.pos y) j).analyticAt
   rw [jetC, ← sub_eq_zero, ← iteratedDeriv_sub (ha j).contDiffAt hf'.contDiffAt]
   exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((ha j).sub hf')).mp
    (c.cluster_inside n hm (c.analytic_box n hf j) hy) k hk
 · intro hy
   funext j
   rw [he]
   exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha j)).mp
    (c.cluster_outside n hm (c.analytic_box n hf j) hy) k hk
omit hm in
private lemma shift_jetC (ha:0<a) (hf:HasDecay a f) (t y:ℝ) (k:ℕ) (j:J):
  jetC (shift t f) y k j =
   ∑ i∈Finset.range (k+1), ↑(k.choose i)*jetC f y i j *
    ((t:ℂ)^(k-i)*Complex.exp (t*iy y)):=
 (hf.laplaceAt (iy_ok ha y) j).iterated_shift t k
private lemma lift_jet_shift (hf : HasDecay a f) (t y : ℝ) (k : ℕ) (hk : k < m y) :
  (iy y∈c.inside n → jetC (shift t (c.lift n f)) y k=jetC (shift t f) y k) ∧
  (iy y∉c.inside n → jetC (shift t (c.lift n f)) y k=0):=by
 have h (i:ℕ) (hi:i∈Finset.range (k+1)):=
  c.lift_jet n hm hf y i (by rw [Finset.mem_range] at hi; omega)
 constructor
 · intro hy
   funext j
   rw [shift_jetC c.b_pos (c.lift_decay n hm hf),shift_jetC c.pos hf]
   exact Finset.sum_congr rfl (fun i hi => by rw [(h i hi).1 hy])
 · intro hy
   funext j
   rw [shift_jetC c.b_pos (c.lift_decay n hm hf)]
   exact Finset.sum_eq_zero (fun i hi => by rw [(h i hi).2 hy]; simp)
end Boxes
structure GoodPackets
  (a b:ℝ) (M:ℕ) (K:ℕ → ℕ → ℝ) (h:ℝ)
  (m:ℝ → ℕ) (f:J → ℝ → ℝ) (u:ℤ → ℝ)
  (v:ℤ → J → ℝ → ℂ) (p:ℤ → J → ℝ → ℝ):Prop where
 decayV (n):HasDecay b (v n)
 decay (n):HasDecay b (p n)
 nonneg (n):0≤p n
 bound (n:ℤ) (k l:ℕ):
  max (decayNorm b k (v n)) (decayNorm b k (p n)) ≤
   K k l*exp (h+a*|u n| + ((M:ℝ)+k-l)*log (W n))*decayNorm a l f
 jets {B}:0<B → DecaySeries B (fun n => shift (u n) (v n)) →
  DecaySeries B (fun n => shift (u n) (p n)) →
  JetMatch m (∑' n,shift (u n) (p n)) f
 label {i j}:f i=f j → ∀ n,p n i=p n j
namespace Boxes
variable (c:Boxes a b m M) (n:ℤ) (t:ℝ)
private def scale (f:J → ℝ → ℂ) (k:ℕ):=W n^(M+k)*(exp (a*|t|)*c.peak n f)
private lemma lift_shift (hm:LogSparse m D) {f:J → ℝ → ℂ} (hf:HasDecay a f) (k:ℕ):
  decayNorm b k (c.lift n (shift (-t) f))≤liftCost b k*c.scale n t f k:=by
 refine (c.lift_norm n hm (hf.shift _) k).trans ?_
 rw [scale, ← mul_assoc]
 exact mul_le_mul_of_nonneg_left (c.peak_shift n hf t) (mul_nonneg (liftCost_pos ..).le (by positivity))
private lemma scale_nonneg {f:J → ℝ → ℂ} (hf:HasDecay a f) (k:ℕ):0≤c.scale n t f k:=
 mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (c.peak_nonneg n hf))
private lemma scale_zero {f:J → ℝ → ℂ} (hf:HasDecay a f) (k:ℕ):
  c.scale n t f 0≤c.scale n t f k:=
 mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_W _) (by omega))
  (mul_nonneg (exp_pos _).le (c.peak_nonneg n hf))
private lemma scale_rapid {f:J → ℝ → ℝ} (hf:HasDecay a f) (k l:ℕ):
  c.scale n t (complexify f) k ≤
   edgeCost a l*exp (a*|t| + ((M:ℝ)+k-l)*log (W n))*decayNorm a l f:=by
 have hp:=(c.peak_rapid n hf.ofReal l).trans (div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left (hf.norm_ofReal l) (edgeCost_pos c.pos l).le) (by positivity))
 rw [scale,exp_add,sub_mul,exp_sub,exp_nat_mul, ← Nat.cast_add,exp_nat_mul,exp_log (W_pos _)]
 exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (exp_pos _).le)
  (by positivity)).trans_eq (by ring)
private def packetCost (b:ℝ) (C:ℕ → ℝ) (k:ℕ):=liftCost b k+liftCost b 0*C k
private lemma packetCost_pos (b:ℝ) {C:ℕ → ℝ} (h : ∀ k,0<C k) (k:ℕ):
  0<packetCost b C k:= add_pos (liftCost_pos ..) (mul_pos (liftCost_pos ..) (h k))

include c in
private lemma packets (hm:LogSparse m D) (hs : ∀ y,m (-y)=m y)
  {q:Unit → ℝ → ℝ} (hq:Majorant b m q)
  {C:ℕ → ℝ} (hC : ∀ k,0<C k) {h:ℝ} (hh:0≤h)
  (hqm : ∀ k,decayNorm b k q≤C k*exp h)
  (u:ℤ → ℝ):
  ∃ (v:_ → _) (p:_ → _), ∀ (f:J → ℝ → ℝ),HasDecay a f →
   GoodPackets a b M (fun k l => packetCost b C k*edgeCost a l) h m f u (v f) (p f):=by
 let F (f:J → ℝ → ℝ) (n):=shift (-u n) (complexify f)
 let v f n:=c.lift n (F f n)
 let p f n:=majorize (liftCost b 0*c.scale n (u n) (complexify f) 0) q (v f n)
 refine ⟨v,p,fun f hf => ?_⟩
 have hF n:HasDecay a (F f n):=hf.ofReal.shift _
 have hv n:HasDecay b (v f n):=c.lift_decay n hm (hF n)
 have hvb n k:=c.lift_shift n (u n) hm hf.ofReal k
 have hp n:=hq.majorize_spec c.b_pos (hv n) (hvb n 0)
 refine ⟨hv,fun n => (hp n).2.1,fun n => (hp n).1, ?_, ?_, ?_⟩
 · intro n k l
   have hpacket:
     max (decayNorm b k (v f n)) (decayNorm b k (p f n)) ≤
      packetCost b C k*exp h*c.scale n (u n) (complexify f) k:=by
    have us:=mul_le_mul_of_nonneg_left (c.scale_zero n (u n) hf.ofReal k) (liftCost_pos b 0).le
    have hn:=c.scale_nonneg n (u n) hf.ofReal k
    have ht:=(hvb n k).trans
     (le_mul_of_one_le_left (mul_nonneg (liftCost_pos ..).le hn) (one_le_exp hh))
    refine (max_le (le_add_of_nonneg_right (mul_nonneg
     (mul_nonneg (liftCost_pos b 0).le (c.scale_nonneg n (u n) hf.ofReal 0))
     (decayNorm_nonneg ..))) ((hp n).2.2.2 k)).trans ?_
    refine (add_le_add ht (mul_le_mul us (hqm k)
     (decayNorm_nonneg ..) (mul_nonneg (liftCost_pos ..).le hn))).trans_eq ?_
    unfold packetCost
    ring
   refine hpacket.trans ((mul_le_mul_of_nonneg_left (c.scale_rapid n (u n) hf k l)
    (mul_nonneg (packetCost_pos b hC _).le (exp_pos _).le)).trans_eq ?_)
   rw [add_assoc h,exp_add h]
   ring
 · intro B hB hsv hsp
   refine JetMatch.clusters c.pos hB hs hsp hsv
    (fun n => (hp n).2.2.1.shift c.b_pos (hp n).2.1 (hv n).re (u n)) hf ?_
   intro y k hk
   obtain ⟨n,hn,hu⟩:=c.unique_inside y (by omega)
   have hz (l:ℤ):=c.lift_jet_shift l hm (hF l) (u l) y k hk
   refine ⟨n,((hz n).1 hn).trans ?_,fun l hl => (hz l).2 fun he => hl (hu l he)⟩
   rw [show shift (u n) (F f n)=complexify f by exact shift_cancel ..]
   rfl
 · intro i j hij n
   have vv:v f n i=v f n j:=by
    have:F f n i=F f n j:=by funext; simp [F,shift,complexify,hij]
    simp [v,lift,V,this]
   funext
   simp [p,majorize,realPart,vv]
end Boxes
open Boxes
lemma exists_packets (ha:0<a) (hab:a≤b) (hD:0<D):
  ∃ (M:ℕ) (K:ℕ → ℕ → ℝ) (H:ℝ),(∀ k l,0<K k l)∧0<H ∧
   ∀ {m:ℝ → ℕ} {δ:ℝ},(∀ y,m (-y)=m y) → LogSparse m D → ZeroGap m δ →
   ∀ {J:Type*} (u:ℤ → ℝ),
   ∃ (v:_ → _) (p:_ → _), ∀ (f:J → ℝ → ℝ),HasDecay a f →
    GoodPackets a b M K (H/δ) m f u (v f) (p f):=by
 have hb:=ha.trans_le hab
 obtain ⟨M,hM⟩:=choose_boxes ha hab hD
 obtain ⟨H,hH,C,hC,hq⟩:=exists_majorant hb hD
 refine ⟨M,fun k l => packetCost b C k*edgeCost a l,H,fun k l =>
  mul_pos (packetCost_pos b hC k) (edgeCost_pos ha l),hH,?_⟩
 intro m δ hs hm hg J u
 obtain ⟨q,hq₁,hq₂⟩:=hq hm hg hs
 obtain ⟨c⟩:=hM m hm
 exact c.packets hm hs hq₁ hC (div_nonneg hH.le hg.pos.le) hq₂ u
end Interpolation
end CurveBSD.BSD.P1
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  (s:Scheme D F)
variable (F) in
structure Span where
 B:Type u
 [cat:SmallCategory B]
 [ab:Abelian B]
 [lenB:Length B]
 [complete:Length.Complete B]
 [mon:MonoidalCategory B]
 [sym:SymmetricCategory B]
 [lin:Linear ℚ B]
 [exactB:TensorExact B]
 [mult:Length.Multiplicative B]
 P:R ⥤ B
 [add:P.Additive]
 [braided:P.Braided]
 I:Type u
 [catI:SmallCategory I]
 [abI:Abelian I]
 [lenI:Length I]
 [completeI:Length.Complete I]
 old:G ⥤ I
 [addOld:old.Additive]
 [lexOld:PreservesFiniteLimits old]
 [rexOld:PreservesFiniteColimits old]
 len_old X:len (old.obj X)=len X
 fresh:B ⥤ I
 [addFresh:fresh.Additive]
 [lexFresh:PreservesFiniteLimits fresh]
 [rexFresh:PreservesFiniteColimits fresh]
 len_fresh X:len (fresh.obj X)=len X
 iso:F ⋙ old ≅ P ⋙ fresh
namespace Span
noncomputable instance projection2502L74p1:BsdAux.TypeOf (@Span.cat) := @Span.cat
noncomputable instance projection2502L74p2:BsdAux.TypeOf (@Span.ab) := @Span.ab
noncomputable instance projection2502L74p3:BsdAux.TypeOf (@Span.lenB) := @Span.lenB
noncomputable instance projection2502L74p4:BsdAux.TypeOf (@Span.complete) := @Span.complete
noncomputable instance projection2502L74p5:BsdAux.TypeOf (@Span.mon) := @Span.mon
noncomputable instance projection2502L74p6:BsdAux.TypeOf (@Span.sym) := @Span.sym
noncomputable instance projection2502L74p7:BsdAux.TypeOf (@Span.lin) := @Span.lin
noncomputable instance projection2502L74p8:BsdAux.TypeOf (@Span.exactB) := @Span.exactB
noncomputable instance projection2502L74p9:BsdAux.TypeOf (@Span.mult) := @Span.mult
noncomputable instance projection2502L74p10:BsdAux.TypeOf (@Span.add) := @Span.add
noncomputable instance projection2502L74p11:BsdAux.TypeOf (@Span.braided) := @Span.braided
noncomputable instance projection2502L74p12:BsdAux.TypeOf (@Span.catI) := @Span.catI
noncomputable instance projection2502L74p13:BsdAux.TypeOf (@Span.abI) := @Span.abI
noncomputable instance projection2502L74p14:BsdAux.TypeOf (@Span.lenI) := @Span.lenI
noncomputable instance projection2502L74p15:BsdAux.TypeOf (@Span.completeI) := @Span.completeI
noncomputable instance projection2502L74p16:BsdAux.TypeOf (@Span.addOld) := @Span.addOld
noncomputable instance projection2502L74p17:BsdAux.TypeOf (@Span.lexOld) := @Span.lexOld
noncomputable instance projection2502L74p18:BsdAux.TypeOf (@Span.rexOld) := @Span.rexOld
noncomputable instance projection2502L74p19:BsdAux.TypeOf (@Span.addFresh) := @Span.addFresh
noncomputable instance projection2502L74p20:BsdAux.TypeOf (@Span.lexFresh) := @Span.lexFresh
noncomputable instance projection2502L74p21:BsdAux.TypeOf (@Span.rexFresh) := @Span.rexFresh
def Match (e:Span F) {X} (a:Subobject (F.obj X)) (b:Subobject (e.P.obj X)):Prop:=
 (a.fmap e.old).push (e.iso.app X).hom=b.fmap e.fresh
end Span
variable [MonoidalCategory G] [F.LaxMonoidal] {s}
structure Extension (r:Ready s) extends Span F where
 scheme:Scheme D P
 framed {X Y} (x:D.Mark X) (y:D.Mark Y):
  Frame (scheme.degree x) (scheme.degree y) (scheme.degree (D.mul x y))
   (leftCut P Y) (rightCut P X)
 exists_match {X} (x:D.Mark X) (a):(s.degree x).Rat a → ∃ b,toSpan.Match a b
 match_left {X} {a b} (h:toSpan.Match (X:=X) a b) (Y:R):
  toSpan.Match (leftCut F Y a) (leftCut P Y b)
 match_right {Y} {a b} (h:toSpan.Match (X:=Y) a b) (X:R):
  toSpan.Match (rightCut F X a) (rightCut P X b)
 top {X} (x:D.Mark X):scheme.degree x ⊤=s.degree x ⊤
 base_nonpos (X) (b):scheme.degree (r.base X) b≤0
 lower {X} (x:D.Mark X) {a b} (h:toSpan.Match a b):
  s.degree x a ≤ scheme.degree x b
 difference {X} (x y:D.Mark X) {a b} (h:toSpan.Match a b) (ha:(s.degree x).Rat a):
  (scheme.degree x).val b-(scheme.degree y).val b =
   (s.degree x).val a-(s.degree y).val a
end BSD.H.Bundles
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.P2.H
open SharedCat
variable {A:Arith.{0}} {ι:Type} [Fintype ι]
private lemma sum_size
  {X:ι → Type} [∀ i,Lattice (X i)] [∀ i,BoundedOrder (X i)]
  [∀ i,MetricSpace (X i)] [∀ i,LengthLattice (X i)]
  {Y:Type} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  (f : ∀ i,X i → Y)
  (bot : ∀ i,f i ⊥=⊥)
  (top:Finset.univ.sup (fun i => f i ⊤)=⊤)
  (lip : ∀ i a b,dirDist (f i a) (f i b)≤dirDist a b)
  (vol:size (⊤:Y) = ∑ i,size (⊤:X i))
  (x : ∀ i,X i):
  size (Finset.univ.sup fun i => f i (x i)) = ∑ i,size (x i):=by
 have g (u v : ∀ i,X i):
   dirDist (Finset.univ.sup fun i => f i (u i)) (Finset.univ.sup fun i => f i (v i)) ≤
   ∑ i,dirDist (u i) (v i):=
  (dirDist_finset_sup_le ..).trans (Finset.sum_le_sum fun i _ => lip i _ _)
 refine le_antisymm ?_ ?_
 · simpa [bot,dirDist] using g x (fun _ => ⊥)
 · have h:=g (fun _ => ⊤) x
   rw [top] at h
   simp only [dirDist,top_inf_eq,vol,Finset.sum_sub_distrib,sub_le_sub_iff_left] at h
   exact h
open Subobject in
private lemma block_top {D:Type} [Category D] [Abelian D]
  (F:A.C ⥤ D) [F.Additive] (X:ι → A.C):
  Finset.univ.sup (fun i => push (F.map (biproduct.ι X i)) ⊤)=⊤:=by
 apply top_unique
 rw [← push_id (⊤:Subobject (F.obj _)), ← F.map_id, ← biproduct.total,F.map_sum]
 refine Finset.sum_induction _ (fun g => push g ⊤≤_) ?_ ?_ ?_
 · exact fun _ _ hi hj => (push_add_le ..).trans (sup_le hi hj)
 · simp
 · intro i hi
   rw [F.map_comp,push_comp]
   exact (push_mono _ le_top).trans (Finset.le_sup (f:=fun j =>
    push (F.map (biproduct.ι X j)) ⊤) hi)
variable {X:ι → A.C}
def blocks (U : ∀ i,Cut (X i)):Cut (⨁ X):=
 Finset.univ.sup fun i => pushCut (biproduct.ι X i) (U i)
@[simp] lemma blocks_top (X:ι → A.C):blocks (X:=X) (fun _ => ⊤)=⊤:=
 block_top A.η X
lemma blocks_mono:Monotone (blocks (X:=X)):=
 fun _ _ h => Finset.sup_mono_fun (fun i _ => pushCut_mono _ (h i))
lemma blocks_sup (U V : ∀ i,Cut (X i)):
  blocks (fun i => U i⊔V i)=blocks U⊔blocks V:=by
 simp only [blocks,pushCut_sup]
 rw [← Finset.sup_sup]; rfl
lemma size_blocks (U : ∀ i,Cut (X i)):size (blocks U) = ∑ i,size (U i):=
 sum_size (fun i => pushCut (biproduct.ι X i))
  (fun _ => pushCut_bot _) (blocks_top _)
  (fun _ => dirDist_pushCut_le _) (by simp_rw [size_top]; exact mass_biproduct X) U
lemma pushCut_le_blocks (U : ∀ i,Cut (X i)) (i:ι):
  pushCut (biproduct.ι X i) (U i)≤blocks U:=
 Finset.le_sup (f:=fun j => pushCut (biproduct.ι X j) (U j)) (Finset.mem_univ _)
lemma rational_blocks {U : ∀ i,Cut (X i)} (hu : ∀ i,Rational (U i)):
  Rational (blocks U):=
 Finset.sup_induction (rational_bot _) (fun _ hx _ hy => hx.sup hy) (fun i _ => (hu i).push _)
lemma blocks_inf (U V : ∀ i,Cut (X i)):
  blocks (fun i => U i⊓V i)=blocks U⊓blocks V:=by
 refine eq_of_le_of_size_eq (le_inf (blocks_mono fun _ => inf_le_left)
  (blocks_mono fun _ => inf_le_right)) ?_
 rw [← add_left_inj (size (blocks U⊔blocks V)),LengthLattice.isSize.modular,
   ← blocks_sup,size_blocks,size_blocks,size_blocks,size_blocks,
   ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
 exact Finset.sum_congr rfl (fun _ _ => LengthLattice.isSize.modular _ _)
omit [Fintype ι] in
private lemma deg_sup {Y:A.C} [Neutral Y] (x:ι → Cut Y) (h : ∀ i,Rational (x i))
  (s:Finset ι):
  Rational (s.sup x) ∧ ∑ i∈s,cutDeg (x i)≤cutDeg (s.sup x):=by
 induction s using Finset.cons_induction with
 | empty => simp [rational_bot]
 | cons i s hi ih =>
   rw [Finset.sup_cons,Finset.sum_cons]
   refine ⟨(h i).sup ih.1, ?_⟩
   linarith [(h i).supermodular ih.1,cutDeg_nonpos (x i⊓s.sup x),ih.2]
lemma le_cutDeg_blocks [∀ i,Neutral (X i)] {U : ∀ i,Cut (X i)}
  (hu : ∀ i,Rational (U i)):
  ∑ i,cutDeg (U i)≤cutDeg (blocks U):=
 le_trans (Finset.sum_le_sum fun i _ => (hu i).cutDeg_le_push _)
  (deg_sup _ (fun i => (hu i).push _) _).2
namespace Depth
variable (d:Depth A)
private def redBlocks (x : ∀ i,Subobject (d.red (X i))):Subobject (d.red (⨁ X)):=
 Finset.univ.sup fun i => (x i).push (d.redMap (biproduct.ι X i))
section
variable [∀ i,Neutral (X i)]
private lemma size_redBlocks (x : ∀ i,Subobject (d.red (X i))):
  size (d.redBlocks x) = ∑ i,size (x i):=by
 refine sum_size (fun i => Subobject.push (d.redMap (biproduct.ι X i)))
  (fun _ => Subobject.push_bot _) (block_top d.R X)
  (fun _ => Torsion.dirDist_push_le _) ?_ x
 simp_rw [size_top_red,mass_biproduct]
 rw [Finset.sum_mul]
private lemma spec_blocks {U : ∀ i,Cut (X i)} (hu : ∀ i,Rational (U i)):
  d.spec (blocks U)=d.redBlocks (fun i => d.spec (U i)):=by
 symm
 refine eq_of_le_of_size_eq (Finset.sup_le fun i _ => (d.spec_push_le (hu i) _).trans
  (d.spec_mono ((hu i).push _) (rational_blocks hu) (pushCut_le_blocks ..))) ?_
 simp_rw [d.size_redBlocks,fun i => d.size_spec (hu i),d.size_spec (rational_blocks hu),size_blocks]
 rw [Finset.sum_mul]
end
variable {Y:A.C}
def miss (K U V:Cut Y):ℝ:=
 dirDist (d.spec K) (d.spec U⊔d.spec V)
lemma miss_zero (K U V:Cut Y):
  d.miss K U V = 0 ↔ sat K ≤ sat U ⊔ sat V ⊔ d.down Y := by
 rw [miss,dirDist_eq_zero,spec,spec,spec,← Subobject.push_sup,
   Subobject.push_le_iff_le_pull,Subobject.pull_push,kernel_π,sup_comm]
lemma miss_pull {Z:A.C} (f:Z ⟶ Y) [Epi f] {K U V:Cut Y}
  (hk:Rational K) (hu:Rational U) (hv:Rational V):
  d.miss (pullCut f K) (pullCut f U) (pullCut f V)=d.miss K U V:=by
 rw [miss, ← d.spec_pull_epi f hk, ← d.spec_pull_epi f hu, ← d.spec_pull_epi f hv,
  ← Subobject.pull_sup,Torsion.dirDist_pull_epi,miss]
lemma miss_push [Neutral Y] {Z:A.C} [Neutral Z] (f:Y ⟶ Z) [Mono f] {K U V:Cut Y}
  (hk:Rational K) (hu:Rational U) (hv:Rational V):
  d.miss (pushCut f K) (pushCut f U) (pushCut f V)=d.miss K U V:=by
 have hs:=saturated_image f
 have:=d.mono_redMap f hs
 rw [miss, ← d.spec_push_mono f hs hk, ← d.spec_push_mono f hs hu,
  ← d.spec_push_mono f hs hv, ← Subobject.push_sup,Torsion.dirDist_push_mono,miss]
lemma miss_blocks [∀ i,Neutral (X i)] {K U V : ∀ i,Cut (X i)}
  (hk : ∀ i,Rational (K i)) (hu : ∀ i,Rational (U i)) (hv : ∀ i,Rational (V i)):
  d.miss (blocks K) (blocks U) (blocks V) = ∑ i,d.miss (K i) (U i) (V i):=by
 have sup (x y : ∀ i,Subobject (d.red (X i))):
   d.redBlocks x⊔d.redBlocks y=d.redBlocks (fun i => x i⊔y i):=by
  simp_rw [redBlocks,← Finset.sup_sup,Subobject.push_sup]
  rfl
 simp_rw [miss,dirDist_eq_size_sup_sub,d.spec_blocks hk,d.spec_blocks hu,
  d.spec_blocks hv,sup,d.size_redBlocks,Finset.sum_sub_distrib]
lemma miss_tensor_top {K U V:Cut Y} (Z:A.C) [Bundle Z]
  (hk:Rational K) (hu:Rational U) (hv:Rational V):
  d.miss ((tensorCut K (⊤:Cut Z))) ((tensorCut U ⊤)) ((tensorCut V ⊤))=d.miss K U V*mass Z:=by
 rw [miss, ← Torsion.dirDist_push_mono (d.redLeft Y Z).hom,Subobject.push_sup,
  d.redLeft_spec hk,d.redLeft_spec hu,d.redLeft_spec hv,
  ← Subobject.sup_tensor,dirDist_tensor_top,miss]
end Depth
variable (W:ι → A.C)
def pack (U : ∀ i,Cut (X i)):Cut (⨁ fun i => X i ⊗ W i):=
 blocks (fun i => (tensorCut (U i) ⊤))
lemma pack_top (X:ι → A.C):pack W (X:=X) (fun _ => ⊤)=⊤:=by simp [pack]
lemma pack_sup (U V : ∀ i,Cut (X i)):
  pack W (fun i => U i⊔V i)=pack W U⊔pack W V:=by
 simp_rw [pack,sup_tensorCut,blocks_sup]
lemma pack_inf (U V : ∀ i,Cut (X i)):
  pack W (fun i => U i⊓V i)=pack W U⊓pack W V:=by
 simp_rw [pack,inf_tensorCut,blocks_inf]
lemma size_pack (U : ∀ i,Cut (X i)):
  size (pack W U) = ∑ i,size (U i)*mass (W i):=by
 simp_rw [pack,size_blocks,size_tensorCut,size_top]; rfl
lemma rational_pack {U : ∀ i,Cut (X i)} (hu : ∀ i,Rational (U i)):
  Rational (pack W U):=
 rational_blocks (fun i => (hu i).tensor (rational_top _))
variable [∀ i,Neutral (X i)] [∀ i,Neutral (W i)]
lemma le_cutDeg_pack {U : ∀ i,Cut (X i)} (hu : ∀ i,Rational (U i)):
  ∑ i,cutDeg (U i)*mass (W i)≤cutDeg (pack W U):=by
 refine le_trans ?_ (le_cutDeg_blocks (fun i => (hu i).tensor (rational_top _)))
 exact Finset.sum_le_sum fun i _ => by
  rw [(hu i).cutDeg_tensor_top,deg_eq_zero,mul_zero,zero_add]
lemma Depth.miss_pack (d:Depth A) {K U V : ∀ i,Cut (X i)}
  (hk : ∀ i,Rational (K i)) (hu : ∀ i,Rational (U i)) (hv : ∀ i,Rational (V i)):
  d.miss (pack W K) (pack W U) (pack W V) =
   ∑ i,d.miss (K i) (U i) (V i)*mass (W i):=by
 rw [pack,pack,pack,
  d.miss_blocks (fun i => (hk i).tensor (rational_top _))
   (fun i => (hu i).tensor (rational_top _)) (fun i => (hv i).tensor (rational_top _))]
 exact Finset.sum_congr rfl (fun i _ => d.miss_tensor_top _ (hk i) (hu i) (hv i))
end BSD.P2.H
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Set Filter Topology
namespace BSD.P2.Score
open SharedCat
variable {I:Type*} {X:I → Type*} {Y:Type*}
 [∀ i,CompleteLattice (X i)] [CompleteLattice Y]
namespace Tracks
variable {φ:BoundedLatticeHom (∀ i,X i) Y}
 {f g : ∀ i,Score (X i)} {F G:Score Y}
lemma le_of_levels (hf:Tracks φ f F) (hg:Tracks φ g G)
  (h : ∀ t,φ (fun i => (f i).level t)≤φ (fun i => (g i).level t)):
  F≤G:=fun t => by
 rw [hf.level,hg.level]
 exact iInf₂_mono fun a _ => h a
lemma mono (hf:Tracks φ f F) (hg:Tracks φ g G)
  (h : ∀ i,f i≤g i):F≤G:=
 hf.le_of_levels hg fun _ => OrderHomClass.mono φ fun i => h i _
lemma bounds (hf:Tracks φ f F) {a b:ℝ}
  (h : ∀ i,Score.const a≤f i∧f i≤Score.const b):
  Score.const a≤F∧F≤Score.const b:=
 ⟨(Tracks.const a).mono hf fun i => (h i).1,hf.mono (.const b) fun i => (h i).2⟩
lemma exists_iff:
  (∃ F,Tracks φ f F) ↔
   (⨆ t,φ (fun i => (f i).level t))=⊤∧(⨅ t,φ (fun i => (f i).level t))=⊥:=by
 constructor
 · rintro ⟨F,hF⟩
   constructor
   · apply top_unique
     rw [← F.exhaustive]
     refine iSup_le fun t => ?_
     obtain ⟨s,hs⟩:=exists_lt t
     exact le_iSup_of_le s (hF.level_le hs)
   · apply bot_unique
     rw [← F.separates]
     exact iInf_mono hF.le_level
 · rintro ⟨he,hs⟩
   exact ⟨ofAnti _ (fun _ _ h => OrderHomClass.mono φ fun i => (f i).antitone h) he hs,
    of_level fun _ => rfl⟩
lemma exists_of_empty_tails {a b:ℝ}
  (ha:φ (fun i => (f i).level a)=⊤)
  (hb:φ (fun i => (f i).level b)=⊥):
  ∃ F,Tracks φ f F:=
 exists_iff.mpr ⟨top_unique (le_iSup_of_le a ha.ge),bot_unique (iInf_le_of_le b hb.le)⟩
end Tracks
namespace Trap
structure Holds (P:ℝ → ℝ → ℝ) (d:ℝ → ℝ):Prop where
 add : ∀ a b c,P a b+P b c=P a c
 mem {a b}:a≤b → P a b∈Icc ((b-a)*d b) ((b-a)*d a)
lemma tendsto {N:Type*} {l:Filter N} {P:N → ℝ → ℝ → ℝ} {d:N → ℝ → ℝ}
  {Q:ℝ → ℝ → ℝ} {e:ℝ → ℝ}
  (hp : ∀ᶠ n in l,Holds (P n) (d n)) (hq:Holds Q e)
  (hd : ∀ x,Tendsto (fun n => d n x) l (𝓝 (e x))) {a b} (hab:a≤b):
  Tendsto (fun n => P n a b) l (𝓝 (Q a b)):=by
 have aux (k:ℕ) : ∀ {x y ε:ℝ},x≤y →
   (1/2)^k*((y-x)*(e x-e y))<ε →
   ∀ᶠ n in l,dist (P n x y) (Q x y)<ε:=by
  induction k with
  | zero =>
    intro x y ε hxy hε
    rw [pow_zero,one_mul,mul_sub] at hε
    filter_upwards [hp,
     (((hd x).const_mul (y-x)).sub_const _).eventually (gt_mem_nhds hε),
     (tendsto_const_nhds.sub ((hd y).const_mul (y-x))).eventually (gt_mem_nhds hε)]
     with n hn h₁ h₂
    rw [Real.dist_eq,abs_lt,neg_lt_sub_iff_lt_add]
    exact ⟨by linarith only [h₂,(hq.mem hxy).2,(hn.mem hxy).1],
     (sub_le_sub (hn.mem hxy).2 (hq.mem hxy).1).trans_lt h₁⟩
  | succ k ih =>
    intro x y ε hxy hε
    let z:=(x+y)/2
    have e₁:x≤z:=by unfold z; linarith
    have e₂:z≤y:=by unfold z; linarith
    have he:(1/2)^k*((z-x)*(e x-e z))+(1/2)^k*((y-z)*(e z-e y))<ε:=by
     refine lt_of_eq_of_lt ?_ hε
     unfold z; ring
    obtain ⟨δ,hδ₁,hδ₂⟩:=exists_between (lt_sub_iff_add_lt.mpr he)
    filter_upwards [hp,ih e₁ hδ₁,ih e₂ (lt_sub_comm.mp hδ₂)] with n hn h₁ h₂
    rw [← hn.add x z y, ← hq.add x z y]
    exact (dist_add_add_le ..).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_sub_cancel _ _))
 refine Metric.tendsto_nhds.mpr fun ε hε => ?_
 have ht:Tendsto (fun k:ℕ => (1/2)^k*((b-a)*(e a-e b))) atTop (𝓝 0):=by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ))
   (by norm_num)).mul_const ((b-a)*(e a-e b))
 obtain ⟨k,hk⟩:=(ht.eventually (gt_mem_nhds hε)).exists
 exact aux k hab hk
lemma Holds.map {P:I → ℝ → ℝ → ℝ} {d:I → ℝ → ℝ}
  (hp : ∀ i,Holds (P i) (d i))
  (w:(I → ℝ) →ₗ[ℝ] ℝ) (hw:Monotone w):
  Holds (fun x y => w (fun i => P i x y)) (fun x => w (fun i => d i x)) where
 add x y z:=by
  rw [← map_add]
  exact congrArg w (funext fun i => (hp i).add x y z)
 mem {x y} hxy:=by
  rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul]
  exact ⟨hw fun i => ((hp i).mem hxy).1,hw fun i => ((hp i).mem hxy).2⟩
private lemma integral (f d:ℝ → ℝ) (hf:Antitone f)
  (h : ∀ a b,a<b → d b≤f a∧f b≤d a):
  Holds (fun a b => ∫ t in a..b,f t) d where
 add _ _ _:=intervalIntegral.integral_add_adjacent_intervals
  hf.intervalIntegrable hf.intervalIntegrable
 mem {a b} hab:=by
  constructor
  · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const
     hf.intervalIntegrable (fun _ hx => (h _ _ hx.2).1)
  · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hab hf.intervalIntegrable
     intervalIntegrable_const (fun _ hx => (h _ _ hx.1).2)
end Trap
namespace Tracks
variable {φ:BoundedLatticeHom (∀ i,X i) Y}
 {f : ∀ i,Score (X i)} {F:Score Y}
 [∀ i,MetricSpace (X i)] [∀ i,LengthLattice (X i)] [∀ i,CompleteSpace (X i)]
 [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
lemma tendsto_linear_trace (hf:Tracks φ f F) {N:Type*} {l:Filter N}
  (w:N → (I → ℝ) →ₗ[ℝ] ℝ) (hw : ∀ᶠ n in l,Monotone (w n))
  (hr : ∀ x : ∀ i,X i,
   Tendsto (fun n => w n (fun i => size (x i))) l (𝓝 (size (φ x))))
  {a b:ℝ} (hb : ∀ i,Score.const a≤f i∧f i≤Score.const b):
  Tendsto (fun n => w n (fun i => (f i).trace)) l (𝓝 F.trace):=by
 let c:=min a b
 have hcb:c≤b:=min_le_right ..
 have hca:=min_le_left a b
 let P (i) (x y) := ∫ t in x..y,size ((f i).level t)
 let Q (x y) := ∫ t in x..y,size (F.level t)
 have hp (i):Trap.Holds (P i) (fun t => size ((f i).level t)):=
  Trap.integral _ _ (fun _ _ h => size_mono ((f i).antitone h))
   (fun _ _ h => ⟨size_mono ((f i).antitone h.le),size_mono ((f i).antitone h.le)⟩)
 have hq:Trap.Holds Q (fun t => size (φ fun i => (f i).level t)):=
  Trap.integral _ _ (fun _ _ h => size_mono (F.antitone h))
   (fun _ _ h => ⟨size_mono ((hf.le_level _).trans (F.antitone h.le)),
    size_mono (hf.level_le h)⟩)
 have ht:=Trap.tendsto (hw.mono fun n hn => Trap.Holds.map hp (w n) hn) hq
  (fun t => hr (fun i => (f i).level t)) hcb
 have hs:Tendsto (fun n => w n (fun i => size (⊤:X i))) l (𝓝 (size (⊤:Y))):=by
  rw [← TopHomClass.map_top φ]; exact hr ⊤
 rw [trace_interval hcb ((const_mono hca).trans (hf.bounds hb).1) (hf.bounds hb).2]
 refine ((hs.const_mul c).add ht).congr (fun n => ?_)
 rw [← smul_eq_mul, ← map_smul, ← map_add]
 exact congrArg (w n) (funext fun i =>
  (trace_interval hcb ((const_mono hca).trans (hb i).1) (hb i).2).symm)
lemma tendsto_trace {l:Filter I} (hf:Tracks φ f F)
  (hr : ∀ x : ∀ i,X i,
   Tendsto (fun i => size (x i)) l (𝓝 (size (φ x))))
  {a b:ℝ} (hb : ∀ᶠ i in l,Score.const a≤f i∧f i≤Score.const b):
  Tendsto (fun i => (f i).trace) l (𝓝 F.trace):=by
 rcases l.eq_or_neBot with rfl | hl
 · exact tendsto_bot
 have mono' (x y : ∀ i,X i) (h : ∀ᶠ i in l,x i≤y i):φ x≤φ y:=by
  rw [← inf_eq_left, ← InfHomClass.map_inf]
  have hle:φ (x⊓y)≤φ x:=OrderHomClass.mono φ inf_le_left
  by_contra hn
  have h':=size_strictMono (lt_of_le_of_ne hle hn)
  exact h'.not_ge (le_of_tendsto_of_tendsto (hr x) (hr (x⊓y)) <|
   h.mono fun i hi => size_mono (le_inf le_rfl hi))
 have hlo:Score.const a≤F:=(Tracks.const _).le_of_levels hf fun t =>
  mono' _ _ <| hb.mono fun _ h => h.1 t
 have hhi:F≤Score.const b:=hf.le_of_levels (.const _) fun t =>
  mono' _ _ <| hb.mono fun _ h => h.2 t
 have hc:=(hf.sup (.const a)).inf (.const b)
 rw [sup_eq_left.mpr hlo,inf_eq_left.mpr hhi] at hc
 refine (hc.tendsto_linear_trace (LinearMap.proj) (.of_forall fun i _ _ h => h i) hr
  (a:=min a b) (fun i => ⟨le_inf
   (le_sup_of_le_right (const_mono (min_le_left ..)))
   (const_mono (min_le_right ..)),inf_le_right⟩)).congr' ?_
 filter_upwards [hb] with i hi
 change ((f i⊔Score.const a)⊓Score.const b).trace=_
 rw [sup_eq_left.mpr hi.1,inf_eq_left.mpr hi.2]
end Tracks
end BSD.P2.Score
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
lemma leak_eq (d:Depth A) (f:X ⟶ Y) (B:Cut X):
  d.leak f B=dgap ((sat B).push f) (d.down Y):=by
 change subdeg _=_
 rw [← dgap_bot_right,Subobject.push_comp,dgap_push (d.π Y),Subobject.pull_bot,
  Depth.kernel_π]
lemma sense_le [Shifts A] (T:Tape A) [T.Detection] (v:Place F) (g:F.G)
  {s a δ:ℝ} (hs:0<s) (ha:0<a)
  (hd:0<δ∨δ=0 ∧ ∃ z,v=Place.finite z)
  {x:ℝ} {B:ℕ → FreqBox} (h:ThinBox x B) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in atTop,
   let d:=A.shiftAt F (g⁻¹•v) (Real.exp x*s)
   let p:=(B n).pulse F g
   dgap ((sat (T.cut a (s•(Cell.place F v).pole+δ•Pole.H))).push
    (T.eval a p)) (d.down _)≤ε*p.mu:=by
 have k:=(Detection.sense (T:=T) F v g hs ha hd h).mul_const (F.degree:ℝ)
 rw [zero_mul] at k
 filter_upwards [k.eventually (ge_mem_nhds hε)] with n hn
 dsimp only
 rw [← leak_eq, ← div_le_iff₀ ((B n).mu_pulse_pos F g),FreqBox.mu_pulse,
  div_div_eq_mul_div]
 simpa [div_mul_eq_mul_div] using hn
end BSD.P2.Tape
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
structure Band (s:Scheme D F) where
 r:R
 a:D.Mark r
 g:G
 m:G
 i:m ⟶ F.obj r
 q:m ⟶ g
 [mono_i:Mono i]
 [epi_q:Epi q]
noncomputable instance projection1661L49p1:BsdAux.TypeOf (@Band.mono_i) := @Band.mono_i
noncomputable instance projection1661L49p2:BsdAux.TypeOf (@Band.epi_q) := @Band.epi_q
namespace Band
variable (A:Band s)
def lift (x:Subobject A.g):Subobject (F.obj A.r):=
 (x.pull A.q).push A.i
lemma lift_inf (x y):A.lift (x⊓y)=A.lift x⊓A.lift y:=by
 simp [lift,Subobject.pull_inf,Subobject.push_inf]
lemma lift_sup (x y):A.lift (x⊔y)=A.lift x⊔A.lift y:=by
 simp [lift,Subobject.pull_sup,Subobject.push_sup]
lemma lift_mono:Monotone A.lift:=
 fun _ _ h => Subobject.push_mono _ (Subobject.pull_mono _ h)
lemma lift_dist (x y):dist (A.lift x) (A.lift y)=dist x y:=by
 simp [lift,dist_push_of_mono,dist_pull_of_epi]
lemma lift_cont:Continuous A.lift:=
 (continuous_push _).comp (continuous_pull _)
lemma lift_top:A.lift ⊤=imageSubobject A.i:=by
 simp [lift,Subobject.push_top]
lemma lift_injective:Function.Injective A.lift:=by
 intro x y h; simpa [h] using (A.lift_dist x y).symm
lemma lift_le_lift (x y):A.lift x≤A.lift y ↔ x≤y:=by
 rw [← inf_eq_left, ← A.lift_inf,A.lift_injective.eq_iff,inf_eq_left]
lemma range_lift (u):
  u∈Set.range A.lift ↔ A.lift ⊥≤u∧u≤A.lift ⊤:=by
 refine ⟨?_,fun ⟨lo,hi⟩ => ⟨(u.pull A.i).push A.q, ?_⟩⟩
 · rintro ⟨x,rfl⟩
   exact ⟨A.lift_mono bot_le,A.lift_mono le_top⟩
 · rw [lift_top] at hi
   rw [lift,Subobject.pull_push,Subobject.push_sup,Subobject.push_pull,
    inf_eq_right.mpr hi, ← Subobject.pull_bot]
   exact sup_eq_right.mpr lo
abbrev of (s:Scheme D F) {X} (x:D.Mark X):Band s where
 r:=X
 a:=x
 g:=F.obj X
 m:=F.obj X
 i:=𝟙 _
 q:=𝟙 _
lemma lift_of {X} (x:D.Mark X) (u):(of s x).lift u=u:=by simp [lift,of]
end Band
structure Interval (s:Scheme D F) extends Band s where
 bot:(s.degree a).Rat (toBand.lift ⊥)
 top:(s.degree a).Rat (toBand.lift ⊤)
namespace Interval
variable (A B:Interval s)
def dg:Degree (Subobject A.g):=
 (s.degree A.a).pull A.lift A.lift_cont A.lift_inf A.lift_sup A.bot A.top
def d:ℝ:=A.dg.val ⊤
lemma coe_d:(A.d:WithBot ℝ)=A.dg ⊤:=A.dg.rat_top.coe
lemma dg_apply (u):
  A.dg u=s.degree A.a (A.lift u) + ↑(-(s.degree A.a).val (A.lift ⊥)):=rfl
lemma dg_rat (u):
  A.dg.Rat u ↔ (s.degree A.a).Rat (A.lift u):=Degree.pull_rat ..
lemma dg_add (u):
  A.dg u+s.degree A.a (A.lift ⊥)=s.degree A.a (A.lift u):=by
 rw [A.dg_apply, ← A.bot.coe,add_assoc, ← WithBot.coe_add,neg_add_cancel]
 simp
lemma dg_eq_of_push (f:A.g ⟶ B.g)
  (h : ∀ v:Subobject A.g,s.degree B.a (B.lift (v.push f))=s.degree A.a (A.lift v))
  (u):B.dg (u.push f)=A.dg u:=by
 have b:=h ⊥
 rw [Subobject.push_bot] at b
 apply WithBot.add_right_cancel B.bot
 rw [B.dg_add,h,b,A.dg_add]
abbrev of (s:Scheme D F) {X} (x:D.Mark X):Interval s where
 toBand:=Band.of s x
 bot:=by rw [Band.lift_of]; exact Degree.rat_bot _
 top:=by rw [Band.lift_of]; exact Degree.rat_top _
lemma lift_of {X} (x:D.Mark X) (u):(of s x).lift u=u:=Band.lift_of ..
lemma dg_of {X} (x:D.Mark X):(of s x).dg=s.degree x:=by
 apply Degree.ext; funext u
 rw [dg_apply,lift_of,lift_of,Degree.val_bot]
 simp
def Strong (e:A.g ≅ B.g):Prop:=
 ∃ (r:A.r ≅ B.r) (m:A.m ≅ B.m),D.Structural A.a B.a r ∧
  A.i ≫ F.map r.hom=m.hom ≫ B.i∧A.q ≫ e.hom=m.hom ≫ B.q
variable {A B} {e:A.g ≅ B.g}
lemma Strong.push (he:Strong A B e) (u:Subobject A.g):
  B.dg (u.push e.hom)=A.dg u:=by
 obtain ⟨r,m,hr,hi,hq⟩:=he
 have step (v:Subobject A.g):
   B.lift (v.push e.hom)=(A.lift v).push (F.map r.hom):=by
  have hm:(v.push e.hom).pull B.q=(v.pull A.q).push m.hom:=by
   rw [← Subobject.push_pull_of_epi m.hom ((v.push e.hom).pull B.q),
    ← Subobject.pull_comp, ← hq,Subobject.pull_comp,Subobject.pull_push_of_mono]
  rw [Band.lift,hm,Band.lift, ← Subobject.push_comp, ← hi,Subobject.push_comp]
 apply A.dg_eq_of_push
 intro v; rw [step,s.invariant hr]
lemma Strong.push_inv (he:Strong A B e) (u:Subobject B.g):
  A.dg (u.push e.inv)=B.dg u:=by
 rw [← he.push, ← Subobject.push_comp,Iso.inv_hom_id,Subobject.push_id]
lemma Strong.top (he:Strong A B e):
  A.dg ⊤=B.dg ⊤:=by rw [← he.push,Subobject.push_iso,Subobject.pull_top]
lemma strong_of {X Y} {x:D.Mark X} {y:D.Mark Y} {r:X ≅ Y} (hr:D.Structural x y r):
  Strong (of s x) (of s y) (F.mapIso r):=
 ⟨r,F.mapIso r,hr,by simp [of,Band.of],by simp [of,Band.of]⟩
variable (A)
lemma strong_to_of [IsIso A.i] (e:A.g ≅ F.obj A.r)
  (h:A.q ≫ e.hom=A.i):
  Strong A (of s A.a) e:=
 ⟨Iso.refl _,asIso A.i,D.refl _,by simp [of,Band.of],by simpa [of,Band.of]⟩
open scoped ZeroObject
abbrev zeroBand (s:Scheme D F):Band s where
 r:=𝟙_ R
 a:=D.one
 g:=0
 m:=0
 i:=0
 q:=𝟙 _
lemma zero_lift (u):(s.degree (zeroBand s).a).Rat ((zeroBand s).lift u):=by
 simp [Band.lift,zeroBand]
abbrev zero (s:Scheme D F):Interval s:=
 ⟨zeroBand s,zero_lift _,zero_lift _⟩
end Interval
namespace Band
abbrev add (A B:Band s):Band s where
 r:=A.r ⊞ B.r
 a:=D.add A.a B.a
 g:=A.g ⊞ B.g
 m:=A.m ⊞ B.m
 i:=pack F A.i B.i
 q:=biprod.map A.q B.q
variable (A B:Band s)
lemma lift_pair (u v):
  (A.add B).lift (pair u v)=sumCut F (A.lift u) (B.lift v):=by
 simp [lift,add,pull_pair,push_pair_pack,sumCut]
lemma d_pair (u v):
  s.degree (A.add B).a ((A.add B).lift (pair u v)) =
  s.degree A.a (A.lift u)+s.degree B.a (B.lift v):=by
 rw [lift_pair]
 exact s.sum ..
lemma rat_pair {u v} (hu:(s.degree A.a).Rat (A.lift u))
  (hv:(s.degree B.a).Rat (B.lift v)):
  (s.degree (A.add B).a).Rat ((A.add B).lift (pair u v)):=by
 rw [Degree.Rat,d_pair]
 exact WithBot.add_ne_bot.mpr ⟨hu,hv⟩
end Band
namespace Interval
variable (A B C:Interval s)
abbrev add:Interval s where
 toBand:=A.toBand.add B.toBand
 bot:=by simpa only [pair_bot] using (A.toBand.rat_pair B.toBand A.bot B.bot)
 top:=by simpa only [pair_top] using (A.toBand.rat_pair B.toBand A.top B.top)
lemma dg_pair (u v):
  (A.add B).dg (pair u v)=A.dg u+B.dg v:=by
 apply WithBot.add_right_cancel (A.add B).bot
 rw [dg_add]; dsimp only [add]
 rw [Band.d_pair, ← pair_bot]
 rw [Band.d_pair,add_add_add_comm,dg_add,dg_add]
lemma dg_add_top:
  (A.add B).dg ⊤=A.dg ⊤+B.dg ⊤:=by
 simpa only [pair_top] using (A.dg_pair B ⊤ ⊤)
lemma d_add:(A.add B).d=A.d+B.d:=by
 rw [← WithBot.coe_eq_coe,WithBot.coe_add,A.coe_d,B.coe_d,coe_d,dg_add_top]
lemma strong_swap:
  Strong (A.add B) (B.add A) (biprod.braiding _ _):=by
 refine ⟨biprod.braiding _ _,biprod.braiding _ _,D.comm _ _,pack_swap .., ?_⟩
 dsimp only [add,Band.add]
 ext <;> simp
lemma strong_assoc:
  Strong ((A.add B).add C) (A.add (B.add C)) (biprod.associator _ _ _):=by
 refine ⟨biprod.associator _ _ _,biprod.associator _ _ _,D.assoc _ _ _,pack_assoc .., ?_⟩
 dsimp only [add,Band.add]
 ext <;> simp
lemma strong_shear:
  Strong (A.add A) (A.add A) (Biprod.unipotentUpper (𝟙 _)):=by
 refine ⟨Biprod.unipotentUpper _,Biprod.unipotentUpper (𝟙 _),D.shear _,pack_shear .., ?_⟩
 dsimp only [add,Band.add]
 ext <;> simp
 all_goals rw [← Category.assoc]; simp
lemma Strong.add_left {B C:Interval s} {e:B.g ≅ C.g} (he:Strong B C e):
  Strong (A.add B) (A.add C) (biprod.mapIso (Iso.refl _) e):=by
 obtain ⟨r,m,hr,hi,hq⟩:=he
 refine ⟨_,biprod.mapIso (Iso.refl _) m,D.lift A.a hr, ?_, ?_⟩
 · apply pack_map
   · simp
   · exact hi
 · dsimp only [add,Band.add,biprod.mapIso]
   ext <;> simp [hq]
noncomputable local instance projection1661L302p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
lemma strong_add_of {X Y} (x:D.Mark X) (y:D.Mark Y):
  Strong ((of s x).add (of s y)) (of s (D.add x y)) (F.mapBiprod X Y).symm:=by
 have hmap:biprod.map (𝟙 (F.obj X)) (𝟙 (F.obj Y))=𝟙 _:=by
  apply biprod.hom_ext <;> simp
 refine ⟨Iso.refl _,(F.mapBiprod X Y).symm,D.refl _, ?_, ?_⟩
 all_goals simp [add,Band.add,of,Band.of,pack_eq,hmap] <;> erw [Category.id_comp,Category.comp_id]
lemma dg_add_of {X Y} (x:D.Mark X) (y:D.Mark Y) (f:F.obj X ⟶ F.obj Y):
  ((of s x).add (of s y)).dg (graphSub f)=s.degree (D.add x y) (graphCut F f):=by
 rw [← (strong_add_of ..).push,dg_of]
 congr 1
 rw [graphSub_eq_image, ← Subobject.image_comp]
 unfold graphCut
 congr 1
 rw [Iso.symm_hom,F.mapBiprod_inv]
 simp [graphIncl]
end Interval
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
namespace Interval
variable (A B C:Interval s)
lemma split_left (u:Subobject (A.g ⊞ B.g)):
  (A.add B).dg u≤A.dg (u.pull biprod.inl)+B.dg (u.push biprod.snd):=by
 have h:=(A.add B).dg.supermodular (pair ⊤ ⊥) u
 rw [inf_axis_left,sup_axis_left,dg_pair,dg_pair,dg_pair,Degree.bot, add_zero,add_zero,add_left_comm] at h

 exact (WithBot.add_le_add_iff_left A.dg.top).mp h
lemma split_right (u:Subobject (A.g ⊞ B.g)):
  (A.add B).dg u≤A.dg (u.push biprod.fst)+B.dg (u.pull biprod.inr):=by
 have h:=(A.add B).dg.supermodular (pair ⊥ ⊤) u
 rw [inf_axis_right,sup_axis_right,dg_pair,dg_pair,dg_pair,Degree.bot,
  zero_add,zero_add,add_comm _ (_+_),add_comm _ (B.dg ⊤),add_assoc] at h
 exact (WithBot.add_le_add_iff_left B.dg.top).mp h
def Integral (f:A.g ⟶ B.g):Prop:=
 A.dg ⊤≤(A.add B).dg (graphSub f)
lemma graph_le (f:A.g ⟶ B.g):
  (A.add B).dg (graphSub f)≤A.dg ⊤:=by
 simpa [graph_pull_right,graph_push_left] using A.split_right B (graphSub f)
lemma zero_integral:Integral A B 0:=by
 rw [Integral,graph_zero,dg_pair,Degree.bot,add_zero]
lemma id_integral:Integral A A (𝟙 _):=by
 rw [Integral, ← shear_image,A.strong_shear.push,dg_pair,Degree.bot,add_zero]
lemma neg_id_integral:Integral A A (-𝟙 _):=by
 rw [Integral, ← shear_inv_image,A.strong_shear.push_inv,dg_pair,Degree.bot,add_zero]
variable {A B C} {f:A.g ⟶ B.g}
lemma Integral.dg_graph (hf:Integral A B f):
  (A.add B).dg (graphSub f)=A.dg ⊤:=
 le_antisymm (graph_le ..) hf
lemma Integral.split (hf:Integral A B f):
  A.dg ⊤≤A.dg (kernelSubobject f)+B.dg (imageSubobject f):=by
 simpa [hf.dg_graph,graph_pull_left,graph_push_right] using A.split_left B (graphSub f)
lemma Integral.rat_kernel (hf:Integral A B f):
  A.dg.Rat (kernelSubobject f):=
 (WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot A.dg.top hf.split)).1
lemma Integral.rat_image (hf:Integral A B f):
  B.dg.Rat (imageSubobject f):=
 (WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot A.dg.top hf.split)).2
lemma Integral.split' (hf:Integral A B f):
  A.d≤A.dg.val (kernelSubobject f)+B.dg.val (imageSubobject f):=by
 rw [← WithBot.coe_le_coe,WithBot.coe_add,hf.rat_kernel.coe,hf.rat_image.coe,A.coe_d]
 exact hf.split
lemma Integral.inv {e:A.g ≅ B.g} (he:Integral A B e.hom) (h:B.dg ⊤≤A.dg ⊤):
  Integral B A e.inv:=by
 rw [Integral, ← graph_reverse,(strong_swap ..).push,he.dg_graph]
 exact h
lemma Integral.post {e:B.g ≅ C.g} (hf:Integral A B f) (he:Strong B C e):
  Integral A C (f ≫ e.hom):=by
 rw [Integral, ← graph_after]
 rw [← hf.dg_graph]
 exact ((he.add_left A).push _).ge
lemma Strong.integral {e:A.g ≅ B.g} (he:Strong A B e):
  Integral A B e.hom:=by
 simpa only [Category.id_comp] using (A.id_integral.post he)
lemma Strong.integral_inv {e:A.g ≅ B.g} (he:Strong A B e):
  Integral B A e.inv:=he.integral.inv he.top.ge
lemma Integral.joint {g:A.g ⊞ B.g ⟶ C.g} (hf:Integral A B f)
  (hg:Integral (A.add B) C g):
  Integral A (B.add C) (biprod.lift f (graphIncl f ≫ g)):=by
 rw [Integral, ← Envelope.joint,(strong_assoc ..).push]
 have h:=((A.add B).add C).dg.supermodular (pair (graphSub f) ⊤) (graphSub g)
 rw [sup_graph,dg_pair,hf.dg_graph,hg.dg_graph,add_assoc,add_comm (C.dg ⊤),
  ← dg_add_top] at h
 exact (WithBot.add_le_add_iff_right (Degree.top _)).mp h
lemma Integral.fst {g:A.g ⟶ B.g ⊞ C.g} (hg:Integral A (B.add C) g):
  Integral A B (g ≫ biprod.fst):=by
 rw [Integral, ← hg.dg_graph, ← (strong_assoc ..).push_inv]
 apply le_trans (split_right ..)
 rw [project_push,project_pull,Degree.bot,add_zero]
lemma Integral.snd {g:A.g ⟶ B.g ⊞ C.g} (hg:Integral A (B.add C) g):
  Integral A C (g ≫ biprod.snd):=by
 simpa using (hg.post (B.strong_swap C)).fst
lemma Integral.comp (hf:Integral A B f) {g:B.g ⟶ C.g} (hg:Integral B C g):
  Integral A C (f ≫ g):=by
 have h:Integral (A.add B) C (biprod.snd ≫ g):=by
  rw [Integral, ← (strong_assoc ..).push,graph_snd,dg_pair,hg.dg_graph,dg_add_top]
 simpa using (hf.joint h).snd
lemma fst_integral (A B:Interval s):Integral (A.add B) A biprod.fst:=by
 simpa using (A.add B).id_integral.fst
lemma snd_integral (A B:Interval s):Integral (A.add B) B biprod.snd:=by
 simpa using (A.add B).id_integral.snd
lemma Integral.pair (hf:Integral A B f) {g:A.g ⟶ C.g} (hg:Integral A C g):
  Integral A (B.add C) (biprod.lift f g):=by
 simpa using hf.joint ((A.fst_integral B).comp hg)
lemma Integral.neg (hf:Integral A B f):Integral A B (-f):=by
 simpa using hf.comp B.neg_id_integral
lemma Integral.add {g:A.g ⟶ B.g} (hf:Integral A B f) (hg:Integral A B g):
  Integral A B (f+g):=by
 simpa using ((hf.pair hg).post B.strong_shear).snd
def maps (A B:Interval s):AddSubgroup (A.g ⟶ B.g) :=
 { carrier:={f | Integral A B f}
 , add_mem':=Integral.add
 , neg_mem':=Integral.neg
 , zero_mem':=zero_integral .. }
instance:SmallCategory (Interval s) where
 Hom A B:=maps A B
 id A:=⟨𝟙 _,A.id_integral⟩
 comp f g:=⟨f.1 ≫ g.1,Integral.comp f.2 g.2⟩
 id_comp f:=Subtype.ext (Category.id_comp f.1)
 comp_id f:=Subtype.ext (Category.comp_id f.1)
 assoc f g h:=Subtype.ext (Category.assoc f.1 g.1 h.1)
instance:Preadditive (Interval s) :=
 { homGroup A B:=inferInstanceAs (AddCommGroup (maps A B))
 , add_comp _ _ _ f g h:=Subtype.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
 , comp_add _ _ _ f g h:=Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1) }
abbrev generic (s:Scheme D F):Interval s ⥤ G where
 obj A:=A.g
 map f:=f.1
 map_id _:=rfl
 map_comp _ _:=rfl
instance:(generic s).Additive where
 map_add:=by intros; rfl
instance:(generic s).Faithful where
 map_injective:=Subtype.ext
lemma integral_map (f:A ⟶ B):Integral A B ((generic s).map f):=f.2
def Strong.iso {e:A.g ≅ B.g} (he:Strong A B e):A ≅ B where
 hom:=⟨_,he.integral⟩
 inv:=⟨_,he.integral_inv⟩
 hom_inv_id:=Subtype.ext e.hom_inv_id
 inv_hom_id:=Subtype.ext e.inv_hom_id
variable (A B)
lemma inl_integral:Integral A (A.add B) biprod.inl:=by
 rw [show (biprod.inl:A.g ⟶ A.g ⊞ B.g)=biprod.lift (𝟙 _) 0 by ext <;> simp]
 exact A.id_integral.pair (zero_integral ..)
lemma inr_integral:Integral B (A.add B) biprod.inr:=by
 rw [show (biprod.inr:B.g ⟶ A.g ⊞ B.g)=biprod.lift 0 (𝟙 _) by ext <;> simp]
 exact (zero_integral ..).pair B.id_integral
abbrev bi:BinaryBicone A B where
 pt:=A.add B
 fst:=⟨_,fst_integral ..⟩
 snd:=⟨_,snd_integral ..⟩
 inl:=⟨_,inl_integral ..⟩
 inr:=⟨_,inr_integral ..⟩
 inl_fst:=Subtype.ext biprod.inl_fst
 inl_snd:=Subtype.ext biprod.inl_snd
 inr_fst:=Subtype.ext biprod.inr_fst
 inr_snd:=Subtype.ext biprod.inr_snd
lemma bi_total:(A.bi B).fst ≫ (A.bi B).inl+(A.bi B).snd ≫ (A.bi B).inr=𝟙 _:=
 Subtype.ext biprod.total
def biBilimit:(A.bi B).IsBilimit:=
 isBinaryBilimitOfTotal _ (bi_total ..)
instance:HasBinaryBiproducts (Interval s) where
 has_binary_biproduct A B:=HasBinaryBiproduct.mk ⟨_,biBilimit A B⟩
lemma zero_isZero:IsZero (zero s):=by
 rw [IsZero.iff_id_eq_zero]
 apply (generic s).map_injective
 exact (isZero_zero G).eq_of_src ..
instance:HasZeroObject (Interval s):=⟨_,zero_isZero⟩
instance:HasFiniteBiproducts (Interval s):=
 have:HasFiniteProducts (Interval s):=hasFiniteProducts_of_has_binary_and_terminal
 HasFiniteBiproducts.of_hasFiniteProducts
variable {A B}
lemma d_iso (e:A ≅ B):A.d=B.d:=by
 let i:A.g ≅ B.g:=(generic s).mapIso e
 have a:Integral A B i.hom:=integral_map e.hom
 have b:Integral B A i.inv:=integral_map e.inv
 rw [← WithBot.coe_eq_coe,A.coe_d,B.coe_d, ← a.dg_graph, ← b.dg_graph,
  ← graph_reverse i,(strong_swap ..).push]
lemma d_biprod (A B:Interval s):(A ⊞ B).d=A.d+B.d:=
 (d_iso (biprod.uniqueUpToIso _ _ (A.biBilimit B)).symm).trans (A.d_add B)
lemma generic_bi_inl (A B:Interval s):
  (generic s).map (A.bi B).inl=biprod.inl:=rfl
lemma generic_bi_inr (A B:Interval s):
  (generic s).map (A.bi B).inr=biprod.inr:=rfl
lemma Strong.generic_iso {e:A.g ≅ B.g} (he:Strong A B e):
  (generic s).map he.iso.hom=e.hom:=rfl
end Interval
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
abbrev Weight:=ℝ ×ₗ ℝ
abbrev rankPart (v:Weight):=(ofLex v).1
abbrev degreePart (v:Weight):=(ofLex v).2
structure Seed (s:Scheme D F) where
 C₀:Type u
 [cat:SmallCategory C₀]
 [abelian:Abelian C₀]
 j₀:Interval s ⥤ C₀
 η₀:C₀ ⥤ G
 point:Interval.generic s ≅ j₀ ⋙ η₀
 [left_j₀:PreservesFiniteLimits j₀]
 [left_η₀:PreservesFiniteLimits η₀]
 [right_η₀:PreservesFiniteColimits η₀]
 span₀ {X A} (f:X ⟶ j₀.obj A):
  ∃ (B:Interval s) (p:j₀.obj B ⟶ X) (g:B ⟶ A),Epi p∧p ≫ f=j₀.map g
 weight₀:Len C₀ Weight
 faithful₀:weight₀.Faithful
 rank₀ (X:C₀):rankPart (weight₀ X)=len (η₀.obj X)
 degree₀ (A:Interval s):degreePart (weight₀ (j₀.obj A))=A.d
noncomputable instance projection1663L61p1:BsdAux.TypeOf (@Seed.cat) := @Seed.cat
noncomputable instance projection1663L61p2:BsdAux.TypeOf (@Seed.abelian) := @Seed.abelian
noncomputable instance projection1663L61p3:BsdAux.TypeOf (@Seed.left_j₀) := @Seed.left_j₀
noncomputable instance projection1663L61p4:BsdAux.TypeOf (@Seed.left_η₀) := @Seed.left_η₀
noncomputable instance projection1663L61p5:BsdAux.TypeOf (@Seed.right_η₀) := @Seed.right_η₀
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
namespace Interval
variable (A B:Interval s)
def raw (u:Subobject A.g):WithBot ℝ:=s.degree A.a (A.lift u)
lemma integral_raw (f:A.g ⟶ B.g):
  Integral A B f ↔ (A.add B).raw (graphSub 0)≤(A.add B).raw (graphSub f):=by
 rw [Integral, ← (A.zero_integral B).dg_graph]
 rw [← WithBot.add_le_add_iff_right (A.add B).bot,dg_add,dg_add]
 rfl
end Interval
namespace Band
variable (A B:Band s) (u:Subobject A.g)
abbrev pre:Band s where
 r:=A.r
 a:=A.a
 g:=u
 m:=pullback u.arrow A.q
 i:=pullback.snd _ _ ≫ A.i
 q:=pullback.fst _ _
lemma pre_lift (v):
  (A.pre u).lift v=A.lift (v.push u.arrow):=by
 simp only [lift,pre,Subobject.push_comp,
  Subobject.push_pull_of_isPullback (IsPullback.of_hasPullback _ _)]
omit [Length G] in
private lemma pre_square {X Y Z M N:G} (i:X ⟶ Z) [Mono i] (q:Y ⟶ Z) (p:M ⟶ N):
  IsPullback (biprod.map p (pullback.fst i q))
   (biprod.map (𝟙 _) (pullback.snd i q)) (biprod.map (𝟙 _) i) (biprod.map p q):=by
 refine IsPullback.mk' ?_ ?_ ?_
 · ext <;> simp [pullback.condition]
 · intro _ _ _ _ h; exact (cancel_mono _).mp h
 · intro T a b h
   have h₁:b ≫ biprod.fst ≫ p=a ≫ biprod.fst:=by
    simpa using congrArg (· ≫ biprod.fst) h.symm
   have h₂:(a ≫ biprod.snd) ≫ i=(b ≫ biprod.snd) ≫ q:=by
    simpa using congrArg (· ≫ biprod.snd) h
   refine ⟨biprod.lift (b ≫ biprod.fst) (pullback.lift _ _ h₂), ?_, ?_⟩
   · ext <;> simp [h₁]
   · ext <;> simp
lemma pre_lift_add (v):
  (B.add (A.pre u)).lift v=(B.add A).lift (v.push (biprod.map (𝟙 _) u.arrow)):=by
 have h:pack F B.i (pullback.snd u.arrow A.q ≫ A.i) =
   biprod.map (𝟙 _) (pullback.snd _ _) ≫ pack F B.i A.i:=by
  ext <;> simp [pack]
 dsimp only [lift,add,pre]
 rw [h,Subobject.push_comp,Subobject.push_pull_of_isPullback (pre_square ..)]
abbrev suf:Band s where
 r:=A.r
 a:=A.a
 g:=u.quot
 m:=A.m
 i:=A.i
 q:=A.q ≫ u.proj
lemma suf_lift (v):
  (A.suf u).lift v=A.lift (v.pull u.proj):=by
 simp only [lift,suf,Subobject.pull_comp]
lemma suf_lift_add (v):
  ((A.suf u).add B).lift v=(A.add B).lift (v.pull (biprod.map u.proj (𝟙 _))):=by
 have h:biprod.map (A.q ≫ u.proj) B.q =
   biprod.map A.q B.q ≫ biprod.map u.proj (𝟙 _):=by ext <;> simp
 dsimp only [lift,add,suf]
 rw [h,Subobject.pull_comp]
end Band
namespace Interval
variable (A B:Interval s) {u:Subobject A.g} (h:A.dg.Rat u)
abbrev pre (h:A.dg.Rat u):Interval s where
 toBand:=A.toBand.pre u
 bot:=by rw [Band.pre_lift,Subobject.push_bot]; exact A.bot
 top:=by rw [Band.pre_lift,Subobject.push_arrow_top]; exact (A.dg_rat _).mp h
abbrev suf (h:A.dg.Rat u):Interval s where
 toBand:=A.toBand.suf u
 bot:=by rw [Band.suf_lift,Subobject.pull_proj_bot]; exact (A.dg_rat _).mp h
 top:=by rw [Band.suf_lift,Subobject.pull_top]; exact A.top
lemma dg_pre (v):
  (A.pre h).dg v=A.dg (v.push u.arrow):=by
 symm; apply dg_eq_of_push
 intro x; rw [← Band.pre_lift]
lemma dg_suf (v):
  (A.suf h).dg v+A.dg u=A.dg (v.pull u.proj):=by
 apply WithBot.add_right_cancel A.bot
 rw [add_assoc,A.dg_add,A.dg_add]
 have p:=(A.suf h).dg_add v
 dsimp only [suf] at p
 rw [Band.suf_lift,Band.suf_lift,Subobject.pull_proj_bot] at p
 exact p
lemma d_pre:(A.pre h).d=A.dg.val u:=by
 rw [← WithBot.coe_eq_coe,coe_d,dg_pre,Subobject.push_arrow_top,h.coe]
lemma d_suf:A.d=(A.pre h).d+(A.suf h).d:=by
 rw [d_pre, ← WithBot.coe_eq_coe,A.coe_d,WithBot.coe_add,h.coe,coe_d, add_comm,dg_suf,Subobject.pull_top]

lemma raw_graph_pre (f:B.g ⟶ u):
  (B.add (A.pre h)).raw (graphSub f)=(B.add A).raw (graphSub (f ≫ u.arrow)):=by
 dsimp only [raw,add,pre]
 rw [Band.pre_lift_add,graph_after]
lemma raw_graph_suf (f:u.quot ⟶ B.g):
  ((A.suf h).add B).raw (graphSub f)=(A.add B).raw (graphSub (u.proj ≫ f)):=by
 dsimp only [raw,add,suf]
 rw [Band.suf_lift_add,graph_before]
lemma integral_pre (f:B.g ⟶ u):
  Integral B (A.pre h) f ↔ Integral B A (f ≫ u.arrow):=by
 rw [integral_raw,integral_raw,raw_graph_pre,raw_graph_pre,zero_comp]
lemma integral_suf (f:u.quot ⟶ B.g):
  Integral (A.suf h) B f ↔ Integral A B (u.proj ≫ f):=by
 rw [integral_raw,integral_raw,raw_graph_suf,raw_graph_suf,comp_zero]
def inc:A.pre h ⟶ A:=
 ⟨u.arrow,by
  have k:=(A.integral_pre _ h _).mp (id_integral _)
  rw [Category.id_comp] at k; exact k⟩
def quo:A ⟶ A.suf h:=
 ⟨u.proj,by
  have k:=(A.integral_suf _ h _).mp (id_integral _)
  erw [Category.comp_id] at k; exact k⟩
lemma generic_inc:(generic s).map (A.inc h)=u.arrow:=rfl
lemma generic_quo:(generic s).map (A.quo h)=u.proj:=rfl
instance:Mono (A.inc h):=
 (generic s).mono_of_mono_map (inferInstanceAs (Mono u.arrow))
variable {A B}
abbrev kerSet (f:A ⟶ B):Subobject A.g:=
 kernelSubobject ((generic s).map f)
lemma rat_kerSet (f:A ⟶ B):A.dg.Rat (kerSet f):=
 (integral_map f).rat_kernel
lemma inc_zero (f:A ⟶ B):A.inc (rat_kerSet f) ≫ f=0:=
 (generic s).map_injective (kernelSubobject_arrow_comp ((generic s).map f))
def incIsKernel (f:A ⟶ B):
  IsLimit (KernelFork.ofι _ (inc_zero f)):=by
 refine KernelFork.IsLimit.ofι' _ _ fun {C} k hk => ?_
 have h:(kerSet f).Factors ((generic s).map k):=
  kernelSubobject_factors _ _ (congrArg ((generic s).map) hk)
 refine ⟨⟨(kerSet f).factorThru _ h, ?_⟩,(generic s).map_injective ((kerSet f).factorThru_arrow _ h)⟩
 apply (A.integral_pre ..).mpr
 rw [Subobject.factorThru_arrow]
 exact integral_map _
instance:HasKernels (Interval s):=⟨fun f => ⟨⟨⟨_,incIsKernel f⟩⟩⟩⟩
lemma generic_ker (f:A ⟶ B):
  PreservesLimit (parallelPair f 0) (generic s):=by
 apply preservesLimit_of_preserves_limit_cone (incIsKernel f)
 refine (KernelFork.isLimitMapConeEquiv ..).symm ?_
 change IsLimit (KernelFork.ofι _ (kernelSubobject_arrow_comp ((generic s).map f)))
 exact KernelFork.IsLimit.ofι' _ _ fun k h =>
  ⟨_,Subobject.factorThru_arrow _ _ (kernelSubobject_factors _ k h)⟩
lemma d_kernel (f:A ⟶ B):
  (kernel f).d=A.dg.val (kerSet f):=
 (d_iso ((kernelIsKernel f).conePointUniqueUpToIso (incIsKernel f))).trans (A.d_pre (rat_kerSet f))
instance:HasFiniteLimits (Interval s):=
 have:HasEqualizers (Interval s):=Preadditive.hasEqualizers_of_hasKernels
 hasFiniteLimits_of_hasEqualizers_and_finite_products
section
noncomputable local instance projection1665L226p1:BsdAux.TypeOf (@generic_ker) := @generic_ker
instance:PreservesFiniteLimits (generic s):=
 (generic s).preservesFiniteLimits_of_preservesKernels
end
lemma split_bound (f:A ⟶ B):
  ↑(A.d-(kernel f).d)≤B.dg (imageSubobject ((generic s).map f)):=by
 rw [d_kernel,(integral_map f).rat_image.le_iff,sub_le_iff_le_add']
 exact (integral_map f).split'
lemma split_nonneg (f:A ⟶ B) (he:Epi ((generic s).map f)):
  A.d-(kernel f).d≤B.d:=by
 have b:=split_bound f
 rw [Subobject.image_eq_top_iff.mpr he] at b
 exact B.dg.rat_top.le_iff.mp b
lemma d_kernel_quo:
  A.d-(kernel (A.quo h)).d=(A.suf h).d:=by
 have k:kerSet (A.quo h)=u:=by
  change kernelSubobject u.proj=_
  rw [← Subobject.pull_bot,Subobject.pull_proj_bot]
 rw [d_kernel,k,A.d_suf h,d_pre]
 exact add_sub_cancel_left ..
end Interval
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
namespace Seed
variable (K:Seed s)
structure Fiber (x:G) where
 raw:K.C₀
 iso:x ≅ K.η₀.obj raw
def C:=FiberObj G K.Fiber
def unbox (X:K.C):K.C₀:=(FiberObj.data X).raw
instance:SmallCategory K.C:=
 inferInstanceAs (SmallCategory (InducedCategory K.C₀ K.unbox))
def reduce:K.C ⥤ K.C₀:=inducedFunctor K.unbox
instance:K.reduce.IsEquivalence where
 faithful:=inferInstanceAs (inducedFunctor K.unbox).Faithful
 full:=inferInstanceAs (inducedFunctor K.unbox).Full
 essSurj:=⟨fun X => ⟨⟨_,X,Iso.refl _⟩,⟨Iso.refl _⟩⟩⟩
noncomputable instance:Abelian K.C:=
 letI:Preadditive K.C:=Preadditive.inducedCategory K.unbox
 have:HasFiniteProducts K.C:=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence K.reduce⟩
 abelianOfEquivalence K.reduce
def iso (X:K.C):FiberObj.point X ≅ K.η₀.obj (K.reduce.obj X):=
 (FiberObj.data X).iso
abbrev η:K.C ⥤ G where
 obj X:=FiberObj.point X
 map {X Y} f:=(K.iso X).hom ≫ K.η₀.map (K.reduce.map f) ≫ (K.iso Y).inv
 map_id X:=by simp
 map_comp f g:=by simp
def ηIso:K.η ≅ K.reduce ⋙ K.η₀:=
 NatIso.ofComponents K.iso (by intros; simp [η])
noncomputable local instance projection1664L78p1:BsdAux.TypeOf (@comp_preservesFiniteLimits) := @comp_preservesFiniteLimits
noncomputable local instance projection1664L78p2:BsdAux.TypeOf (@comp_preservesFiniteColimits) := @comp_preservesFiniteColimits
instance:PreservesFiniteLimits K.η:=preservesFiniteLimits_of_natIso K.ηIso.symm
instance:PreservesFiniteColimits K.η:=preservesFiniteColimits_of_natIso K.ηIso.symm
instance:K.η.Additive:=K.η.additive_of_preserves_binary_products
abbrev j:Interval s ⥤ K.C where
 obj A:=⟨A.g,K.j₀.obj A,K.point.app A⟩
 map f:=⟨K.j₀.map f⟩
 map_id X:=K.reduce.map_injective (K.j₀.map_id X)
 map_comp f g:=K.reduce.map_injective (K.j₀.map_comp f g)
instance:PreservesFiniteLimits K.j:=
 have:PreservesFiniteLimits (K.j ⋙ K.reduce):=K.left_j₀
 preservesFiniteLimits_of_reflects_of_preserves K.j K.reduce
instance:K.j.Additive:=K.j.additive_of_preserves_binary_products
lemma η_j {A B} (f:A ⟶ B):
  K.η.map (K.j.map f)=(Interval.generic s).map f:=by
 change K.point.hom.app A ≫ (K.j₀ ⋙ K.η₀).map f ≫ K.point.inv.app B =
  (Interval.generic s).map f
 rw [← K.point.hom.naturality_assoc]
 simp
instance:K.j.Faithful where
 map_injective {A B} f g h:=by
  apply (Interval.generic s).map_injective
  rw [← K.η_j, ← K.η_j,h]
lemma span {X A} (f:X ⟶ K.j.obj A):
  ∃ (B:Interval s) (p:K.j.obj B ⟶ X) (g:B ⟶ A),Epi p∧p ≫ f=K.j.map g:=by
 obtain ⟨B,p,g,hp,eq⟩:=K.span₀ (A:=A) (K.reduce.map f)
 exact ⟨B,⟨p⟩,g,K.reduce.epi_of_epi_map hp,K.reduce.map_injective eq⟩
lemma cover (X:K.C):
  ∃ (A:Interval s) (p:K.j.obj A ⟶ X),Epi p:=by
 obtain ⟨A,p,_,hp,_⟩:=K.span (0:X ⟶ K.j.obj (Interval.zero s))
 exact ⟨A,p,hp⟩
abbrev asFiberCat:FiberCat G where
 Fiber:=K.Fiber
 cat:=inferInstanceAs (SmallCategory K.C)
 abelian:=inferInstanceAs (Abelian K.C)
 map:=K.η.map
 id:=K.η.map_id
 comp:=K.η.map_comp
def weight:Len K.C Weight:=K.weight₀.precomp K.reduce
def rank (X:K.C):=len (K.η.obj X)
def deg (X:K.C):=degreePart (K.weight X)
lemma deg_j (A:Interval s):K.deg (K.j.obj A)=A.d:=K.degree₀ A
lemma faithful:K.weight.Faithful:=by
 intro X h
 have z:IsZero (K.reduce.obj X):=K.faithful₀ h
 rw [IsZero.iff_id_eq_zero]
 exact K.reduce.map_injective (z.eq_of_src ..)
lemma rank_eq (X:K.C):rankPart (K.weight X)=K.rank X:=
 (K.rank₀ _).trans (len_iso (K.iso X).symm)
variable {K}
variable {X Y:K.C}
lemma weight_le:
  K.weight X≤K.weight Y ↔
  K.rank X<K.rank Y∨K.rank X=K.rank Y∧K.deg X≤K.deg Y:=by
 rw [← rank_eq, ← rank_eq]
 exact Prod.Lex.le_iff
lemma rank_zero:K.rank X=0 ↔ IsZero (K.η.obj X):=len_eq_zero
lemma deg_iso (i:X ≅ Y):K.deg X=K.deg Y:=
 congrArg degreePart (K.weight.len_iso i)
lemma deg_short_exact {S:ShortComplex K.C} (h:S.ShortExact):
  K.deg S.X₂=K.deg S.X₁+K.deg S.X₃:=
 congrArg degreePart (K.weight.len_shortExact h)
lemma isZero_of_deg (h:IsZero (K.η.obj X)) (h':K.deg X≤0):IsZero X:=by
 apply K.faithful
 apply le_antisymm _ (K.weight.len_nonneg X)
 exact Prod.Lex.le_iff.mpr (.inr ⟨(K.rank_eq X).trans (rank_zero.mpr h),h'⟩)
lemma deg_mk (f:X ⟶ Y) [Mono f]:K.deg (Subobject.mk f)=K.deg X:=
 congrArg degreePart (K.weight.size_mk f)
lemma deg_image (f:X ⟶ Y):
  K.deg (imageSubobject f)=K.deg X-K.deg (kernel f):=by
 apply eq_sub_of_add_eq'
 exact congrArg degreePart (K.weight.len_kernel_add_rk f)
lemma epi_of_deg (f:X ⟶ Y) (e:Epi (K.η.map f))
  (h:K.deg Y≤K.deg (imageSubobject f)):Epi f:=by
 rw [Preadditive.epi_iff_isZero_cokernel]
 apply isZero_of_deg
 · exact ((Preadditive.epi_iff_isZero_cokernel _).mp e).of_iso (PreservesCokernel.iso ..)
 · have e':K.deg (imageSubobject f)+K.deg (cokernel f)=K.deg Y:=
    congrArg degreePart (K.weight.rk_add_len_cokernel f)
   simpa using e'.le.trans h
lemma torsion_size (h:IsZero (K.η.obj X)):
  IsSize (fun U:Subobject X => K.deg U) where
 bot:=congrArg degreePart (K.weight.size_bot X)
 strictMono:=by
  have z (U:Subobject X):K.rank U=0:=
   rank_zero.mpr (h.of_mono (K.η.map U.arrow))
  intro U V huv
  exact lt_of_not_ge fun hn =>
   huv.ne (K.weight.eq_of_le_of_size_le K.faithful huv.le
    (weight_le.mpr (.inr ⟨(z V).trans (z U).symm,hn⟩)) Contravariant.AddLECancellable)
 modular U V:=congrArg degreePart (K.weight.size_inf_add_size_sup U V)
def Bundle (X:K.C):Prop:=P2.H.ArithAux.bundle K.η X
lemma Bundle.sub_zero (hY:Bundle Y) (f:X ⟶ Y) [Mono f] (h:IsZero (K.η.obj X)):
  IsZero X:=by
 let i:=Subobject.underlyingIso f
 exact (hY (.mk f) (h.of_iso (K.η.mapIso i))).of_iso i.symm
lemma Bundle.sub (hY:Bundle Y) (f:X ⟶ Y) [Mono f]:Bundle X:=
 fun U h => hY.sub_zero (U.arrow ≫ f) h
lemma Bundle.mono (hX:Bundle X) (f:X ⟶ Y) (hf:Mono (K.η.map f)):Mono f:=
 (Preadditive.mono_iff_isZero_kernel _).mpr (hX.sub_zero (kernel.ι f)
  (((Preadditive.mono_iff_isZero_kernel _).mp hf).of_iso (PreservesKernel.iso ..)))
lemma Bundle.map_zero (hY:Bundle Y) {f:X ⟶ Y} (h:K.η.map f=0):f=0:=by
 have h₁:K.η.map (image.ι f)=0:=by
  rw [← cancel_epi (K.η.map (factorThruImage f)), ← Functor.map_comp,image.fac,h,comp_zero]
 have h₂:IsZero (image f):=by
  apply hY.sub_zero (image.ι f)
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (K.η.map (image.ι f)),h₁]
  simp
 rw [← image.fac f,h₂.eq_of_src (image.ι f) 0,comp_zero]
lemma Bundle.greatest (hY:Bundle Y) (f:X ⟶ Y) (h:Mono (K.η.map f)):
  IsGreatest {U:Subobject X | IsZero (K.η.obj U)} (kernelSubobject f):=by
 constructor
 · exact ((Preadditive.mono_iff_isZero_kernel _).mp h).of_iso
    (K.η.mapIso (kernelSubobjectIso f) ≪≫ PreservesKernel.iso ..)
 · intro U hU
   rw [Subobject.le_kernel_iff]
   exact hY.map_zero (IsZero.eq_of_src hU ..)
end Seed
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Envelope
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  {s:Scheme D F}
namespace Seed
variable (K:Seed s)
variable {A B:Interval s}
lemma deg_bound (U:Subobject (K.j.obj A)):
  ↑(K.deg U)≤A.dg (U.fmap K.η):=by
 obtain ⟨B,p,f,hp,eq⟩:=K.span U.arrow
 have h:imageSubobject (K.j.map f)=U:=by
  rw [← eq,Subobject.image_comp_epi,imageSubobject_mono,Subobject.mk_arrow]
 rw [← h,deg_image,deg_j, ← deg_iso (PreservesKernel.iso K.j f),deg_j,
  Subobject.fmap_image]
 erw [K.η_j]
 exact Interval.split_bound f
lemma bundle_j (A:Interval s):Bundle (K.j.obj A):=by
 intro U h
 apply isZero_of_deg h
 have hb:U.fmap K.η=⊥:=by
  rw [Subobject.fmap_def,h.eq_of_src (K.η.map U.arrow) 0]
  simp
 have b:=K.deg_bound U
 rw [hb,Degree.bot] at b
 exact WithBot.coe_le_coe.mp b
lemma deg_bound_mk {X:K.C} (f:X ⟶ K.j.obj A) [Mono f]:
  ↑(K.deg X)≤A.dg (imageSubobject (K.η.map f)):=by
 rw [← Subobject.fmap_mk]
 have t:=K.deg_bound (Subobject.mk f)
 erw [deg_mk] at t
 exact t
lemma integral (f:K.j.obj A ⟶ K.j.obj B):A.Integral B (K.η.map f):=by
 let g:K.j.obj A ⟶ K.j.obj (A.add B):=
  K.j.map (A.bi B).inl+f ≫ K.j.map (A.bi B).inr
 have hg:K.η.map g=graphIncl (K.η.map f):=by
  unfold g
  rw [K.η.map_add,K.η.map_comp,η_j,η_j,
   Interval.generic_bi_inl,Interval.generic_bi_inr]
  rw [graphIncl,biprod.lift_eq,Category.id_comp]
 have:Mono g:=(K.bundle_j A).mono _ (by erw [hg]; infer_instance)
 rw [Interval.Integral,graphSub_eq_image]
 have t:=K.deg_bound_mk g
 erw [deg_j,Interval.coe_d,congrArg (fun u:A.g ⟶ (A.add B).g => imageSubobject u) hg] at t
 exact t
instance:K.j.Full where
 map_surjective {A B} f:=by
  let g:A ⟶ B:=⟨_,K.integral f⟩
  refine ⟨g,sub_eq_zero.mp ((K.bundle_j B).map_zero ?_)⟩
  rw [K.η.map_sub,η_j,sub_eq_zero]
lemma realize {u:Subobject A.g} (h:A.dg.Rat u):
  ∃ U:Subobject (K.j.obj A),U.fmap K.η=u∧K.deg U=A.dg.val u:=by
 haveI:=preserves_mono_of_preservesLimit K.j (A.inc h)
 refine ⟨Subobject.mk (K.j.map (A.inc h)), ?_, ?_⟩
 · rw [Subobject.fmap_mk]
   erw [η_j,Interval.generic_inc]
   exact (imageSubobject_mono _).trans (Subobject.mk_arrow _)
 · rw [deg_mk,deg_j,Interval.d_pre]
lemma realized (u:Subobject A.g) (r:ℝ):
  (∃ U:Subobject (K.j.obj A),U.fmap K.η=u∧r≤K.deg U) ↔ ↑r≤A.dg u:=by
 constructor
 · rintro ⟨U,rfl,h⟩
   exact (WithBot.coe_le_coe.mpr h).trans (K.deg_bound U)
 · rw [Degree.coe_le_iff]
   rintro ⟨hu,h⟩
   obtain ⟨U,e,e'⟩:=K.realize hu
   exact ⟨U,e,h.trans_eq e'.symm⟩
instance epi_quo {u:Subobject A.g} (h:A.dg.Rat u):
  Epi (K.j.map (A.quo h)):=by
 apply epi_of_deg
 · erw [η_j,Interval.generic_quo]
   exact inferInstanceAs (Epi u.proj)
 · rw [deg_j,deg_image,deg_j, ← deg_iso (PreservesKernel.iso K.j _),deg_j,
    Interval.d_kernel_quo]
private lemma descend {T X Y:K.C} (p:T ⟶ X) (q:T ⟶ Y) [Epi p] [Epi q]
  (b:Bundle Y) (h:kernelSubobject (K.η.map q)=kernelSubobject (K.η.map p)):
  ∃ f:X ⟶ Y,Epi f∧Mono (K.η.map f):=by
 have kz:kernel.ι p ≫ q=0:=by
  apply b.map_zero
  rw [K.η.map_comp, ← Subobject.image_le_kernel_iff,h,Subobject.image_le_kernel_iff]
  rw [← K.η.map_comp,kernel.condition,K.η.map_zero]
 set f:=Abelian.epiDesc p q kz
 have e:p ≫ f=q:=Abelian.comp_epiDesc ..
 refine ⟨f,epi_of_epi_fac e, ?_⟩
 rw [← Subobject.kernel_eq_bot_iff]
 apply Subobject.pull_injective (K.η.map p)
 rw [← Subobject.kernel_comp,Subobject.pull_bot]
 simpa only [← K.η.map_comp,e] using h
lemma saturate (X:K.C):
  ∃ (B:Interval s) (f:X ⟶ K.j.obj B),Epi f∧Mono (K.η.map f):=by
 obtain ⟨A,p,hp⟩:=K.cover X
 have h:A.dg.Rat (kernelSubobject (K.η.map p)):=by
  rw [← Subobject.fmap_kernel]
  exact Degree.rat_of_le (K.deg_bound _)
 refine ⟨_,K.descend p (K.j.map (A.quo h)) (K.bundle_j _) ?_⟩
 erw [congrArg (fun f:A.g ⟶ (A.suf h).g => kernelSubobject f) (K.η_j (A.quo h))]
 change kernelSubobject (kernelSubobject (K.η.map p)).proj=_
 rw [← Subobject.pull_bot,Subobject.pull_proj_bot]
lemma largest (X:K.C):
  ∃ U,IsGreatest {U:Subobject X | IsZero (K.η.obj U)} U:=by
 obtain ⟨B,f,-,h⟩:=K.saturate X
 exact ⟨_,(K.bundle_j B).greatest f h⟩
variable {K} {X Y:K.C}
lemma Bundle.exists_iso (b:Bundle X):
  ∃ A,Nonempty (X ≅ K.j.obj A):=by
 obtain ⟨A,f,hf,h⟩:=K.saturate X
 have:IsIso f:=(isIso_iff_mono_and_epi _).mpr ⟨b.mono f h,hf⟩
 exact ⟨A,⟨asIso f⟩⟩
lemma deg_push (f:X ⟶ Y) [Mono f] (U:Subobject X):
  K.deg (U.push f)=K.deg U:=
 congrArg degreePart (K.weight.size_push_of_mono f U)
lemma Bundle.bounded (b:Bundle X):
  ∃ r, ∀ U:Subobject X,K.deg U≤r:=by
 obtain ⟨A,⟨i⟩⟩:=b.exists_iso
 obtain ⟨r,hr⟩:=A.dg.bounded
 refine ⟨r,fun U => ?_⟩
 rw [← deg_push i.hom U, ← WithBot.coe_le_coe]
 exact (K.deg_bound _).trans (hr _)
lemma Bundle.usc (b:Bundle X) (r:ℝ):
  IsClosed {u | ∃ U:Subobject X,U.fmap K.η=u∧r≤K.deg U}:=by
 obtain ⟨A,⟨i⟩⟩:=b.exists_iso
 have e (u:Subobject (K.η.obj X)):
   (∃ U:Subobject X,U.fmap K.η=u∧r≤K.deg U) ↔
   ↑r≤A.dg (u.push (K.η.map i.hom)):=by
  rw [← K.realized]
  constructor
  · rintro ⟨U,rfl,h⟩
    exact ⟨U.push i.hom,Subobject.fmap_push .., by rwa [deg_push]⟩
  · rintro ⟨V,e,h⟩
    refine ⟨V.push i.inv, ?_,by rwa [deg_push]⟩
    rw [Subobject.fmap_push,e, ← Subobject.push_comp, ← K.η.map_comp,
     Iso.hom_inv_id,K.η.map_id,Subobject.push_id]
 simp only [e]
 exact (A.dg.closed r).preimage (continuous_push _)
def Neutral (X:K.C):Prop:=Bundle X∧K.deg X=0 ∧ ∀ U:Subobject X,K.deg U≤0
lemma Neutral.of_iso (i:X ≅ Y) (h:Neutral Y):Neutral X:=by
 refine ⟨h.1.sub i.hom,(deg_iso i).trans h.2.1,fun U => ?_⟩
 rw [← deg_push i.hom U]
 exact h.2.2 _
lemma neutral_j (K:Seed s) (A:Interval s):
  Neutral (K.j.obj A) ↔ A.d=0 ∧ ∀ u,A.dg u ≤ ↑(0:ℝ):=by
 rw [Neutral,deg_j,and_iff_right (K.bundle_j A),and_congr_right_iff]
 intro _
 constructor
 · intro h u
   by_cases hu:A.dg.Rat u
   · obtain ⟨U,_,e⟩:=K.realize hu
     rw [hu.ge_iff, ← e]
     exact h U
   · rw [not_not.mp hu]; exact bot_le
 · exact fun h U => WithBot.coe_le_coe.mp ((K.deg_bound U).trans (h _))
end Seed
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
namespace Scheme
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  (s:Scheme D F)
variable [MonoidalCategory G]
def Framed [F.LaxMonoidal]:Prop:=
 ∀ {X Y:R} (x:D.Mark X) (y:D.Mark Y),
  Frame (s.degree x) (s.degree y) (s.degree (D.mul x y))
   (leftCut F Y) (rightCut F X)
variable [SymmetricCategory G] [Linear ℚ G] [TensorExact G] [Length.Complete G]
  [Length.Multiplicative G] [F.Braided]
open P2.H Functor.LaxMonoidal
structure Interpret (s:Scheme D F) where
 category:FiberCat G
 structureOver:OverArith category
 fiber {X}:D.Mark X → category.Fiber (F.obj X)
variable {s}
abbrev Interpret.arith (m:s.Interpret):Arith:=
 m.structureOver.arith
abbrev Interpret.obj (m:s.Interpret) {X} (x:D.Mark X):m.arith.C:=
 ⟨_,m.fiber x⟩
structure Model (s:Scheme D F) extends s.Interpret where
 frameCompat:FrameCompat toInterpret.arith
 bundle_obj {X} (x:D.Mark X):Bundle (toInterpret.obj x)
 cutDegree_obj {X} (x:D.Mark X) (a:Cut (toInterpret.obj x)):
  cutDegree a=s.degree x a
 addIso {X Y} (x:D.Mark X) (y:D.Mark Y):
  toInterpret.obj x ⊞ toInterpret.obj y ≅ toInterpret.obj (D.add x y)
 generic_inl {X Y} (x:D.Mark X) (y:D.Mark Y):
  toInterpret.arith.η.map (biprod.inl ≫ (addIso x y).hom)=F.map biprod.inl
 generic_inr {X Y} (x:D.Mark X) (y:D.Mark Y):
  toInterpret.arith.η.map (biprod.inr ≫ (addIso x y).hom)=F.map biprod.inr
 mulIso {X Y} (x:D.Mark X) (y:D.Mark Y):
  @MonoidalCategoryStruct.tensorObj _ _ toInterpret.arith.iMonoidalCategoryC.toMonoidalCategoryStruct (toInterpret.obj x) (toInterpret.obj y) ≅ toInterpret.obj (D.mul x y)
 generic_mulIso {X Y} (x:D.Mark X) (y:D.Mark Y):
  @Functor.LaxMonoidal.μ _ _ _ _ _ _ toInterpret.arith.η toInterpret.arith.iBraided.toMonoidal.toLaxMonoidal (toInterpret.obj x) (toInterpret.obj y) ≫
   toInterpret.arith.η.map (mulIso x y).hom=μ F X Y
 oneIso : @MonoidalCategoryStruct.tensorUnit _ _ toInterpret.arith.iMonoidalCategoryC.toMonoidalCategoryStruct ≅ toInterpret.obj D.one
 generic_oneIso:
  @Functor.LaxMonoidal.ε _ _ _ _ _ _ toInterpret.arith.η toInterpret.arith.iBraided.toMonoidal.toLaxMonoidal ≫ toInterpret.arith.η.map oneIso.hom=ε F
 structural {X Y} {x:D.Mark X} {y:D.Mark Y} {i:X ≅ Y}:
  D.Structural x y i →
  ∃ e:toInterpret.obj x ≅ toInterpret.obj y,toInterpret.arith.η.map e.hom=F.map i.hom
 lift_iff {X Y} (x:D.Mark X) (y:D.Mark Y) (f:F.obj X ⟶ F.obj Y):
  (∃ g:toInterpret.obj x ⟶ toInterpret.obj y,toInterpret.arith.η.map g=f) ↔
  s.degree x ⊤ ≤ s.degree (D.add x y) (graphCut F f)
 exists_interval (B:toInterpret.arith.C) [Bundle B]:
  ∃ (X:R) (x:D.Mark X) (M:toInterpret.arith.C)
   (i:M ⟶ toInterpret.obj x) (q:M ⟶ B),
   Mono i∧Bundle (cokernel i)∧Epi q
noncomputable instance projection1659L98p1:BsdAux.TypeOf (@Model.frameCompat) := @Model.frameCompat
noncomputable instance projection1659L98p2:BsdAux.TypeOf (@Model.bundle_obj) := @Model.bundle_obj
namespace Model
variable (m:s.Model) {X:R} (x:D.Mark X)
lemma cutD_obj:cutD (m.obj x)=s.degree x:=by
 apply Degree.ext; funext a
 exact m.cutDegree_obj ..
lemma deg_obj:deg (m.obj x)=(s.degree x).val ⊤:=by
 rw [← cutD_top,m.cutD_obj]
lemma rational_obj (a:Cut (m.obj x)):
  Rational a ↔ (s.degree x).Rat a:=by
 rw [← cutD_rat,m.cutD_obj]
lemma cutDeg_obj (a:Cut (m.obj x)) (h:Rational a):
  cutDeg a=(s.degree x).val a:=by
 rw [← cutD_val h,m.cutD_obj]
end Model
end Scheme
end BSD.H.Bundles
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Flat Filter Mat Real
open scoped Topology ENNReal Classical
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open Plane Item Finset
private lemma collect {E F:Type*} [SemilatticeSup E] [OrderBot E]
  [SemilatticeSup F] [OrderBot F] (f:E → F) (bot:f ⊥=⊥)
  (join : ∀ x y,f (x⊔y)=f x⊔f y) {I:Type} [Fintype I] (g:I → E):
  f (univ.sup g)=univ.sup (fun i => f (g i)):=
 map_finset_sup (⟨⟨f,join⟩,bot⟩:SupBotHom E F) _ _
variable {e:Axis} {d:ℝ}
structure Tray (m:Hub J K) (e:Axis) (d:ℝ) (I:Type) where
 shape:Shape J
 r:Probe m e d shape
 items:I → Item r
section
variable {G H:Type} [Fintype G] [Fintype H]
variable (X:Tray m e d G) (Y:Tray m e d H)
private def pile (a:G → ℝ):Item X.r:=univ.sup fun i => resize (a i) (X.items i)
private def tab (a):=(pile X a).worth
private abbrev both:Tray m e d (G×H):=
 ⟨_,X.r.ten Y.r,fun i => (X.items i.1).ten (Y.items i.2)⟩
private lemma pile_mono:Monotone (pile X):=
 fun _ _ h => sup_mono_fun fun i _ => resize_mono _ (h i)
private lemma pile_sup (a b):pile X (a⊔b)=pile X a⊔pile X b:=by
 unfold pile
 rw [← sup_sup]
 exact congrArg _ (funext fun _ => (resize_mono _).map_sup _ _)
private lemma tab_stack:Stack (tab X) where
 mono:=Item.mono.comp (pile_mono X)
 clip a:=by
  have z:pile X 0=⊥:=by simp [pile]
  rw [tab,pile_sup,z,sup_bot_eq]; rfl
 hom a c hc:=by
  have k:pile X (c•a)=resize c (pile X a):=by
   rw [pile,pile,collect (resize c) (resize_bot _) (fun _ _ => resize_sup ..)]
   exact congrArg _ (funext fun _ => (resize_mul _ hc _).symm)
  rw [tab,tab,k,worth_resize _ hc]
 submod a b:=by
  unfold tab; rw [pile_sup]
  exact Item.submod _ _ (pile_mono X inf_le_left) (pile_mono X inf_le_right)
private lemma tab_pair (a:G → ℝ) {b:H → ℝ} (hb:0≤b):
  tab (both X Y) (fun k => a k.1*b k.2)=tab X a*tab Y b:=by
 have k:pile (both X Y) (fun k => a k.1*b k.2)=(pile X a).ten (pile Y b):=by
  have e (p:Item X.r):=collect p.ten p.ten_bot (p.ten_sup) (fun i => resize (b i) (Y.items i))
  unfold pile
  conv_rhs =>
   rw [show Item.ten (univ.sup _) _=_ from collect (fun p => Item.ten p _)
    (bot_ten _) (fun _ _ => Item.sup_ten ..) _]
  simp_rw [e]
  simp only [both,scale_product _ _ (hb _)]
  exact eq_of_forall_ge_iff fun _ => by simp
 rw [tab,tab,tab,k,worth_ten]
private lemma tab_via {f} (h:X.r.toTester.EqualVia Y.r.toTester f)
  (v:H ≃ G) (e : ∀ i,act f (X.items (v i)).val=(Y.items i).val)
  (a):tab X a=tab Y (a∘v):=by
 refine Item.via _ _ h ?_
 rw [pile,pile,collect Item.val Item.bot Item.sup,collect Item.val Item.bot Item.sup,
  collect (act f) (act_bot _) (act_sup _)]
 apply eq_of_forall_ge_iff
 intro z
 simp only [Finset.sup_le_iff,mem_univ,forall_true_left]
 rw [← v.forall_congr_right]
 simp only [act_resize _ _ (e _),Function.comp_apply]
end
private def counter (m:Hub J K) (e:Axis) (d:ℝ):Bourse where
 Panel:=fun I _ => Tray m e d I
 price:=tab
 pair:=both
 stack:=tab_stack
 factor:=tab_pair
 rotate X Y:=tab_via (both X Y) (both Y X)
  (Tester.swap X.r.toTester Y.r.toTester) (Equiv.prodComm ..)
  (fun i => ten_swap (X.items i.2).val (Y.items i.1).val)
 assoc X Y Z:=tab_via (both (both X Y) Z) (both X (both Y Z))
  (Tester.assoc X.r.toTester Y.r.toTester Z.r.toTester) (Equiv.prodAssoc ..).symm
  (fun i => ten_assoc (X.items i.1).val (Y.items i.2.1).val (Z.items i.2.2).val)
section
variable {I:Type} [Fintype I]
private abbrev focus (X:Tray m e d I) (a:I → ℝ):
  Tray m e d I:=⟨_,X.r,fun i => resize (a i) (X.items i)⟩
private lemma focused (X:Tray m e d I) {a} (ha:0≤a) (x):
  tab (focus X a) x=tab X (a*x):=by
 suffices pile (focus X a) x=pile X (a*x) from congrArg worth this
 unfold pile
 refine congrArg _ (funext fun i => (resize_mul' _ (ha i) _).trans ?_)
 rw [mul_comm,Pi.mul_apply]
end
private lemma slice (X Y:Tray m e d Bool) (p:Profile (tab X∘flag))
  (q:Profile (tab Y∘flag)) (c):
  Slice (tab X∘flag) (tab Y∘flag) c (fun u v => tab (both X Y) (slate c u v)):=by
 apply (counter m e d).slice X Y p q
 intro a b ha hb
 refine ⟨focus X a,focus Y b,focused X ha,focused Y hb, ?_⟩
 intro x
 suffices pile (both (focus X a) (focus Y b)) x=pile (both X Y)
   (fun k => a k.1*b k.2*x k) from congrArg worth this
 simp only [pile,both,focus,scale_product _ _ (hb _),
  resize_mul' _ (mul_nonneg (ha _) (hb _)),mul_comm _ (x _)]
variable {r:Probe m e d A} {s:Probe m e d B}
structure Contract (r:Probe m e d A) where
 num:Item r
 base:Item r
 unit:base.worth=1
namespace Contract
variable (X:Contract r) (Y:Contract s)
abbrev ten:Contract (r.ten s):=
 ⟨X.num.ten Y.num,X.base.ten Y.base,by rw [worth_ten,X.unit,Y.unit,one_mul]⟩
def bundle (c):=X.num⊔resize c X.base
def fee (c):=(X.bundle c).worth
private abbrev drawer:Tray m e d Bool:=
 ⟨_,r,fun i => if i then X.base else X.num⟩
private lemma two (a):
  tab X.drawer a=(resize (a false) X.num⊔resize (a true) X.base).worth:=by
 rw [tab,pile,show univ=({false,true}:Finset Bool) from by decide]
 simp [drawer]
private lemma fee_eq:X.fee=tab X.drawer∘flag:=by
 ext; simp [fee,bundle,two,flag]
lemma profile:Profile X.fee:=by
 rw [X.fee_eq]
 exact (tab_stack _).profile (by simp [two,X.unit])
lemma slice (c):
  ∃ H,Slice X.fee Y.fee c H∧(X.ten Y).fee c=H 0 0:=by
 have p:=X.profile
 have q:=Y.profile
 rw [fee_eq] at p q
 rw [X.fee_eq,Y.fee_eq]
 refine ⟨_,Exchange.slice _ _ p q c, ?_⟩
 rw [tab,pile,show univ=({(false,false),(false,true),(true,false),(true,true)}:
  Finset (Bool×Bool)) by decide]
 simp [slate,fee,bundle,both,drawer,ten]
end Contract
end CurveBSD.BSD.H.Row.Exchange
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Flat Filter Mat Real
open scoped Topology ENNReal Classical
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open MeasureTheory Plane Item
variable {e:Axis} {d p:ℝ} {r:Probe m e d A} {s:Probe m e d B}
namespace Contract
variable {X X' X'':Contract r} {Y:Contract s}
variable {t:Probe m e d C}
def credit (X:Contract r) (p):=moment p X.fee
def Covers (X:Contract r) (p):=Integrable (payout p X.fee)
def Liquid (X:Contract r) := ∀ {p},1<p → X.Covers p
lemma nonneg (X:Contract r) (hp:1<p):0≤X.credit p:=
 integral_nonneg (X.profile.payout_nonneg hp)
lemma lower (hp:1<p) (hX:X.Covers p):
  X.num.worth^p≤X.credit p:=by
 rw [show X.num.worth=X.fee 0 by simp [fee,bundle]]
 exact X.profile.lower hp hX
lemma submul (hp:1<p) (hX:X.Covers p) (hY:Y.Covers p):
  (X.ten Y).Covers p∧(X.ten Y).credit p≤X.credit p*Y.credit p:=
 X.profile.submul Y.profile (X.ten Y).profile hp hX hY (fun c _ => X.slice Y c)
lemma Liquid.ten (hX:X.Liquid) (hY:Y.Liquid):(X.ten Y).Liquid:=
 fun hp => (submul hp (hX hp) (hY hp)).1
lemma mono (hp:1<p) (hX:X.Covers p)
  (e:X'.base=X.base) (h:X'.num≤X.num):
  X'.Covers p∧X'.credit p≤X.credit p:=
 X'.profile.mono_moment hp hX (fun _ _ => Item.mono (sup_le_sup h (by rw [e])))
lemma Liquid.mono (hX:X.Liquid) (e:X'.base=X.base) (h:X'.num≤X.num):
  X'.Liquid:=
 fun hp => (Contract.mono hp (hX hp) e h).1
lemma subadd (hp:1<p) (hX:X.Covers p) (hX':X'.Covers p)
  (e:X.base=X'.base) (e':X.base=X''.base)
  (h:X''.num≤X.num⊔X'.num):
  X''.Covers p∧X''.credit p≤X.credit p+X'.credit p:=by
 have sub (c:ℝ) (hc:0≤c):
   X''.fee c-c≤(X.fee c-c)+(X'.fee c-c):=by
  have k:=(X.bundle c).submod (X'.bundle c) (z:=resize c X.base)
   le_sup_right (by rw [e]; exact le_sup_right)
  rw [worth_resize _ hc,X.unit,mul_one] at k
  have u:X''.bundle c≤X.bundle c⊔X'.bundle c:=
   sup_le (h.trans (sup_le_sup le_sup_left le_sup_left))
    ((by rw [← e']; exact le_sup_right:_≤X.bundle c).trans le_sup_left)
  unfold fee; linarith [Item.mono u]
 have bd:payout p X''.fee≤payout p X.fee+payout p X'.fee:=by
  intro x
  simp only [Pi.add_apply,payout,premium_eq, ← mul_add]
  exact mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left (sub _ (exp_pos _).le) (exp_pos _).le) (ticket_pos hp _).le
 have i:=Integrable.add hX hX'
 have j:=X''.profile.integrate hp i bd
 exact ⟨j,(integral_mono j i bd).trans_eq (integral_add hX hX')⟩
lemma Liquid.merge (hX:X.Liquid) (hX':X'.Liquid)
  (e:X.base=X'.base) (e':X.base=X''.base)
  (h:X''.num≤X.num⊔X'.num):X''.Liquid:=
 fun hp => (subadd hp (hX hp) (hX' hp) e e' h).1
lemma premium_rule (X:Contract r) (x):
  premium X.fee x=(X.base⊔resize (exp x) X.num).worth-1:=by
 rw [premium,fee,bundle, ← worth_resize _ (exp_pos _).le,resize_sup,
   resize_mul _ (exp_pos _).le, ← exp_add,add_neg_cancel,exp_zero,resize_one,sup_comm]
lemma scaled (hX:X.Covers p) (e:X'.base=X.base)
  (t:ℝ) (h:X'.num=resize (exp t) X.num):
  X'.Covers p∧X'.credit p=exp (p*t)*X.credit p:=
 moment_shift hX _ fun x => by
  rw [premium_rule,premium_rule,e,h,resize_mul _ (exp_pos _).le,exp_add]
lemma empty (p:ℝ) (h:X.num=⊥):X.Covers p∧X.credit p=0:=by
 have k:payout p X.fee=0:=by
  ext; simp [payout,premium_rule,h,X.unit]
 simp [Covers,credit,moment,k]
lemma flat (hp:1<p) (h:X.num=X.base):X.Covers p∧X.credit p=1:=by
 have k:X.fee=max 1:=by
  ext c
  have e:=(resize_mono X.base).map_sup 1 c
  rw [resize_one] at e
  rw [fee,bundle,h, ← e,worth_resize _ (le_max_of_le_left zero_le_one),X.unit,mul_one]
 rw [Covers,credit,k]
 simpa using moment_flat hp (zero_le_one (α:=ℝ))
lemma liquid_flat (h:X.num=X.base):X.Liquid:=fun hp => (flat hp h).1
abbrev par (X:Contract r):Contract r:=⟨X.base,X.base,X.unit⟩
private lemma fee_via {f} (h:r.toTester.EqualVia s.toTester f)
  (a:act f X.num.val=Y.num.val) (b:act f X.base.val=Y.base.val):
  X.fee=Y.fee:=by
 ext c
 refine Item.via _ _ h ?_
 simp only [bundle,Item.sup,act_sup,a,X.base.act_resize Y.base b]
section
variable (X Y) (Z:Contract t)
lemma swap:(X.ten Y).credit p=(Y.ten X).credit p:=
 congrArg (moment p) (fee_via (X:=X.ten Y) (Y:=Y.ten X) (Tester.swap r.toTester s.toTester)
  (ten_swap X.num.val _) (ten_swap X.base.val _))
lemma assoc:((X.ten Y).ten Z).credit p=(X.ten (Y.ten Z)).credit p:=
 congrArg (moment p) (fee_via (X:= (X.ten Y).ten Z) (Y:=X.ten (Y.ten Z))
  (Tester.assoc r.toTester s.toTester t.toTester)
  (ten_assoc X.num.val _ _) (ten_assoc X.base.val _ _))
lemma ten_flat (h:X.num=X.base):(X.ten Y).credit p=Y.credit p:=by
 have k:(X.ten Y).fee=Y.fee:=by
  ext c
  change (X.num.ten Y.num⊔resize c (X.base.ten Y.base)).worth=_
  rw [h, ← ten_resize, ← Item.ten_sup,worth_ten,X.unit,one_mul]
  rfl
 rw [credit,k]; rfl
end
abbrev diag (X X':Contract r):Contract r.double:=
 ⟨X.num.diag X'.num,X.base.diag X'.base,
  by linarith [worth_diag X.base X'.base,X.unit,X'.unit]⟩
lemma diagonal (hX:X.Covers p) (hX':X'.Covers p):
  (X.diag X').Covers p ∧
   (X.diag X').credit p=(X.credit p+X'.credit p)/2:=by
 have k c:2*(X.diag X').fee c=X.fee c+X'.fee c:=by
  simp [fee,bundle,diag,resize_diag,diag_sup,worth_diag]
 have eq:payout p (X.diag X').fee=fun x => (payout p X.fee x+payout p X'.fee x)/2:=by
  ext x; unfold payout premium
  linear_combination ticket p x*exp x/2*k (exp (-x))
 rw [Covers,credit,moment,eq,integral_div,integral_add hX hX']
 exact ⟨(Integrable.add hX hX').div_const _,rfl⟩
lemma Liquid.diag (hX:X.Liquid) (hX':X'.Liquid):(X.diag X').Liquid:=
 fun hp => (diagonal (hX hp) (hX' hp)).1
lemma triangle_ten (hp:1<p) {W:Contract r.double}
  (h:Item.Tri W.num X.num X'.num) (b:Item.Tri W.base X.base X'.base)
  (hW:W.Covers p) (hX:X.Covers p) (hX':X'.Covers p) (hY:Y.Covers p):
  (X.ten Y).credit p+(X'.ten Y).credit p≤2*(W.ten Y).credit p:=by
 have k c:(X.ten Y).fee c+(X'.ten Y).fee c≤2*(W.ten Y).fee c:=by
  change _≤2*((W.num.ten Y.num)⊔resize c (W.base.ten Y.base)).worth
  rw [worth_distribute,distribute_sup,distribute_resize]
  exact ((h.ten Y.num).sup ((b.ten Y.base).resize c)).worth
 have iw:=(submul hp hW hY).1
 have ix:=(submul hp hX hY).1
 have ix':=(submul hp hX' hY).1
 unfold credit moment
 rw [← integral_add ix ix', ← integral_const_mul]
 refine integral_mono (Integrable.add ix ix') (Integrable.const_mul iw _) fun x => ?_
 dsimp only [payout,premium]
 have u:=ticket_pos hp x
 linear_combination ticket p x*exp x*k (exp (-x))
end Contract
end CurveBSD.BSD.H.Row.Exchange
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Flat Filter Mat Real
open scoped Topology ENNReal Classical
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open MeasureTheory Plane Item
variable {e:Axis} {d p:ℝ} {r:Probe m e d A} {s:Probe m e d B}
namespace Contract
variable {X:Contract r} {Y:Contract s}
variable {u a b:ℝ}
def Ceiling (X:Contract r) (u a:ℝ):Prop:=
 ∃ (r':Probe m e u A) (Y:Contract r'),
  r'.toTester.Climb r.toTester∧Y.num.val=X.num.val ∧
  Y.base.val=X.base.val∧Y.num.worth≤a
lemma Ceiling.ten (hx:X.Ceiling u a) (hy:Y.Ceiling u b):
  (X.ten Y).Ceiling u (a*b):=by
 obtain ⟨_,P,h,k,l,i⟩:=hx
 obtain ⟨_,Q,h',k',l',i'⟩:=hy
 refine ⟨_,P.ten Q,h.ten h',congrArg₂ Plane.ten k k',congrArg₂ Plane.ten l l',?_⟩
 exact (worth_ten _ _).trans_le
  (mul_le_mul i i' Q.num.nonneg (P.num.nonneg.trans i))
lemma Ceiling.par (hx:X.Ceiling u a):X.par.Ceiling u 1:=by
 obtain ⟨_,P,h,_,l,_⟩:=hx
 exact ⟨_,P.par,h,l,l,P.unit.le⟩
lemma Ceiling.bound (hx:X.Ceiling u a) (hp:1<p) (he:d/u=p) (x):
  premium X.fee x≤a*exp (p*x)/p:=by
 obtain ⟨r',X',h,num,base,ha⟩:=hx
 let q:=X.base⊔resize (exp x) X.num
 let q':=X'.base⊔resize (exp (p*x)) X'.num
 have pd:u*p=d:=by rw [← he]; field_simp [r'.hd.ne']
 have k:q'.val=q.val:=by
  simp only [q,q',Item.sup,resize_pos _ (exp_pos _),num,base,log_exp,← mul_assoc,pd]
 have g:q.worth^p≤q'.worth:=by
  rw [worth,worth, ← he,ENNReal.toReal_rpow, ← k]
  exact ENNReal.toReal_mono q'.fin (Probe.climb h q'.val)
 have g':=X'.base.submod (resize (exp (p*x)) X'.num) bot_le bot_le
 rw [worth_bot,add_zero,X'.unit,worth_resize _ (exp_pos _).le] at g'
 have v:=one_add_mul_self_le_rpow_one_add
  (show -1≤q.worth-1 by linarith [q.nonneg]) hp.le
 rw [add_sub_cancel] at v
 rw [premium_rule,le_div_iff₀ (by linarith)]
 linarith [v.trans (g.trans g'),mul_le_mul_of_nonneg_left ha (exp_pos (p*x)).le]
lemma liquid (h : ∀ p:ℝ,1<p → ∃ a,X.Ceiling (d/p) a):X.Liquid:=by
 apply X.profile.funded
 intro p hp
 obtain ⟨a,ha⟩:=h p hp
 exact ⟨a/p,fun x => (ha.bound hp (by field_simp [r.hd.ne']) x).trans_eq (by ring)⟩
private structure Bundle (m:Hub J K) (e:Axis) (d:ℝ) where
 shape:Shape J
 probe:Probe m e d shape
 x:Contract probe
private def prefixPower (X:Contract r):ℕ → Bundle m e d
 | 0 => ⟨_,_,X.par⟩
 | n+1 => ⟨_,_,X.ten (prefixPower X n).x⟩
private def suffixPower (Y:Contract s):ℕ → Bundle m e d
 | 0 => ⟨_,_,Y.par⟩
 | n+1 => ⟨_,_,(suffixPower Y n).x.ten Y⟩
private lemma pre_liquid (hX:X.Liquid) (k):(prefixPower X k).x.Liquid:=by
 induction k with
 | zero => rw [prefixPower]; exact liquid_flat rfl
 | succ k ih => rw [prefixPower]; exact hX.ten ih
private lemma post_liquid (hX:X.Liquid) (k):(suffixPower X k).x.Liquid:=by
 induction k with
 | zero => rw [suffixPower]; exact liquid_flat rfl
 | succ k ih => rw [suffixPower]; exact ih.ten hX
private lemma envelope (hp:1<p) (he:d/u=p) (ha:0<a)
  (hX:X.Liquid) (h:X.Ceiling u a):
  ∃ L:ℝ,0≤L ∧ ∀ j:ℕ,(suffixPower X j).x.credit p≤(L*j+8)*a^j:=by
 obtain ⟨L,l,k⟩:=linear_envelope hp ha X.credit (fun _ => X.nonneg)
 refine ⟨L,l,fun j =>
  k j _ (suffixPower X j).x.profile (post_liquid hX j) (fun q hq => ?_) ?_⟩
 · change (suffixPower X j).x.credit q≤_
   induction j with
   | zero =>
     rw [pow_zero,suffixPower]
     exact (flat hq rfl).2.le
   | succ j ih =>
     rw [pow_succ,suffixPower]
     exact (submul hq (post_liquid hX j hq) (hX hq)).2.trans
      (mul_le_mul_of_nonneg_right ih (X.nonneg hq))
 · have hy:(suffixPower X j).x.Ceiling u (a^j):=by
    induction j with
    | zero => rw [pow_zero,suffixPower]; exact h.par
    | succ j ih => rw [pow_succ,suffixPower]; exact ih.ten h
   exact hy.bound hp he
private lemma rotate {t:Probe m e d C}
  (X:Contract r) (Y:Contract s) (Z:Contract t):
  (X.ten (Y.ten Z)).credit p=(Y.ten (Z.ten X)).credit p:=by
 rw [swap,assoc]
private lemma prefix_lower (hp:1<p) {U V:Contract r} {T:Contract r.double}
  (hU:U.Liquid) (hV:V.Liquid) (hT:T.Liquid)
  (h:Item.Tri T.num U.num V.num) (b:Item.Tri T.base U.base V.base)
  (k:ℕ) (hY:Y.Liquid):
  ((U.num.worth^p+V.num.worth^p)/2)^k*Y.num.worth^p ≤
   ((prefixPower T k).x.ten Y).credit p:=by
 induction k generalizing B with
 | zero =>
   rw [prefixPower,ten_flat _ _ rfl,pow_zero,one_mul]
   exact lower hp (hY hp)
 | succ k ih =>
   rw [prefixPower]
   change _≤((T.ten (prefixPower T k).x).ten Y).credit _
   rw [assoc]
   have z:=triangle_ten hp h b (hT hp) (hU hp) (hV hp)
    ((Liquid.ten (pre_liquid hT k) hY) hp)
   rw [rotate U,rotate V] at z
   have w:=(add_le_add (ih (hY.ten hU)) (ih (hY.ten hV))).trans z
   rw [← div_le_iff₀' (by norm_num:(0:ℝ)<2)] at w
   apply le_trans _ w
   have g (W:Contract r):(Y.ten W).num.worth^p=Y.num.worth^p*W.num.worth^p:=by
    simp [ten,worth_ten,mul_rpow Y.num.nonneg W.num.nonneg]
   rw [g,g,pow_succ]
   exact le_of_eq (by ring)
private lemma split (hp:1<p) {T W G:Contract r}
  (hW:W.Liquid) (hG:G.Liquid)
  (split:T.num≤W.num⊔G.num) (e:W.base=G.base) (e':W.base=T.base)
  (hY:Y.Liquid):
  (T.ten Y).credit p≤(W.ten Y).credit p+G.credit p*Y.credit p:=by
 obtain ⟨i,k⟩:=submul hp (hG hp) (hY hp)
 apply le_trans _ (add_le_add le_rfl k)
 refine (subadd hp (hW.ten hY hp) i (congrArg (fun x => x.ten Y.base) e)
  (congrArg (fun x => x.ten Y.base) e') ?_).2
 simpa [ten] using Item.ten_le split (le_refl Y.num)
lemma pressure (hp:1<p) (he:d/u=p)
  {U V:Contract r} {T W G:Contract r.double}
  (hU:U.Liquid) (hV:V.Liquid)
  (hW:W.Liquid) (hG:G.Liquid)
  (dec:T.num≤W.num⊔G.num) (e:W.base=G.base) (e':W.base=T.base)
  (h:Item.Tri T.num U.num V.num) (b:Item.Tri T.base U.base V.base)
  (ha:0<a) (ceil:W.Ceiling u a):
  (U.num.worth^p+V.num.worth^p)/2≤a+G.credit p:=by
 have hT:T.Liquid:=hW.merge hG e e' dec
 obtain ⟨L,l,seed⟩:=envelope hp he ha hW ceil
 refine amplify ha (G.nonneg hp) l
  (fun k j => ((prefixPower T k).x.ten (suffixPower W j).x).credit p)
  (fun k => ?_) (fun j => ?_) (fun k j => ?_)
 · have lo:=prefix_lower hp hU hV hT h b k (post_liquid hW 0)
   have q:(suffixPower W 0).x.num.worth=1:=by rw [suffixPower]; exact W.unit
   rwa [q,one_rpow,mul_one] at lo
 · rw [prefixPower,ten_flat _ _ rfl]
   exact seed j
 · have z:=split hp hW hG dec e e'
    (Liquid.ten (pre_liquid hT k) (post_liquid hW j))
   rw [← assoc T,rotate W] at z
   rw [prefixPower,suffixPower]
   exact z
end Contract
end CurveBSD.BSD.H.Row.Exchange
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory Filter Count
open scoped ENNReal
namespace Count.Reduced
variable {σ:Scale} {I J:Index} {G:ℕ → Type} [∀ n,AddCommGroup (G n)]
lemma mk_eq_zero {x}:mk σ I G x=0 ↔ cost σ x=0:=by
 rw [← map_zero (mk σ I G),mk_eq_mk,sub_zero]
lemma reindex_mk (p : ∀ n,J n → I n) (x):
  reindex p (mk σ I G x)=mk σ J G (fun n i => x n (p n i)):=rfl
@[simp] theorem charge_eq_zero {x:Reduced σ I G}:charge x=0 ↔ x=0:=by
 obtain ⟨x,rfl⟩:=mk_surj x
 exact mk_eq_zero.symm
@[simp] theorem charge_zero:charge (0:Reduced σ I G)=0:=charge_eq_zero.mpr rfl
@[simp] theorem charge_neg (x:Reduced σ I G):charge (-x)=charge x:=by
 obtain ⟨x,rfl⟩:=mk_surj x
 rw [← map_neg]
 exact cost_neg ..
lemma charge_reindex_le (x:Reduced σ I G) (p : ∀ n,J n → I n):
  charge (reindex (J:=J) p x)≤charge x:=by
 obtain ⟨x,rfl⟩:=mk_surj x
 exact cost_reindex_le ..
end Count.Reduced
namespace CountCat
open Reduced
variable {σ:Scale} {X Y Z:CountCat σ} {I J:Index}
abbrev index (X:CountCat σ):Index where
 val:=X
 fintype _:=Fintype.ofFinite _
def universal (X:CountCat σ):X.Test X.index:=
 X.test _ (fun _ x => x)
lemma charge_le_weight (x:X.Test I):charge x≤X.weight:=by
 obtain ⟨x,rfl⟩:=mk_surj x
 apply rate_mono
 exact Eventually.of_forall fun _ => Set.ncard_le_card _
lemma charge_ne_top (x:X.Test I):charge x ≠ ∞ :=
 ne_top_of_le_ne_top X.bounded (charge_le_weight x)
lemma charge_universal (X:CountCat σ):charge X.universal=X.weight:=by
 change Count.cost σ (fun n (x:X n) => x)=_
 simp [Count.cost,weight]
lemma hom_ext_universal {u v:X ⟶ Y}
  (h:app X.index u X.universal=app X.index v X.universal):u=v:=by
 apply hom_ext
 intro I x
 obtain ⟨x,rfl⟩:=mk_surj x
 change app I u (reindex x X.universal)=app I v (reindex x X.universal)
 rw [← naturality,h,naturality]
def Rep (u:X ⟶ Y) (f : ∀ n,X n → Y n):Prop:=
 app X.index u X.universal=Y.test X.index f
lemma exists_rep (u:X ⟶ Y) : ∃ f,Rep u f:=by
 obtain ⟨f,h⟩:=mk_surj (app X.index u X.universal)
 exact ⟨f,h.symm⟩
namespace Rep
variable {u v:X ⟶ Y} {f g : ∀ n,X n → Y n}
lemma app_test (h:Rep u f) (x : ∀ n,I n → X n):
  app I u (X.test I x)=Y.test I (fun n i => f n (x n i)):=by
 change app I u (reindex x X.universal)=_
 unfold Rep at h
 rw [← naturality,h]; rfl
lemma eq_iff (h:Rep u f) (k:Rep v g):
  u=v ↔ Count.cost σ (f-g)=0:=by
 unfold Rep at *
 rw [←mk_eq_mk (I:=X.index), ← h, ← k]
 exact ⟨fun e => by rw [e],hom_ext_universal⟩
lemma congr (h:Rep u f) (k:Count.cost σ (f-g)=0):Rep u g:=
 h.trans ((mk_eq_mk ..).mpr k)
lemma comp {v:Y ⟶ Z} {g} (h:Rep u f) (k:Rep v g):
  Rep (u ≫ v) (fun n => g n∘f n):=by
 unfold Rep at h ⊢
 rw [app_comp,h]
 exact k.app_test _
lemma add (h:Rep u f) (k:Rep v g):Rep (u+v) (f+g):=by
 unfold Rep at *
 rw [app_add,h,k,map_add]
lemma sub (h:Rep u f) (k:Rep v g):Rep (u-v) (f-g):=by
 unfold Rep at *
 rw [app_sub,h,k,map_sub]
lemma id:Rep (𝟙 X) (fun _ x => x):=rfl
lemma zero:Rep (0:X ⟶ Y) 0:=by rw [Rep,app_zero,map_zero]
end Rep
lemma charge_app_le (u:X ⟶ Y) (x:X.Test I):charge (app I u x)≤charge x:=by
 obtain ⟨f,h⟩:=exists_rep u
 obtain ⟨x,rfl⟩:=mk_surj x
 rw [h.app_test]
 exact cost_map_le ..
lemma weight_mono_retract (u:X ⟶ Y) (v:Y ⟶ X) (h:u ≫ v=𝟙 X):
  X.weight≤Y.weight:=by
 rw [← charge_universal]
 conv_lhs => rw [← app_id X.index X.universal, ← h,app_comp]
 exact (charge_app_le ..).trans (charge_le_weight _)
end CountCat
namespace Count
open Reduced
variable {A B:ℕ → Type} [∀ n,AddCommGroup (A n)] [∀ n,AddCommGroup (B n)]
 {σ:Scale}
def AlmostAdd (σ:Scale) (f : ∀ n,A n → B n):Prop:=
 cost σ (fun n (z:A n×A n) => f n (z.1+z.2)-(f n z.1+f n z.2))=0
lemma AlmostAdd.of_eventually {f : ∀ n,A n → B n}
  (h : ∀ᶠ n in σ.f, ∀ x y,f n (x+y)=f n x+f n y):AlmostAdd σ f:=by
 unfold AlmostAdd
 refine (cost_congr ?_).trans (cost_zero σ)
 exact h.mono fun _ hn => funext fun z => sub_eq_zero.mpr (hn ..)
variable [∀ n,Finite (A n)] {f : ∀ n,A n → B n} {I:Index}
def AlmostAdd.additive (h:AlmostAdd σ f):
  (∀ n,I n → A n) →+ Reduced σ I B where
 toFun x:=mk σ I B (fun n i => f n (x n i))
 map_zero':=mk_eq_zero.mpr (cost_const σ I (fun n => f n 0))
 map_add' x y:=by
  rw [← map_add,mk_eq_mk]
  exact le_antisymm ((cost_reindex_le σ
   (fun n (z:A n×A n) => f n (z.1+z.2)-(f n z.1+f n z.2))
   (fun n i => (x n i,y n i))).trans h.le) zero_le
def AlmostAdd.reduced (h:AlmostAdd σ f) (I:Index):
  Reduced σ I A →+ Reduced σ I B:=
 QuotientAddGroup.lift _ h.additive (fun x hx =>
  mk_eq_zero.mpr (le_antisymm ((cost_map_le σ x f).trans hx.le) zero_le))
end Count
namespace CountCat
open Reduced
variable {σ:Scale} {X Y:CountCat σ}
def byRep (X Y:CountCat σ) (f : ∀ n,X n → Y n):X ⟶ Y:=by
 classical
 exact if h:AlmostAdd σ f then mkHom h.reduced
  (fun I J p x => by obtain ⟨x,rfl⟩:=mk_surj x; rfl) else 0
variable {f : ∀ n,X n → Y n}
lemma rep_byRep (h:AlmostAdd σ f):Rep (byRep X Y f) f:=by
 rw [byRep,dite_eq_left h]; rfl
lemma Rep.almostAdd {u:X ⟶ Y} (h:Rep u f):AlmostAdd σ f:=by
 let I:Index:={
  val n:=X n×X n
  fintype _:=Fintype.ofFinite _
 }
 let x : ∀ n,I n → X n:=fun _ => Prod.fst
 let y : ∀ n,I n → X n:=fun _ => Prod.snd
 change Count.cost σ ((fun n i => f n ((x+y) n i)) -
  ((fun n i => f n (x n i))+(fun n i => f n (y n i))))=0
 rw [← mk_eq_mk,map_add, ← h.app_test, ← h.app_test, ← h.app_test,map_add,map_add]
lemma almostAdd_iff:AlmostAdd σ f ↔ ∃ u:X ⟶ Y,Rep u f:=
 ⟨fun h => ⟨_,rep_byRep h⟩,fun ⟨_,h⟩ => h.almostAdd⟩
def ofAdd (X Y:CountCat σ) (f : ∀ n,X n →+ Y n):X ⟶ Y:=
 byRep X Y (fun n => f n)
lemma rep_ofAdd (f : ∀ n,X n →+ Y n):
  Rep (ofAdd X Y f) (fun n => f n):=
 rep_byRep (.of_eventually (Eventually.of_forall fun _ => map_add _))
end CurveBSD.BSD.P2.CountCat
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits Filter Topology
namespace BSD.P2
open Count
namespace CountCat
variable {σ:Scale}
section
variable {X Y Z:CountCat σ} {u v:X ⟶ Y} {f g : ∀ n,X n → Y n}
lemma Rep.unique (hf:Rep u f) (hg:Rep v f):u=v:=
 (hf.eq_iff hg).mpr (by rw [sub_self,cost_zero])
lemma Rep.of_eventually (hf:Rep u f) (h : ∀ᶠ n in σ.f, ∀ x,f n x=g n x):
  Rep u g:=
 hf.congr ((cost_congr (x:=f-g) (y:=0) (h.mono fun _ hn =>
  sub_eq_zero.mpr (funext hn))).trans (cost_zero σ))
lemma Rep.eq_of_eventually (hf:Rep u f) (hg:Rep v g)
  (h : ∀ᶠ n in σ.f, ∀ x,f n x=g n x):u=v:=
 (hf.of_eventually h).unique hg
lemma comp_ofAdd (a : ∀ n,X n →+ Y n) (b : ∀ n,Y n →+ Z n):
  ofAdd X Y a ≫ ofAdd Y Z b=ofAdd X Z (fun n => (b n).comp (a n)):=
 ((rep_ofAdd a).comp (rep_ofAdd b)).unique (rep_ofAdd _)
lemma ofAdd_id:
  ofAdd X X (fun _ => AddMonoidHom.id _)=𝟙 X:=
 (rep_ofAdd _).unique Rep.id
lemma ofAdd_zero:ofAdd X Y 0=0:=
 (rep_ofAdd _).unique Rep.zero
lemma Rep.nsmul (k:ℕ) (hf:Rep u f):Rep (k•u) (k•f):=by
 induction k with
 | zero => rw [zero_smul,zero_smul]; exact Rep.zero
 | succ _ ih => rw [succ_nsmul,succ_nsmul]; exact ih.add hf
end
variable (X Y:CountCat σ)
lemma thin_prod:Thin σ (fun n => X n×Y n):=by
 obtain ⟨I,m,hI,hm,he⟩:=X.thin
 obtain ⟨J,k,hJ,hk,hf⟩:=Y.thin
 let K:Index:=⟨fun n => I n⊕J n⟩
 let l (n):K n → ℕ:=Sum.elim (m n) (k n)
 refine ⟨K,l,?_,fun n => ?_,fun n => ?_⟩
 · have h:=hI.add hJ
   rw [zero_add] at h
   refine h.congr fun n => ?_
   have hc:K.card n=I.card n+J.card n:=Fintype.card_sum
   rw [hc,Nat.cast_add,add_div]
 · rintro (i|j)
   · exact hm n i
   · exact hk n j
 · let e:(∀ i,ZMod (l n i)) ≃+ (∀ i,ZMod (m n i))×(∀ j,ZMod (k n j)):=
    { toEquiv:=Equiv.sumPiEquivProdPi (fun i:I n⊕J n => ZMod (l n i))
      map_add':=fun _ _ => rfl }
   exact ⟨((he n).some.prodCongr (hf n).some).trans e.symm⟩
lemma prod_rate:
  rate σ (fun n => Nat.card (X n×Y n))=X.weight+Y.weight:=by
 simp only [Nat.card_prod]
 exact rate_mul (Eventually.of_forall fun _ => Nat.card_pos)
  (Eventually.of_forall fun _ => Nat.card_pos)
protected def prod:CountCat σ where
 val n:=X n×Y n
 thin:=thin_prod ..
 bounded:=by
  rw [prod_rate]
  exact ENNReal.add_ne_top.mpr ⟨X.bounded,Y.bounded⟩
lemma weight_prod:(X.prod Y).weight=X.weight+Y.weight:=prod_rate ..
def prodFst:X.prod Y ⟶ X:=ofAdd _ _ (fun _ => .fst _ _)
def prodSnd:X.prod Y ⟶ Y:=ofAdd _ _ (fun _ => .snd _ _)
def prodInl:X ⟶ X.prod Y:=ofAdd _ _ (fun _ => .inl _ _)
def prodInr:Y ⟶ X.prod Y:=ofAdd _ _ (fun _ => .inr _ _)
lemma prodFst_rep:Rep (X.prodFst Y) (fun _ => Prod.fst):=rep_ofAdd _
lemma prodSnd_rep:Rep (X.prodSnd Y) (fun _ => Prod.snd):=rep_ofAdd _
lemma prodInl_rep:Rep (X.prodInl Y) (fun _ x => (x,0)):=rep_ofAdd _
lemma prodInr_rep:Rep (X.prodInr Y) (fun _ y => (0,y)):=rep_ofAdd _
def prodBicone:BinaryBicone X Y where
 pt:=X.prod Y
 fst:=X.prodFst Y
 snd:=X.prodSnd Y
 inl:=X.prodInl Y
 inr:=X.prodInr Y
 inl_fst:=((prodInl_rep ..).comp (prodFst_rep ..)).unique Rep.id
 inl_snd:=((prodInl_rep ..).comp (prodSnd_rep ..)).unique Rep.zero
 inr_fst:=((prodInr_rep ..).comp (prodFst_rep ..)).unique Rep.zero
 inr_snd:=((prodInr_rep ..).comp (prodSnd_rep ..)).unique Rep.id
lemma prod_total:X.prodFst Y ≫ X.prodInl Y+X.prodSnd Y ≫ X.prodInr Y=𝟙 _:=
 (((prodFst_rep ..).comp (prodInl_rep ..)).add
  ((prodSnd_rep ..).comp (prodInr_rep ..))).eq_of_eventually Rep.id
   (Eventually.of_forall fun _ z =>
    Prod.ext (add_zero z.1) (zero_add z.2))
def prodBiconeIsBilimit:(prodBicone X Y).IsBilimit:=
 isBinaryBilimitOfTotal _ (prod_total ..)
end BSD.P2.CountCat
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory Limits Filter Topology CurveBSD.BSD.P2.Count
open scoped ENNReal
namespace CountCat.Proof
open Reduced
variable {σ:Scale} {X Y Z:CountCat σ}
def mass (u:X ⟶ Y):ℝ≥0∞ := charge (app X.index u X.universal)
lemma charge_app_le_mass (u:X ⟶ Y) {I:Index} (x:X.Test I):
  charge (app I u x) ≤ mass u := by
 obtain ⟨x,rfl⟩:=mk_surj x
 change charge (app I u (reindex x X.universal))≤_
 rw [← naturality]
 exact charge_reindex_le ..
lemma mass_le_target (u:X ⟶ Y):mass u≤Y.weight:=
 charge_le_weight _
lemma mass_pre_le (u : X ⟶ Y) (v : Y ⟶ Z) : mass (u ≫ v) ≤ mass v :=
 charge_app_le_mass v (app X.index u X.universal)
lemma mass_post_le (u : X ⟶ Y) (v : Y ⟶ Z) : mass (u ≫ v) ≤ mass u :=
 charge_app_le v (app X.index u X.universal)
lemma mass_id (X:CountCat σ):mass (𝟙 X)=X.weight:=charge_universal X
lemma mass_zero:mass (0:X ⟶ Y)=0:=charge_zero
lemma mass_rep {u:X ⟶ Y} {f} (hf:Rep u f):mass u=Count.cost σ f:=
 congrArg charge hf
section Cover
open scoped Pointwise
private lemma pack {G:Type} [AddCommGroup G] [Finite G] (A B:Set G)
  (h:B.Nonempty):
  ∃ P:Set G,P.ncard*B.ncard≤(A+B).ncard∧A⊆P+(B-B):=by
 have hb:(0:ℝ)<B.ncard:=by exact_mod_cast (Set.ncard_pos B.toFinite).mpr h
 obtain ⟨P,-,hP,hcov,-⟩:=Set.ruzsa_covering_add
  (K:=(A+B).ncard/(B.ncard:ℝ)) A.toFinite B.toFinite h
  (by rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,div_mul_cancel₀ _ hb.ne'])
 rw [Nat.card_coe_set_eq,le_div_iff₀ hb] at hP
 exact ⟨P,by exact_mod_cast hP,hcov⟩
private lemma app_cover (u:X ⟶ Y) (v:Z ⟶ Y)
  (h : ∀ (I : Index) x z, charge (app I u x + app I v z) ≤ mass v)
  (I:Index) (x:X.Test I) : ∃ z,app I v z=app I u x:=by
 obtain ⟨f,hf⟩:=exists_rep u
 obtain ⟨g,hg⟩:=exists_rep v
 let A (n):=Set.range (f n)
 let B (n):=Set.range (g n)
 choose P hP hc using fun n => pack (A n) (B n) (Set.range_nonempty _)
 have hc' n (a:X n) : ∃ z w,f n a-(g n z-g n w)∈P n:=by
  obtain ⟨p,hp,y,hy,e⟩:=Set.mem_add.mp (hc n (show f n a∈A n from ⟨a,rfl⟩))
  obtain ⟨-,⟨z,rfl⟩,-,⟨w,rfl⟩,rfl⟩:=Set.mem_sub.mp hy
  exact ⟨z,w,by rw [←e,add_sub_cancel_right]; exact hp⟩
 have hr:rate σ (fun n => (P n).ncard)≤0:=by
  have hb:mass v=rate σ (fun n => (B n).ncard):=mass_rep hg
  apply (ENNReal.add_le_add_iff_right (show mass v ≠ ∞ from charge_ne_top _)).mp
  rw [zero_add]
  conv_lhs => rw [hb]
  rw [← rate_mul]
  · apply (rate_mono (Eventually.of_forall hP)).trans
    let J:=(X.prod Z).index
    have hh:=h J (X.test J (fun _ => Prod.fst)) (Z.test J (fun _ => Prod.snd))
    erw [hf.app_test,hg.app_test, ← map_add] at hh
    refine le_trans (rate_mono (Eventually.of_forall fun n => ?_)) hh
    refine Set.ncard_le_ncard ?_
    intro b hb
    obtain ⟨-,⟨a,rfl⟩,-,⟨z,rfl⟩,rfl⟩:=Set.mem_add.mp hb
    exact ⟨(a,z),rfl⟩
  · exact Eventually.of_forall fun n => by
     obtain ⟨_,_,he⟩:=hc' n 0
     exact (Set.ncard_pos (P n).toFinite).mpr ⟨_,he⟩
  · exact Eventually.of_forall fun n =>
     (Set.ncard_pos (B n).toFinite).mpr (Set.range_nonempty _)
 obtain ⟨x,rfl⟩:=mk_surj x
 choose z w hw using fun n i => hc' n (x n i)
 use Z.test I z-Z.test I w
 symm
 rw [map_sub,hg.app_test,hg.app_test,hf.app_test,← map_sub,mk_eq_mk]
 refine le_antisymm ((rate_mono (Eventually.of_forall fun n => ?_)).trans hr) zero_le
 exact Set.ncard_le_ncard (Set.range_subset_iff.mpr (hw n))
end Cover
theorem span_column (u : X ⟶ Y) (t : Z ⟶ X) (h : mass u ≤ mass (t ≫ u))
  (I:Index) (x:X.Test I):
  ∃ z,app I (t ≫ u) z=app I u x:=
 app_cover u (t ≫ u) (fun _ _ _ => by
  rw [app_comp, ← map_add]
  exact (charge_app_le_mass ..).trans h) I x
section
variable {u:X ⟶ Y} {f} (hf:Rep u f) (hi : ∀ n,Function.Injective (f n))
include hf hi
lemma charge_eq_of_inj {I:Index} (x:X.Test I):
  charge (app I u x)=charge x:=by
 obtain ⟨x,rfl⟩:=mk_surj x
 rw [hf.app_test]
 apply rate_congr
 exact Eventually.of_forall fun n => by
  dsimp only
  rw [Set.range_comp',Set.ncard_image_of_injective _ (hi n)]
lemma mass_of_inj:mass u=X.weight:=by
 rw [mass,charge_eq_of_inj hf hi,charge_universal]
lemma iso_of_inj (h:Y.weight≤X.weight):IsIso u:=by
 have inj I:Function.Injective (app I u):=by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [← charge_eq_zero,← charge_eq_of_inj hf hi a,ha,charge_zero]
 have surj I:Function.Surjective (app I u):=
  app_cover (𝟙 Y) u (fun _ _ _ =>
   (charge_le_weight _).trans (h.trans_eq (mass_of_inj hf hi).symm)) I
 let R (I) (y:Y.Test I) (x:X.Test I):=app I u x=y
 have hR:GoodRule R:={
  total:=surj
  unique:=fun h k => inj _ (h.trans k.symm)
  add:=by intros; unfold R at *; rw [map_add]; congr 1
  nat:=fun p h => (naturality u p _).symm.trans (congrArg _ h)
 }
 refine ⟨byRule R,hom_ext (fun _ _ => hR.spec rfl),hom_ext fun I y => ?_⟩
 obtain ⟨x,rfl⟩:=surj I y
 exact congrArg (app I u) (hR.spec rfl)
end
structure Orders (σ:Scale) where
 val:ℕ → ℕ
 pos (n:ℕ):0<val n
 bounded:rate σ val ≠ ∞
instance:CoeFun (Orders σ) (fun _ => ℕ → ℕ):=⟨Orders.val⟩
instance (p:Orders σ) (n):NeZero (p n):=⟨(p.pos n).ne'⟩
lemma card_zmod (p:ℕ) [NeZero p]:Nat.card (ZMod p)=p:=by
 rw [Nat.card_eq_fintype_card,ZMod.card]
abbrev Orders.obj (p:Orders σ):CountCat σ where
 val n:=ZMod (p n)
 thin:=by
  let I:Index:=⟨fun _ => Unit⟩
  refine ⟨I,fun n _ => p n, ?_,fun _ _ => (p.pos _).ne',fun n =>
   ⟨(AddEquiv.piUnique (fun _:Unit => ZMod (p n))).symm⟩⟩
  simp only [Index.card,I,Fintype.card_unit,Nat.cast_one]
  exact tendsto_const_nhds.div_atTop σ.s_top
 bounded:=by simpa only [card_zmod] using p.bounded
lemma Orders.weight_obj (p:Orders σ):p.obj.weight=rate σ p:=by
 simp only [weight,obj,card_zmod]
section Mixed
variable {G H:Type} [AddCommGroup G] [AddCommGroup H]
def defect (f:G → H) (xy:G×G):H:=
 f (xy.1+xy.2)-(f xy.1+f xy.2)
lemma carry {n:ℕ} [NeZero n] (a b:ZMod n):
  ∃ e:Fin 2,(a+b).val+e.val*n=a.val+b.val:=by
 rcases lt_or_ge (a.val+b.val) n with h|h
 · exact ⟨0,by simp [ZMod.val_add_of_lt h]⟩
 · exact ⟨1,by simp [ZMod.val_add_of_le h,Nat.sub_add_cancel h]⟩
private lemma mixed_fin {m:ℕ} {d:Fin m → ℕ} [∀ i,NeZero (d i)]
  (e:G ≃+ (∀ i,ZMod (d i))) (p:ℕ) (hp:Nat.card G≤p):
  ∃ f:G → ZMod p,Function.Injective f ∧
   (Set.range (defect f)).ncard≤2^m:=by
 have hcard:Nat.card G = ∏ i,d i:=by
  rw [Nat.card_congr e.toEquiv,Nat.card_pi]; simp
 let digits x i:Fin (d i):=⟨(e x i).val,ZMod.val_lt _⟩
 let code x:=finPiFinEquiv (digits x)
 let w (i:Fin m) := ∏ j,d (Fin.castLE i.is_lt.le j)
 have hcode x:(code x).val = ∑ i,(e x i).val*w i:=finPiFinEquiv_apply _
 have hlt x:(code x).val<p:=
  (code x).isLt.trans_le (hcard ▸ hp)
 refine ⟨fun x => ((code x).val:ZMod p), ?_, ?_⟩
 · intro x y h
   have hh:=congrArg ZMod.val h
   rw [ZMod.val_natCast_of_lt (hlt _),ZMod.val_natCast_of_lt (hlt _)] at hh
   have hd:digits x=digits y:=finPiFinEquiv.injective (Fin.ext hh)
   exact e.injective (funext fun i =>
    ZMod.val_injective _ (congrArg Fin.val (congrFun hd i)))
 let D (c:Fin m → Fin 2) := ∑ i,(c i).val*d i*w i
 let E c:ZMod p := -(D c:ZMod p)
 refine (Set.ncard_le_ncard (t:=Set.range E) ?_ (Set.finite_range _)).trans ?_
 · rintro _ ⟨⟨x,y⟩,rfl⟩
   choose c hc using fun i => carry (e x i) (e y i)
   have heq:(code (x+y)).val+D c=(code x).val+(code y).val:=by
    unfold D
    rw [hcode,hcode,hcode,map_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply,← add_mul,hc,add_mul]
   use c
   dsimp only [E,defect]
   rw [← Nat.cast_add,← heq,Nat.cast_add]
   abel
 · simpa [Nat.card_eq_fintype_card] using
    (Set.ncard_image_le (f:=E) (Set.finite_univ))
private lemma mixed {ι:Type} [Fintype ι] {d:ι → ℕ} [∀ i,NeZero (d i)]
  (e:G ≃+ (∀ i,ZMod (d i))) (p:ℕ) (hp:Nat.card G≤p):
  ∃ f:G → ZMod p,Function.Injective f ∧
   (Set.range (defect f)).ncard≤2^Fintype.card ι:=by
 let r:=(Fintype.equivFin ι).symm
 let e':(∀ i,ZMod (d i)) ≃+ (∀ j,ZMod (d (r j))):={
  toEquiv:=(r.piCongrLeft (fun i => ZMod (d i))).symm
  map_add':=fun _ _ => rfl
 }
 exact mixed_fin (e.trans e') p hp
end Mixed
lemma exists_prime (X:CountCat σ) (r:ℕ):
  ∃ p:Orders σ,(∀ n,(p n).Prime)∧(∀ n,r<p n)∧Nonempty (X ≅ p.obj):=by
 let c n:=Nat.card (X n)
 have cpos n:0<c n:=Nat.card_pos
 choose m hm hlt hle using fun n =>
  Nat.bertrand (max (c n) r) ((cpos n).trans_le (le_max_left ..)).ne'
 have hw:rate σ m≤X.weight:=by
  apply (rate_mono (Eventually.of_forall hle)).trans
  apply (rate_mul_le σ (fun _ => 2) _).trans
  rw [rate_const,zero_add,rate_max σ c (fun _ => r),rate_const]
  exact max_le le_rfl zero_le
 let p:Orders σ:=⟨m,fun n => (hm n).pos,ne_top_of_le_ne_top X.bounded hw⟩
 refine ⟨p,hm,fun n => lt_of_le_of_lt (le_max_right ..) (hlt n),?_⟩
 obtain ⟨I,d,hI,hd,he⟩:=X.thin
 have : ∀ n i,NeZero (d n i):=fun n i => ⟨hd n i⟩
 choose f hi hf using fun n =>
  mixed (he n).some (p n) ((le_max_left ..).trans (hlt n).le)
 have hc:rate σ (fun n => 2^I.card n)=0:=by
  rw [rate_of_tendsto (t:=0),ENNReal.ofReal_zero]
  have h:=hI.mul_const (Real.log 2)
  rw [zero_mul] at h
  exact h.congr fun n => by rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,div_mul_eq_mul_div]
 have ha:AlmostAdd σ f:=
  le_antisymm ((rate_mono (Eventually.of_forall hf)).trans hc.le) zero_le
 obtain ⟨u,hu⟩:=(almostAdd_iff (X:=X) (Y:=p.obj)).mp ha
 have:IsIso u:=iso_of_inj hu hi (by rw [p.weight_obj]; exact hw)
 exact ⟨asIso u⟩
end CurveBSD.BSD.P2.CountCat.Proof
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory Limits Filter Topology Count
open scoped ENNReal
namespace CountCat.Proof
section Progressions
variable {G H:Type} [AddCommGroup G] [AddCommGroup H]
def prog (m:ℕ) (v:G) (i:ZMod m):G:=
 i.val•v
private lemma defect_prog (m:ℕ) [NeZero m] (v:G):
  (Set.range (defect (prog m v))).ncard≤2:=by
 let w (e:Fin 2) := -((e.val*m)•v)
 have hw:(Set.range w).ncard≤2:=by
  simpa using (Set.ncard_image_le (f:=w) Set.finite_univ)
 apply le_trans (Set.ncard_le_ncard _ (Set.finite_range w)) hw
 rintro _ ⟨⟨i,j⟩,rfl⟩
 obtain ⟨e,he⟩:=carry i j
 use e
 dsimp only [defect,prog,w]
 rw [← add_smul,← he,add_smul]
 abel
variable {p:ℕ} [Fact p.Prime]
lemma nsmul_inj {n:ℕ} (hn:0<n) (hp:n<p):
  Function.Injective (fun x:ZMod p => n•x):=by
 intro x y h
 dsimp only at h
 rw [nsmul_eq_mul,nsmul_eq_mul] at h
 exact mul_left_cancel₀
  (mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt hn hp)) h
private lemma avoid (S:Set (ZMod p)) (hS:S.Nonempty):
  ∃ (m : ℕ) (v : ZMod p), 0 < m ∧ m ≤ p ∧ p ≤ m * S.ncard ∧
   ∀ i j,i.val<j.val → prog m v j-prog m v i∉S:=by
 let k:=(p-1)/S.ncard
 have hp:0<p:=(Fact.out (p:=p.Prime)).pos
 have hk:k<p:=(Nat.div_le_self ..).trans_lt (by omega)
 have hex : ∃ v, ∀ d:Fin k,(d.val+1)•v∉S:=by
  by_contra! h
  choose d hd using h
  let r v:Fin k×S:=(d v,⟨_,hd v⟩)
  have hi:Function.Injective r:=by
   intro x y e
   have e1:d x=d y:=congrArg Prod.fst e
   have e2:=congrArg (fun z => z.2.val) e
   dsimp only [r] at e2
   rw [e1] at e2
   exact nsmul_inj (Nat.succ_pos (d y).val) (by omega) e2
  have hc:=Nat.card_le_card_of_injective r hi
  rw [card_zmod,Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq] at hc
  have:=hc.trans (Nat.div_mul_le_self ..)
  omega
 obtain ⟨v,hv⟩:=hex
 refine ⟨k+1,v,Nat.succ_pos _,hk,?_,?_⟩
 · rw [mul_comm]
   have h:p-1<S.ncard*(k+1):=
    Nat.lt_mul_div_succ _ ((Set.ncard_pos S.toFinite).mpr hS)
   omega
 · intro i j h
   have hj:=ZMod.val_lt j
   let d:Fin k:=⟨j.val-i.val-1,by omega⟩
   have e:j.val=d.val+1+i.val:=by dsimp [d]; omega
   rw [prog,prog,e,add_smul,add_sub_cancel_right]
   exact hv d
private lemma preimage [Finite G] (f:G → H)
  (S:Set G) (hs : ∀ u∈S, -f u∈Set.range (defect f)):
  S.ncard*(Set.range f).ncard ≤
   Nat.card G*((Set.range (defect f)).ncard*(Set.range (defect f)).ncard):=by
 let D:=Set.range (defect f)
 have:Finite D:=(Set.finite_range _).to_subtype
 choose j hj using fun y:Set.range f => y.property
 let r (z:S×Set.range f):G×D×D:=
  (z.1.val+j z.2,⟨_,hs _ z.1.property⟩,
   ⟨defect f (z.1.val,j z.2),⟨_,rfl⟩⟩)
 have eq (z:S×Set.range f):
   f (r z).1+(r z).2.1.val-(r z).2.2.val=z.2.val:=by
  dsimp only [r,defect]
  rw [hj]; abel
 have hi:Function.Injective r:=by
  intro z w e
  have e2:z.2=w.2:=Subtype.ext (by rw [← eq,← eq,e])
  have e1:=congrArg Prod.fst e
  dsimp only [r] at e1
  rw [e2] at e1
  exact Prod.ext (Subtype.ext (add_right_cancel e1)) e2
 simpa only [Nat.card_prod,Nat.card_coe_set_eq] using Nat.card_le_card_of_injective r hi
private lemma extract_finite (f:ZMod p → G):
  ∃ (m : ℕ) (v : ZMod p), 0 < m ∧ m ≤ p ∧
   (Set.range f).ncard ≤
    m*((Set.range (defect f)).ncard*(Set.range (defect f)).ncard) ∧
   Function.Injective (f∘prog m v):=by
 let S:={u | - f u∈Set.range (defect f)}
 have mem {x y} (e:f x=f y):y-x∈S:=by
  refine ⟨(y-x,x),?_⟩
  dsimp only [defect]
  rw [sub_add_cancel,e]
  abel
 have hS:S.Nonempty:=⟨_,mem (rfl:f 0=_)⟩
 obtain ⟨m,v,hm,hle,hp,hv⟩:=avoid S hS
 have:NeZero m:=⟨hm.ne'⟩
 refine ⟨m,v,hm,hle,?_,?_⟩
 · apply Nat.le_of_mul_le_mul_left _ ((Set.ncard_pos S.toFinite).mpr hS)
   apply (preimage f S (fun _ h => h)).trans
   rw [card_zmod, ← mul_assoc _ m,mul_comm _ m]
   exact Nat.mul_le_mul_right _ hp
 · intro i j e
   rcases lt_trichotomy i.val j.val with h|h|h
   · exact (hv _ _ h (mem e)).elim
   · exact ZMod.val_injective _ h
   · exact (hv _ _ h (mem e.symm)).elim
private lemma extend_finite [Finite G] (f:G → ZMod p) (hi:Function.Injective f):
  ∃ (m : ℕ) (v : ZMod p), 0 < m ∧ m ≤ p ∧
   p ≤ m * (Nat.card G * (Set.range (defect f)).ncard) ∧
   Function.Injective (fun z:G×ZMod m => f z.1+prog m v z.2):=by
 let φ (z:G×Set.range (defect f)):=f z.1+z.2.val
 let S:=Set.range φ
 have mem x y:f x-f y∈S:=by
  refine ⟨(x-y,⟨defect f (x-y,y),⟨_,rfl⟩⟩),?_⟩
  dsimp only [φ,defect]
  rw [sub_add_cancel]
  abel
 obtain ⟨m,v,hm,hle,hp,hv⟩:=avoid S ⟨_,mem 0 0⟩
 have:NeZero m:=⟨hm.ne'⟩
 refine ⟨m,v,hm,hle,?_,?_⟩
 · apply hp.trans
   apply Nat.mul_le_mul_left
   simpa [S,Nat.card_coe_set_eq] using Set.ncard_image_le (f:=φ) Set.finite_univ
 · rintro ⟨x,i⟩ ⟨y,j⟩ e
   have eq:prog m v j-prog m v i=f x-f y:=by
    rw [sub_eq_sub_iff_add_eq_add,add_comm]
    exact e.symm
   rcases lt_trichotomy i.val j.val with h|h|h
   · exact (hv _ _ h (by rw [eq]; exact mem ..)).elim
   · obtain rfl:=ZMod.val_injective _ h
     exact Prod.ext (hi (add_right_cancel e)) rfl
   · exact (hv _ _ h (by rw [← neg_sub,eq,neg_sub]; exact mem ..)).elim
end Progressions
section Columns
variable {σ:Scale} {X Y:CountCat σ}
private lemma prog_arrow (p:Orders σ) (X:CountCat σ) (v : ∀ n,X n):
  ∃ t:p.obj ⟶ X,Rep t (fun n => prog (p n) (v n)):=by
 apply almostAdd_iff.mp
 exact le_antisymm
  ((rate_mono (Eventually.of_forall fun n => defect_prog (p n) (v n))).trans
   (rate_const σ 2).le) zero_le
private def Embedded (u:X ⟶ Y):Prop:=
 ∃ f,Rep u f ∧ ∀ n,Function.Injective (f n)
private lemma extract (p:Orders σ) (hp : ∀ n,(p n).Prime) (u:p.obj ⟶ Y):
  ∃ (Z:CountCat σ) (t:Z ⟶ p.obj),
   mass u ≤ mass (t ≫ u) ∧ Embedded (t ≫ u) := by
 obtain ⟨f,hf⟩:=exists_rep u
 have : ∀ n,Fact (p n).Prime:=fun n => ⟨hp n⟩
 choose m v hm hle hr hi using fun n => extract_finite (f n)
 let q:Orders σ:=
  ⟨m,hm,ne_top_of_le_ne_top p.bounded (rate_mono (Eventually.of_forall hle))⟩
 obtain ⟨t,ht⟩:=prog_arrow q p.obj v
 refine ⟨q.obj,t,?_,_,ht.comp hf,hi⟩
 rw [mass_rep hf,mass_of_inj (ht.comp hf) hi,q.weight_obj]
 let D n:=(Set.range (defect (f n))).ncard
 have hD:rate σ D=0:=hf.almostAdd
 apply (rate_mono (Eventually.of_forall hr)).trans
 apply (rate_mul_le σ m _).trans
 apply (add_le_add le_rfl (rate_mul_le σ D D)).trans
 rw [hD,zero_add,add_zero]
private lemma extend (p:Orders σ) (hp : ∀ n,(p n).Prime) (u:X ⟶ p.obj)
  (hu:Embedded u):
  ∃ r,u ≫ r=𝟙 X:=by
 obtain ⟨f,hf,hi⟩:=hu
 have : ∀ n,Fact (p n).Prime:=fun n => ⟨hp n⟩
 choose m v hm hle hr he using fun n => extend_finite (f n) (hi n)
 let q:Orders σ:=
  ⟨m,hm,ne_top_of_le_ne_top p.bounded (rate_mono (Eventually.of_forall hle))⟩
 obtain ⟨t,ht⟩:=prog_arrow q p.obj v
 let Z:=q.obj
 let b:=X.prodBicone Z
 let w:=b.fst ≫ u+b.snd ≫ t
 have hw:IsIso w:=by
  apply iso_of_inj (((prodFst_rep X Z).comp hf).add ((prodSnd_rep X Z).comp ht)) he
  rw [p.weight_obj,weight_prod,add_comm]
  change rate σ p≤q.obj.weight+X.weight
  rw [q.weight_obj]
  apply (rate_mono (Eventually.of_forall hr)).trans
  apply (rate_mul_le σ m _).trans
  apply add_le_add le_rfl
  let D n:=(Set.range (defect (f n))).ncard
  have hD:rate σ D=0:=hf.almostAdd
  apply (rate_mul_le σ _ D).trans
  rw [hD,add_zero]
  exact le_rfl
 have e:b.inl ≫ w=u:=by simp [w,Preadditive.comp_add]
 exact ⟨inv w ≫ b.fst,by rw [← e]; simp⟩
private lemma factor_prime
  (p q:Orders σ) (hp : ∀ n,(p n).Prime) (hq : ∀ n,(q n).Prime)
  (u:p.obj ⟶ q.obj):
  ∃ (Z:CountCat σ) (a:p.obj ⟶ Z) (b:Z ⟶ q.obj),
   a ≫ b=u∧IsSplitEpi a∧IsSplitMono b:=by
 obtain ⟨Z,t,hm,ht⟩:=extract p hp u
 obtain ⟨r,hr⟩:=extend q hq _ ht
 refine ⟨Z,u ≫ r,t ≫ u,?_,.mk' ⟨t,by rw [← Category.assoc,hr]⟩,.mk' ⟨r,hr⟩⟩
 apply hom_ext
 intro I x
 obtain ⟨z,e⟩:=span_column u t hm I x
 rw [app_comp,app_comp I u r, ← e, ← app_comp I _ r,hr,app_id]
lemma factor (u:X ⟶ Y):
  ∃ (Z:CountCat σ) (a:X ⟶ Z) (b:Z ⟶ Y),
   a ≫ b=u∧IsSplitEpi a∧IsSplitMono b:=by
 obtain ⟨p,hp,-,e⟩:=exists_prime X 0
 obtain ⟨q,hq,-,g⟩:=exists_prime Y 0
 obtain ⟨e⟩:=e
 obtain ⟨g⟩:=g
 obtain ⟨Z,a,b,h,ha,hb⟩:=factor_prime p q hp hq (e.inv ≫ u ≫ g.hom)
 refine ⟨Z,e.hom ≫ a,b ≫ g.inv,?_,inferInstance,inferInstance⟩
 rw [Category.assoc,← Category.assoc a,h]; simp
end Columns
section Laws
variable {σ:Scale} {X Y:CountCat σ}
open BSD.SharedCat
lemma zero_weight:IsZero X ↔ X.weight=0:=by
 rw [IsZero.iff_id_eq_zero, ← mass_id]
 constructor
 · intro h; rw [h,mass_zero]
 · intro h
   exact hom_ext_universal (Reduced.charge_eq_zero.mp h)
private lemma products (σ:Scale):HasFiniteProducts (CountCat σ):=by
 let p:Orders σ:=
  ⟨fun _ => 1,fun _ => Nat.one_pos,by rw [rate_const]; exact ENNReal.zero_ne_top⟩
 have:HasZeroObject (CountCat σ):=
  ⟨p.obj,zero_weight.mpr (p.weight_obj.trans (rate_const σ 1))⟩
 have:HasBinaryBiproducts (CountCat σ):=
  ⟨fun _ _ => .mk ⟨_,prodBiconeIsBilimit ..⟩⟩
 exact hasFiniteProducts_of_has_binary_and_terminal
private lemma ginv (u:X ⟶ Y):HasGInv u:=by
 obtain ⟨_,_,_,rfl,_,_⟩:=factor u
 exact HasGInv.comp_of_split ..
lemma split (u:X ⟶ Y) : ∃ g,u ≫ g ≫ u=u:=ginv u
private lemma idem (σ:Scale):IsIdempotentComplete (CountCat σ):=by
 constructor
 intro X u h
 obtain ⟨Y,e,i,rfl,_,_⟩:=factor u
 refine ⟨Y,i,e,?_,rfl⟩
 rw [← cancel_mono i,Category.id_comp,← cancel_epi e,Category.assoc i,
  ← Category.assoc e,h]
lemma abelian_laws (σ:Scale):
  HasFiniteProducts (CountCat σ)∧HasKernels (CountCat σ)∧HasCokernels (CountCat σ) ∧
  IsNormalMonoCategory (CountCat σ)∧IsNormalEpiCategory (CountCat σ):=by
 have:=idem σ
 have hk:HasKernels (CountCat σ):=⟨fun u => (ginv u).hasKernel⟩
 have hc:HasCokernels (CountCat σ):=⟨fun u => (ginv u).hasCokernel⟩
 refine ⟨products σ,hk,hc,⟨?_⟩,⟨?_⟩⟩
 · intro X Y u h
   have he:AbsKernel u (cokernel.π u):=
    ⟨(ginv u).cokernel.toAbsExact,h⟩
   exact ⟨_,_,_,he.isLimit⟩
 · intro X Y u h
   have he:AbsCokernel (kernel.ι u) u:=
    ⟨(ginv u).kernel.toAbsExact,h⟩
   exact ⟨_,_,_,he.isColimit⟩
lemma linear_rat (σ:Scale):Nonempty (Linear ℚ (CountCat σ)):=by
 refine ⟨ratLinear ?_⟩
 intro n hn X
 obtain ⟨p,hp,hlt,⟨e⟩⟩:=exists_prime X n
 have : ∀ k,Fact (p k).Prime:=fun k => ⟨hp k⟩
 have:IsIso (n•𝟙 p.obj):=
  iso_of_inj (Rep.id.nsmul n) (fun k => nsmul_inj (Nat.pos_of_ne_zero hn) (hlt k)) le_rfl
 have h:n•𝟙 X=e.hom ≫ (n•𝟙 p.obj) ≫ e.inv:=by simp
 rw [h]
 infer_instance
end Laws
end CurveBSD.BSD.P2.CountCat.Proof
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits
namespace BSD.P2.CountCat
lemma abelian_laws (σ:Count.Scale):
  HasFiniteProducts (CountCat σ)∧HasKernels (CountCat σ)∧HasCokernels (CountCat σ) ∧
  IsNormalMonoCategory (CountCat σ)∧IsNormalEpiCategory (CountCat σ):=by
 exact Proof.abelian_laws σ
instance (σ:Count.Scale):Abelian (CountCat σ) where
 has_finite_products:=(abelian_laws σ).1
 has_kernels:=(abelian_laws σ).2.1
 has_cokernels:=(abelian_laws σ).2.2.1
 toIsNormalMonoCategory:=(abelian_laws σ).2.2.2.1
 toIsNormalEpiCategory:=(abelian_laws σ).2.2.2.2
lemma linear_rat (σ:Count.Scale):Nonempty (Linear ℚ (CountCat σ)):=by
 exact Proof.linear_rat σ
instance (σ:Count.Scale):Linear ℚ (CountCat σ):=
 Classical.choice (linear_rat σ)
lemma split {σ:Count.Scale} {X Y:CountCat σ} (f:X ⟶ Y):
  ∃ g,f ≫ g ≫ f=f:=by
 exact Proof.split f
end BSD.P2.CountCat
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2
open CurveBSD.BSD.P2.Count Filter
open scoped ENNReal
structure Canvas where
 u:Factorial
 F:Level
 c:ℝ
 c_pos:0<c
namespace Canvas
def scale (C:Canvas) (ι:Type):Scale:=
 C.u.scale (Nat.card ι) (C.F.degree*C.c)
variable (C:Canvas) {ι:Type} (P:ι → Pencil) (a:ι → ℚ)
def volume (a:ι → ℚ):ℝ := ∏ᶠ i,(a i:ℝ)
abbrev Frame (d:ι → ℕ) := ∀ i,(P i).HMon (d i)
def degrees (n:ℕ) (i:ι):ℕ:=
 (P i).power (a i) n.factorial
abbrev Box (n:ℕ):=Frame P (degrees P a n)
open Classical in
def Vanish (d:ι → ℕ) (i:ι) (x:(P i).Point) (r:ℕ)
  (z:Frame P d → Qbar):Prop:=
 ∀ m:Frame P d,((P i).taylor x (d i) r).mulVec (fun b => z (Function.update m i b))=0
def rows (t:ℝ) (n:ℕ):ℕ:=
 ⌊(n.factorial:ℝ)*t⌋₊
variable (p:Pole) (I:Index)
open Classical in
def leaf:Marker P → ℝ → Lists I (Box P a) → Prop
 | .pin d,t,x =>
   if d.IsPin∧0<d then
    ∃ y,Count.cost (C.scale ι) (x-y)=0∧BB (C.scale ι) C.F (p-t⁺ • d) y
   else t≤0∨Count.cost (C.scale ι) x=0
 | .jet i b,t,x =>
   ∃ y,Count.cost (C.scale ι) (x-y)=0∧BB (C.scale ι) C.F p y ∧
    ∀ᶠ n in C.u.f, ∀ j,Vanish P (degrees P a n) i b (rows t n) (y n j)
def level:Term (Marker P) → ℝ → Lists I (Box P a) → Prop
 | .atom m,t,x => C.leaf P a p I m t x
 | .const c,t,x => t≤c∨Count.cost (C.scale ι) x=0
 | .shift e c,t,x => level e (t-c) x
 | .scale e c,t,x =>
   if 0<c then level e (t/c) x else t≤0∨Count.cost (C.scale ι) x=0
 | .inf e f,t,x => level e t x∧level f t x
 | .add e f,t,x =>
   ∀ r s:ℝ,r+s<t →
    ∃ y z,Count.cost (C.scale ι) (y+z-x)=0 ∧
     BB (C.scale ι) C.F p y∧BB (C.scale ι) C.F p z ∧
     level e r y∧level f s z
def levelLength (e:Term (Marker P)) (t:ℝ):ℝ:=
 (⨆ (I:Index) (x:Lists I (Box P a))
  (_:BB (C.scale ι) C.F p x) (_:C.level P a p I e t x),Count.cost (C.scale ι) x).toReal
end Canvas
def reference {ι:Type} (u:Factorial) (P:ι → Pencil) (a:ι → ℚ)
  (w:ℝ) (e:Term (Marker P)) (t:ℝ):ℝ:=
 (limUnder atTop fun F:Level =>
  (⟨u,F,1,zero_lt_one⟩:Canvas).levelLength P a (w•Pole.H) e t)/Canvas.volume a
end CurveBSD.BSD.P2
end
end
