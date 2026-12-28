import Conjectures.Goldbach.Bsd386Dispersion.Volume002
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Defs
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.RingTheory.Etale.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.Flat.Collision
open Finset Block
variable {m:ℕ}
def blockExp (b:Block) (k:Fin m → ℕ):Expn (Site m):=
 ∑ i,k i•eVar (b,i)
lemma blockExp_apply (b:Block) (k:Fin m → ℕ) (c:Block) (j:Fin m):
  blockExp b k (c,j)=if b=c then k j else 0:=by
 by_cases h:b=c <;> simp [blockExp,Finsupp.finsetSum_apply,eVar,
  Finsupp.single_apply,h]
lemma block_weight (w:Site m → ℤ) (b:Block) (k:Fin m → ℕ):
  wt w (blockExp b k) = ∑ i,w (b,i)*(k i:ℤ):=by
 simp only [blockExp,map_sum,map_nsmul,wt_eVar,nsmul_eq_mul,mul_comm]
lemma block_uses {g:Grade (Site m)} {b:Block} {k:Fin m → ℕ}
  (h : ∀ i,(b,i)∈g.zone):Uses g (blockExp b k):=by
 rintro ⟨c,i⟩ hi
 rw [blockExp_apply,ite_eq_right]
 rintro rfl
 exact hi (h i)
lemma block_secondary {w:Site m → ℤ} (b:Block) (k:Fin m → ℕ)
  (h : ∀ i,w (b,i)=2*(i.val:ℤ)+1):
  wt w (blockExp b k)=(wgt k:ℤ):=by
 simp [block_weight,wgt,h]
lemma kernel_initial {e t:ℕ} (S:Slice m e t) (a:Fin t)
  {b c:Block} {w:Site m → ℤ}
  (hb : ∀ i,w (b,i) = -2*S.r a i)
  (hc : ∀ j,w (c,j)=2*(j.val:ℤ)+1):
  Initial w (kernel m b c) (blockExp b (S.r a)+blockExp c (S.c a)):=by
 let p (i j:Fin m):ℕ:=if j.val<S.r a i then 1 else 0
 have hp (i j:Fin m):Initial w (1+letter b i*letter c j)
   (p i j•eVar (b,i)+p i j•eVar (c,j)):=by
  have h:=(Initial.varJet (w:=w) (b,i)).mul (Initial.varJet (c,j))
  dsimp only [p]
  split
  · rw [one_smul,one_smul,add_comm 1]
    exact h.add Initial.one (by rw [map_add,wt_eVar,wt_eVar,map_zero,hb,hc]; omega)
  · rw [zero_smul,zero_smul,add_zero]
    exact Initial.one.add h (by rw [map_add,wt_eVar,wt_eVar,map_zero,hb,hc]; omega)
 suffices (blockExp b (S.r a)+blockExp c (S.c a)) =
   ∑ i, ∑ j,(p i j•eVar (b,i)+p i j•eVar (c,j)) by
  rw [this]
  exact Initial.prod fun i _ => Initial.prod fun j _ => hp i j
 simp only [sum_add_distrib,blockExp]
 congr 1
 · refine sum_congr rfl fun i _ => ?_
   have hi : ∑ j,p i j=S.r a i:=sum_ilt (S.le a i)
   rw [← hi,sum_smul]
 · rw [sum_comm]
   refine sum_congr rfl fun j _ => ?_
   have hj : ∑ i,p i j=S.c a j:=(S.eq a j).symm
   rw [← hj,sum_smul]
variable {e f t u:ℕ}
def target (S:Slice m e t) (T:Slice m f u)
  (i i':Fin t) (j j':Fin u):Expn (Site m):=
 (blockExp B (S.r i)+blockExp A (S.c i')) +
  (blockExp C' (T.r j)+blockExp D (T.c j'))
lemma diagonal (S:Slice m e t) (T:Slice m f u)
  (i i':Fin t) (j j':Fin u):
  cf (target S T i i' j j') (kernel m B A*kernel m C' D) =
   if i=i'∧j=j' then 1 else 0:=by
 let w:Site m → ℤ
  | (B,k) => -2*S.r i k
  | (A,k) => 2*(k.val:ℤ)+1
  | (C',k) => -2*T.r j k
  | (D,k) => 2*(k.val:ℤ)+1
 have h:Initial w (kernel m B A*kernel m C' D) (target S T i i j j):=
  (kernel_initial S i (fun _ => rfl) (fun _ => rfl)).mul
   (kernel_initial T j (fun _ => rfl) (fun _ => rfl))
 have hw:wt w (target S T i i' j j')=wt w (target S T i i j j):=by
  simp only [target,map_add,block_secondary (w:=w) A _ (fun _ => rfl),
   block_secondary (w:=w) D _ (fun _ => rfl)]
  rw [S.level i' i,T.level j' j]
 split
 · next hij =>
    rw [← hij.1, ← hij.2]
    exact h.coeff
 · next hij =>
    by_contra! hn
    have he:=(h.unique hn hw.le).symm
    refine hij ⟨S.inj ?_,T.inj ?_⟩
    · funext k
      simpa [target,blockExp_apply] using congrArg (fun z:Expn (Site m) => z (A,k)) he
    · funext k
      simpa [target,blockExp_apply] using congrArg (fun z:Expn (Site m) => z (D,k)) he
theorem crosses_of_energy {a b p q : ℕ}
    (he : e ≤ m) (hf : f ≤ m)
    (ht : (2*m^2+1) * t ≤ N e)
    (hu : (2*m^2+1) * u ≤ N f)
    (h : 2*(e+f) ≤ a+b)
    (hp : N a * (e+1) ≤ p)
    (hq : N b * (e+1) ≤ q) :
    Crosses (Fin t) (Fin u) p q := by
  obtain ⟨S⟩ := slice_exists he ht
  obtain ⟨T⟩ := slice_exists hf hu
  obtain ⟨w,z,lo,hi,hcol⟩ := collision m ((a:ℤ)-e-f)
  obtain ⟨F,G,hFG⟩ := (expansion_low m).factor (disjoint_lo m) rfl
    (l := (e:ℤ)+f) (w := w) (fun i j _ h => by
      have := lo _ h
      simp only [leftLo,one_mul]
      omega) hp
  obtain ⟨F',G',hFG'⟩ := (expansion_high m).factor (disjoint_hi m) rfl
    (l := f) (w := z) (fun i j hj hz => by
      have := hi _ hz
      simp only [leftHi,neg_one_mul]
      omega) hq
  refine ⟨(fun i j => F (blockExp B (S.r i) + blockExp C' (T.r j))),
    (fun i j => G (blockExp A (S.c i) + blockExp D (T.c j))),
    (fun i j => F' (blockExp B (S.r i) + blockExp D (T.c j))),
    (fun i j => G' (blockExp A (S.c i) + blockExp C' (T.r j))), ?_⟩
  intro i i' j j'
  trans (if i = i' ∧ j = j' then 1 else 0 : ℤ)
  · congr
  dsimp only
  refine (diagonal S T i i' j j').symm.trans ?_
  rw [← hcol,map_add, ← hFG, ← hFG']
  · unfold target; ac_rfl
  all_goals first
    | exact Uses.add (block_uses (fun _ => Or.inl rfl)) (block_uses (fun _ => Or.inr rfl))
    | rw [map_add,block_weight,block_weight]
  · simp [leftHi]
    exact_mod_cast T.bound' j'
  · simp [rhs]
    exact_mod_cast S.bound' i'
  · simp [leftLo]
    exact_mod_cast Nat.add_le_add (S.bound i) (T.bound j)
  · simp [rhs]
    exact_mod_cast S.bound' i'
end CurveBSD.BSD.Flat.Collision
section
open Filter
namespace CurveBSD.BSD.Flat
namespace Collision
open Real Filter Topology
private def energyAt (r:ℝ) (n:ℕ):ℕ := ⌊r*n⌋₊ ^ 2
private lemma energy_lim {r:ℝ} (hr:0<r):
  Tendsto (fun n => energyAt r n/(n:ℝ)^2) atTop (𝓝 (r^2)):=by
 simpa only [Function.comp_def,energyAt,Nat.cast_pow,div_pow] using
  ((tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop).pow 2
private lemma energy_bound {r:ℝ} (hr:0<r):
  ∀ᶠ n in atTop,energyAt r n≤n^3:=by
 filter_upwards [(energy_lim hr).eventually (gt_mem_nhds (show r^2<r^2+1 by linarith)),
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r^2+1)),
  eventually_gt_atTop 0] with n hn hk hn0
 change energyAt r n/(n:ℝ)^2<_ at hn
 have h:=(div_le_iff₀ (by positivity:0<(n:ℝ)^2)).mp (hn.le.trans hk)
 rw [← pow_succ'] at h
 exact_mod_cast h
private def Rate (c:ℝ):Prop:=
 Tendsto (fun n:ℕ => log (N (n^2))/n) atTop (𝓝 c)
private lemma log_lim {c t:ℝ} (hc:0<c) (h:Rate c) (ht:0<t):
  Tendsto (fun n => log (N (energyAt (t/c) n))/n) atTop (𝓝 t):=by
 have hr:=div_pos ht hc
 have ha:Tendsto (fun n:ℕ => ⌊t/c*n⌋₊) atTop atTop:=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
 have H:=(h.comp ha).mul
  ((tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop)
 rw [mul_div_cancel₀ _ hc.ne'] at H
 apply H.congr'
 filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
 dsimp [Function.comp_def,energyAt]
 rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
private lemma log_loss:
  Tendsto (fun n:ℕ => log ((n:ℝ)^7)/n) atTop (𝓝 0):=by
 simp_rw [log_pow,mul_div_assoc]
 simpa [Function.comp_def] using
  ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
   ((7:ℕ):ℝ))
private lemma wire {c t r:ℝ} (hc:0<c) (h:Rate c) (ht:0<t) (hr:t<r):
  ∀ᶠ n:ℕ in atTop,
   (2*(n^3)^2+1) * ⌈exp (n*t)⌉₊ ≤ N (energyAt (r/c) n):=by
 filter_upwards [(log_loss.add (tendsto_const_nhds (x:=t))).eventually_lt
  (log_lim hc h (ht.trans hr)) (by simpa),eventually_ge_atTop 6] with n hn hn6
 have hn6':(6:ℝ)≤n:=by exact_mod_cast hn6
 have hn0:(0:ℝ)<n:=by linarith
 have:=N_pos (energyAt (r/c) n)
 suffices (2*((n:ℝ)^3)^2+1) * ⌈exp (n*t)⌉₊ ≤ (N (energyAt (r/c) n):ℝ) by
  exact_mod_cast this
 calc
  _≤(2*((n:ℝ)^3)^2+1)*(2*exp (n*t)):=by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   have he:1≤exp (n*t):=one_le_exp_iff.mpr (by positivity)
   linarith [Nat.ceil_lt_add_one (exp_pos (n*t)).le]
  _≤(n:ℝ)^7*exp (n*t):=by
   rw [← mul_assoc]
   apply mul_le_mul_of_nonneg_right _ (by positivity)
   have:(1:ℝ)≤(n:ℝ)^6:=one_le_pow₀ (by linarith)
   nlinarith
  _≤_:=by
   rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp]
   field_simp at hn
   linarith
private lemma rank {c p r:ℝ} (hc:0<c) (h:Rate c) (hr:0<r) (hp:r<p):
  ∀ᶠ n:ℕ in atTop, ∀ e≤n^3,
   N (energyAt (r/c) n)*(e+1) ≤ ⌊exp (n*p)⌋₊ := by
 filter_upwards [((log_lim hc h hr).add log_loss).eventually_lt
  (tendsto_const_nhds (x:=p)) (by simpa),eventually_ge_atTop 2] with n hn hn2
 intro e he
 have hn0:0<n:=by omega
 have:e+1≤n^7:=calc
  _≤n^4:=by
   have:1≤n^3:=Nat.one_le_pow _ _ hn0
   nlinarith
  _≤_:=Nat.pow_le_pow_right hn0 (by decide)
 refine (Nat.mul_le_mul_left _ this).trans (Nat.le_floor ?_)
 have:=N_pos (energyAt (r/c) n)
 push_cast
 rw [← log_le_log_iff (by positivity) (by positivity),
  log_mul (by positivity) (by positivity),log_exp]
 rw [← add_div,div_lt_iff₀ (by positivity)] at hn
 linarith
lemma eventually_crosses_core {t u p q:ℝ}
  (ht:0<t) (hu:0<u) (hp:0<p) (hq:0<q)
  (h:2*(t^2+u^2)<p^2+q^2):
  ∀ᶠ n:ℕ in atTop,Crosses
   (Fin ⌈Real.exp (n*t)⌉₊) (Fin ⌈Real.exp (n*u)⌉₊)
   ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊ := by
 obtain ⟨c,hc,hc'⟩:=exists_rate
 have H : ∀ᶠ d:ℝ in 𝓝[>] 0,
   2*((t+d)^2+(u+d)^2)<(p-d)^2+(q-d)^2:=by
  have h1:Continuous (fun d => 2*((t+d)^2+(u+d)^2)):=by fun_prop
  have h2:Continuous (fun d => (p-d)^2+(q-d)^2):=by fun_prop
  exact ((h1.tendsto 0).eventually_lt (h2.tendsto 0) (by simpa)).filter_mono
   nhdsWithin_le_nhds
 obtain ⟨d,hd,hd0,hpd,hqd⟩:=(H.and ((eventually_mem_nhdsWithin).and
  ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)).and
   (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hq))))).exists
 change 0<d at hd0
 have ht':=add_pos ht hd0
 have hu':=add_pos hu hd0
 have hp':=sub_pos.mpr hpd
 have hq':=sub_pos.mpr hqd
 have hd':2*(((t+d)/c)^2+((u+d)/c)^2)<((p-d)/c)^2+((q-d)/c)^2:=by
  simp only [div_pow, ← add_div, ← mul_div_assoc]
  exact div_lt_div_of_pos_right hd (by positivity)
 have E:=(((energy_lim (div_pos ht' hc)).add (energy_lim (div_pos hu' hc))).const_mul 2
  ).eventually_lt ((energy_lim (div_pos hp' hc)).add (energy_lim (div_pos hq' hc))) hd'
 filter_upwards [eventually_gt_atTop 0,E,
  energy_bound (div_pos ht' hc),energy_bound (div_pos hu' hc),
  wire hc hc' ht (lt_add_of_pos_right _ hd0),wire hc hc' hu (lt_add_of_pos_right _ hd0),
  rank hc hc' hp' (sub_lt_self _ hd0),rank hc hc' hq' (sub_lt_self _ hd0)]
  with n hn en te ue wt wu rp rq
 refine crosses_of_energy te ue wt wu ?_ (rp _ te) (rq _ te)
 rw [← add_div, ← add_div, ← mul_div_assoc,
  div_lt_div_iff_of_pos_right (by positivity)] at en
 exact_mod_cast en.le
end Collision
end CurveBSD.BSD.Flat
end
section
open Filter
namespace CurveBSD.BSD.Flat
open Filter
lemma eventually_crosses {t u p q:ℝ}
  (ht:0<t) (hu:0<u) (hp:0<p) (hq:0<q)
  (h:2*(t^2+u^2)<p^2+q^2):
  ∀ᶠ n:ℕ in atTop,Crosses
   (Fin ⌈Real.exp (n*t)⌉₊) (Fin ⌈Real.exp (n*u)⌉₊)
   ⌊Real.exp (n*p)⌋₊ ⌊Real.exp (n*q)⌋₊ := by
 exact Collision.eventually_crosses_core ht hu hp hq h
end CurveBSD.BSD.Flat
end
section
open Filter
namespace CurveBSD.BSD.Flat.Capacity
open BSD.H
variable {P Q K L M:Type}
open Set Filter Topology
open scoped RealInnerProductSpace Classical
variable {n:ℕ}
open MeasureTheory ProbabilityTheory Frequency
abbrev E (n:ℕ):=EuclideanSpace ℝ (Fin n)
abbrev D (n:ℕ):=EuclideanSpace ℝ (Option (Fin n))
abbrev Corner (n:ℕ):=Fin n → Bool
def sign:Bool → ℝ
 | true => 1
 | false => -1
def vertex (i:Corner n):E n := .toLp 2 (fun k => sign (i k)/Real.sqrt n)
lemma vertex_norm (hn:0<n) (i:Corner n) : ‖vertex i‖ = 1:=by
 rw [EuclideanSpace.norm_eq]
 have h (b:Bool):(sign b)^2=1:=by cases b <;> norm_num [sign]
 simp [vertex,sq_abs,div_pow,h,hn.ne']
lemma vertex_injective (hn:0<n):
  Function.Injective (vertex (n:=n)):=by
 intro i j hij
 funext k
 have ha:Real.sqrt (n:ℝ)≠0:=by positivity
 have h:sign (i k)/Real.sqrt n=sign (j k)/Real.sqrt n:=
  congrArg (fun x:E n => x k) hij
 have:=(div_left_inj' ha).mp h
 revert this
 cases (i k) <;> cases (j k) <;> norm_num [sign]
def embed (n:ℕ):E n →ₗᵢ[ℝ] D n where
 toFun x := .toLp 2 fun k => k.elim 0 x.ofLp
 map_add' x y:=by ext k; cases k <;> simp
 map_smul' t x:=by ext k; cases k <;> simp
 norm_map' x:=by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp [Fintype.sum_option]
@[simp] theorem embed_none (x:E n):embed n x none=0:=rfl
@[simp] theorem embed_some (x:E n) (k):embed n x (some k)=x k:=rfl
variable {ι:Type} [Fintype ι]
lemma int_abs (k:ι):
  Integrable (fun q:EuclideanSpace ℝ ι => |q k|) (stdGaussian _):=by
 simpa [EuclideanSpace.inner_single_left] using (int_lin (EuclideanSpace.single k (1:ℝ))).abs
lemma mean_abs (k:ι):
  (∫ q:EuclideanSpace ℝ ι, |q k| ∂stdGaussian _)=2/zed ℝ:=by
 let a:=EuclideanSpace.single k (1:ℝ)
 have h (q:EuclideanSpace ℝ ι) : |q k| = max ⟪a,q⟫ 0+max ⟪-a,q⟫ 0:=by
  simp [a,inner_neg_left,EuclideanSpace.inner_single_left]
 simp_rw [h]
 rw [integral_add,
  pos_part,pos_part]
 · simp [a]
   ring
 all_goals exact (int_lin _).sup (integrable_zero ..)
lemma width_cube (hn:0<n) (z:E n):
  gwidth (Finset.univ.image fun i => z+vertex i)=2*Real.sqrt n:=by
 let s:=Finset.univ.image fun i => z+vertex i
 have hs:s.Nonempty:=Finset.univ_nonempty.image ..
 have h (q:E n):s.sup' hs (⟪·,q⟫) =
   ⟪z,q⟫+(∑ k, |q k|)/Real.sqrt n:=by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x hx => ?_
    obtain ⟨i, -, rfl⟩:=Finset.mem_image.mp hx
    rw [inner_add_left,add_le_add_iff_left,PiLp.inner_apply,Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    change q k*(sign (i k)/Real.sqrt n)≤_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    cases i k
    · simpa [sign] using neg_le_abs (q k)
    · simpa [sign] using le_abs_self (q k)
  · let i:Corner n:=fun k => decide (0≤q k)
    have hi:z+vertex i∈s:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine le_trans ?_ (Finset.le_sup' _ hi)
    rw [inner_add_left,add_le_add_iff_left,PiLp.inner_apply,Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    change _≤q k*(sign (i k)/Real.sqrt n)
    rw [← mul_div_assoc]
    rcases lt_or_ge (q k) 0 with h|h
    · simp [abs_of_neg h,i,h.not_ge,sign]
    · simp [abs_of_nonneg h,i,h,sign]
 change gwidth s=_
 rw [gwidth_eq,dite_eq_left hs, ← zed_real]
 simp_rw [h]
 rw [integral_add (int_lin _),lin_mean,zero_add,integral_div,integral_finsetSum]
 · simp [mean_abs]
   field_simp [zed_pos.ne']
   rw [Real.sq_sqrt (by positivity)]
 · exact fun k _ => int_abs k
 · exact (integrable_finsetSum _ fun k _ => int_abs k).div_const _
def patch (i:Corner n) (R:ℝ):Finset (D n):=
 Finset.univ.image fun j => embed n (R•(vertex j-vertex i))
lemma patch_ne (i:Corner n) (R):(patch i R).Nonempty:=Finset.univ_nonempty.image ..
def gain (i:Corner n) (v:D n) (R:ℝ):ℝ:=
 gwidth (insert v (patch i R))-gwidth (patch i R)
def toggle (i j:Corner n):Option (Fin n) → ℝ
 | none => 1
 | some k => if i k=j k then 1 else -1
lemma toggle_abs (i j:Corner n) (k) : |toggle i j k| = 1:=by
 cases k
 · simp [toggle]
 · rw [toggle]; split <;> norm_num
def spin (i j:Corner n):D n →ₗᵢ[ℝ] D n where
 toFun x := .toLp 2 fun k => toggle i j k*x k
 map_add' x y:=by ext; simp [mul_add]
 map_smul' t x:=by ext; simp [mul_left_comm]
 norm_map' x:=by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp [toggle_abs, -sq_abs]
lemma abs_spin (i j:Corner n) (x:D n) (k) : |spin i j x k| = |x k| := by
 simp [spin,toggle_abs]
def turnCorner (i j x:Corner n):Corner n:=
 fun k => if i k=j k then x k else !(x k)
lemma spin_vertex (i j x:Corner n):
  spin i j (embed n (vertex x))=embed n (vertex (turnCorner i j x)):=by
 ext (_ | k)
 · simp [spin]
 · simp [spin,toggle,vertex,turnCorner]
   split <;> cases x k <;> simp [sign,neg_div]
lemma spin_gain (i j:Corner n) (v:D n) (R:ℝ):
  gain j (spin i j v) R=gain i v R:=by
 have hi:turnCorner i j i=j:=by
  funext k
  unfold turnCorner; cases i k <;> cases j k <;> rfl
 have ht (x):turnCorner i j (turnCorner i j x)=x:=by
  funext k; simp [turnCorner]; split <;> simp
 have hp:patch j R=(patch i R).image (spin i j):=by
  ext y
  simp only [patch,Finset.image_image,Function.comp_def,map_smul,map_sub,
   spin_vertex,hi,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨turnCorner i j x,by rw [ht]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
 unfold gain
 rw [hp, ← Finset.image_insert,gwidth_image_impl,gwidth_image_impl]
def capTerm (i:Corner n) (v:D n) (R:ℝ) (q:D n):ℝ:=
 let c:=(patch i R).sup' (patch_ne i R) (⟪·,q⟫)
 max ⟪v,q⟫ c-c
lemma gain_eq (i:Corner n) (v:D n) (R:ℝ):
  gain i v R=zed ℝ * ∫ q,capTerm i v R q ∂stdGaussian (D n):=by
 rw [gain,gwidth_eq,gwidth_eq,dite_eq_left (by simp),dite_eq_left (patch_ne ..),
  ← mul_sub, ← zed_real, ← integral_sub (int_support _) (int_support _)]
 simp_rw [Finset.sup'_insert (patch_ne i R)]
 rfl
lemma iterm (i:Corner n) (v:D n) (R:ℝ):
  Integrable (capTerm i v R) (stdGaussian _):=
 ((int_lin _).sup (int_support _)).sub (int_support _)
def major (v q:D n):ℝ := ∑ k, |v k| * |q k|
theorem major_nonneg (v q : D n) : 0 ≤ major v q := by unfold major; positivity
theorem term_le (i j : Corner n) (v : D n) (R : ℝ) (q : D n) :
    capTerm j (spin i j v) R q ≤ major v q := by
  have hp : 0 ∈ patch j R := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by simp⟩
  have h := Finset.le_sup' (⟪·,q⟫) hp
  rw [inner_zero_left] at h
  unfold capTerm
  refine sub_le_iff_le_add.mpr (max_le ?_ (le_add_of_nonneg_left (major_nonneg ..)))
  refine le_add_of_le_of_nonneg ?_ h
  rw [PiLp.inner_apply]
  apply Finset.sum_le_sum
  intro k _
  change q k * spin i j v k ≤ _
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_spin, mul_comm]
lemma imajor (v:D n):Integrable (major v) (stdGaussian _):=
 integrable_finsetSum _ fun k _ => (int_abs k).const_mul _
lemma mean_major (v:D n):
  zed ℝ * (∫ q,major v q ∂stdGaussian _)≤2*Real.sqrt (n+1) * ‖v‖ := by
 unfold major
 rw [integral_finsetSum]
 · simp_rw [integral_const_mul,mean_abs, ← Finset.sum_mul]
   have:(∑ k, |v k|)≤Real.sqrt (n+1) * ‖v‖ := by
    rw [EuclideanSpace.norm_eq]
    simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => 1) (fun k => |v k|)
   have hz:0<zed ℝ:=zed_pos
   field_simp
   exact this
 · exact fun k _ => (int_abs k).const_mul _
def capSum (i:Corner n) (v:D n) (R:ℝ) (q:D n):ℝ:=
 ∑ j,capTerm j (spin i j v) R q
theorem eventual_pointwise (hn : 0 < n) (i : Corner n) (v : D n) :
    ∀ᵐ q ∂stdGaussian (D n), ∀ᶠ R in atTop, capSum i v R q ≤ major v q := by
  have h : ∀ᵐ q ∂stdGaussian (D n), ∀ j k, j ≠ k →
      ⟪embed n (vertex j),q⟫ ≠ ⟪embed n (vertex k),q⟫ := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ae_all_iff.mpr fun hjk => ?_
    simpa [inner_sub_left, sub_eq_zero] using gauss_ae_ne (sub_ne_zero.mpr
        ((embed n).injective.ne ((vertex_injective hn).ne hjk)))
  filter_upwards [h] with q hq
  obtain ⟨k, hk, hmax⟩ := Finset.univ.exists_max_image
    (fun j => ⟪embed n (vertex j),q⟫) Finset.univ_nonempty
  have hz : ∀ᶠ R in atTop, ∀ j, j ≠ k → capTerm j (spin i j v) R q = 0 := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
    have hp := sub_pos.mpr ((hmax j (Finset.mem_univ _)).lt_of_ne (hq j k hj))
    filter_upwards [eventually_ge_atTop (⟪spin i j v,q⟫ / _)]
      with R hR
    refine sub_eq_zero.mpr (max_eq_right ?_)
    have hm : embed n (R • (vertex k - vertex j)) ∈ patch j R :=
      Finset.mem_image_of_mem _ hk
    refine le_trans ?_ (Finset.le_sup' _ hm)
    rw [map_smul, real_inner_smul_left, map_sub, inner_sub_left]
    exact (div_le_iff₀ hp).mp hR
  filter_upwards [hz] with R hR
  rw [capSum, Finset.sum_eq_single k (fun j _ hj => hR j hj) (by simp)]
  exact term_le ..
lemma gain_limit (hn:0<n) (i:Corner n) (v:D n):
  ∃ f:ℝ → ℝ,(∀ R,Fintype.card (Corner n)*gain i v R≤f R) ∧
   ∃ b,Tendsto f atTop (𝓝 b)∧b≤2*Real.sqrt (n+1) * ‖v‖ := by
 have ii (R):Integrable (capSum i v R) (stdGaussian _):=
  integrable_finsetSum _ fun _ _ => iterm ..
 refine ⟨fun R => zed ℝ * ∫ q,max (capSum i v R q) (major v q) ∂stdGaussian _,
  fun R => ?_,_, ?_,mean_major v⟩
 · have h:zed ℝ * (∫ q,capSum i v R q ∂stdGaussian _) =
     Fintype.card (Corner n)*gain i v R:=by
    unfold capSum
    rw [integral_finsetSum _ (fun _ _ => iterm ..),Finset.mul_sum]
    simp_rw [← gain_eq,spin_gain]
    simp
   rw [← h]
   exact mul_le_mul_of_nonneg_left
    (integral_mono (ii R) ((ii R).sup (imajor v)) (fun _ => le_max_left ..)) zed_pos.le
 · apply Tendsto.const_mul
   let N:ℝ:=Fintype.card (Corner n)
   refine tendsto_integral_filter_of_dominated_convergence
    (fun q => (N+1)*major v q)
    (Eventually.of_forall fun R => ((ii R).sup (imajor v)).1)
    (Eventually.of_forall fun R => Eventually.of_forall fun q => ?_)
    ((imajor v).const_mul _) ?_
   · rw [Real.norm_of_nonneg ((major_nonneg ..).trans (le_max_right ..)),add_mul,one_mul]
     refine max_le (le_add_of_le_of_nonneg ?_ (major_nonneg ..))
      (le_add_of_nonneg_left (mul_nonneg (by unfold N; positivity) (major_nonneg ..)))
     simpa [capSum,N] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term_le i j v R q)
   · filter_upwards [eventual_pointwise hn i v] with q hq
     exact tendsto_const_nhds.congr' (hq.mono fun R hR => (max_eq_right hR).symm)
end CurveBSD.BSD.Flat.Capacity
end
namespace CurveBSD
open IsDedekindDomain NumberField
namespace BSD
abbrev GalAbs (K:Type*) [Field K]:=Gal(AlgebraicClosure K/K)
class LocalFld (F:Type*) [NontriviallyNormedField F]:Prop
  extends IsUltrametricDist F,ProperSpace F,CharZero F
instance (p:ℕ) [Fact p.Prime]:LocalFld ℚ_[p] where
structure FiniteModel where
 F:Type
 [field:NontriviallyNormedField F]
 [isLocal:LocalFld F]
 p:Nat.Primes
 [normed:NormedAlgebra ℚ_[p] F]
 [finiteDimensional:FiniteDimensional ℚ_[p] F]
structure InfiniteModel where
 F:Type
 [field:RCLike F]
noncomputable instance projection15L66p1:BsdAux.TypeOf (@FiniteModel.field) := @FiniteModel.field
noncomputable instance projection15L66p2:BsdAux.TypeOf (@FiniteModel.isLocal) := @FiniteModel.isLocal
noncomputable instance projection15L66p3:BsdAux.TypeOf (@FiniteModel.normed) := @FiniteModel.normed
noncomputable instance projection15L66p4:BsdAux.TypeOf (@FiniteModel.finiteDimensional) := @FiniteModel.finiteDimensional
namespace InfiniteModel
variable (M:InfiniteModel)
instance:NontriviallyNormedField M.F:=letI:=M.field; inferInstance
instance:NormedAlgebra ℝ M.F:=letI:=M.field; inferInstance
instance:ProperSpace M.F:=by let:=M.field; infer_instance
instance:FiniteDimensional ℝ M.F:=by let:=M.field; infer_instance
instance:CharZero M.F:=by let:=M.field; infer_instance
end InfiniteModel
structure CompletionModel where
 F:Type
 [field:NontriviallyNormedField F]
 [proper:ProperSpace F]
 [charZero:CharZero F]
noncomputable instance projection15L88p1:BsdAux.TypeOf (@CompletionModel.field) := @CompletionModel.field
noncomputable instance projection15L88p2:BsdAux.TypeOf (@CompletionModel.proper) := @CompletionModel.proper
noncomputable instance projection15L88p3:BsdAux.TypeOf (@CompletionModel.charZero) := @CompletionModel.charZero
abbrev models {A B:Type} (f:A → FiniteModel) (g:B → InfiniteModel):
  A⊕B → CompletionModel
 | .inl i => { F:=(f i).F }
 | .inr i => { F:=(g i).F }
class Places (K:Type) [Field K] [NumberField K] where
 fin:Type
 prime:fin ≃ HeightOneSpectrum (𝓞 K)
 finiteModel:fin → FiniteModel
 inf:Type
 arch:inf ≃ InfinitePlace K
 infiniteModel:inf → InfiniteModel
 q:fin → ℕ
 q_spec (i):q i=Ideal.absNorm (prime i).asIdeal
 alg (w:fin⊕inf):Algebra K (models finiteModel infiniteModel w).F
 dense (w:fin⊕inf):DenseRange (alg w).algebraMap
 finite_spec (i:fin) (x:K):
  ‖(alg (.inl i)).algebraMap x‖ ≤ 1 ↔ (prime i).valuation K x≤1
 infinite_spec (i:inf) (x:K):
  ‖(alg (.inr i)).algebraMap x‖ = arch i x
abbrev FPlace (K:Type) [Field K] [NumberField K] [Places K]:=Places.fin K
abbrev IPlace (K:Type) [Field K] [NumberField K] [Places K]:=Places.inf K
namespace FPlace
variable {K:Type} [Field K] [NumberField K] [Places K]
def equivPrime:FPlace K ≃ HeightOneSpectrum (𝓞 K):=Places.prime
def toPrime (v:FPlace K):HeightOneSpectrum (𝓞 K):=equivPrime v
abbrev asIdeal (v:FPlace K):Ideal (𝓞 K):=v.toPrime.asIdeal
abbrev Completion (v:FPlace K):=(Places.finiteModel v).F
instance (v:FPlace K):Algebra K v.Completion:=
 Places.alg (.inl v)
lemma dense (v:FPlace K):DenseRange (algebraMap K v.Completion):=
 Places.dense (.inl v)
lemma norm_le_one_iff (v:FPlace K) (x:K):
  ‖algebraMap K v.Completion x‖ ≤ 1 ↔ v.toPrime.valuation K x≤1:=
 Places.finite_spec v x
abbrev p (v:FPlace K):Nat.Primes:=(Places.finiteModel v).p
abbrev q (v:FPlace K):ℕ:=Places.q v
lemma q_eq (v:FPlace K):v.q=Ideal.absNorm v.asIdeal:=Places.q_spec v
lemma one_lt_q (v:FPlace K):1<v.q:=
 v.q_eq.symm ▸ NumberField.HeightOneSpectrum.one_lt_absNorm v.toPrime
lemma q_pos (v:FPlace K):0<v.q:=Nat.zero_lt_one.trans v.one_lt_q
instance (v:FPlace K):NeZero v.q:=⟨v.q_pos.ne'⟩
def localDegree (v:FPlace K):ℕ:=Module.finrank ℚ_[v.p] v.Completion
def below (E:Type) [Field E] [NumberField E] [Places E] [Algebra E K]
  (v:FPlace K):FPlace E:=
 equivPrime.symm (v.toPrime.under (𝓞 E))
end FPlace
namespace IPlace
variable {K:Type} [Field K] [NumberField K] [Places K]
def equivInfinite:IPlace K ≃ InfinitePlace K:=Places.arch
def toInfinite (v:IPlace K):InfinitePlace K:=equivInfinite v
abbrev Completion (v:IPlace K):=(Places.infiniteModel v).F
abbrev rclike (v:IPlace K):RCLike v.Completion:=(Places.infiniteModel v).field
instance (v:IPlace K):Algebra K v.Completion:=
 Places.alg (.inr v)
lemma dense (v:IPlace K):DenseRange (algebraMap K v.Completion):=
 Places.dense (.inr v)
lemma norm_eq (v:IPlace K) (x:K):
  ‖algebraMap K v.Completion x‖ = v.toInfinite x:=
 Places.infinite_spec v x
def localDegree (v:IPlace K):ℕ:=Module.finrank ℝ v.Completion
instance:Finite (IPlace K):=Finite.of_equiv _ equivInfinite.symm
def below (E:Type) [Field E] [NumberField E] [Places E] [Algebra E K]
  (v:IPlace K):IPlace E:=
 equivInfinite.symm (v.toInfinite.comap (algebraMap E K))
end IPlace
inductive Place (K:Type) [Field K] [NumberField K] [Places K] where
| finite:FPlace K → Place K
| infinite:IPlace K → Place K
namespace Place
variable {K:Type} [Field K] [NumberField K] [Places K]
abbrev toSum:Place K → FPlace K⊕IPlace K
 | .finite v => .inl v
 | .infinite v => .inr v
abbrev Completion (v:Place K):=
 (models Places.finiteModel Places.infiniteModel v.toSum).F
instance (v:Place K):Algebra K v.Completion:=Places.alg v.toSum
lemma dense (v:Place K):DenseRange (algebraMap K v.Completion):=
 Places.dense v.toSum
def localDegree:Place K → ℕ
 | .finite v => v.localDegree
 | .infinite v => v.localDegree
def modulus (v:Place K) (x:v.Completion):ℝ := ‖x‖ ^ v.localDegree
def below (E:Type) [Field E] [NumberField E] [Places E] [Algebra E K]:
  Place K → Place E
 | .finite v => .finite (v.below E)
 | .infinite v => .infinite (v.below E)
end Place
open Rat.HeightOneSpectrum in
instance:Places ℚ where
 fin:=Nat.Primes
 prime:=primesEquiv.symm
 finiteModel p:={ F:=ℚ_[p],p:=p }
 inf:=Unit
 arch:=Equiv.ofUnique _ _
 infiniteModel _:={ F:=ℝ }
 q p:=p
 q_spec p:=by
  change (p:ℕ)=Ideal.absNorm ((Ideal.span {(p:ℤ)}).map
   (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm)
  rw [Ideal.map_span,Set.image_singleton,map_natCast,Ideal.absNorm_span_natCast,
   RingOfIntegers.rank,Module.finrank_self,pow_one]
 alg _:=DivisionRing.toRatAlgebra
 dense w:=by
  cases w with
  | inl p => exact Padic.denseRange_ratCast p
  | inr _ => exact (Rat.denseRange_cast (𝕜:=ℝ))
 finite_spec p x:=by
  change ‖(x:ℚ_[p])‖ ≤ 1 ↔ _
  rw [Padic.norm_rat_le_one_iff_padicValuation_le_one]
  have h:=valuation_equiv_padicValuation
   (primesEquiv.symm p:HeightOneSpectrum (𝓞 ℚ))
  simp only [Equiv.apply_symm_apply] at h
  exact (Valuation.isEquiv_iff_val_le_one.mp h).symm
 infinite_spec _ x:=by
  change ‖(x:ℝ)‖ = _
  rw [Rat.infinitePlace_apply,Rat.cast_abs,Real.norm_eq_abs]
abbrev ratPlace (p:Nat.Primes):FPlace ℚ:=p
instance:Unique (IPlace ℚ):=(inferInstance:Unique Unit)
abbrev ratInf:IPlace ℚ:=()
section Local
variable (F:Type*) [NormedField F] [IsUltrametricDist F]
def localSubring:ValuationSubring F :=
 { carrier:={x | ‖x‖ ≤ 1}
 , zero_mem':=norm_zero.trans_le zero_le_one
 , one_mem':=norm_one.le
 , mul_mem' hx hy:=(norm_mul _ _).trans_le <| le_trans (mul_le_of_le_one_left (norm_nonneg _) hx) hy
 , neg_mem' hx:=(norm_neg _).trans_le hx
 , add_mem' hx hy:=(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
 , mem_or_inv_mem' x:=by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    exact (le_total ‖x‖ 1).imp id fun h =>
     (norm_inv x).trans_le (inv_le_one_of_one_le₀ h) }
abbrev LocalInt:Type _ := ↥(localSubring F)
abbrev LocalRes:=IsLocalRing.ResidueField (LocalInt F)
end Local
end BSD
end CurveBSD
end
section
noncomputable section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD
section Krull
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
lemma gal_eventually_one [Algebra.IsIntegral K L] (x:L):
  ∀ᶠ σ:Gal(L/K) in 𝓝 1,σ x=x:=
 (stabilizer_isOpen_of_isIntegral (K:=K) x).mem_nhds
  (show (1:Gal(L/K))∈MulAction.stabilizer _ x from Subgroup.one_mem _)
lemma tendsto_gal_one {X:Type*} {l:Filter X} (f:X → Gal(L/K))
  (h : ∀ x:L, ∀ᶠ y in l,f y x=x):
  Tendsto f l (𝓝 1):=by
 intro s hs
 rw [Filter.mem_map]
 obtain ⟨E,hE,hsub⟩:=(krullTopology_mem_nhds_one_iff K L s).mp hs
 let b:=Module.finBasis K E
 have hb : ∀ᶠ y in l, ∀ i,f y (b i)=(b i:L):=
  eventually_all.mpr (fun i => h _)
 refine hb.mono fun y hy => hsub ?_
 apply (E.mem_fixingSubgroup_iff _).mpr
 have hf:(f y).toLinearMap.comp E.val.toLinearMap=E.val.toLinearMap:=
  b.ext hy
 intro x hx
 exact DFunLike.congr_fun hf ⟨x,hx⟩
end Krull
section Restrict
variable {K E L M:Type*} [Field K] [Field E] [Field L] [Field M]
 [Algebra K E] [Algebra K L] [Algebra K M] [Algebra L M]
 [IsScalarTower K L M] [Normal K E]
def galRestrictHom (i:E →ₐ[K] M):Gal(M/L) →* Gal(E/K):=
 letI:=i.toRingHom.toAlgebra
 haveI:IsScalarTower K E M := .of_algebraMap_eq (fun x => (i.commutes x).symm)
 (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom K)
lemma galRestrictHom_apply (i:E →ₐ[K] M) (σ:Gal(M/L)) (x:E):
  i (galRestrictHom i σ x)=σ (i x):=
 letI:=i.toRingHom.toAlgebra
 haveI:IsScalarTower K E M := .of_algebraMap_eq (fun x => (i.commutes x).symm)
 (σ.restrictScalars K).restrictNormal_commutes E x
variable [Algebra.IsIntegral L M]
def galRestrict (i:E →ₐ[K] M):Gal(M/L) →ₜ* Gal(E/K) where
 toMonoidHom:=galRestrictHom i
 continuous_toFun:=continuous_of_continuousAt_one (galRestrictHom (L:=L) i) (by
  rw [ContinuousAt,map_one]
  apply tendsto_gal_one
  intro x
  filter_upwards [gal_eventually_one (K:=L) (i x)] with σ h
  exact i.injective ((galRestrictHom_apply i σ x).trans h))
lemma galRestrict_apply (i:E →ₐ[K] M) (σ:Gal(M/L)) (x:E):
  i (galRestrict i σ x)=σ (i x):=
 galRestrictHom_apply i σ x
end Restrict
namespace GalAbs
variable {K L E:Type*} [Field K] [Field L] [Field E]
 [Algebra K L] [Algebra K E]
variable (K L) in
def lift:AlgebraicClosure K →ₐ[K] AlgebraicClosure L:=IsAlgClosed.lift
def restrict (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  GalAbs L →ₜ* GalAbs K:=
 galRestrict i
lemma restrict_apply (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (σ:GalAbs L) (x:AlgebraicClosure K):
  i (restrict i σ x)=σ (i x):=
 galRestrict_apply i σ x
variable [Normal K E]
def quotient (i:E →ₐ[K] AlgebraicClosure K):GalAbs K →ₜ* Gal(E/K):=
 galRestrict i
lemma quotient_apply (i:E →ₐ[K] AlgebraicClosure K) (σ:GalAbs K) (x:E):
  i (quotient i σ x)=σ (i x):=
 galRestrict_apply i σ x
lemma quotient_surjective (i:E →ₐ[K] AlgebraicClosure K):
  Function.Surjective (quotient i):=by
 let:=i.toRingHom.toAlgebra
 have:IsScalarTower K E (AlgebraicClosure K):=
  .of_algebraMap_eq (fun x => (i.commutes x).symm)
 intro σ
 obtain ⟨τ,h⟩:=AlgEquiv.restrictNormalHom_surjective (E:=AlgebraicClosure K) σ
 exact ⟨τ,h⟩
end GalAbs
namespace Place
variable {K:Type} [Field K] [NumberField K] [Places K] (v:Place K)
def prolong:AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion:=
 GalAbs.lift _ _
def loc:GalAbs v.Completion →ₜ* GalAbs K:=
 GalAbs.restrict v.prolong
lemma loc_apply (σ:GalAbs v.Completion) (x:AlgebraicClosure K):
  v.prolong (v.loc σ x)=σ (v.prolong x):=
 GalAbs.restrict_apply _ _ _
def decomp:Subgroup (GalAbs K):=v.loc.toMonoidHom.range
end Place
namespace LocalNorm
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
scoped instance:NormedField (AlgebraicClosure F):=
 spectralNorm.normedField F _
scoped instance:NormedAlgebra F (AlgebraicClosure F):=
 spectralNorm.normedAlgebra F _
scoped instance:IsUltrametricDist (AlgebraicClosure F):=
 IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  (isNonarchimedean_spectralNorm (K:=F))
end LocalNorm
open scoped LocalNorm
section Local
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
variable {F} in
lemma GalAbs.norm_apply (σ:GalAbs F) (x:AlgebraicClosure F) : ‖σ x‖ = ‖x‖ :=
 (spectralNorm_eq_of_equiv σ x).symm
def localInertia:Subgroup (GalAbs F) where
 carrier:={σ | ∀ x:AlgebraicClosure F, ‖x‖ ≤ 1 → ‖σ x-x‖ < 1}
 one_mem':=by intro x _; simp
 mul_mem' {σ τ} hσ hτ x hx:=by
  change ‖σ (τ x)-x‖ < 1
  rw [← sub_add_sub_cancel (σ (τ x)) (τ x) x]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
   (max_lt (hσ _ ((τ.norm_apply _).trans_le hx)) (hτ _ hx))
 inv_mem' {σ} h x hx:=by
  rw [← σ.norm_apply,map_sub,show σ (σ⁻¹ x)=x from by simp,norm_sub_rev]
  exact h _ hx
instance:(localInertia F).Normal where
 conj_mem σ h τ x hx:=by
  let y:=τ⁻¹ x
  have hy : ‖y‖ ≤ 1:=(GalAbs.norm_apply _ _).trans_le hx
  have e:τ y=x:=by simp [y]
  change ‖τ (σ y)-x‖ < 1
  simpa only [map_sub,e] using
   show ‖τ (σ y-y)‖ < 1 from (τ.norm_apply _).trans_lt (h _ hy)
def IsLocalArithFrob (σ:GalAbs F):Prop:=
 ∀ x:AlgebraicClosure F, ‖x‖ ≤ 1 →
  ‖σ x-x^Nat.card (LocalRes F)‖ < 1
def localFrob:GalAbs F:=Classical.epsilon (IsLocalArithFrob F)
end Local
namespace FPlace
variable {K:Type} [Field K] [NumberField K] [Places K] (v:FPlace K)
abbrev prolong:AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion:=
 (Place.finite v).prolong
abbrev loc:GalAbs v.Completion →ₜ* GalAbs K:=
 (Place.finite v).loc
abbrev decomp:Subgroup (GalAbs K):=(Place.finite v).decomp
def inertia:Subgroup (GalAbs K):=
 (localInertia v.Completion).map v.loc.toMonoidHom
def arithFrob:GalAbs K:=v.loc (localFrob v.Completion)
lemma arithFrob_mem_decomp:v.arithFrob∈v.decomp:=⟨_,rfl⟩
lemma inertia_le_decomp:v.inertia≤v.decomp:=by
 rintro _ ⟨x,_,rfl⟩
 exact ⟨_,rfl⟩
lemma decomp_le_normalizer_inertia:v.decomp≤Subgroup.normalizer v.inertia:=by
 have H (g) (hg:g∈v.decomp) (x) (hx:x∈v.inertia):
   g*x*g⁻¹∈v.inertia:=by
  obtain ⟨g,rfl⟩:=hg
  obtain ⟨x,hx,rfl⟩:=hx
  have n:(localInertia v.Completion).Normal:=inferInstance
  exact ⟨_,n.conj_mem x hx g,by rw [map_mul,map_mul,map_inv]⟩
 intro g hg
 rw [Subgroup.mem_normalizer_iff]
 exact fun x => ⟨H g hg x,fun h => by
  simpa [mul_assoc] using H _ (v.decomp.inv_mem hg) _ h⟩
lemma arithFrob_mem_normalizer:v.arithFrob∈Subgroup.normalizer v.inertia:=
 v.decomp_le_normalizer_inertia v.arithFrob_mem_decomp
end FPlace
namespace IPlace
variable {K:Type} [Field K] [NumberField K] [Places K] (v:IPlace K)
abbrev prolong:AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion:=
 (Place.infinite v).prolong
abbrev loc:GalAbs v.Completion →ₜ* GalAbs K:=
 (Place.infinite v).loc
abbrev decomp:Subgroup (GalAbs K):=(Place.infinite v).decomp
end IPlace
end BSD
end CurveBSD
end
end
noncomputable section
namespace CurveBSD
open NumberField
namespace BSD
namespace IPlace
variable {K:Type} [Field K] [NumberField K] [Places K] (v:IPlace K)
def toComplex:AlgebraicClosure v.Completion ≃ₐ[ℝ] ℂ:=
 letI:IsAlgClosure ℝ ℂ:=⟨inferInstance,inferInstance⟩
 IsAlgClosure.equivOfAlgebraic ℝ v.Completion _ _
def complexClosure:AlgebraicClosure K →ₐ[ℚ] ℂ:=
 (v.toComplex.toAlgHom.restrictScalars ℚ).comp (v.prolong.restrictScalars ℚ)
def complexCompletion:v.Completion →ₐ[ℝ] ℂ:=
 v.toComplex.toAlgHom.comp (IsScalarTower.toAlgHom ℝ v.Completion _)
def complexEmbedding:K →+* ℂ:=
 v.complexCompletion.toRingHom.comp (algebraMap K v.Completion)
lemma complexClosure_apply (x:AlgebraicClosure K):
  v.complexClosure x=v.toComplex (v.prolong x):=rfl
end IPlace
lemma norm_algHom_of_finite {k F L:Type*}
  [NontriviallyNormedField k] [CompleteSpace k]
  [NormedField F] [NormedField L]
  [NormedAlgebra k F] [NormedAlgebra k L] [FiniteDimensional k F]
  (f:F →ₐ[k] L) (x:F) : ‖f x‖ = ‖x‖ := by
 by_cases hx:x=0
 · simp [hx]
 have h (y:F) (hy:y≠0) : ‖f y‖ ≤ ‖y‖ := by
  let g:=f.toLinearMap.toContinuousLinearMap
  by_contra! H
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt ‖g‖ ((one_lt_div (norm_pos_iff.mpr hy)).mpr H)
  rw [div_pow,lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hy) n), ← norm_pow,
   ← norm_pow, ← map_pow] at hn
  exact hn.not_ge (g.le_opNorm _)
 apply le_antisymm (h x hx)
 have h':=h x⁻¹ (inv_ne_zero hx)
 rwa [map_inv₀,norm_inv,norm_inv,inv_le_inv₀ (norm_pos_iff.mpr ((map_ne_zero f).mpr hx))
  (norm_pos_iff.mpr hx)] at h'
namespace IPlace
variable {K:Type} [Field K] [NumberField K] [Places K] (v:IPlace K)
lemma norm_complexCompletion (x:v.Completion):
  ‖v.complexCompletion x‖ = ‖x‖ :=
 norm_algHom_of_finite _ _
lemma norm_complexEmbedding (x:K):
  ‖v.complexEmbedding x‖ = v.toInfinite x:=
 (v.norm_complexCompletion _).trans (v.norm_eq _)
end IPlace
def qbarComplex:AlgebraicClosure ℚ →ₐ[ℚ] ℂ:=ratInf.complexClosure
end BSD
end CurveBSD
end
section
noncomputable section
namespace CurveBSD.BSD
open Topology IsLocalRing
variable {F:Type*} [NormedField F] [IsUltrametricDist F]
namespace LocalInt
lemma norm_coe (x:LocalInt F) : ‖(x:F)‖ = ‖x‖ := rfl
lemma norm_le_one (x:LocalInt F) : ‖x‖ ≤ 1:=x.property
lemma dvd_iff {x y:LocalInt F}:x∣y ↔ ‖y‖ ≤ ‖x‖ := by
 constructor
 · rintro ⟨z,rfl⟩
   rw [norm_mul]
   exact mul_le_of_le_one_right (norm_nonneg _) z.norm_le_one
 · intro h
   by_cases hx:x=0
   · simpa [hx] using h
   have hx':(x:F)≠0:=fun H => hx (Subtype.ext H)
   have hz : ‖(y:F)/x‖ ≤ 1:=by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hx')).mpr h
   exact ⟨⟨_,hz⟩,Subtype.ext (mul_div_cancel₀ _ hx').symm⟩
lemma isUnit_iff {x:LocalInt F}:IsUnit x ↔ ‖x‖ = 1:=by
 rw [isUnit_iff_dvd_one,dvd_iff,norm_one]
 exact ⟨le_antisymm x.norm_le_one,Eq.ge⟩
lemma mem_maximalIdeal_iff {x:LocalInt F}:
  x∈maximalIdeal (LocalInt F) ↔ ‖x‖ < 1:=by
 change ¬ IsUnit x ↔ _
 rw [isUnit_iff]
 exact ⟨lt_of_le_of_ne x.norm_le_one,ne_of_lt⟩
lemma residue_eq_zero {x:LocalInt F}:residue _ x=0 ↔ ‖x‖ < 1:=
 (residue_eq_zero_iff _).trans mem_maximalIdeal_iff
lemma residue_eq {x y:LocalInt F}:residue _ x=residue _ y ↔ ‖x-y‖ < 1:=by
 rw [← sub_eq_zero, ← map_sub,residue_eq_zero]
variable (F)
lemma set_eq_closedBall:(localSubring F:Set F)=Metric.closedBall 0 1:=by
 ext
 rw [Metric.mem_closedBall,dist_zero_right]
 rfl
lemma isOpen:IsOpen (localSubring F:Set F):=by
 rw [set_eq_closedBall]
 exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
lemma isOpenEmbedding_coe:IsOpenEmbedding (fun x:LocalInt F => (x:F)):=
 (isOpen F).isOpenEmbedding_subtypeVal
lemma isClosed:IsClosed (localSubring F:Set F):=by
 rw [set_eq_closedBall]
 exact Metric.isClosed_closedBall
instance [CompleteSpace F]:CompleteSpace (LocalInt F):=
 (isClosed F).completeSpace_coe
instance [ProperSpace F]:CompactSpace (LocalInt F):=
 have:IsCompact (localSubring F:Set F):=by
  rw [set_eq_closedBall]
  exact isCompact_closedBall _ _
 isCompact_iff_compactSpace.mp this
lemma isLocallyConstant_residue:IsLocallyConstant (residue (LocalInt F)):=by
 rw [IsLocallyConstant.iff_exists_open]
 intro x
 refine ⟨Metric.ball x 1,Metric.isOpen_ball,Metric.mem_ball_self one_pos, ?_⟩
 intro y hy
 rw [residue_eq, ← dist_eq_norm]
 exact hy
instance [ProperSpace F]:Finite (LocalRes F):=by
 have h:=(isLocallyConstant_residue F).range_finite
 rw [Set.range_eq_univ.mpr residue_surjective,Set.finite_univ_iff] at h
 exact h
variable {F}
lemma isOpen_ideal {I:Ideal (LocalInt F)} (hI:I≠⊥):IsOpen (I:Set (LocalInt F)):=by
 obtain ⟨x,hx,h⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hI
 apply I.toAddSubgroup.isOpen_of_mem_nhds (g:=0)
 refine Metric.mem_nhds_iff.mpr ⟨‖x‖, norm_pos_iff.mpr h,fun y hy => ?_⟩
 rw [Metric.mem_ball,dist_zero_right] at hy
 exact I.mem_of_dvd (dvd_iff.mpr hy.le) hx
lemma isClosed_ideal (I:Ideal (LocalInt F)):IsClosed (I:Set (LocalInt F)):=by
 by_cases hI:I=⊥
 · rw [hI]
   exact isClosed_singleton
 exact I.toAddSubgroup.isClosed_of_isOpen (isOpen_ideal hI)
end LocalInt
variable {E:Type*} [NormedField E] [IsUltrametricDist E]
section Map
variable (f:F →+* E) (hf : ∀ x, ‖f x‖ = ‖x‖)
abbrev LocalInt.map:LocalInt F →+* LocalInt E where
 toFun x:=⟨f x,(hf x).trans_le x.norm_le_one⟩
 map_zero':=Subtype.ext (map_zero f)
 map_one':=Subtype.ext (map_one f)
 map_add' x y:=Subtype.ext (map_add f (x:F) (y:F))
 map_mul' x y:=Subtype.ext (map_mul f (x:F) (y:F))
lemma LocalInt.isometry_map:Isometry (LocalInt.map f hf):=
 AddMonoidHomClass.isometry_of_norm _ (fun x => hf x)
instance:IsLocalHom (LocalInt.map f hf) where
 map_nonunit x h:=
  LocalInt.isUnit_iff.mpr ((hf x).symm.trans (LocalInt.isUnit_iff.mp h))
def LocalRes.map:LocalRes F →+* LocalRes E:=
 ResidueField.map (LocalInt.map f hf)
lemma LocalRes.map_residue (x:LocalInt F):
  LocalRes.map f hf (residue _ x)=residue _ (LocalInt.map f hf x):=rfl
end Map
variable [NormedAlgebra F E]
variable (F E) in
abbrev LocalInt.alg:Algebra (LocalInt F) (LocalInt E) where
 smul x y:=⟨(x:F)•(y:E),by
  change ‖(x:F)•(y:E)‖ ≤ 1
  exact (norm_smul_le _ _).trans (le_trans (mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one) y.norm_le_one)⟩
 algebraMap:=LocalInt.map (algebraMap F E) (norm_algebraMap' E)
 commutes' x y:=mul_comm _ _
 smul_def' x y:=Subtype.ext (Algebra.smul_def (x:F) (y:E))
namespace LocalIntAlgebra
noncomputable scoped instance (priority:=100) projection213L175p1:BsdAux.TypeOf (@LocalInt.alg) := @LocalInt.alg
end LocalIntAlgebra
open scoped LocalIntAlgebra
variable (F E)
instance:IsLocalHom (algebraMap (LocalInt F) (LocalInt E)):=
 inferInstanceAs (IsLocalHom (LocalInt.map (algebraMap F E) (norm_algebraMap' E)))
lemma LocalInt.scalarTower:
  IsScalarTower (LocalInt F) (LocalInt E) E:=
 .of_algebraMap_eq (fun _ => rfl)
lemma LocalInt.isometry_algebraMap:
  Isometry (algebraMap (LocalInt F) (LocalInt E)):=
 LocalInt.isometry_map (algebraMap F E) (norm_algebraMap' E)
lemma LocalRes.map_algebraMap:
  LocalRes.map (algebraMap F E) (norm_algebraMap' E) =
   algebraMap (LocalRes F) (LocalRes E):=by
 ext x
 obtain ⟨x,rfl⟩:=residue_surjective x
 rfl
variable (L:Type*) [NormedField L] [IsUltrametricDist L]
 [NormedAlgebra F L] [NormedAlgebra E L] [IsScalarTower F E L]
lemma LocalInt.scalarTower_trans:
  IsScalarTower (LocalInt F) (LocalInt E) (LocalInt L):=
 .of_algebraMap_eq (fun x => Subtype.ext (IsScalarTower.algebraMap_apply F E L x))
end CurveBSD.BSD
end
end
section
noncomputable section
namespace CurveBSD.BSD
section
variable {L:Type} [Field L] [NumberField L] [Places L]
instance (priority:=90) (v:FPlace ℚ):
  NontriviallyNormedField (Place.finite v).Completion:=
 (inferInstance:NontriviallyNormedField v.Completion)
instance (priority:=90) (v:IPlace ℚ):
  NontriviallyNormedField (Place.infinite v).Completion:=
 (inferInstance:NontriviallyNormedField v.Completion)
instance (priority:=90) (v:FPlace ℚ):LocalFld (Place.finite v).Completion:=
 (inferInstance:LocalFld v.Completion)
instance (priority:=90) (w:FPlace L):
  NormedAlgebra (ratPlace w.p).Completion w.Completion:=
 (inferInstance:NormedAlgebra ℚ_[w.p] w.Completion)
instance (priority:=90) (w:IPlace L):
  NormedAlgebra ratInf.Completion w.Completion:=
 (inferInstance:NormedAlgebra ℝ w.Completion)
end
namespace PlaceNorm
open scoped LocalNorm
section Arch
variable (F:Type) [NontriviallyNormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
def archEquiv:AlgebraicClosure F ≃ₐ[ℝ] ℂ:=
 letI:IsAlgClosure ℝ ℂ:=⟨inferInstance,inferInstance⟩
 IsAlgClosure.equivOfAlgebraic ℝ F _ _
scoped instance (priority:=900):NormedField (AlgebraicClosure F):=
 NormedField.induced _ _ (archEquiv F) (archEquiv F).injective
scoped instance (priority:=900):NormedAlgebra F (AlgebraicClosure F) where
 norm_smul_le r x:=by
  have h : ‖algebraMap F (AlgebraicClosure F) r‖ = ‖r‖ :=
   norm_algHom_of_finite
    ((archEquiv F).toAlgHom.comp (IsScalarTower.toAlgHom ℝ F _)) r
  rw [Algebra.smul_def,norm_mul,h]
end Arch
variable {K:Type} [Field K] [NumberField K] [Places K]
abbrev byCases (v:Place K):NormedField (AlgebraicClosure v.Completion):=
 Place.rec (motive:=fun w:Place K => NormedField (AlgebraicClosure w.Completion))
  (fun _ => inferInstance) (fun _ => inferInstance) v
scoped instance (v:Place K):NormedField (AlgebraicClosure v.Completion) where
 toNorm:=(byCases v).toNorm
 toMetricSpace:=(byCases v).toMetricSpace
 dist_eq:=by
  cases v <;> exact NormedField.dist_eq
 norm_mul:=by
  cases v <;> exact norm_mul
scoped instance (v:Place K):
  NormedAlgebra v.Completion (AlgebraicClosure v.Completion) where
 norm_smul_le:=by
  cases v <;> exact norm_smul_le
end PlaceNorm
open IntermediateField in
lemma norm_algHom {k F L:Type*} [NontriviallyNormedField k] [CompleteSpace k]
  [NormedField F] [NormedField L] [NormedAlgebra k F] [NormedAlgebra k L]
  [Algebra.IsAlgebraic k F] (f:F →ₐ[k] L) (x:F):
  ‖f x‖ = ‖x‖ := by
 have:FiniteDimensional k k⟮x⟯ :=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
 exact norm_algHom_of_finite (f.comp k⟮x⟯.val) ⟨x,mem_adjoin_simple_self _ _⟩
open scoped LocalNorm PlaceNorm
variable {K:Type} [Field K] [NumberField K] [Places K]
namespace Place
variable (v:Place K)
def abs:AbsoluteValue K ℝ:=
 (NormedField.toAbsoluteValue _).comp (algebraMap K v.Completion).injective
def absClosure:AbsoluteValue (AlgebraicClosure K) ℝ:=
 (NormedField.toAbsoluteValue _).comp v.prolong.toRingHom.injective
lemma abs_apply (x:K):v.abs x = ‖algebraMap K v.Completion x‖ := rfl
lemma absClosure_apply (x:AlgebraicClosure K):
  v.absClosure x = ‖v.prolong x‖ := rfl
lemma absClosure_algebraMap (x:K):
  v.absClosure (algebraMap _ _ x)=v.abs x:=by
 rw [absClosure_apply,AlgHom.commutes,
  IsScalarTower.algebraMap_apply K v.Completion (AlgebraicClosure v.Completion),
  norm_algebraMap',abs_apply]
lemma absClosure_loc (σ:GalAbs v.Completion) (x:AlgebraicClosure K):
  v.absClosure (v.loc σ x)=v.absClosure x:=by
 rw [absClosure_apply,loc_apply]
 exact norm_algHom σ.toAlgHom _
end Place
namespace FPlace
variable (v:FPlace K)
abbrev abs:=(Place.finite v).abs
abbrev absClosure:=(Place.finite v).absClosure
lemma abs_apply (x:K):v.abs x = ‖algebraMap K v.Completion x‖ := rfl
lemma absClosure_apply (x:AlgebraicClosure K):
  v.absClosure x = ‖v.prolong x‖ := rfl
lemma absClosure_algebraMap (x:K):
  v.absClosure (algebraMap _ _ x)=v.abs x:=
 Place.absClosure_algebraMap _ _
end FPlace
namespace IPlace
variable (v:IPlace K)
abbrev abs:=(Place.infinite v).abs
abbrev absClosure:=(Place.infinite v).absClosure
end IPlace
lemma FPlace.isNonarchimedean_abs (v:FPlace K):IsNonarchimedean v.abs:=by
 intro x y
 rw [FPlace.abs_apply,map_add]
 exact IsUltrametricDist.norm_add_le_max _ _
namespace IPlace
variable (v:IPlace K)
lemma abs_eq (x:K):v.abs x=v.toInfinite x:=
 v.norm_eq x
end IPlace
end CurveBSD.BSD
end
end
noncomputable section
namespace CurveBSD.BSD.FPlace
section
open NumberField IsDedekindDomain
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma asIdeal_injective:Function.Injective (asIdeal (K:=K)):=
 fun _ _ h => equivPrime.injective (HeightOneSpectrum.ext h)
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable (w:FPlace L)
variable (K) in
lemma asIdeal_below:(w.below K).asIdeal=w.asIdeal.under (𝓞 K):=by
 simp only [below,asIdeal,toPrime,Equiv.apply_symm_apply]; rfl
lemma below_eq_iff (v:FPlace K):
  w.below K=v ↔ w.asIdeal.LiesOver v.asIdeal:=
 ⟨fun h => ⟨h ▸ w.asIdeal_below K⟩,
  fun _ => asIdeal_injective ((w.asIdeal_below K).trans (Ideal.over_def _ _).symm)⟩
instance:w.asIdeal.LiesOver (w.below K).asIdeal:=⟨w.asIdeal_below K⟩
lemma mem_primesOverFinset (v:FPlace K):
  w.asIdeal∈IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L) ↔ w.below K=v:=by
 rw [IsDedekindDomain.mem_primesOverFinset_iff v.toPrime.ne_bot,below_eq_iff]
 exact and_iff_right (by infer_instance)
variable (L) in
def fiberEquiv (v:FPlace K):
  {w:FPlace L // w.below K=v} ≃ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L):=
 Equiv.ofBijective
  (fun w => ⟨w.val.asIdeal,(w.val.mem_primesOverFinset _).mpr w.prop⟩) (by
   refine ⟨fun _ _ h => Subtype.ext (asIdeal_injective (Subtype.mk.inj h)), ?_⟩
   rintro ⟨P,hP⟩
   obtain ⟨hp,h⟩:=(IsDedekindDomain.mem_primesOverFinset_iff v.toPrime.ne_bot _).mp hP
   have hbot:P≠⊥:=Ideal.ne_bot_of_liesOver_of_ne_bot v.toPrime.ne_bot P
   obtain ⟨w,hw⟩:=(equivPrime (K:=L)).surjective ⟨P,hp,hbot⟩
   have e:w.asIdeal=P:=congrArg HeightOneSpectrum.asIdeal hw
   subst P
   exact ⟨⟨w,(w.below_eq_iff v).mpr h⟩,rfl⟩)
instance (v:FPlace K):Fintype {w:FPlace L // w.below K=v}:=
 Fintype.ofEquiv _ (fiberEquiv L v).symm
variable (K)
abbrev inertiaDeg:ℕ:=w.asIdeal.inertiaDeg (𝓞 K)
abbrev ramificationIdx:ℕ:=w.asIdeal.ramificationIdx (𝓞 K)
lemma q_eq_pow:w.q=(w.below K).q^w.inertiaDeg K:=by
 rw [q_eq,q_eq]
 exact (Ideal.absNorm_pow_inertiaDeg (w.below K).asIdeal w.asIdeal).symm
omit [Places K] in
lemma inertiaDeg_pos:0<w.inertiaDeg K:=Ideal.inertiaDeg_pos _ _
omit [Places K] in
lemma ramificationIdx_pos:0<w.ramificationIdx K:=Ideal.ramificationIdx_pos _ _
lemma q_below_le:(w.below K).q≤w.q:=
 calc
  _≤(w.below K).q^w.inertiaDeg K:=Nat.le_self_pow (w.inertiaDeg_pos K).ne' _
  _=w.q:=(w.q_eq_pow K).symm
variable {K} (L)
lemma sum_ramification_inertia (v:FPlace K):
  ∑ w:{w:FPlace L // w.below K=v},
   w.val.ramificationIdx K * w.val.inertiaDeg K=Module.finrank K L:=by
 let e:{w:FPlace L // w.below K=v} ≃ v.asIdeal.primesOver (𝓞 L):=
  (fiberEquiv L v).trans (Equiv.subtypeEquivRight fun _ =>
   IsDedekindDomain.mem_primesOverFinset_iff v.toPrime.ne_bot _)
 let:=Fintype.ofEquiv _ e
 rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
  ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)]
 exact Fintype.sum_equiv e _ _ (fun _ => rfl)
lemma card_fiber_le (v:FPlace K):
  Fintype.card {w:FPlace L // w.below K=v}≤Module.finrank K L:=by
 rw [← v.sum_ramification_inertia L,Fintype.card_eq_sum_ones]
 exact Finset.sum_le_sum (fun w _ => Nat.mul_pos
  (w.val.ramificationIdx_pos K) (w.val.inertiaDeg_pos K))
instance (v:FPlace K):Nonempty {w:FPlace L // w.below K=v}:=by
 by_contra! h
 exact Module.finrank_pos (R:=K) (M:=L) |>.ne (by
  rw [← v.sum_ramification_inertia L,Finset.univ_eq_empty,Finset.sum_empty])
variable (K)
lemma below_surjective:Function.Surjective (below K:FPlace L → FPlace K):=
 fun v => let ⟨w⟩:=(inferInstance:Nonempty {w:FPlace L // w.below K=v})
      ⟨w.val,w.prop⟩
section Tower
variable {M:Type} [Field M] [NumberField M] [Places M]
 [Algebra K M] [Algebra L M] [IsScalarTower K L M]
lemma below_below (w:FPlace M):(w.below L).below K=w.below K:=by
 apply asIdeal_injective
 rw [asIdeal_below,asIdeal_below,asIdeal_below,Ideal.under_under]
omit [Places K] [NumberField K] in
lemma inertiaDeg_tower (w:FPlace M):
  w.inertiaDeg K=(w.below L).inertiaDeg K * w.inertiaDeg L:=
 Ideal.inertiaDeg_tower _ _
omit [Places K] [NumberField K] in
lemma ramificationIdx_tower (w:FPlace M):
  w.ramificationIdx K=(w.below L).ramificationIdx K * w.ramificationIdx L:=
 Ideal.ramificationIdx_tower _ _
end Tower
variable {K} (v:FPlace K)
@[simp] theorem below_self:v.below K=v:=by
 apply asIdeal_injective
 rw [asIdeal_below]
 rfl
@[simp] theorem inertiaDeg_self:v.inertiaDeg K=1:=
 Nat.eq_of_mul_eq_mul_right (v.inertiaDeg_pos K) (by
  simpa only [below_self,one_mul] using (v.inertiaDeg_tower K K).symm)
@[simp] theorem ramificationIdx_self:v.ramificationIdx K=1:=
 Nat.eq_of_mul_eq_mul_right (v.ramificationIdx_pos K) (by
  simpa only [below_self,one_mul] using (v.ramificationIdx_tower K K).symm)
lemma norm_lt_one_iff (x:K):
  ‖algebraMap K v.Completion x‖ < 1 ↔ v.toPrime.valuation K x<1:=by
 by_cases hx:x=0
 · simp [hx]
 have h:=v.norm_le_one_iff x⁻¹
 rw [map_inv₀,map_inv₀,norm_inv,
  inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero (algebraMap K v.Completion)).mpr hx)),
  inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero (v.toPrime.valuation K)).mpr hx))] at h
 exact not_le.symm.trans ((not_congr h).trans not_le)
lemma natCast_mem (n:ℕ):
  (n:𝓞 K)∈v.asIdeal ↔ (v.p:ℕ)∣n:=by
 rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K:=K),
  ← norm_lt_one_iff]
 change ‖algebraMap K v.Completion (n:K)‖ < 1 ↔ _
 rw [map_natCast,
  ← map_natCast (algebraMap ℚ_[v.p] v.Completion),norm_algebraMap,
  norm_one,mul_one,Padic.norm_natCast_lt_one_iff]
lemma p_mem:((v.p:ℕ):𝓞 K)∈v.asIdeal:=
 (v.natCast_mem _).mpr dvd_rfl
variable (K) {L} in
@[simp] theorem p_below:(w.below K).p=w.p:=by
 have h (n:ℕ):((w.below K).p:ℕ)∣n ↔ (w.p:ℕ)∣n:=by
  rw [← natCast_mem, ← natCast_mem,asIdeal_below,Ideal.mem_under,map_natCast]
 exact Subtype.ext (Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl))
lemma below_rat:v.below ℚ=ratPlace v.p:=
 v.p_below ℚ
lemma q_eq_p_pow:v.q=(v.p:ℕ)^v.inertiaDeg ℚ:=by
 rw [v.q_eq_pow ℚ,below_rat]
 rfl
lemma tendsto_below (K':Type) [Field K'] [NumberField K'] [Places K']
  [Algebra K' K]:
  Filter.Tendsto (below K':FPlace K → _) Filter.cofinite Filter.cofinite:=
 Filter.Tendsto.cofinite_of_finite_preimage_singleton (fun v =>
  Set.finite_coe_iff.mp (inferInstance:Finite {w:FPlace K // w.below K'=v}))
lemma tendsto_p:Filter.Tendsto (p:FPlace K → _) Filter.cofinite Filter.cofinite:=
 (tendsto_below (K:=K) ℚ).congr (fun v => v.below_rat)
instance:Infinite (FPlace K):=
 Infinite.of_surjective (β:=Nat.Primes) _ (below_surjective ℚ K)
instance:Countable (FPlace K):=
 letI:Countable (FPlace ℚ):=inferInstanceAs (Countable Nat.Primes)
 Countable.of_equiv _ (Equiv.sigmaFiberEquiv (below ℚ))
end
section
open NumberField IsDedekindDomain IsLocalRing
variable {K:Type} [Field K] [NumberField K] [Places K] (v:FPlace K)
lemma norm_algebraMap_int_le (x:𝓞 K):
  ‖algebraMap K v.Completion (x:K)‖ ≤ 1:=
 (v.norm_le_one_iff _).mpr (v.toPrime.valuation_le_one x)
lemma norm_algebraMap_int_lt (x:𝓞 K):
  ‖algebraMap K v.Completion (x:K)‖ < 1 ↔ x∈v.asIdeal:=
 (v.norm_lt_one_iff _).trans (v.toPrime.valuation_lt_one_iff_mem x)
instance:Algebra (𝓞 K) (LocalInt v.Completion):=
 (((algebraMap K v.Completion).comp (algebraMap (𝓞 K) K)).codRestrict
  (localSubring v.Completion) (v.norm_algebraMap_int_le)).toAlgebra
abbrev intMap:𝓞 K →+* LocalInt v.Completion:=algebraMap _ _
lemma coe_intMap (x:𝓞 K):
  (v.intMap x:v.Completion)=algebraMap K v.Completion (x:K):=rfl
instance:IsScalarTower (𝓞 K) (LocalInt v.Completion) v.Completion:=
 .of_algebraMap_eq (fun _ => rfl)
lemma intMap_injective:Function.Injective v.intMap:=by
 intro x y e
 have h:=congrArg (fun z:LocalInt v.Completion => (z:v.Completion)) e
 exact Subtype.ext ((algebraMap K v.Completion).injective h)
instance:FaithfulSMul (𝓞 K) (LocalInt v.Completion):=
 (faithfulSMul_iff_algebraMap_injective ..).mpr v.intMap_injective
lemma norm_algebraMap_lt_iff (x y:K):
  ‖algebraMap K v.Completion x‖ < ‖algebraMap K v.Completion y‖ ↔
   v.toPrime.valuation K x<v.toPrime.valuation K y:=by
 by_cases h:y=0
 · simp [h]
 have h₁:=norm_pos_iff.mpr ((map_ne_zero (algebraMap K v.Completion)).mpr h)
 have h₂:=pos_iff_ne_zero.mpr ((map_ne_zero (v.toPrime.valuation K)).mpr h)
 rw [← div_lt_one h₁, ← norm_div, ← map_div₀,norm_lt_one_iff,
  map_div₀,div_lt_one₀ h₂]
lemma norm_algebraMap_le_iff (x y:K):
  ‖algebraMap K v.Completion x‖ ≤ ‖algebraMap K v.Completion y‖ ↔
   v.toPrime.valuation K x≤v.toPrime.valuation K y:=
 not_lt.symm.trans ((not_congr (v.norm_algebraMap_lt_iff y x)).trans not_lt)
lemma exists_small_norm_algebraMap {r:ℝ} (hr:0<r):
  ∃ x:K,x≠0 ∧ ‖algebraMap K v.Completion x‖ < r:=by
 let x:=((v.p:ℕ):𝓞 K)
 have h:=(v.norm_algebraMap_int_lt x).mpr v.p_mem
 obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one hr h
 exact ⟨(x:K)^n,pow_ne_zero _ (Nat.cast_ne_zero.mpr v.p.property.ne_zero),
  by rw [map_pow,norm_pow]; exact hn⟩
lemma denseRange_intMap:DenseRange v.intMap:=by
 rw [Metric.denseRange_iff]
 intro y r hr
 obtain ⟨x,hx⟩:=Metric.denseRange_iff.mp v.dense (y:v.Completion)
  (min r 1) (lt_min hr one_pos)
 have h:v.toPrime.valuation K x≤1:=by
  rw [← norm_le_one_iff, ← dist_zero_left]
  apply (IsUltrametricDist.dist_triangle_max _ (y:v.Completion) _).trans
  rw [dist_zero_left]
  exact max_le y.property (lt_min_iff.mp hx).2.le
 obtain ⟨z,hz,hzr⟩:=v.exists_small_norm_algebraMap hr
 obtain ⟨a,ha⟩:=v.toPrime.exists_valuation_sub_lt_of_integer h
  (Units.mk0 _ ((map_ne_zero (v.toPrime.valuation K)).mpr hz))
 use a
 change dist (y:v.Completion) (algebraMap K v.Completion (a:K))<r
 apply (IsUltrametricDist.dist_triangle_max _ (algebraMap K v.Completion x) _).trans_lt
 apply max_lt (lt_min_iff.mp hx).1
 rw [dist_comm,dist_eq_norm, ← map_sub]
 exact ((v.norm_algebraMap_lt_iff _ z).mpr ha).trans hzr
lemma intMap_mem_maximalIdeal (x:𝓞 K):
  v.intMap x∈maximalIdeal (LocalInt v.Completion) ↔ x∈v.asIdeal:=
 LocalInt.mem_maximalIdeal_iff.trans (v.norm_algebraMap_int_lt x)
instance:(maximalIdeal (LocalInt v.Completion)).LiesOver v.asIdeal:=
 ⟨Ideal.ext (fun x => (v.intMap_mem_maximalIdeal x).symm)⟩
lemma map_asIdeal:
  v.asIdeal.map v.intMap=maximalIdeal (LocalInt v.Completion):=by
 apply le_antisymm
 · exact Ideal.map_le_iff_le_comap.mpr (fun x => (v.intMap_mem_maximalIdeal x).mpr)
 · intro x
   rw [LocalInt.mem_maximalIdeal_iff]
   refine v.denseRange_intMap.induction_on x ?_ ?_
   · exact isClosed_imp (isOpen_lt continuous_norm continuous_const)
      (LocalInt.isClosed_ideal (v.asIdeal.map v.intMap))
   · intro y hy
     exact Ideal.mem_map_of_mem _ ((v.norm_algebraMap_int_lt y).mp hy)
lemma residue_intMap_surjective:
  Function.Surjective ((residue _).comp v.intMap):=by
 intro y
 obtain ⟨y,rfl⟩:=residue_surjective y
 obtain ⟨x,hx⟩:=Metric.denseRange_iff.mp v.denseRange_intMap y 1 one_pos
 rw [dist_eq_norm, ← LocalInt.residue_eq] at hx
 exact ⟨x,hx.symm⟩
lemma residue_intMap_eq_zero (x:𝓞 K):
  residue _ (v.intMap x)=0 ↔ x∈v.asIdeal:=
 (residue_eq_zero_iff _).trans (v.intMap_mem_maximalIdeal x)
def residueEquiv:(𝓞 K ⧸ v.asIdeal) ≃+* LocalRes v.Completion:=
 let f:=Ideal.Quotient.lift v.asIdeal ((residue _).comp v.intMap)
  (fun x => (v.residue_intMap_eq_zero x).mpr)
 RingEquiv.ofBijective f ⟨by let:=Ideal.Quotient.field v.asIdeal; exact f.injective,by
  intro y
  obtain ⟨x,h⟩:=v.residue_intMap_surjective y
  exact ⟨Ideal.Quotient.mk _ x,h⟩⟩
lemma card_localRes:Nat.card (LocalRes v.Completion)=v.q:=by
 rw [← Nat.card_congr v.residueEquiv.toEquiv,q_eq,Ideal.absNorm_apply]
 rfl
end
end BSD.FPlace
section
open NumberField
open scoped Pointwise
namespace BSD.FPlace
variable (K:Type) [Field K] [NumberField K]
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
variable (w:FPlace L)
def decompOver:Subgroup Gal(L/K):=
 MulAction.stabilizer Gal(L/K) w.asIdeal
def inertiaOver:Subgroup Gal(L/K):=
 w.asIdeal.inertia Gal(L/K)
instance:Finite (𝓞 L ⧸ w.asIdeal):=
 w.asIdeal.finiteQuotientOfFreeOfNeBot w.toPrime.ne_bot
omit [NumberField K] in
lemma inertiaOver_le:w.inertiaOver K≤w.decompOver K:=
 w.asIdeal.inertia_le_stabilizer
variable [IsGalois K L]
def frobOver:Gal(L/K):=arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal
lemma frobOver_spec:IsArithFrobAt (𝓞 K) (w.frobOver K) w.asIdeal:=
 IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal
lemma frobOver_mem:w.frobOver K∈w.decompOver K:=
 (w.frobOver_spec K).mem_stabilizer
end BSD.FPlace
end
section
namespace BSD.Common.Herbrand
variable {G:Type*} [Group G]
def phi (lower:ℕ → Subgroup G) (i:ℕ):ℝ:=
 ∑ j∈Finset.range i,(Nat.card (lower (j+1)):ℝ)/Nat.card (lower 0)
def upper (lower:ℕ → Subgroup G) (r:ℝ):=
 lower (sInf {i | r≤phi lower i})
end BSD.Common.Herbrand
namespace BSD.FPlace
variable {F:Type} [Field F] [NumberField F] [Places F]
variable (K:Type) [Field K] [Algebra K F]
def lower (w:FPlace F) (i:ℕ):Subgroup Gal(F/K):=
 (w.asIdeal^(i+1)).inertia _
def upper (w:FPlace F) (r:ℝ):Subgroup Gal(F/K):=
 Common.Herbrand.upper (w.lower K) r
end BSD.FPlace
end
namespace BSD
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
section
variable (E:Type*) [NormedField E] [NormedAlgebra F E] [IsUltrametricDist E]
  [Algebra.IsAlgebraic F E]
omit [IsUltrametricDist E] in
lemma norm_gal_apply (σ:Gal(E/F)) (x:E) : ‖σ x‖ = ‖x‖ := by
 rw [NormedAlgebra.norm_eq_spectralNorm F,NormedAlgebra.norm_eq_spectralNorm F]
 exact (spectralNorm_eq_of_equiv σ x).symm
abbrev galIntAction:MulSemiringAction Gal(E/F) (LocalInt E) where
 smul σ x:=⟨σ x,(norm_gal_apply F E σ x).trans_le x.2⟩
 mul_smul _ _ _:=rfl
 one_smul _:=rfl
 smul_zero σ:=Subtype.ext (map_zero σ)
 smul_one σ:=Subtype.ext (map_one σ)
 smul_add σ x y:=Subtype.ext (map_add σ (x:E) (y:E))
 smul_mul σ x y:=Subtype.ext (map_mul σ (x:E) (y:E))
def localLower (i:ℕ):Subgroup Gal(E/F):=
 letI:=galIntAction F E
 (IsLocalRing.maximalIdeal (LocalInt E)^(i+1)).inertia _
def localUpperOver (r:ℝ):Subgroup Gal(E/F):=
 Common.Herbrand.upper (localLower F E) r
end
open scoped LocalNorm
def localUpper (r:ℝ):Subgroup (GalAbs F):=
 ⨅ L:FiniteGaloisIntermediateField F (AlgebraicClosure F),
  (localUpperOver F L r).comap (GalAbs.quotient L.val).toMonoidHom
def localWild:Subgroup (GalAbs F):=
 ⨅ L:FiniteGaloisIntermediateField F (AlgebraicClosure F),
  (localLower F L 1).comap (GalAbs.quotient L.val).toMonoidHom
lemma mem_localUpper (r:ℝ) (σ:GalAbs F):
  σ∈localUpper F r ↔ ∀ L:FiniteGaloisIntermediateField F (AlgebraicClosure F),
   GalAbs.quotient L.val σ∈localUpperOver F L r:=
 Subgroup.mem_iInf
lemma mem_localWild (σ:GalAbs F):
  σ∈localWild F ↔ ∀ L:FiniteGaloisIntermediateField F (AlgebraicClosure F),
   GalAbs.quotient L.val σ∈localLower F L 1:=
 Subgroup.mem_iInf
def FPlace.absUpper {K:Type} [Field K] [NumberField K] [Places K]
  (v:FPlace K) (r:ℝ):Subgroup (GalAbs K):=
 (localUpper v.Completion r).map v.loc.toMonoidHom
end CurveBSD.BSD
end
section
noncomputable section
open Filter
namespace CurveBSD.BSD
open Topology Filter IsLocalRing Polynomial
section
variable (E:Type*) [NormedField E] [IsUltrametricDist E]
instance [IsAlgClosed E]:IsAlgClosed (LocalRes E):=by
 apply IsAlgClosed.of_exists_root
 intro p hp h
 have hl:p∈lifts (residue (LocalInt E)):=Polynomial.map_surjective _ residue_surjective _
 obtain ⟨q,rfl,d,hq⟩:=lifts_and_degree_eq_and_monic hl hp
 obtain ⟨x,hx⟩:=IsAlgClosed.exists_aeval_eq_zero E q (by rw [d]; exact h.degree_pos.ne')
 have:IsIntegral (LocalInt E) x:=⟨q,hq,hx⟩
 obtain ⟨y,rfl⟩:=IsIntegrallyClosed.isIntegral_iff.mp this
 refine ⟨residue _ y, ?_⟩
 rw [aeval_algebraMap_apply_eq_algebraMap_eval,map_eq_zero_iff _
  (FaithfulSMul.algebraMap_injective _ _)] at hx
 rw [eval_map_apply,hx,map_zero]
lemma card_localRes_padic (p:ℕ) [Fact p.Prime]:
  Nat.card (LocalRes ℚ_[p])=p:=by
 let e:LocalRes ℚ_[p] ≃+* ZMod p:=PadicInt.residueField
 rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,ZMod.card]
end
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
namespace LocalFld
def p:Nat.Primes:=⟨ringChar (LocalRes F),CharP.prime_ringChar _⟩
end LocalFld
namespace LocalNorm
scoped instance:Algebra (LocalInt F) (LocalInt (AlgebraicClosure F)):=
 LocalInt.alg ..
scoped instance:IsScalarTower (LocalInt F) (LocalInt (AlgebraicClosure F)) (AlgebraicClosure F):=
 LocalInt.scalarTower ..
scoped instance:MulSemiringAction (GalAbs F) (LocalInt (AlgebraicClosure F)):=
 galIntAction ..
scoped instance:SMulCommClass (GalAbs F) (LocalInt F) (LocalInt (AlgebraicClosure F)) where
 smul_comm σ x y:=Subtype.ext (σ.toLinearMap.map_smul (x:F) y.val)
scoped instance:SMulCommClass (GalAbs F) (LocalRes F) (LocalRes (AlgebraicClosure F)) where
 smul_comm σ x y:=by
  obtain ⟨x,rfl⟩:=residue_surjective x
  obtain ⟨y,rfl⟩:=residue_surjective y
  have h:=congrArg (residue _) (smul_comm σ x y)
  rw [Algebra.smul_def,Algebra.smul_def] at h ⊢
  exact h
scoped instance:Algebra.IsInvariant (LocalInt F) (LocalInt (AlgebraicClosure F)) (GalAbs F) where
 isInvariant x h:=by
  have h' : ∀ σ:GalAbs F,σ x.val=x.val:=fun σ => congrArg Subtype.val (h σ)
  obtain ⟨y,hy⟩:=(InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr h'
  have hy' : ‖y‖ ≤ 1:=by
   rw [← norm_algebraMap' (AlgebraicClosure F),hy]
   exact x.property
  exact ⟨⟨y,hy'⟩,Subtype.ext hy⟩
private lemma contDiscrete
  [TopologicalSpace (LocalInt (AlgebraicClosure F))]
  [DiscreteTopology (LocalInt (AlgebraicClosure F))]:
  ContinuousSMul (GalAbs F) (LocalInt (AlgebraicClosure F)):=by
 apply continuousSMul_iff_stabilizer_isOpen.mpr
 intro x
 apply Subgroup.isOpen_of_mem_nhds
 exact (gal_eventually_one x.val).mono fun σ h => Subtype.ext h
scoped instance:Algebra.IsIntegral (LocalInt F) (LocalInt (AlgebraicClosure F)):=by
 let:TopologicalSpace (LocalInt (AlgebraicClosure F)):=⊥
 have:DiscreteTopology (LocalInt (AlgebraicClosure F)):=⟨rfl⟩
 have:=contDiscrete F
 exact Algebra.IsInvariant.isIntegral_of_profinite (G:=GalAbs F)
scoped instance:Algebra.IsAlgebraic (LocalRes F) (LocalRes (AlgebraicClosure F)) where
 isAlgebraic x:=by
  obtain ⟨x,rfl⟩:=residue_surjective x
  exact (IsIntegral.map_of_comp_eq (residue _) _ (by ext; rfl)
   (Algebra.IsIntegral.isIntegral (R:=LocalInt F) x)).isAlgebraic
scoped instance:IsAlgClosure (LocalRes F) (LocalRes (AlgebraicClosure F)):=
 ⟨inferInstance,inferInstance⟩
end LocalNorm
open scoped LocalNorm
variable {F} in
lemma LocalInt.residue_smul (σ:GalAbs F) (x:LocalInt (AlgebraicClosure F)):
  residue _ (σ•x)=σ•residue _ x:=rfl
def residueGal:GalAbs F →ₜ* Gal((LocalRes (AlgebraicClosure F))/LocalRes F):=
 let g:GalAbs F →* Gal((LocalRes (AlgebraicClosure F))/LocalRes F):=
  { toFun:=MulSemiringAction.toAlgEquiv _ _
    map_one':=DFunLike.ext _ _ fun x => one_smul (GalAbs F) x
    map_mul':=fun σ τ => DFunLike.ext _ _ fun x => mul_smul σ τ x }
 ⟨g,continuous_of_continuousAt_one g (by
  rw [ContinuousAt,map_one]
  apply tendsto_gal_one
  intro x
  obtain ⟨x,rfl⟩:=residue_surjective x
  filter_upwards [gal_eventually_one (K:=F) x.val] with σ h
  exact congrArg (residue _) (show σ•x=x from Subtype.ext h))⟩
lemma residueGal_apply (σ:GalAbs F) (x:(LocalRes (AlgebraicClosure F))):residueGal F σ x=σ•x:=rfl
lemma ker_residueGal:(residueGal F).ker=localInertia F:=by
 ext σ
 change residueGal F σ=1 ↔ _
 constructor
 · intro h x hx
   have:=DFunLike.congr_fun h (residue _ ⟨x,hx⟩)
   rw [residueGal_apply,AlgEquiv.one_apply, ← LocalInt.residue_smul,LocalInt.residue_eq] at this
   exact this
 · intro h
   apply DFunLike.ext _ _
   intro x
   obtain ⟨x,rfl⟩:=residue_surjective x
   rw [residueGal_apply,AlgEquiv.one_apply, ← LocalInt.residue_smul]
   exact LocalInt.residue_eq.mpr (h x x.property)
lemma isLocalArithFrob_iff_residue (σ:GalAbs F):
  IsLocalArithFrob F σ ↔ ∀ x:(LocalRes (AlgebraicClosure F)),σ•x=x^Nat.card (LocalRes F):=by
 constructor
 · intro h x
   obtain ⟨x,rfl⟩:=residue_surjective x
   rw [← LocalInt.residue_smul, ← map_pow,LocalInt.residue_eq]
   exact h x x.property
 · intro h x hx
   specialize h (residue _ ⟨x,hx⟩)
   rw [← LocalInt.residue_smul, ← map_pow,LocalInt.residue_eq] at h
   exact h
lemma residueGal_surjective:Function.Surjective (residueGal F):=by
 let:TopologicalSpace (LocalInt (AlgebraicClosure F)):=⊥
 have:DiscreteTopology (LocalInt (AlgebraicClosure F)):=⟨rfl⟩
 have:=LocalNorm.contDiscrete F
 intro τ
 obtain ⟨σ,hσ⟩:=Ideal.Quotient.stabilizerHom_surjective_of_profinite (G:=GalAbs F)
  (maximalIdeal (LocalInt F)) (maximalIdeal (LocalInt (AlgebraicClosure F))) τ
 refine ⟨σ,DFunLike.ext _ _ fun x => ?_⟩
 obtain ⟨x,rfl⟩:=residue_surjective x
 rw [residueGal_apply, ← LocalInt.residue_smul]
 exact DFunLike.congr_fun hσ (residue _ x)
section
variable (E:Type*) [NormedField E] [NormedAlgebra F E] [Algebra.IsAlgebraic F E]
lemma LocalInt.isIntegral_iff (x:E):IsIntegral (LocalInt F) x ↔ ‖x‖ ≤ 1:=by
 let M:=LocalInt (AlgebraicClosure F)
 let i:E →ₐ[F] AlgebraicClosure F:=IsAlgClosed.lift
 rw [← isIntegral_algHom_iff (i.restrictScalars (LocalInt F)) i.injective,
  ← norm_algHom i x]
 constructor
 · intro hx
   obtain ⟨y,hy⟩:=IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A:=M))
   exact hy ▸ y.property
 · intro hx
   let y:M:=⟨_,hx⟩
   exact (Algebra.IsIntegral.isIntegral (R:=LocalInt F) y).map
    (IsScalarTower.toAlgHom (LocalInt F) M _)
instance [IsUltrametricDist E]:
  IsIntegralClosure (LocalInt E) (LocalInt F) E where
 algebraMap_injective:=Subtype.val_injective
 isIntegral_iff:=by
  intro x
  rw [LocalInt.isIntegral_iff]
  exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩
end
lemma LocalRes.isOpen_stabilizer (x:(LocalRes (AlgebraicClosure F))):
  IsOpen (MulAction.stabilizer (GalAbs F) x:Set (GalAbs F)):=
 (stabilizer_isOpen_of_isIntegral x).preimage (residueGal F).continuous
namespace LocalNorm
scoped instance:ContinuousSMul (GalAbs F) (AlgebraicClosure F) where
 continuous_smul:=by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨σ,x⟩
  have h:Tendsto (fun p:GalAbs F×AlgebraicClosure F => σ⁻¹*p.1)
    (𝓝 (σ,x)) (𝓝 1):=by
   simpa using (continuous_fst.tendsto (σ,x)).const_mul σ⁻¹
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.eventually (gal_eventually_one x),
   Metric.tendsto_nhds.mp (continuous_snd.tendsto (σ,x)) ε hε] with ⟨τ,y⟩ he hd
  change σ⁻¹ (τ x)=x at he
  have hx:=congrArg σ he
  simp at hx
  change dist (τ y) (σ x)<ε
  rw [← hx,dist_eq_norm, ← map_sub,GalAbs.norm_apply, ← dist_eq_norm]
  exact hd
scoped instance:ContinuousSMul (GalAbs F) (LocalInt (AlgebraicClosure F)):=
 (LocalInt.isOpenEmbedding_coe _).isInducing.continuousSMul (continuous_id (X:=GalAbs F)) rfl
end LocalNorm
end CurveBSD.BSD
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD
open Filter Topology
variable {K L:Type*} [Field K] [Field L]
section Topology
lemma countable_field_ext (K:Type*) [Field K] [Countable K]
  (L:Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]:Countable L:=
 Set.countable_univ_iff.mp ((Algebraic.countable K L).mono
  (fun _ _ => Algebra.IsAlgebraic.isAlgebraic _))
lemma countable_numberField (K:Type*) [Field K] [NumberField K]:Countable K:=
 countable_field_ext ℚ K
instance [NumberField K]:Countable (AlgebraicClosure K):=
 letI:=countable_numberField K
 countable_field_ext K _
variable [Algebra K L]
lemma gal_eventually_eq [Algebra.IsIntegral K L] (σ:Gal(L/K)) (x:L):
  ∀ᶠ τ in 𝓝 σ,τ x=σ x:=by
 have h:Tendsto (σ⁻¹ * ·) (𝓝 σ) (𝓝 1):=by
  simpa using! (continuous_const.mul continuous_id:
   Continuous (σ⁻¹ * ·)).tendsto σ
 filter_upwards [h.eventually (gal_eventually_one x)] with τ hτ
 simpa using congrArg σ hτ
lemma gal_continuous_eval [Algebra.IsIntegral K L] [TopologicalSpace L] (x:L):
  Continuous (fun σ:Gal(L/K) => σ x):=
 continuous_iff_continuousAt.mpr fun σ => tendsto_const_nhds.congr'
  (EventuallyEq.symm (gal_eventually_eq σ x))
lemma gal_secondCountable (K L:Type*) [Field K] [Field L] [Algebra K L]
  [IsGalois K L] [Countable L]:
  SecondCountableTopology Gal(L/K):=by
 let:TopologicalSpace L:=⊥
 have:DiscreteTopology L:=⟨rfl⟩
 let f:Gal(L/K) → (L → L):=fun σ x => σ x
 have:Continuous f:=continuous_pi (fun x => gal_continuous_eval x)
 exact (this.isClosedEmbedding DFunLike.coe_injective).isEmbedding.secondCountableTopology
end Topology
instance [NumberField K]:SecondCountableTopology (GalAbs K):=
 gal_secondCountable _ _
section Embeddings
variable {M:Type*} [Field M] [Algebra K L] [Algebra K M]
lemma embedding_injective (i:L →ₐ[K] M):Function.Injective i:=i.injective
lemma exists_gal_precomp [Normal K L] (i j:L →ₐ[K] M):
  ∃ σ:Gal(L/K), ∀ x,i (σ x)=j x:=by
 let:=i.toRingHom.toAlgebra
 have:IsScalarTower K L M := .of_algebraMap_eq (fun x => (i.commutes x).symm)
 exact ⟨j.restrictNormal' L,j.restrictNormal_commutes L⟩
lemma exists_gal_postcomp [Normal K M] (i j:L →ₐ[K] M):
  ∃ σ:Gal(M/K), ∀ x,σ (i x)=j x:=by
 let:=i.toRingHom.toAlgebra
 have:IsScalarTower K L M := .of_algebraMap_eq (fun x => (i.commutes x).symm)
 exact ⟨AlgEquiv.ofBijective (j.liftNormal M) (AlgHom.normal_bijective K M M _),
  j.liftNormal_commutes M⟩
end Embeddings
namespace GalAbs
variable [Algebra K L]
lemma restrict_conj (i j:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (σ:GalAbs K) (h : ∀ x,j (σ x)=i x) (τ:GalAbs L):
  restrict j τ=σ*restrict i τ*σ⁻¹:=by
 rw [eq_mul_inv_iff_mul_eq]
 exact AlgEquiv.ext fun x => embedding_injective j <| by
  rw [AlgEquiv.mul_apply,restrict_apply,h,AlgEquiv.mul_apply,h,restrict_apply]
variable [Algebra.IsAlgebraic K L]
lemma lift_surjective (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  Function.Surjective i:=by
 let j:=IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)
 obtain ⟨σ,h⟩:=exists_gal_precomp i j.symm.toAlgHom
 exact fun x => ⟨_,(h (j x)).trans (j.symm_apply_apply x)⟩
def liftEquiv (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L:=
 AlgEquiv.ofBijective i ⟨i.injective,lift_surjective i⟩
def embedding (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  L →ₐ[K] AlgebraicClosure K:=
 (liftEquiv i).symm.toAlgHom.comp (IsScalarTower.toAlgHom K L _)
lemma embedding_commutes (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (x):
  i (embedding i x)=algebraMap _ _ x:=
 (liftEquiv i).apply_symm_apply _
lemma restrict_injective (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  Function.Injective (restrict i):=by
 intro σ τ h
 ext x
 obtain ⟨x,rfl⟩:=lift_surjective i x
 rw [← restrict_apply, ← restrict_apply,h]
lemma embedding_surjective:
  Function.Surjective (embedding (K:=K) (L:=L)):=by
 intro j
 obtain ⟨σ,h⟩:=exists_gal_postcomp j (embedding (lift K L))
 let i:=(lift K L).comp σ.toAlgHom
 refine ⟨i,AlgHom.ext fun x => embedding_injective i ?_⟩
 rw [embedding_commutes]
 exact ((congrArg (lift K L) (h x)).trans (embedding_commutes _ _)).symm
lemma restrict_embedding (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  (τ:GalAbs L) (x):
  restrict i τ (embedding i x)=embedding i x:=
 embedding_injective i <| by rw [restrict_apply,embedding_commutes,AlgEquiv.commutes]
lemma mem_range_restrict (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (σ:GalAbs K):
  σ∈(restrict i).range ↔ ∀ x,σ (embedding i x)=embedding i x:=by
 constructor
 · rintro ⟨τ,rfl⟩
   exact restrict_embedding i τ
 intro h
 let τ:GalAbs L:=
  { ((liftEquiv i).symm.trans (σ.trans (liftEquiv i))).toRingEquiv with
    commutes':=fun x => (congrArg i (h x)).trans (embedding_commutes i x) }
 refine ⟨τ,AlgEquiv.ext fun x => embedding_injective i ?_⟩
 refine (restrict_apply i τ x).trans ?_
 change i (σ ((liftEquiv i).symm (liftEquiv i x)))=_
 rw [AlgEquiv.symm_apply_apply]
lemma range_restrict (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  (restrict i).range=(embedding i).fieldRange.fixingSubgroup:=by
 ext σ
 rw [mem_range_restrict,IntermediateField.mem_fixingSubgroup_iff]
 constructor
 · rintro h _ ⟨x,rfl⟩
   exact h x
 · exact fun h x => h _ ⟨x,rfl⟩
def cosetEquiv (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  (GalAbs K ⧸ (restrict i).range) ≃ (L →ₐ[K] AlgebraicClosure K):=by
 let f (σ:GalAbs K):=σ.toAlgHom.comp (embedding i)
 have h (σ τ:GalAbs K):
   (QuotientGroup.leftRel (restrict i).range) σ τ ↔ f σ=f τ:=by
  rw [QuotientGroup.leftRel_apply,mem_range_restrict]
  constructor
  · intro h
    ext x
    change σ (embedding i x)=τ _
    simpa using (congrArg σ (h x)).symm
  · intro h x
    have hx:σ (embedding i x)=τ (embedding i x):=DFunLike.congr_fun h x
    rw [AlgEquiv.mul_apply, ← hx]
    simp
 refine Equiv.ofBijective (Quotient.lift f fun σ τ => (h σ τ).mp) ⟨?_,?_⟩
 · rintro ⟨σ⟩ ⟨τ⟩ hστ
   exact Quotient.sound ((h σ τ).mpr hστ)
 · intro j
   obtain ⟨σ,hσ⟩:=exists_gal_postcomp (embedding i) j
   exact ⟨⟦σ⟧,AlgHom.ext hσ⟩
lemma cosetEquiv_mk (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (σ:GalAbs K):
  cosetEquiv i (σ:GalAbs K ⧸ (restrict i).range) =
   σ.toAlgHom.comp (embedding i):=rfl
lemma restrict_isClosedEmbedding [PerfectField L]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  IsClosedEmbedding (restrict i):=
 (restrict i).continuous.isClosedEmbedding (restrict_injective i)
omit [Algebra.IsAlgebraic K L]
variable [FiniteDimensional K L]
lemma index_range_restrict [Algebra.IsSeparable K L]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  (restrict i).range.index=Module.finrank K L:=by
 rw [Subgroup.index,Nat.card_congr (cosetEquiv i),Nat.card_eq_fintype_card,
  AlgHom.card]
lemma isOpen_range_restrict (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  IsOpen ((restrict i).range:Set (GalAbs K)):=by
 have:FiniteDimensional K (embedding i).fieldRange:=
  FiniteDimensional.of_surjective
   (embedding i).equivFieldRange.toAlgHom.toLinearMap
   (embedding i).equivFieldRange.surjective
 rw [range_restrict]
 exact IntermediateField.fixingSubgroup_isOpen _
lemma restrict_isOpenEmbedding [PerfectField L]
  (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure L):
  IsOpenEmbedding (restrict i):=
 ⟨(restrict_isClosedEmbedding i).isEmbedding,isOpen_range_restrict i⟩
end GalAbs
lemma norm_le_one_of_integral_int {F:Type*} [NormedField F] [IsUltrametricDist F]
  {x:F} (hx:IsIntegral ℤ x) : ‖x‖ ≤ 1:=by
 obtain ⟨y,rfl⟩:=IsIntegrallyClosed.algebraMap_eq_of_integral
  (hx.tower_top (A:=LocalInt F))
 exact y.2
namespace FPlace
open scoped LocalNorm
variable {k:Type} [Field k] [NumberField k] [Places k]
lemma loc_apply (v:FPlace k) (σ:GalAbs v.Completion) (x:AlgebraicClosure k):
  v.prolong (v.loc σ x)=σ (v.prolong x):=
 GalAbs.restrict_apply v.prolong σ x
lemma eventually_prolong_le_one (x:AlgebraicClosure k):
  ∀ᶠ v:FPlace k in cofinite, ‖v.prolong x‖ ≤ 1:=by
 have hx:IsAlgebraic ℤ x:=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr
   ((Algebra.IsAlgebraic.isAlgebraic (R:=k) x).restrictScalars ℚ)
 obtain ⟨n,hn,hx⟩:=hx.exists_integral_multiple
 have hev : ∀ᶠ n':ℕ in cofinite,n.natAbs<n':=by
  rw [Nat.cofinite_eq_atTop]
  exact eventually_gt_atTop _
 have ht:Tendsto (fun v:FPlace k => (v.p:ℕ)) cofinite cofinite:=
  Subtype.val_injective.tendsto_cofinite.comp tendsto_p
 filter_upwards [ht.eventually hev] with v hv
 have H : ‖(n:ℚ_[v.p])‖ = 1:=by
  refine le_antisymm (Padic.norm_int_le_one _) (not_lt.mp fun h => hv.not_ge ?_)
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
  simpa using Int.natAbs_dvd_natAbs.mpr (Padic.norm_intCast_lt_one_iff.mp h)
 have h:=norm_le_one_of_integral_int (hx.map v.prolong)
 rw [map_zsmul,zsmul_eq_mul,norm_mul,
  ← map_intCast (algebraMap v.Completion (AlgebraicClosure v.Completion)),
  norm_algebraMap,norm_one,mul_one,
  ← map_intCast (algebraMap ℚ_[v.p] v.Completion),
  norm_algebraMap,norm_one,mul_one,H,one_mul] at h
 exact h
lemma eventually_prolong_eq_one {x:AlgebraicClosure k} (hx:x≠0):
  ∀ᶠ v:FPlace k in cofinite, ‖v.prolong x‖ = 1:=by
 filter_upwards [eventually_prolong_le_one x,eventually_prolong_le_one x⁻¹] with v h h'
 rw [map_inv₀,norm_inv,inv_le_one₀ (norm_pos_iff.mpr ((map_ne_zero _).mpr hx))] at h'
 exact le_antisymm h h'
lemma eventually_inertia_fix (x:AlgebraicClosure k):
  ∀ᶠ v:FPlace k in cofinite, ∀ σ∈v.inertia,σ x=x:=by
 let S:=(Set.range (fun σ:GalAbs k => σ x)) \ {x}
 have hS:S.Finite:=by
  let:TopologicalSpace (AlgebraicClosure k):=⊥
  have:DiscreteTopology (AlgebraicClosure k):=⟨rfl⟩
  exact (isCompact_range (gal_continuous_eval x)).finite_of_discrete.sdiff
 have hev : ∀ᶠ v:FPlace k in cofinite, ∀ y∈S, ‖v.prolong (y-x)‖ = 1:=
  (eventually_all_finite hS).mpr fun y hy =>
   eventually_prolong_eq_one (sub_ne_zero.mpr hy.2)
 filter_upwards [hev,eventually_prolong_le_one x] with v hv hx σ hσ
 obtain ⟨τ,hτ,hτσ⟩:=hσ
 change v.loc τ=σ at hτσ
 subst σ
 by_contra ne
 specialize hv (v.loc τ x) ⟨⟨_,rfl⟩,ne⟩
 rw [map_sub,loc_apply] at hv
 exact (hτ _ hx).ne hv
lemma tendsto_inertia (f:FPlace k → GalAbs k)
  (hf : ∀ v,f v∈v.inertia):
  Tendsto f cofinite (𝓝 1):=
 tendsto_gal_one f fun x =>
  (eventually_inertia_fix x).mono fun v hv => hv _ (hf v)
lemma eventually_inertia_subset {s:Set (GalAbs k)} (hs:s∈𝓝 1):
  ∀ᶠ v:FPlace k in cofinite,(v.inertia:Set (GalAbs k))⊆s:=by
 have H (v:FPlace k):
   ∃ σ∈v.inertia,σ∈s → (v.inertia:Set (GalAbs k))⊆s:=by
  by_cases h:(v.inertia:Set (GalAbs k))⊆s
  · exact ⟨1,v.inertia.one_mem,fun _ => h⟩
  · obtain ⟨σ,hσ,hn⟩:=Set.not_subset.mp h
    exact ⟨σ,hσ,fun h => (hn h).elim⟩
 choose f hf h using H
 filter_upwards [(tendsto_inertia f hf).eventually (eventually_mem_set.mpr hs)] with v hv
 exact h v hv
lemma eventually_inertia_le {H:Subgroup (GalAbs k)} (hH:IsOpen (H:Set (GalAbs k))):
  ∀ᶠ v:FPlace k in cofinite,v.inertia≤H:=
 eventually_inertia_subset (hH.mem_nhds H.one_mem)
end FPlace
end CurveBSD.BSD
end
namespace CurveBSD.BSD.LocalDegreeImpl
section
open FiniteField Function
variable (k l:Type*) [Field k] [Fintype k] [Field l] [Algebra k l]
  [Algebra.IsAlgebraic k l]
private lemma restrict_frob (E:Type*) [Field E] [Finite E] [Algebra k E] (i:E →ₐ[k] l):
  galRestrict i (frobeniusAlgEquivOfAlgebraic k l)=frobeniusAlgEquivOfAlgebraic k E:=by
 apply DFunLike.ext _ _
 intro x
 apply (show Injective i from i.injective)
 rw [galRestrict_apply,coe_frobeniusAlgEquivOfAlgebraic,
  coe_frobeniusAlgEquivOfAlgebraic,map_pow]
private lemma dense_frob:DenseRange (fun n:ℕ => frobeniusAlgEquivOfAlgebraic k l^n):=by
 intro σ
 apply mem_closure_iff.mpr
 intro U hU hσ
 have h:(σ * ·) ⁻¹' U∈nhds 1:=
  (hU.preimage (by fun_prop)).mem_nhds (by simpa)
 obtain ⟨E,hE,h⟩:=(krullTopology_mem_nhds_one_iff ..).mp h
 have:Finite E:=Module.finite_of_finite k
 obtain ⟨n,hn⟩:=(bijective_frobeniusAlgEquivOfAlgebraic_pow k E).2 (galRestrict E.val σ)
 dsimp only at hn
 refine ⟨_,?_,n.val,rfl⟩
 let τ:=frobeniusAlgEquivOfAlgebraic k l^n.val
 have he:galRestrict E.val (σ⁻¹*τ)=1:=by
  rw [map_mul,map_inv,inv_mul_eq_one]
  rw [← hn, ← restrict_frob k l E E.val, ← map_pow]
 have hf:σ⁻¹*τ∈E.fixingSubgroup:=by
  apply (E.mem_fixingSubgroup_iff _).mpr
  intro x hx
  have:=galRestrict_apply E.val (σ⁻¹*τ) ⟨x,hx⟩
  rw [he] at this
  exact this.symm
 simpa using h hf
lemma finite_degree_iso [IsAlgClosure k l]:
  ∃ d:Gal(l/k) →ₜ* Multiplicative ZHat,Bijective d ∧
   d (frobeniusAlgEquivOfAlgebraic k l)=ZHat.gen:=by
 have:IsAlgClosed l:=IsAlgClosure.isAlgClosed k
 obtain ⟨f,hf⟩:=ZHat.exists_lift (frobeniusAlgEquivOfAlgebraic k l)
 have hfi:Injective f:=by
  apply (injective_iff_map_eq_one f).mpr
  intro x hx
  apply Multiplicative.toAdd.injective
  apply ZHat.ext
  intro n
  have:Fact (Nat.Prime (ringChar k)):=⟨CharP.prime_ringChar k⟩
  let E:=Extension k (ringChar k) n
  let i:E →ₐ[k] l:=IsAlgClosed.lift
  change ZHat.evalMul n x=ZHat.evalMul n 1
  rw [map_one, ← ZHat.map_eq_one_iff ((galRestrict i).comp f)]
  · simp [hx]
  · change orderOf (galRestrict i (f ZHat.gen))=_
    rw [hf,restrict_frob,
     orderOf_frobeniusAlgEquivOfAlgebraic]
    exact finrank_extension ..
 have hfs:Surjective f:=by
  intro σ
  exact (dense_frob k l).induction_on σ (isCompact_range f.continuous).isClosed
   (fun n => ⟨ZHat.gen^n,by rw [map_pow,hf]⟩)
 let e:=MulEquiv.ofBijective f ⟨hfi,hfs⟩
 let h:=e.toEquiv.toHomeomorphOfContinuousClosed f.continuous f.continuous.isClosedMap
 refine ⟨⟨e.symm.toMonoidHom,h.symm.continuous⟩,e.symm.bijective, ?_⟩
 rw [← hf]
 exact e.symm_apply_apply _
end
open scoped LocalNorm
lemma exists_map (F:Type*) [NontriviallyNormedField F] [LocalFld F]:
  ∃ d:GalAbs F →ₜ* Multiplicative ZHat,Function.Surjective d ∧
   d.ker=localInertia F ∧
   ∀ σ,IsLocalArithFrob F σ ↔ d σ=ZHat.gen:=by
 let:=Fintype.ofFinite (LocalRes F)
 obtain ⟨d,hd,hd1⟩:=finite_degree_iso (LocalRes F) (LocalRes (AlgebraicClosure F))
 refine ⟨d.comp (residueGal F),hd.2.comp (residueGal_surjective F), ?_,fun σ => ?_⟩
 · rw [← ker_residueGal]
   ext σ
   change d (residueGal F σ)=1 ↔ residueGal F σ=1
   rw [← map_one d,hd.1.eq_iff]
 · change _ ↔ d (residueGal F σ)=_
   rw [isLocalArithFrob_iff_residue, ← hd1,hd.1.eq_iff,DFunLike.ext_iff,
    Nat.card_eq_fintype_card]
   rfl
end LocalDegreeImpl
section
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
lemma localDegree_exists:
  ∃ d:GalAbs F →ₜ* Multiplicative ZHat,Function.Surjective d ∧
   d.ker=localInertia F ∧
   ∀ σ,IsLocalArithFrob F σ ↔ d σ=ZHat.gen:=by
 exact LocalDegreeImpl.exists_map F
def localDegreeMap:GalAbs F →ₜ* Multiplicative ZHat:=
 (localDegree_exists F).choose
lemma localDegreeMap_surjective:Function.Surjective (localDegreeMap F):=
 (localDegree_exists F).choose_spec.1
lemma ker_localDegreeMap:(localDegreeMap F).ker=localInertia F:=
 (localDegree_exists F).choose_spec.2.1
variable {F} in
lemma isLocalArithFrob_iff {σ:GalAbs F}:
  IsLocalArithFrob F σ ↔ localDegreeMap F σ=ZHat.gen:=
 (localDegree_exists F).choose_spec.2.2 σ
lemma localFrob_spec:IsLocalArithFrob F (localFrob F):=
 Classical.epsilon_spec (by
  obtain ⟨σ,h⟩:=localDegreeMap_surjective F ZHat.gen
  exact ⟨σ,isLocalArithFrob_iff.mpr h⟩)
@[simp]
lemma localDegreeMap_frob:localDegreeMap F (localFrob F)=ZHat.gen:=
 isLocalArithFrob_iff.mp (localFrob_spec F)
lemma localDegreeMap_isOpenQuotientMap:
  IsOpenQuotientMap (localDegreeMap F):=
 MonoidHom.isOpenQuotientMap_of_isQuotientMap
  ((localDegreeMap F).continuous.isClosedMap.isQuotientMap
   (localDegreeMap F).continuous (localDegreeMap_surjective F))
variable {F} in
lemma localDegreeMap_eq_one_iff {σ:GalAbs F}:
  localDegreeMap F σ=1 ↔ σ∈localInertia F:=by
 rw [← ker_localDegreeMap]
 rfl
lemma isClosed_localInertia:IsClosed (localInertia F:Set (GalAbs F)):=by
 rw [← ker_localDegreeMap]
 exact isClosed_eq (localDegreeMap F).continuous continuous_const
instance:CompactSpace (localInertia F):=
 isCompact_iff_compactSpace.mp (isClosed_localInertia F).isCompact
lemma dense_localFrob_inertia:
  DenseRange (fun x:ℕ×localInertia F => localFrob F^x.1*x.2.1):=by
 apply (Dense.preimage ZHat.denseRange_pow_gen
  (localDegreeMap_isOpenQuotientMap F).isOpenMap).mono
 rintro σ ⟨n,hn⟩
 refine ⟨(n,⟨(localFrob F^n)⁻¹*σ,localDegreeMap_eq_one_iff.mp ?_⟩),?_⟩
 · rw [map_mul,map_inv,map_pow,localDegreeMap_frob, ← hn,inv_mul_cancel]
 · simp
variable {F}
lemma GalAbs.local_induction {P:GalAbs F → Prop} (σ:GalAbs F)
  (inertia : ∀ τ∈localInertia F,P τ)
  (frob:P (localFrob F))
  (mul : ∀ τ υ,P τ → P υ → P (τ*υ))
  (closed:IsClosed {σ | P σ}):P σ:=by
 refine (dense_localFrob_inertia F).induction_on σ closed ?_
 rintro ⟨n,τ⟩
 exact mul _ _ (by
  induction n with
  | zero => simpa only [pow_zero] using inertia 1 (Subgroup.one_mem _)
  | succ n ih =>
    rw [pow_succ]
    exact mul _ _ ih frob) (inertia _ τ.2)
end
end CurveBSD.BSD
end
section
noncomputable section
namespace CurveBSD.BSD
open scoped LocalNorm LocalIntAlgebra
open IsLocalRing
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
 (E:Type*) [NontriviallyNormedField E] [LocalFld E] [NormedAlgebra F E]
lemma LocalFld.finiteDimensional:FiniteDimensional F E:=
 .of_locallyCompactSpace F
namespace LocalNorm
variable {K L:Type*} [NontriviallyNormedField K] [NormedField L]
 [NormedAlgebra K L] (S:IntermediateField K L)
scoped instance:NontriviallyNormedField S where
 non_trivial:=by
  obtain ⟨x,hx⟩:=NormedField.exists_one_lt_norm K
  exact ⟨_,(norm_algebraMap' S x).symm ▸ hx⟩
scoped instance [LocalFld K] [IsUltrametricDist L] [FiniteDimensional K S]:
  LocalFld S where
 toProperSpace:=FiniteDimensional.proper K S
 toCharZero:=charZero_of_injective_algebraMap (algebraMap K S).injective
scoped instance:NormedAlgebra S L where
 norm_smul_le x y:=(norm_mul (x:L) y).le
end LocalNorm
def localDeg:ℕ:=Module.finrank (LocalRes F) (LocalRes E)
lemma localDeg_pos:0<localDeg F E:=by
 unfold localDeg
 exact Module.finrank_pos
instance:NeZero (localDeg F E):=⟨(localDeg_pos F E).ne'⟩
lemma card_localRes_eq_pow:
  Nat.card (LocalRes E)=Nat.card (LocalRes F)^localDeg F E:=by
 let:=Fintype.ofFinite (LocalRes F)
 let:=Fintype.ofFinite (LocalRes E)
 rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
 exact Module.card_eq_pow_finrank
lemma localDeg_eq_iff (n:ℕ):
  localDeg F E=n ↔ Nat.card (LocalRes E)=Nat.card (LocalRes F)^n:=by
 rw [card_localRes_eq_pow F E]
 exact (pow_right_strictMono₀ Finite.one_lt_card).injective.eq_iff.symm
lemma localDeg_mul (L:Type*) [NontriviallyNormedField L] [LocalFld L]
  [NormedAlgebra F L] [NormedAlgebra E L]:
  localDeg F L=localDeg F E*localDeg E L:=by
 rw [localDeg_eq_iff,card_localRes_eq_pow E L,card_localRes_eq_pow F E,pow_mul]
lemma localDegreeMap_eq_iff (σ τ:GalAbs F):
  localDegreeMap F σ=localDegreeMap F τ ↔
   ∀ x:AlgebraicClosure F, ‖x‖ ≤ 1 → ‖σ x-τ x‖ < 1:=by
 rw [eq_comm, ← inv_mul_eq_one, ← map_inv, ← map_mul,
  localDegreeMap_eq_one_iff]
 apply forall_congr' fun x => forall_congr' fun _ => ?_
 rw [← τ.norm_apply,map_sub,AlgEquiv.mul_apply]
 simp
lemma localFrob_pow_spec (n:ℕ) (x:AlgebraicClosure F) (hx : ‖x‖ ≤ 1):
  ‖(localFrob F^n) x-x^(Nat.card (LocalRes F)^n)‖ < 1:=by
 induction n with
 | zero => simp
 | succ n ih =>
   let y:=x^(Nat.card (LocalRes F)^n)
   rw [pow_succ',AlgEquiv.mul_apply,pow_succ,pow_mul,
    ← sub_add_sub_cancel _ (localFrob F y)]
   refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
   · rw [← map_sub,GalAbs.norm_apply]
     exact ih
   · apply localFrob_spec F y
     exact (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) hx)
lemma localDegreeMap_eq_pow_iff (σ:GalAbs F) (n:ℕ):
  localDegreeMap F σ=ZHat.gen^n ↔
   ∀ x:AlgebraicClosure F, ‖x‖ ≤ 1 →
    ‖σ x-x^(Nat.card (LocalRes F)^n)‖ < 1:=by
 rw [← localDegreeMap_frob F, ← map_pow,localDegreeMap_eq_iff]
 apply forall_congr' fun x => forall_congr' fun hx => ?_
 have h:=localFrob_pow_spec F n x hx
 rw [← dist_eq_norm] at h
 rw [← dist_eq_norm, ← dist_eq_norm]
 exact ⟨fun hx => (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt hx h),
  fun hx => (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt
   (max_lt hx ((dist_comm _ _).trans_lt h))⟩
variable {F E}
variable (i:AlgebraicClosure F →ₐ[F] AlgebraicClosure E)
lemma norm_prolong (x:AlgebraicClosure F) : ‖i x‖ = ‖x‖ := by
 let:NormedAlgebra F (AlgebraicClosure E):=
  { (inferInstance:Algebra F (AlgebraicClosure E)) with
    norm_smul_le:=by
     intro r x
     rw [Algebra.smul_def,norm_mul,
      IsScalarTower.algebraMap_apply F E (AlgebraicClosure E),
      norm_algebraMap' _ (algebraMap F E r),norm_algebraMap' _ r] }
 exact norm_algHom i x
lemma restrict_mem_localInertia (σ:GalAbs E):
  GalAbs.restrict i σ∈localInertia F ↔ σ∈localInertia E:=by
 have:=LocalFld.finiteDimensional F E
 constructor
 · intro h y hy
   obtain ⟨x,rfl⟩:=GalAbs.lift_surjective i y
   rw [← GalAbs.restrict_apply, ← map_sub,norm_prolong]
   exact h _ ((norm_prolong i _).symm.trans_le hy)
 · intro h x hx
   rw [← norm_prolong i,map_sub,GalAbs.restrict_apply]
   exact h _ ((norm_prolong i _).trans_le hx)
lemma localDegreeMap_restrict (σ:GalAbs E):
  localDegreeMap F (GalAbs.restrict i σ) =
   localDegreeMap E σ^localDeg F E:=by
 induction σ using GalAbs.local_induction with
 | inertia σ h =>
   rw [localDegreeMap_eq_one_iff.mpr h,one_pow,localDegreeMap_eq_one_iff,
    restrict_mem_localInertia]
   exact h
 | frob =>
   rw [localDegreeMap_frob,localDegreeMap_eq_pow_iff]
   intro x hx
   rw [← norm_prolong i,map_sub,GalAbs.restrict_apply,
    map_pow, ← card_localRes_eq_pow]
   exact localFrob_spec E _ ((norm_prolong i _).trans_le hx)
 | mul σ τ hσ hτ =>
   rw [map_mul,map_mul,hσ,hτ,map_mul,mul_pow]
 | closed =>
   exact isClosed_eq
    ((localDegreeMap F).continuous.comp (GalAbs.restrict i).continuous)
    ((localDegreeMap E).continuous.pow _)
lemma evalMul_eq_one_iff (n:ℕ+) (x:Multiplicative ZHat):
  ZHat.evalMul n x=1 ↔ ∃ y:Multiplicative ZHat,x=y^n.val:=by
 change ZHat.eval n x.toAdd=0 ↔ ∃ y:ZHat,x.toAdd=n.val•y
 simp only [ZHat.eval_eq_zero_iff,dvd_def,nsmul_eq_mul]
lemma localDegreeMap_image_restrict:
  (GalAbs.restrict i).range.map (localDegreeMap F).toMonoidHom =
   (ZHat.evalMul ((localDeg F E).toPNat (localDeg_pos F E))).ker:=by
 ext x
 refine Iff.trans ?_ (evalMul_eq_one_iff _ _).symm
 constructor
 · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
   exact ⟨_,localDegreeMap_restrict i σ⟩
 · rintro ⟨y,rfl⟩
   obtain ⟨σ,rfl⟩:=localDegreeMap_surjective E y
   exact ⟨_,⟨σ,rfl⟩,localDegreeMap_restrict i σ⟩
lemma range_restrict_sup_localInertia:
  (GalAbs.restrict i).range⊔localInertia F =
   (ZHat.evalMul ((localDeg F E).toPNat (localDeg_pos F E))).ker.comap
    (localDegreeMap F).toMonoidHom:=by
 rw [← localDegreeMap_image_restrict i,Subgroup.comap_map_eq]
 rw [← ker_localDegreeMap]
lemma index_evalMul_ker (n:ℕ+):(ZHat.evalMul n).ker.index=n:=by
 rw [Subgroup.index,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
  (ZHat.evalMul n).toMonoidHom (ZHat.eval_surjective n)).toEquiv]
 change Nat.card (ZMod n)=_
 rw [Nat.card_eq_fintype_card,ZMod.card]
lemma index_range_restrict_sup_localInertia:
  ((GalAbs.restrict i).range⊔localInertia F).index=localDeg F E:=by
 rw [range_restrict_sup_localInertia,Subgroup.index_comap_of_surjective]
 · exact index_evalMul_ker _
 · exact localDegreeMap_surjective F
lemma relIndex_mul_localDeg:
  (GalAbs.restrict i).range.relIndex ((GalAbs.restrict i).range⊔localInertia F) *
   localDeg F E=Module.finrank F E:=by
 have:=LocalFld.finiteDimensional F E
 rw [← index_range_restrict_sup_localInertia i,
  Subgroup.relIndex_mul_index le_sup_left,
  GalAbs.index_range_restrict]
variable (F E)
def localRam:ℕ:=Module.finrank F E/localDeg F E
lemma localRam_mul_localDeg:
  localRam F E*localDeg F E=Module.finrank F E:=
 Nat.div_mul_cancel ⟨_,(mul_comm .. |>.trans
  (relIndex_mul_localDeg (GalAbs.lift F E))).symm⟩
lemma localRam_pos:0<localRam F E:=by
 have:=LocalFld.finiteDimensional F E
 have:0<Module.finrank F E:=Module.finrank_pos
 rw [← localRam_mul_localDeg] at this
 exact Nat.pos_of_mul_pos_right this
instance:NeZero (localRam F E):=⟨(localRam_pos F E).ne'⟩
lemma localRam_eq_iff (n:ℕ):
  localRam F E=n ↔ Module.finrank F E=n*localDeg F E:=by
 rw [← localRam_mul_localDeg,mul_left_inj' (NeZero.ne (localDeg F E))]
lemma localRam_mul (L:Type*) [NontriviallyNormedField L] [LocalFld L]
  [NormedAlgebra F L] [NormedAlgebra E L] [IsScalarTower F E L]:
  localRam F L=localRam F E*localRam E L:=by
 rw [localRam_eq_iff,localDeg_mul F E L,mul_mul_mul_comm,
  localRam_mul_localDeg,localRam_mul_localDeg,Module.finrank_mul_finrank]
variable {F E}
lemma relIndex_range_restrict:
  (GalAbs.restrict i).range.relIndex ((GalAbs.restrict i).range⊔localInertia F) =
   localRam F E:=
 ((localRam_eq_iff F E _).mpr (relIndex_mul_localDeg i).symm).symm
lemma localInertia_le_iff:
  localInertia F≤(GalAbs.restrict i).range ↔ localRam F E=1:=by
 rw [← relIndex_range_restrict i,Subgroup.relIndex_eq_one,
  sup_le_iff,and_iff_right le_rfl]
end CurveBSD.BSD
end
end
noncomputable section
namespace CurveBSD.BSD
section
open IsDedekindDomain IsLocalRing WithZero
variable (F:Type*) [NontriviallyNormedField F] [LocalFld F]
instance:IsDiscreteValuationRing (LocalInt F) where
 principal I:=by
  obtain ⟨x,hx,h⟩:=(LocalInt.isClosed_ideal I).isCompact.exists_isMaxOn
   ⟨0,I.zero_mem⟩ continuous_norm.continuousOn
  exact ⟨x,le_antisymm
   (fun _ hy => Ideal.mem_span_singleton.mpr (LocalInt.dvd_iff.mpr (h hy)))
   ((Ideal.span_singleton_le_iff_mem I).mpr hx)⟩
 not_a_field':=by
  obtain ⟨x,hx,h⟩:=NormedField.exists_norm_lt F one_pos
  let y:LocalInt F:=⟨x,h.le⟩
  have hy:y∈maximalIdeal (LocalInt F):=LocalInt.mem_maximalIdeal_iff.mpr h
  exact (Submodule.ne_bot_iff _).mpr ⟨y,hy,norm_pos_iff.mp hx⟩
namespace LocalFld
abbrev prime:HeightOneSpectrum (LocalInt F):=
 IsDiscreteValuationRing.maximalIdeal _
def val:Valuation F ℤᵐ⁰:=(prime F).valuation F
lemma val_surjective:Function.Surjective (val F):=
 (prime F).valuation_surjective F
lemma val_coe (x:LocalInt F):val F x=(prime F).intValuation x:=
 (prime F).valuation_of_algebraMap x
lemma val_le_one {x}:val F x≤1 ↔ ‖x‖ ≤ 1:=by
 constructor
 · intro h
   obtain ⟨x,rfl⟩:=IsDiscreteValuationRing.exists_lift_of_le_one h
   exact x.property
 · intro h
   exact (prime F).valuation_le_one ⟨x,h⟩
lemma val_le_val {x y}:val F x≤val F y ↔ ‖x‖ ≤ ‖y‖ := by
 by_cases h:y=0
 · simp [h]
 rw [← div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero (val F)).mpr h)),
  ← map_div₀,val_le_one,norm_div,div_le_one (norm_pos_iff.mpr h)]
lemma val_lt_val {x y}:val F x<val F y ↔ ‖x‖ < ‖y‖ := by
 rw [← not_le,val_le_val,not_le]
lemma val_eq_val {x y}:val F x=val F y ↔ ‖x‖ = ‖y‖ := by
 simp only [le_antisymm_iff,val_le_val]
lemma val_lt_one {x}:val F x<1 ↔ ‖x‖ < 1:=by
 rw [← map_one (val F),val_lt_val,norm_one]
lemma val_eq_one {x}:val F x=1 ↔ ‖x‖ = 1:=by
 rw [← map_one (val F),val_eq_val,norm_one]
lemma mem_pow_iff (x:LocalInt F) (n:ℕ):
  x∈maximalIdeal (LocalInt F)^n ↔ val F x≤exp (-(n:ℤ)):=by
 rw [val_coe,(prime F).intValuation_le_pow_iff_mem]
 rfl
lemma span_eq_maximalIdeal {π:LocalInt F}:
  Ideal.span {π}=maximalIdeal (LocalInt F) ↔ val F π=exp (-1):=by
 constructor
 · intro h
   rw [val_coe]
   apply (prime F).intValuation_singleton _ h.symm
   rintro rfl
   rw [Ideal.span_singleton_eq_bot.mpr rfl] at h
   exact (prime F).ne_bot h.symm
 · intro h
   ext x
   rw [Ideal.mem_span_singleton,LocalInt.dvd_iff, ← LocalInt.norm_coe,
    ← LocalInt.norm_coe, ← val_le_val,h]
   simpa only [pow_one,Nat.cast_one] using (mem_pow_iff F x 1).symm
lemma exists_uniformizer : ∃ π:LocalInt F,val F π=exp (-1):=by
 obtain ⟨x,h⟩:=val_surjective F (exp (-1))
 have:val F x≤1:=by rw [h, ← exp_zero,exp_le_exp]; decide
 exact ⟨⟨x,(val_le_one F).mp this⟩,h⟩
open Multiplicative
def ord:Fˣ →* Multiplicative ℤ where
 toFun x:=ofAdd (- (val F x).log)
 map_one':=by simp
 map_mul' x y:=by rw [Units.val_mul,map_mul,log_mul,neg_add,ofAdd_add]; all_goals simp
lemma val_eq_exp_neg_ord (x:Fˣ):val F x=exp (-(ord F x).toAdd):=by
 change _=exp (- - _)
 rw [neg_neg,exp_log]
 simp
lemma ord_surjective:Function.Surjective (ord F):=by
 intro n
 obtain ⟨x,h⟩:=val_surjective F (exp (-n.toAdd))
 refine ⟨Units.mk0 x (fun e => exp_ne_zero (h.symm.trans (by simp [e]))),?_⟩
 rw [← toAdd.injective.eq_iff, ← neg_inj, ← exp_inj, ← val_eq_exp_neg_ord]
 exact h
lemma ord_eq {x y:Fˣ}:
  ord F x=ord F y ↔ ‖(x:F)‖ = ‖(y:F)‖ := by
 rw [← val_eq_val,val_eq_exp_neg_ord,val_eq_exp_neg_ord,exp_inj,
  neg_inj,toAdd.injective.eq_iff]
lemma ord_eq_one {x:Fˣ}:
  ord F x=1 ↔ ‖(x:F)‖ = 1:=by
 rw [← map_one (ord F),ord_eq,Units.val_one,norm_one]
lemma ord_le {x y:Fˣ}:
  ord F x≤ord F y ↔ ‖(y:F)‖ ≤ ‖(x:F)‖ := by
 rw [← val_le_val,val_eq_exp_neg_ord,val_eq_exp_neg_ord,exp_le_exp,neg_le_neg_iff]
 rfl
lemma norm_eq_of_close {x y:F} (h:dist x y < ‖y‖) : ‖x‖ = ‖y‖ := by
 rw [dist_eq_norm,sub_eq_add_neg] at h
 rw [← norm_neg y] at h ⊢
 exact IsUltrametricDist.norm_eq_of_add_norm_lt_max (h.trans_le (le_max_right ..))
lemma isLocallyConstant_ord:IsLocallyConstant (ord F):=by
 rw [IsLocallyConstant.iff_eventually_eq]
 intro x
 exact (Metric.tendsto_nhds.mp (Units.continuous_val.tendsto x) _
  (norm_pos_iff.mpr x.ne_zero)).mono fun _ h => (ord_eq F).mpr (norm_eq_of_close F h)
lemma norm_eq_of_val_eq_pow (x y:F) (n:ℤ)
  (h:val F x=val F y^n) : ‖x‖ = ‖y‖ ^ n:=by
 rw [← norm_zpow, ← val_eq_val,map_zpow₀]
 exact h
lemma norm_eq_of_uniformizer {π:F} (hπ:val F π=exp (-1)) (x:Fˣ):
  ‖(x:F)‖ = ‖π‖ ^ (ord F x).toAdd:=by
 apply norm_eq_of_val_eq_pow
 rw [val_eq_exp_neg_ord,hπ, ← exp_zsmul]
 simp
variable (p:ℕ) [Fact p.Prime]
lemma val_padic_p:val ℚ_[p] p=exp (-1):=by
 rw [← map_natCast (algebraMap (LocalInt ℚ_[p]) ℚ_[p])]
 exact (span_eq_maximalIdeal ℚ_[p]).mp PadicInt.maximalIdeal_eq_span_p.symm
lemma ord_padic (x:ℚ_[p]ˣ):(ord ℚ_[p] x).toAdd=(x:ℚ_[p]).valuation:=by
 have h:=norm_eq_of_uniformizer _ (val_padic_p p) x
 rw [Padic.norm_p,inv_zpow, ← zpow_neg,Padic.norm_eq_zpow_neg_valuation x.ne_zero] at h
 have hp:1<(p:ℝ):=by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
 exact neg_inj.mp ((zpow_right_strictMono₀ hp).injective h.symm)
end LocalFld
namespace FPlace
open NumberField
variable {K:Type} [Field K] [NumberField K] [Places K] (v:FPlace K)
open LocalFld
instance:Module.IsTorsionFree (𝓞 K) (LocalInt v.Completion):=
 Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
lemma ramificationIdx'_intMap:
  v.asIdeal.ramificationIdx' (maximalIdeal (LocalInt v.Completion))=1:=by
 rw [← v.map_asIdeal]
 apply Ideal.ramificationIdx'_map_self_eq_one
 · rw [show algebraMap .. = v.intMap from rfl,v.map_asIdeal]
   exact Ideal.IsPrime.ne_top inferInstance
 · rw [show algebraMap .. = v.intMap from rfl,v.map_asIdeal]
   exact (LocalFld.prime _).ne_bot
lemma val_algebraMap (x:K):
  val v.Completion (algebraMap K v.Completion x)=v.toPrime.valuation K x:=by
 let w:=LocalFld.prime v.Completion
 have:w.asIdeal.LiesOver v.toPrime.asIdeal:=
  inferInstanceAs ((maximalIdeal (LocalInt v.Completion)).LiesOver v.asIdeal)
 have h:=HeightOneSpectrum.valuation_liesOver v.Completion v.toPrime w x
 rw [← Ideal.ramificationIdx'_eq_ramificationIdx v.toPrime.asIdeal w.asIdeal v.toPrime.ne_bot,
  show v.toPrime.asIdeal.ramificationIdx' w.asIdeal=1 from v.ramificationIdx'_intMap,
  pow_one] at h
 exact h.symm
lemma val_intMap (x:𝓞 K):
  val v.Completion (v.intMap x)=v.toPrime.intValuation x:=
 (v.val_algebraMap x).trans (v.toPrime.valuation_of_algebraMap x)
lemma intMap_mem_pow (x:𝓞 K) (n:ℕ):
  v.intMap x∈maximalIdeal (LocalInt v.Completion)^n ↔ x∈v.asIdeal^n:=by
 rw [LocalFld.mem_pow_iff,val_intMap]
 exact v.toPrime.intValuation_le_pow_iff_mem x n
end FPlace
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
variable {K L:Type} [Field K] [Field L] [NumberField L] [Places L] [Algebra K L]
namespace FPlace
instance:SMul Gal(L/K) (FPlace L) where
 smul σ w:=equivPrime.symm ⟨σ•w.asIdeal,inferInstance,by
  rw [← Ideal.smul_bot σ]
  exact (MulAction.injective σ).ne w.toPrime.ne_bot⟩
lemma asIdeal_inj {w u:FPlace L}:w.asIdeal=u.asIdeal ↔ w=u:=
 ⟨fun h => equivPrime.injective (HeightOneSpectrum.ext h),by rintro rfl; rfl⟩
lemma asIdeal_smul (σ:Gal(L/K)) (w:FPlace L):
  (σ•w).asIdeal=σ•w.asIdeal:=
 congrArg HeightOneSpectrum.asIdeal (equivPrime.apply_symm_apply _)
instance:MulAction Gal(L/K) (FPlace L) where
 one_smul w:=asIdeal_inj.mp <| by rw [asIdeal_smul,one_smul]
 mul_smul σ τ w:=asIdeal_inj.mp <| by
  rw [asIdeal_smul,asIdeal_smul,asIdeal_smul,mul_smul]
lemma mem_decompOver {w:FPlace L} {σ:Gal(L/K)}:
  σ∈w.decompOver K ↔ σ•w=w:=by
 rw [← asIdeal_inj,asIdeal_smul]
 rfl
end FPlace
namespace IPlace
instance:MulAction Gal(L/K) (IPlace L):=
 equivInfinite.mulAction _
lemma toInfinite_inj {w u:IPlace L}:w.toInfinite=u.toInfinite ↔ w=u:=
 equivInfinite.injective.eq_iff
lemma toInfinite_smul (σ:Gal(L/K)) (w:IPlace L):
  (σ•w).toInfinite=σ•w.toInfinite:=
 equivInfinite.apply_symm_apply _
end IPlace
namespace Place
instance:SMul Gal(L/K) (Place L) where
 smul σ
  | .finite v => .finite (σ•v)
  | .infinite v => .infinite (σ•v)
lemma smul_finite (σ:Gal(L/K)) (v:FPlace L):
  σ•Place.finite v=Place.finite (σ•v):=rfl
lemma smul_infinite (σ:Gal(L/K)) (v:IPlace L):
  σ•Place.infinite v=Place.infinite (σ•v):=rfl
instance:MulAction Gal(L/K) (Place L) where
 one_smul v:=by cases v <;> simp only [smul_finite,smul_infinite,one_smul]
 mul_smul σ τ v:=by cases v <;> simp only [smul_finite,smul_infinite,mul_smul]
end Place
section ComplexConjugation
open ComplexEmbedding
variable (k:Type*) {M:Type*} [Field k] [Field M] [Algebra k M] (i:M →+* ℂ)
open Classical in
def conjAt:Gal(M/k):=
 if h : ∃ σ:Gal(M/k),IsConj i σ then h.choose else 1
lemma conjAt_cases:
  IsConj i (conjAt k i)∨conjAt k i=1 ∧ ¬ ∃ σ:Gal(M/k),IsConj i σ:=by
 unfold conjAt
 split
 · rename_i h; exact .inl h.choose_spec
 · exact .inr ⟨rfl,by assumption⟩
variable {k i}
lemma conjAt_eq {σ:Gal(M/k)} (h:IsConj i σ):conjAt k i=σ:=by
 rcases conjAt_cases k i with h' | ⟨_,hn⟩
 · exact h'.ext h
 · exact (hn ⟨_,h⟩).elim
lemma isConj_conjAt [IsGalois k M] (h:IsReal (i.comp (algebraMap k M))):
  IsConj i (conjAt k i):=by
 obtain ⟨σ,hσ⟩:=exists_comp_symm_eq_of_comp_eq i (conjugate i) h.symm
 have hc:IsConj i σ.symm:=hσ.symm
 rwa [conjAt_eq hc]
lemma conjAt_of_not_real (h : ¬IsReal (i.comp (algebraMap k M))):
  conjAt k i=1:=by
 rcases conjAt_cases k i with hc | ⟨hc,_⟩
 · exact (h hc.isReal_comp).elim
 exact hc
variable (k i)
lemma conjAt_sq:conjAt k i^2=1:=by
 rcases conjAt_cases k i with hc | ⟨hc,_⟩
 · rw [sq]
   exact AlgEquiv.ext (isConj_apply_apply hc)
 · simp [hc]
variable {k i}
lemma smul_mk_eq_mk_iff {σ:Gal(M/k)}:
  σ•InfinitePlace.mk i=InfinitePlace.mk i ↔ σ=1∨σ=conjAt k i:=by
 rw [← MulAction.mem_stabilizer_iff,InfinitePlace.mem_stabilizer_mk_iff]
 constructor
 · exact Or.imp id (fun h => (conjAt_eq h).symm)
 · rintro (rfl | rfl)
   · exact .inl rfl
   rcases conjAt_cases k i with hc | ⟨hc,_⟩
   · exact .inr hc
   · exact .inl hc
private lemma unique_other {G:Type*} [One G] {x y:G}
  (h : ∀ z,z=1∨z=x ↔ z=1∨z=y):x=y:=
 ((h x).mp (.inr rfl)).elim
  (fun hx => ((h y).mpr (.inr rfl)).elim (fun hy => hx.trans hy.symm) Eq.symm) id
variable (k)
end ComplexConjugation
namespace IPlace
abbrev IsReal (w:IPlace L):=w.toInfinite.IsReal
lemma mk_complexEmbedding (w:IPlace L):
  InfinitePlace.mk w.complexEmbedding=w.toInfinite:=by
 ext x
 exact w.norm_complexEmbedding x
lemma isReal_iff (w:IPlace L):
  w.IsReal ↔ ComplexEmbedding.IsReal w.complexEmbedding:=by
 rw [← InfinitePlace.isReal_mk_iff,mk_complexEmbedding]
lemma isReal_rat (w:IPlace ℚ):w.IsReal:=by
 rw [isReal_iff,ComplexEmbedding.isReal_iff]
 exact Subsingleton.elim _ _
variable (K)
def conjOver (w:IPlace L):Gal(L/K):=
 conjAt K w.complexEmbedding
lemma conjOver_sq (w:IPlace L):w.conjOver K ^ 2=1:=
 conjAt_sq K _
variable {K}
lemma smul_eq_iff {w:IPlace L} {σ:Gal(L/K)}:
  σ•w=w ↔ σ=1∨σ=w.conjOver K:=by
 rw [← toInfinite_inj,toInfinite_smul, ← mk_complexEmbedding,smul_mk_eq_mk_iff]
 rfl
lemma conjOver_smul (σ:Gal(L/K)) (w:IPlace L):
  (σ•w).conjOver K=σ*w.conjOver K * σ⁻¹:=by
 apply unique_other
 intro τ
 rw [← smul_eq_iff, ← inv_smul_eq_iff, ← mul_smul, ← mul_smul,smul_eq_iff,
  mul_assoc,inv_mul_eq_iff_eq_mul,inv_mul_eq_iff_eq_mul,
  ← eq_mul_inv_iff_mul_eq,mul_one,mul_inv_cancel,eq_mul_inv_iff_mul_eq]
variable (K) [NumberField K] [Places K]
lemma toInfinite_below (w:IPlace L):
  (w.below K).toInfinite=w.toInfinite.comap (algebraMap K L):=
 equivInfinite.apply_symm_apply _
lemma isReal_below_iff (w:IPlace L):
  (w.below K).IsReal ↔ ComplexEmbedding.IsReal
   (w.complexEmbedding.comp (algebraMap K L)):=by
 rw [IsReal,toInfinite_below, ← mk_complexEmbedding,
  InfinitePlace.comap_mk,InfinitePlace.isReal_mk_iff]
variable {K}
variable [IsGalois K L]
lemma isConj_conjOver {w:IPlace L} (h:(w.below K).IsReal):
  ComplexEmbedding.IsConj w.complexEmbedding (w.conjOver K):=
 isConj_conjAt ((w.isReal_below_iff K).mp h)
lemma conjOver_eq_one_iff {w:IPlace L} (h:(w.below K).IsReal):
  w.conjOver K=1 ↔ w.IsReal:=by
 rw [(isConj_conjOver h).ext_iff,ComplexEmbedding.isConj_one_iff,isReal_iff]
end IPlace
end
section
open scoped LocalIntAlgebra LocalNorm
open IsDedekindDomain IsLocalRing
variable (F E:Type*)
  [NontriviallyNormedField F] [LocalFld F] [NontriviallyNormedField E] [LocalFld E]
  [NormedAlgebra F E]
noncomputable local instance projection544L48p1:BsdAux.TypeOf (@LocalFld.finiteDimensional) := @LocalFld.finiteDimensional
noncomputable local instance projection544L50p1:BsdAux.TypeOf (@LocalInt.scalarTower) := @LocalInt.scalarTower
instance:Module.Finite (LocalInt F) (LocalInt E):=
 IsIntegralClosure.finite _ F E _
instance:Module.IsTorsionFree (LocalInt F) (LocalInt E):=
 Module.isTorsionFree_iff_faithfulSMul.mpr
  ((faithfulSMul_iff_algebraMap_injective ..).mpr (LocalInt.isometry_algebraMap F E).injective)
instance (F:Type*) [NormedField F] [IsUltrametricDist F] (L:Type*) [Field L] [Algebra F L]:
  Module.IsTorsionFree (LocalInt F) L:=
 Module.isTorsionFree_iff_faithfulSMul.mpr ((faithfulSMul_iff_algebraMap_injective ..).mpr
  ((algebraMap F L).injective.comp Subtype.val_injective))
lemma LocalInt.finrank:
  Module.finrank (LocalInt F) (LocalInt E)=Module.finrank F E:=
 IsIntegralClosure.rank ..
lemma ramificationIdx'_eq_localRam:
  (maximalIdeal (LocalInt F)).ramificationIdx' (maximalIdeal (LocalInt E)) =
   localRam F E:=by
 symm
 let p:=maximalIdeal (LocalInt F)
 let q:=maximalIdeal (LocalInt E)
 let:Unique (p.primesOver (LocalInt E)):=
  { default:=Ideal.primesOver.mk p q
    uniq:=fun Q => Subtype.ext (eq_maximalIdeal (inferInstance:Q.1.IsMaximal)) }
 have h:=p.sum_ramification_inertia_eq_finrank (LocalInt E)
 rw [Fintype.sum_unique,LocalInt.finrank] at h
 change q.ramificationIdx (LocalInt F)*q.inertiaDeg (LocalInt F)=_ at h
 rw [Ideal.inertiaDeg_eq_of_isMaximal p q] at h
 rw [localRam_eq_iff,Ideal.ramificationIdx'_eq_ramificationIdx p q (LocalFld.prime F).ne_bot]
 exact h.symm
namespace LocalFld
lemma val_algebraMap (x:F):
  val E (algebraMap F E x)=val F x^localRam F E:=by
 have:(prime E).asIdeal.LiesOver (prime F).asIdeal:=
  inferInstanceAs ((maximalIdeal (LocalInt E)).LiesOver (maximalIdeal (LocalInt F)))
 rw [← ramificationIdx'_eq_localRam,Ideal.ramificationIdx'_eq_ramificationIdx
  (maximalIdeal (LocalInt F)) (maximalIdeal (LocalInt E)) (prime F).ne_bot]
 exact (HeightOneSpectrum.valuation_liesOver E (prime F) (prime E) x).symm
lemma norm_norm_eq (x:E):
  ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E:=by
 rw [← norm_algebraMap' (AlgebraicClosure F),Algebra.norm_eq_prod_embeddings,norm_prod]
 simp_rw [norm_algHom]
 rw [Finset.prod_const,Finset.card_univ,AlgHom.card]
lemma val_norm (x:E):
  val F (Algebra.norm F x)=val E x^localDeg F E:=by
 rw [← pow_left_inj₀ zero_le zero_le (NeZero.ne (localRam F E))]
 rw [← val_algebraMap, ← pow_mul,mul_comm,localRam_mul_localDeg, ← map_pow,
  val_eq_val,norm_algebraMap',norm_norm_eq,norm_pow]
open Multiplicative WithZero
lemma ord_algebraMap (x:Fˣ):
  ord E (Units.map (algebraMap F E).toMonoidHom x)=(ord F x)^localRam F E:=by
 rw [← toAdd.injective.eq_iff, ← neg_inj, ← exp_inj, ← val_eq_exp_neg_ord,toAdd_pow,
  ← smul_neg,exp_nsmul, ← val_eq_exp_neg_ord]
 exact val_algebraMap F E x
lemma ord_norm (x:Eˣ):
  ord F (Units.map (Algebra.norm F) x)=(ord E x)^localDeg F E:=by
 rw [← toAdd.injective.eq_iff, ← neg_inj, ← exp_inj, ← val_eq_exp_neg_ord,toAdd_pow,
  ← smul_neg,exp_nsmul, ← val_eq_exp_neg_ord]
 exact val_norm F E x
lemma norm_pow_finrank (p:ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] E] (x:Eˣ):
  ‖(x:E)‖ ^ Module.finrank ℚ_[p] E =
   (Nat.card (LocalRes E):ℝ)^(-(ord E x).toAdd):=by
 let y:=Units.map (Algebra.norm ℚ_[p]) x
 rw [← norm_norm_eq]
 change ‖(y:ℚ_[p])‖ = _
 rw [Padic.norm_eq_zpow_neg_valuation y.ne_zero, ← ord_padic p y,
  card_localRes_eq_pow ℚ_[p] E,card_localRes_padic,Nat.cast_pow,
  show y=Units.map (Algebra.norm ℚ_[p]) x from rfl,ord_norm,
  toAdd_pow, ← smul_neg,nsmul_eq_mul,zpow_mul,zpow_natCast]
lemma map_maximalIdeal:
  (maximalIdeal (LocalInt F)).map (algebraMap (LocalInt F) (LocalInt E)) =
   maximalIdeal (LocalInt E)^localRam F E:=by
 obtain ⟨π,hπ⟩:=exists_uniformizer F
 rw [← (span_eq_maximalIdeal F).mpr hπ,Ideal.map_span,Set.image_singleton]
 ext x
 rw [Ideal.mem_span_singleton,mem_pow_iff,LocalInt.dvd_iff]
 rw [← LocalInt.norm_coe, ← LocalInt.norm_coe, ← val_le_val]
 change _≤val E (algebraMap F E π) ↔ _
 rw [ val_algebraMap,hπ, ← exp_nsmul]
 simp
lemma exists_norm_eq (h:localRam F E=1) (x:E):
  ∃ y:F, ‖x‖ = ‖y‖ := by
 obtain ⟨y,hy⟩:=val_surjective F (val E x)
 exact ⟨y,by rw [← norm_algebraMap' E y, ← val_eq_val,val_algebraMap,h,pow_one,hy]⟩
end LocalFld
open IntermediateField
variable (L:IntermediateField F (AlgebraicClosure F))
private lemma exists_restrict [FiniteDimensional F L]:
  ∃ i:AlgebraicClosure F →ₐ[F] AlgebraicClosure L,
   (GalAbs.restrict i).range=L.fixingSubgroup:=by
 obtain ⟨i,hi⟩:=GalAbs.embedding_surjective L.val
 exact ⟨i,by rw [GalAbs.range_restrict,hi,fieldRange_val]⟩
lemma localInertia_le_fixing_iff [FiniteDimensional F L]:
  localInertia F≤L.fixingSubgroup ↔ localRam F L=1:=by
 obtain ⟨i,hi⟩:=exists_restrict F L
 rw [← hi]
 exact localInertia_le_iff (E:=L) i
variable {F} in
lemma exists_norm_eq_of_inertia_fixed (x:AlgebraicClosure F)
  (hx : ∀ σ∈localInertia F,σ x=x):
  ∃ y:F, ‖x‖ = ‖y‖ := by
 have:FiniteDimensional F F⟮x⟯ :=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
 have hu:localRam F F⟮x⟯ = 1:=by
  rw [← localInertia_le_fixing_iff, ← le_iff_le,adjoin_simple_le_iff,mem_fixedField_iff]
  exact hx
 exact LocalFld.exists_norm_eq F F⟮x⟯ hu ⟨x,mem_adjoin_simple_self F x⟩
namespace LocalFld
variable (n:ℕ+)
def ur:IntermediateField F (AlgebraicClosure F):=
 fixedField ((ZHat.evalMul n).comp (localDegreeMap F)).ker
lemma fixing_ur:
  (ur F n).fixingSubgroup=((ZHat.evalMul n).comp (localDegreeMap F)).ker:=
 InfiniteGalois.fixingSubgroup_fixedField
  ⟨_,isClosed_eq ((ZHat.evalMul n).comp (localDegreeMap F)).continuous continuous_const⟩
instance:FiniteDimensional F (ur F n):=by
 rw [← InfiniteGalois.isOpen_iff_finite,fixing_ur]
 exact (isOpen_discrete {1}).preimage ((ZHat.evalMul n).comp (localDegreeMap F)).continuous
lemma finrank_ur:Module.finrank F (ur F n)=n:=by
 obtain ⟨i,hi⟩:=exists_restrict F (ur F n)
 rw [← GalAbs.index_range_restrict (L:=ur F n) i,hi,fixing_ur]
 exact (Subgroup.index_comap_of_surjective (ZHat.evalMul n).ker (f:=(localDegreeMap F).toMonoidHom)
  (localDegreeMap_surjective F)).trans (index_evalMul_ker n)
lemma inertia_le_fixing_ur:localInertia F≤(ur F n).fixingSubgroup:=by
 rw [fixing_ur]
 intro σ h
 change ZHat.evalMul n (localDegreeMap F σ)=1
 rw [localDegreeMap_eq_one_iff.mpr h,map_one]
lemma localRam_ur:localRam F (ur F n)=1:=
 (localInertia_le_fixing_iff ..).mp (inertia_le_fixing_ur F n)
instance:Normal F (ur F n):=by unfold ur; infer_instance
lemma localDeg_ur:localDeg F (ur F n)=n:=by
 have h:=localRam_mul_localDeg F (ur F n)
 rw [localRam_ur,one_mul,finrank_ur] at h
 exact h
noncomputable local instance projection544L261p1:BsdAux.TypeOf (@LocalInt.scalarTower_trans) := @LocalInt.scalarTower_trans
section
lemma exists_ur_res (S:Set (LocalRes (AlgebraicClosure F))) [Finite S]:
  ∃ n:ℕ+, S⊆Set.range (algebraMap (LocalRes (ur F n)) _):=by
 let A:=adjoin (LocalRes F) S
 letI:Algebra (LocalRes F) A:=A.algebra'
 have:FiniteDimensional (LocalRes F) A:=
  finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
 have:Finite A:=Module.finite_of_finite (LocalRes F)
 let d:ℕ+ := ⟨Module.finrank (LocalRes F) A,Module.finrank_pos⟩
 refine ⟨d,?_⟩
 obtain ⟨f⟩:Nonempty (A →ₐ[LocalRes F] LocalRes (ur F d)):=
  FiniteField.nonempty_algHom_of_finrank_dvd (dvd_of_eq (localDeg_ur F d).symm)
 obtain ⟨σ,hσ⟩:=exists_gal_precomp ((IsScalarTower.toAlgHom ..).comp f) A.val
 intro x hx
 exact ⟨_,hσ ⟨x,subset_adjoin _ _ hx⟩⟩
end
lemma etale (h:localRam F E=1):Algebra.Etale (LocalInt F) (LocalInt E):=by
 have:Algebra.FormallyUnramified (LocalInt F) (LocalInt E):=
  .of_map_maximalIdeal (by rw [map_maximalIdeal,h,pow_one])
 have:Algebra.FinitePresentation (LocalInt F) (LocalInt E):=
  Algebra.FinitePresentation.of_finiteType.mp inferInstance
 exact .of_formallyUnramified_of_flat
instance:Algebra.Etale (LocalInt F) (LocalInt (ur F n)):=
 etale F _ (localRam_ur F n)
end LocalFld
end
section
open NumberField
open scoped Pointwise
variable {K:Type} [Field K] [NumberField K] [Places K]
 {L:Type} [Field L] [NumberField L] [Places L]
 {M:Type} [Field M] [NumberField M] [Places M]
 [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
namespace FPlace
local instance galSMulCommClass:SMulCommClass Gal(L/K) (𝓞 K) (𝓞 L):=
 ⟨fun σ x y => by
  rw [Algebra.smul_def x,Algebra.smul_def x]
  exact Subtype.ext (show σ (algebraMap K L x*y)=algebraMap K L x*σ y by
   rw [map_mul,AlgEquiv.commutes])⟩
lemma below_smul (w:FPlace L) (σ:Gal(L/K)):
  (σ•w).below K=w.below K:=by
 rw [← asIdeal_inj,asIdeal_below,asIdeal_below,asIdeal_smul,Ideal.under_smul]
omit [NumberField K] [Places K] in
lemma inertiaDeg_smul (w:FPlace L) (σ:Gal(L/K)):
  (σ•w).inertiaDeg K=w.inertiaDeg K:=by
 rw [inertiaDeg,asIdeal_smul,Ideal.inertiaDeg_smul]
omit [NumberField K] [Places K] in
lemma ramificationIdx_smul (w:FPlace L) (σ:Gal(L/K)):
  (σ•w).ramificationIdx K=w.ramificationIdx K:=by
 rw [ramificationIdx,asIdeal_smul,Ideal.ramificationIdx_smul]
omit [NumberField K] [Places K] [NumberField L] [Places L] in
lemma restrictScalars_smul (w:FPlace M) (σ:Gal(M/L)):
  σ.restrictScalars K•w=σ•w:=
 asIdeal_inj.mp <| by rw [asIdeal_smul,asIdeal_smul]; rfl
omit [Places K] in
lemma p_smul (w:FPlace L) (σ:Gal(L/K)):(σ•w).p=w.p:=by
 rw [← restrictScalars_smul (K:=ℚ), ← p_below ℚ,below_smul,p_below]
omit [Places K] in
lemma q_smul (w:FPlace L) (σ:Gal(L/K)):(σ•w).q=w.q:=by
 rw [← restrictScalars_smul (K:=ℚ),q_eq_pow ℚ,inertiaDeg_smul,below_smul,
  ← q_eq_pow ℚ]
variable [IsGalois K L]
lemma exists_smul_eq {w w':FPlace L} (h:w.below K=w'.below K):
  ∃ σ:Gal(L/K),σ•w=w':=by
 have:=(w.below_eq_iff _).mp h
 obtain ⟨σ,hσ⟩:=Ideal.exists_smul_eq_of_isGaloisGroup
  (w'.below K).asIdeal w.asIdeal w'.asIdeal Gal(L/K)
 exact ⟨σ,asIdeal_inj.mp ((asIdeal_smul ..).trans hσ)⟩
variable (K)
lemma card_decompOver (w:FPlace L):
  Nat.card (w.decompOver K)=w.ramificationIdx K * w.inertiaDeg K:=by
 rw [decompOver,Ideal.card_stabilizer_eq (w.below K).asIdeal,
  Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K),
  Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(L/K)]
lemma card_inertiaOver (w:FPlace L):
  Nat.card (w.inertiaOver K)=w.ramificationIdx K:=by
 rw [inertiaOver,Ideal.card_inertia_eq_ramificationIdxIn (w.below K).asIdeal,
  Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K)]
end FPlace
namespace IPlace
@[simp] lemma below_self (v:IPlace K):v.below K=v:=
 toInfinite_inj.mp (v.toInfinite_below K)
variable (K L) in
lemma below_below (w:IPlace M):(w.below L).below K=w.below K:=by
 rw [← toInfinite_inj,toInfinite_below,toInfinite_below,toInfinite_below]
 ext x
 change w.toInfinite (algebraMap L M (algebraMap K L x)) =
  w.toInfinite (algebraMap K M x)
 rw [IsScalarTower.algebraMap_apply K L M]
variable (K L) in
lemma below_surjective:Function.Surjective (below K:IPlace L → IPlace K):=by
 intro v
 obtain ⟨w,hw⟩:=InfinitePlace.comap_surjective (K:=L) v.toInfinite
 obtain ⟨w,rfl⟩:=equivInfinite.surjective w
 exact ⟨w,toInfinite_inj.mp ((w.toInfinite_below K).trans hw)⟩
instance (v:IPlace K):Nonempty {w:IPlace L // w.below K=v}:=
 let ⟨w,h⟩:=below_surjective K L v
 ⟨⟨w,h⟩⟩
instance:Nonempty (IPlace K):=
 let ⟨w,_⟩:=below_surjective ℚ K ratInf
 ⟨w⟩
lemma below_smul (w:IPlace L) (σ:Gal(L/K)):
  (σ•w).below K=w.below K:=by
 rw [← toInfinite_inj,toInfinite_below,toInfinite_below,toInfinite_smul]
 ext x
 change w.toInfinite (σ.symm (algebraMap K L x))=w.toInfinite (algebraMap K L x)
 rw [AlgEquiv.commutes]
omit [NumberField K] [Places K] [NumberField L] [Places L] in
lemma restrictScalars_smul (w:IPlace M) (σ:Gal(M/L)):
  σ.restrictScalars K•w=σ•w:=rfl
lemma exists_smul_eq [IsGalois K L] {w w':IPlace L}
  (h:w.below K=w'.below K):
  ∃ σ:Gal(L/K),σ•w=w':=by
 rw [← toInfinite_inj,toInfinite_below,toInfinite_below] at h
 obtain ⟨σ,hσ⟩:=InfinitePlace.exists_smul_eq_of_comap_eq h
 exact ⟨σ,toInfinite_inj.mp ((toInfinite_smul ..).trans hσ)⟩
end IPlace
namespace Place
variable (K) in
lemma below_finite (w:FPlace L):
  (Place.finite w).below K = .finite (w.below K):=rfl
variable (K) in
lemma below_infinite (w:IPlace L):
  (Place.infinite w).below K = .infinite (w.below K):=rfl
@[simp] lemma below_self (v:Place K):v.below K=v:=by
 cases v with
 | finite v => exact congrArg finite v.below_self
 | infinite v => exact congrArg infinite v.below_self
variable (K L) in
lemma below_below (w:Place M):(w.below L).below K=w.below K:=by
 cases w with
 | finite w => exact congrArg finite (w.below_below K L)
 | infinite w => exact congrArg infinite (w.below_below K L)
lemma below_smul (w:Place L) (σ:Gal(L/K)):
  (σ•w).below K=w.below K:=by
 cases w with
 | finite w => exact congrArg finite (w.below_smul σ)
 | infinite w => exact congrArg infinite (w.below_smul σ)
omit [NumberField K] [Places K] [NumberField L] [Places L] in
lemma restrictScalars_smul (w:Place M) (σ:Gal(M/L)):
  σ.restrictScalars K•w=σ•w:=by
 cases w with
 | finite w => exact congrArg finite (w.restrictScalars_smul σ)
 | infinite w => exact congrArg infinite (w.restrictScalars_smul σ)
lemma exists_smul_eq [IsGalois K L] {w w':Place L}
  (h:w.below K=w'.below K):
  ∃ σ:Gal(L/K),σ•w=w':=by
 cases w <;> cases w'
 · obtain ⟨σ,hσ⟩:=FPlace.exists_smul_eq (finite.inj h)
   exact ⟨σ,congrArg finite hσ⟩
 · cases h
 · cases h
 · obtain ⟨σ,hσ⟩:=IPlace.exists_smul_eq (infinite.inj h)
   exact ⟨σ,congrArg infinite hσ⟩
variable (L)
def finiteFiberEquiv (v:FPlace K):
  {w:FPlace L // w.below K=v} ≃ {w:Place L // w.below K = .finite v}:=
 Equiv.ofBijective (fun w => ⟨.finite w.1,congrArg finite w.2⟩) (by
  constructor
  · exact fun _ _ h => Subtype.ext (finite.inj (congrArg Subtype.val h))
  · rintro ⟨w,h⟩
    cases w with
    | finite w => exact ⟨⟨w,finite.inj h⟩,rfl⟩
    | infinite => cases h)
def infiniteFiberEquiv (v:IPlace K):
  {w:IPlace L // w.below K=v} ≃ {w:Place L // w.below K = .infinite v}:=
 Equiv.ofBijective (fun w => ⟨.infinite w.1,congrArg infinite w.2⟩) (by
  constructor
  · exact fun _ _ h => Subtype.ext (infinite.inj (congrArg Subtype.val h))
  · rintro ⟨w,h⟩
    cases w with
    | infinite w => exact ⟨⟨w,infinite.inj h⟩,rfl⟩
    | finite => cases h)
instance (v:Place K):Fintype {w:Place L // w.below K=v}:=
 have:Finite {w:Place L // w.below K=v}:=by
  cases v with
  | finite v => exact Finite.of_equiv _ (finiteFiberEquiv L v)
  | infinite v => exact Finite.of_equiv _ (infiniteFiberEquiv L v)
 Fintype.ofFinite _
instance (v:Place K):Nonempty {w:Place L // w.below K=v}:=by
 cases v with
 | finite v => exact (finiteFiberEquiv L v).nonempty_congr.mp inferInstance
 | infinite v => exact (infiniteFiberEquiv L v).nonempty_congr.mp inferInstance
variable (K)
lemma below_surjective:Function.Surjective (below K:Place L → Place K):=
 fun v => let w:{w:Place L // w.below K=v}:=Classical.ofNonempty
      ⟨w.1,w.2⟩
lemma tendsto_below:
  Filter.Tendsto (below K:Place L → _) Filter.cofinite Filter.cofinite:=
 Filter.Tendsto.cofinite_of_finite_preimage_singleton (fun v =>
  Set.finite_coe_iff.mp (inferInstance:Finite {w:Place L // w.below K=v}))
instance:Infinite (Place K):=
 Infinite.of_injective finite (fun _ _ => finite.inj)
instance:Countable (Place K):=by
 have:Function.LeftInverse (Sum.elim finite infinite) (toSum (K:=K)):=
  fun v => by cases v <;> rfl
 exact this.injective.countable
end Place
end
section
def NormFrom {F:Type} [Field F] (χ:GalAbs F →* (Multiplicative (AddCircle (1:ℚ)))) (x:Fˣ):Prop:=
 x∈(Units.map (Algebra.norm F (S:=IntermediateField.fixedField χ.ker))).range
variable {K:Type} [Field K] [NumberField K] [Places K]
structure CyclicAux (S:Finset (FPlace K)) (n:ℕ) where
 char:GalAbs K →* (Multiplicative (AddCircle (1:ℚ)))
 loc (v:Place K):v.Completionˣ →* (Multiplicative (AddCircle (1:ℚ)))
 open_ker:IsOpen (char.ker:Set (GalAbs K))
 unram : ∀ v∈S,v.inertia≤char.ker
 high : ∀ v∈S,n∣orderOf (char v.arithFrob)
 loc_finite : ∀ v∈S, ∀ (x:v.Completionˣ) (m:ℤ),
  ‖(x:v.Completion)‖ ^ v.localDegree=(v.q:ℝ)^(-m) →
  loc (.finite v) x=char v.arithFrob^m
 loc_real (v:IPlace K):v.localDegree=1 → loc (.infinite v) (-1)≠1
 char_real (v:IPlace K):
  v.localDegree=1 → char.comp v.loc.toMonoidHom≠1
 norm_iff (y : ∀ v:Place K,v.Completionˣ)
   (_:{v | y v≠1}.Finite):
  (∃ x:Kˣ, ∀ v:Place K,NormFrom (char.comp v.loc.toMonoidHom)
   (y v/Units.map (algebraMap K _).toMonoidHom x)) ↔
  (∏ᶠ v,loc v (y v))=1
end
namespace H.Restrict
open Real
namespace PowerLog
lemma log_inj {x y:ℝ} (hx:0<x) (hy:0<y):log x=log y → x=y:=
 fun h ↦ Real.log_injOn_pos hx hy h
end PowerLog
lemma PowerLog.identities:
  (∀ x y:ℝ,x≠0 → y≠0 → log (x*y)=log x+log y) ∧
  (∀ x y:ℝ,x≠0 → y≠0 → log (x/y)=log x-log y) ∧
  (∀ (x:ℝ) (n:ℕ),log (x^n)=n*log x) ∧
  (∀ x y:ℝ,0<x → log (x^y)=y*log x) ∧
  (∀ (x:ℝ) (n:ℤ),log (x^n)=n*log x) ∧
  (∀ x:ℝ,log x⁻¹ = -log x) ∧
  (∀ x:ℝ,0≤x → log (√x)=log x/2) ∧
  (∀ x:ℝ,log (exp x)=x)∧log 1=0 ∧
  (∀ m n:ℕ,((m^n:ℕ):ℝ)=(m:ℝ)^n) ∧
  (∀ m n:ℕ,((m*n:ℕ):ℝ)=(m:ℝ)*n) ∧
  (∀ m n:ℕ,((m+n:ℕ):ℝ)=(m:ℝ)+n) ∧
  (∀ n:ℕ,((n:ℤ):ℝ)=(n:ℝ)) ∧
  (∀ n:ℤ,((-n:ℤ):ℝ) = -(n:ℝ)):=
 ⟨fun _ _ => log_mul,fun _ _ => log_div,log_pow,fun _ y hx => log_rpow hx y,
  log_zpow,log_inv,fun _ => log_sqrt,log_exp,log_one,
  fun m n => Nat.cast_pow m n,fun m n => Nat.cast_mul m n,fun m n => Nat.cast_add m n,
  fun n => Int.cast_natCast n,fun n => Int.cast_neg n⟩
end CurveBSD.BSD.H.Restrict
end
