import Conjectures.Goldbach.Bsd386Dispersion.Volume084
import Conjectures.Goldbach.Bsd386Dispersion.Volume086
import Mathlib.MeasureTheory.Measure.MeasuredSets
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H
open NumberField MeasureTheory Filter Twist
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
variable {ι L D I:Type}
namespace DRow
variable [AddCommGroup D] (k:ℕ) (f:Bits p D →ₗ[Ink p] Ink p)
def linear:DRow p D where
 k:=k
 read x:=f (Bits.inc p x)
 read_add x y:=by simp
lemma fits_linear (x:Bits p D):
  (linear k f).Fits x (f x):=by
 induction x using Bits.inductionOn with
 | inc a x => rw [map_smul]; exact ((linear k f).fits_inc x).smul a
 | add x y hx hy => rw [map_add]; exact hx.add hy
lemma ker_linear (b:ℝ):
  (linear k f).ker b=Submodule.comap f (Ink.panel p k b):=by
 ext x; rw [(fits_linear ..).mem_ker,Submodule.mem_comap,Ink.mem_panel]; rfl
end DRow
namespace Front
def panel (b:Module.Basis I ℤ (𝓞 K)) (k:ℕ) (y:Twist (Ink p) K)
  (f:Plane → ℝ):Etch p (𝓞 K) where
 ι:=I
 finite:=Module.Finite.finite_basis b
 row i:=DRow.linear k ((coeff b i).comp (LinearMap.mulLeft (Ink p) y))
 threshold _:=f
variable (b:Module.Basis I ℤ (𝓞 K)) {q:Plane} {A:BandAlg (CPlus p)}
lemma mem (k:ℕ) (y:Twist (Ink p) K) (f:Plane → ℝ)
  {x:Twist (Ink p) K}:
  x∈(panel b k y f).kernel q ↔ y*x∈Ink.twPanel p K k (f q):=by
 rw [Tests.mem_kernel,Ink.mem_twPanel b]
 refine forall_congr' fun i => ?_
 dsimp only [panel]
 rw [DRow.ker_linear,Submodule.mem_comap,Ink.mem_panel]
 rfl
lemma kernel_one (k:ℕ) (f:Plane → ℝ):
  (panel b k (1:Twist (Ink p) K) f).kernel q=Ink.twPanel p K k (f q):=by
 ext; rw [mem,one_mul]
variable {a:BoxShape p K} {f:Plane → ℝ} {k:ℕ} {y:Twist (Ink p) K}
lemma kernel_nib (h:Ink.Nib 0 a.σ a.m (f q) k y):
  (panel b k y f).kernel q=Ink.tintSub 0 a.σ a.m (f q):=by
 ext; rw [mem,Ink.mem_tintSub,h.tint,base_self]
 rfl
lemma read (f:Plane → ℝ) (i:I) (x:𝓞 K):
  ((panel b k y f).row i).read x=coeff b i (y*inc (Ink p) x):=by
 simp only [panel,DRow.linear,LinearMap.comp_apply,LinearMap.mulLeft_apply]
 rw [show Bits.inc p x=inc (Ink p) x by rfl]
lemma pass_nib (h:Ink.Nib 0 a.σ a.m (f q) k y)
  (l:Listener (𝓞 K) A):
  (panel b k y f).Pass a.page q l ↔
   A.GTint a.page q 0 a.σ a.m (f q) (l.readK id):=by
 rw [Listener.readK_eq,h.germ_twist b]
 refine forall_congr' fun i => ?_
 rw [funext (read b _ i)]
 rfl
lemma read_one (f:Plane → ℝ) (i:I) (x:𝓞 K):
  ((panel b k (1:Twist (Ink p) K) f).row i).read x=b.repr x i:=by
 rw [read,one_mul,coeff_inc]
lemma pass_one {P:Page} {l:Listener (𝓞 K) A}
  (h:A.GFull P q (f q) (l.readK id)):
  (panel b k (1:Twist (Ink p) K) f).Pass P q l:=by
 intro i
 have d:=h b i k
 erw [Listener.coeff_readK,Listener.readZ_eq] at d
 rw [funext (read_one b _ i)]
 exact d
lemma gaze (z:D → 𝓞 K) (h : ∀ q∈a.shell.region,Ink.Nib 0 a.σ a.m (f q) k y):
  ((panel b k y f).gaze a.page a.shell).pull z=a.gaze z f:=by
 apply Gaze.ext
 intro A l
 apply eventually_congr
 filter_upwards [a.shell.ae_region] with q hq
 rw [pass_nib b (h q hq),Listener.comp_readK]
 rfl
end Front
lemma Detector.int [AddCommGroup D] (k:ℕ) (P:Page) (s:Shell p) (u:Base)
  (x:D →+ ℤ) (r:DRow p D) (hk:r.k=k) (hr : ∀ d,r.read d=x d):
  Detector ((Tests.single r (pitch u)).gaze P s)
   (Reel.record (locs fun _ => u) (fun d => (x d:ZMod (p.val^k)))):=by
 let y:D →+ ZMod (p.val^k):=(Int.castAddHom _).comp x
 refine (Detector.cast_record k P s u y).congr ?_
 simp only [Tests.gaze_single,DRow.comp_k,DRow.cast_k,hk]
 exact fun l => eventually_congr (.of_forall fun q => l.gDepth_congr fun d => by
  rw [DRow.comp_read,DRow.cast_read,hr]
  simpa using DRow.Cast.dvd p k (y d).val (x d) (by simp [y]))
namespace Front
variable (b:Module.Basis I ℤ (𝓞 K))
def residue (N:ℕ) (x:𝓞 K) (i:I):ZMod N:=b.repr x i
lemma detector (k:ℕ) (P:Page) (s:Shell p) (u:Base):
  Detector ((panel b k 1 (pitch u)).gaze P s)
   (Reel.record (locs fun _ => u) (residue b (p.val^k))):=by
 let:=Module.Finite.finite_basis b
 let:=Fintype.ofFinite I
 let:Fintype (panel (p:=p) b k 1 (pitch u)).ι:=inferInstanceAs (Fintype I)
 rw [Reel.record_tuple]
 exact .rows _ (fun i => .int _ P s u (b.coord i).toAddMonoidHom _ rfl (read_one b _ i))
lemma fee [Finite L] [Nonempty L] {l:Lens ι (CPlus p)}
  {F:Reel ι (CPlus p) L} {c:ι → Base} {r:L → 𝓞 K}
  (k:ℕ) (P:Page) (s:Shell p) (u:Base)
  (good:l.Good F) (held:l.Holds F (locs c) r)
  {g:Plane → ℝ} (int:Integrable g s.μ)
  (bud : ∀ᵐ q ∂s.μ, ∃ o:Etch p (𝓞 K),o.Pass P q (l.mic F c r) ∧
   Ink.len (o.kernel q) (Ink.twPanel p K k (pitch u q))≤g q):
  l.inc F (Reel.record (locs (jog c u)) (fun i => residue b (p.val^k) (r i))) ≤
   ∫ q,g q ∂s.μ:=by
 have h:=Detector.fee (f:=id) (detector b k P s u)
  (fun _ => (continuous_pitch u).continuousOn.lowerSemicontinuousOn) good held int
 rw [Zoom.play_record] at h
 simp_rw [kernel_one] at h
 exact h bud
end Front
namespace RecordImpl
open Front
variable {l:Lens ι (CPlus p)} {F:Reel ι (CPlus p) L} {c:ι → Base} [Finite L] [Nonempty L]
variable {a:BoxShape p K}
lemma branch_fee {z:D → 𝓞 K} {s:L → D} {X:Reel Temp (CPlus p) D}
  {f j:Plane → ℝ}
  (hx:Detector (a.gaze z f) X)
  (hf:LowerSemicontinuousOn f a.shell.region)
  {B:ℝ} (hb : ∀ q∈a.shell.region,f q∈Set.Icc 0 B)
  (hi:Integrable f a.shell.μ) (hj:Integrable j a.shell.μ)
  (h:l.Good F) (hs:l.Holds F (locs c) s)
  (old:a.gaze z j _ (l.mic F c s)):
  l.inc F (l.play c s X) ≤
   ∫ q,(a.m*max (f q-j q) 0) ∂a.shell.μ:=by
 let b:=RingOfIntegers.basis K
 obtain ⟨k,y,n⟩:=Ink.exists_some_nib 0 a.σ a.m B
 rw [← gaze b z (fun q m => n.mono (hb q m).2)] at hx
 refine hx.fee (fun _ => hf) h hs (((hi.sub hj).sup (integrable_zero ..)).const_mul _) ?_
 filter_upwards [old,a.shell.ae_region] with q tag m
 obtain ⟨k',y',n'⟩:=Ink.exists_some_nib 0 a.σ a.m (j q)
 refine ⟨panel b k' y' j, ?_, ?_⟩
 · rw [pass_nib b n',Listener.comp_readK]; exact tag
 · rw [kernel_nib b n',kernel_nib b (n.mono (hb q m).2),
    Ink.len_tintSub_tintSub,posPart_of_nonneg (hb q m).1]
   exact mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_left (le_posPart _) _) le_rfl) (by positivity)
variable {r:L → 𝓞 K} {x:Stain}
def tail (a:BoxShape p K) (u:Base):=
 a.m * ∫ q,(pitch u q-Real.log p)⁺ ∂a.shell.μ
omit [NumberField K] in
lemma tail_int (a:BoxShape p K) (u:Base):
  Integrable (fun q => (pitch u q-Real.log p)⁺) a.shell.μ:=
 ((a.shell.integrable_pitch _).sub (integrable_const _)).pos_part
private lemma account (a:BoxShape p K) (A B z:ℝ) (hA:0≤A):
  (Module.finrank ℚ K:ℝ)*a.m*(z⁺ - A⁺)⁺
   - a.m*((min z (min B (Real.log p)))⁺ - A⁺)⁺ ≤
  a.γ (p.val^a.m)*(z-A)⁺ + a.m*(z-B)⁺ + a.m*(z-Real.log p)⁺ := by
 have alg (w:ℝ):(w⁺ - A⁺)⁺ = (w-A)⁺ := by
  simp only [posPart_def]; grind
 have s:(z-A)⁺ ≤
   (min z (min B (Real.log p))-A)⁺ + (z-B)⁺ + (z-Real.log p)⁺ := by
  simp only [posPart_def]; grind
 rw [alg,alg,BoxShape.γ,Nat.cast_pow,Real.log_pow, ← mul_assoc,
  mul_div_cancel_right₀ _ (Ink.logp_pos p).ne']
 linarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) a.m)]
lemma clear (old:l.Bounds F c r a x) (held:l.Holds F (locs c) r):
  ∀ᵐ q ∂a.shell.μ,a.Clear q (x.h q) (x.j q) ((l.mic F c r).readK id):=by
 have d:=old.mic (z:=id) (u:=0) (by simpa)
 rw [jog_zero] at d
 simpa [BoxShape.Reads] using d
lemma low_fee (b:Module.Basis I ℤ (𝓞 K)) (u:Base)
  (good:l.Good F) (held:l.Holds F (locs c) r)
  (old:l.Bounds F c r a x) (fit:x.Fit a.shell) (nn:0 ≤ᵐ[a.shell.μ] x.h):
  l.inc F (Reel.record (locs (jog c u)) (fun i => residue b (p.val^a.m) (r i))) ≤
   a.diff (p.val^a.m) x (.linear u)+tail a u:=by
 rw [BoxShape.diff,tail, ← integral_const_mul,
  ← integral_add (a.integrable_diff _ fit .linear) ((tail_int a u).const_mul _)]
 refine Front.fee b _ a.page _ u good held
  ((a.integrable_diff _ fit .linear).add ((tail_int _ _).const_mul _)) ?_
 filter_upwards [clear old held,nn] with q clear nn
 let v:=min (pitch u q) (min (x.j q) (Real.log p))
 obtain ⟨y,nib⟩ : ∃ y,Ink.Nib 0 a.σ a.m v a.m y:=
  Ink.exists_nib (by simpa using show v≤Real.log p from min_le_of_right_le (min_le_right ..))
 refine ⟨(panel b a.m 1 x.h).concat (panel b a.m y (fun _ => v)), ?_, ?_⟩
 · rw [Tests.pass_concat,pass_nib b (f:=fun _ => v) nib]
   exact ⟨pass_one b clear.full,clear.tint.mono le_rfl
    (min_le_of_right_le (min_le_left ..))⟩
 · rw [Tests.kernel_concat,kernel_one,kernel_nib b (f:=fun _ => v) nib,
    nib.saving _ (min_le_left ..)]
   exact account a _ _ _ nn
end RecordImpl
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open MeasureTheory Filter
open scoped Topology
variable {p:Nat.Primes} {ι L M D E I:Type}
lemma Reel.record_zip {K:Type} [CommMonoidWithZero K] (c:ι → Point)
  (x:L → D) (y:L → E):
  Reel.record (K:=K) c (fun i => (x i,y i)) =
   Reel.record c x*Reel.record c y:=by
 funext i
 let Z:Factor Point K L:=Factor.record (c i) (fun j => (x j,y j))
 let X:Factor Point K L:=Factor.record (c i) x
 let Y:Factor Point K L:=Factor.record (c i) y
 have hz:Z.Holds (c i) (fun j => (x j,y j)):=Factor.holds_record ..
 have hx:(X*Y).Holds (c i) x:=(Factor.holds_record ..).mul _
 have hy:(X*Y).Holds (c i) y:=(Factor.holds_record ..).dvd (dvd_mul_left ..)
 have ex:Z*X=Z:=Factor.Holds.mul_record
  (fun _ _ h => congrArg Prod.fst (hz h))
 have ey:Z*Y=Z:=Factor.Holds.mul_record
  (fun _ _ h => congrArg Prod.snd (hz h))
 calc
  Z=Z*(X*Y):=by rw [← mul_assoc,ex,ey]
  _=X*Y:=(mul_comm ..).trans (Factor.Holds.mul_record
   (fun _ _ h => Prod.ext (hx h) (hy h)))
variable [Finite L] [Nonempty L]
namespace Lens
structure Stored (l:Lens ι (CPlus p)) (F:Reel ι (CPlus p) L) (c:ι → Base)
  (x:L → ℤ) (P:Page) (s:Shell p) (h:Plane → ℝ):Prop where
 good:l.Good F
 held:l.Holds F (locs c) x
 read (k:ℕ) : ∀ᵐ q ∂s.μ,(l.alg F c).GDepth P q k (h q) ((l.eval F c).readZ x)
namespace Stored
variable {l:Lens ι (CPlus p)} {F G:Reel ι (CPlus p) L} {c:ι → Base}
  {x y:L → ℤ} {P:Page} {s:Shell p} {h:Plane → ℝ}
lemma eq:(l.eval F c).readZ x=(l.mic F c x).font (fun n => n):=by
 rw [Zoom.mic_font,Listener.readZ_eq]
lemma pull [Finite M] [Nonempty M] {G:Reel ι (CPlus p) M}
  (hx:l.Stored F c x P s h) (g:l.Good G) (f:M → L)
  (dvd:Reel.pull f F∣G):
  l.Stored G c (x∘f) P s h:=by
 refine ⟨g,(hx.held.pull f).dvd dvd,fun k => ?_⟩
 have r:=hx.good.live.refines_pull g.live hx.held (f:=f)
  (.of_forall fun _ => by obtain ⟨_,rfl⟩:=dvd; exact dvd_mul_right ..)
 filter_upwards [hx.read k] with q d
 rw [eq] at d ⊢
 exact r.gDepth d
lemma mul (hx:l.Stored F c x P s h) (g:l.Good (F*G)):
  l.Stored (F*G) c x P s h:=
 hx.pull g id (by rw [Reel.pull_id]; exact dvd_mul_right ..)
lemma add (hx:l.Stored F c x P s h) (hy:l.Stored F c y P s h):
  l.Stored F c (x+y) P s h:=by
 refine ⟨hx.good,hx.held.zip_call hy.held (· + ·),fun k => ?_⟩
 filter_upwards [hx.read k,hy.read k] with q d e
 rw [map_add]
 exact d.add e
lemma sub (hx:l.Stored F c x P s h) (hy:l.Stored F c y P s h):
  l.Stored F c (x-y) P s h:=by
 refine ⟨hx.good,hx.held.zip_call hy.held (· - ·),fun k => ?_⟩
 filter_upwards [hx.read k,hy.read k] with q d e
 rw [map_sub]
 exact d.sub e
lemma nsmul (hx:l.Stored F c x P s h) (n:ℕ):
  l.Stored F c (n•x) P s h:=by
 refine ⟨hx.good,hx.held.comp (n • ·),fun k => ?_⟩
 filter_upwards [hx.read k] with q d
 rw [map_nsmul]
 simpa only [Nat.cast_smul_eq_nsmul] using d.smul n
lemma cancel (hx:l.Stored F c (p.val•x) P s h):
  l.Stored F c x P s h:=by
 refine ⟨hx.good,hx.held.of (fun _ _ e => nsmul_right_injective p.property.ne_zero e),fun k => ?_⟩
 filter_upwards [hx.read (k+1)] with q d
 rw [map_nsmul] at d
 rw [← BandAlg.GDepth.p_mul,Nat.cast_smul_eq_nsmul]; exact d
lemma cancel_pow {m:ℕ} (hx:l.Stored F c (p.val^m•x) P s h):
  l.Stored F c x P s h:=by
 induction m with
 | zero => simpa using hx
 | succ m ih =>
   rw [pow_succ',mul_smul] at hx
   exact ih hx.cancel
lemma mono (hx:l.Stored F c x P s h) {h':Plane → ℝ} (le:h'≤h):
  l.Stored F c x P s h':=
 ⟨hx.good,hx.held,fun k => (hx.read k).mono fun _ d => d.mono le_rfl (le _)⟩
lemma pitch_from {u:Base} (g:l.Good F)
  (held:l.Holds F (locs c) x) (held':l.Holds F (locs (jog c u)) x):
  l.Stored F c x P s (pitch u):=by
 refine ⟨g,held,fun k => .of_forall fun q => ?_⟩
 rw [eq,show pitch u q=0-pitch (-u) q by simp]
 exact (g.live.moves held' held (.of_forall fun i => by simp [jog])).gDepth .zero_bound
lemma safe (hx:l.Stored F c x P s h) (u:Base):
  l.Good (F*Reel.record (locs (jog c u)) x):=
 (hx.good.record_safe (v:=0) (by rw [jog_zero]; exact hx.held) u).1
def deficit (s:Shell p) (h:Plane → ℝ) (u:Base):=
 ∫ q,(pitch u q-h q)⁺ ∂s.μ
lemma deficit_nonneg (u:Base):0≤deficit s h u:=
 integral_nonneg fun _ => posPart_nonneg _
lemma residue_fee (hx:l.Stored F c x P s h) (hi:Integrable h s.μ)
  (u:Base) (k:ℕ):
  l.inc F (Reel.record (locs (jog c u)) (fun i => (x i:ZMod (p.val^k)))) ≤
   k*deficit s h u:=by
 let r:DRow p ℤ:=⟨k,fun n => n,by simp⟩
 have fee:=Detector.fee (f:=id) (Detector.int k P s u (.id ℤ) r rfl (fun _ => rfl))
  (fun _ => (continuous_pitch u).continuousOn.lowerSemicontinuousOn) hx.good hx.held
  (((s.integrable_pitch u).sub hi).pos_part.const_mul (k:ℝ))
 rw [Zoom.play_record] at fee
 rw [deficit, ← integral_const_mul]
 apply fee
 filter_upwards [hx.read k] with q d
 refine ⟨Tests.single r h, ?_, ?_⟩
 · rw [Tests.pass_single]
   rw [eq] at d
   exact d
 · rw [Tests.kernel_single,Tests.kernel_single]
   refine (r.len_ker_ker_le ..).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
   change ((pitch u q)⁺ - (h q)⁺)⁺ ≤ (pitch u q-h q)⁺
   clear * -
   simp only [posPart_def]
   grind
private lemma fee_aux (hx:l.Stored F c x P s h) (hi:Integrable h s.μ)
  (u:Base) {B:ℕ} (hB:0<B) (small : ∀ i,x i∈Set.Ico 0 (B:ℤ)) (n:ℕ):
  l.inc F (Reel.record (locs (jog c u)) x) ≤
   (Real.log B/Real.log p+(1/2:ℝ)^n)*deficit s h u:=by
 induction n generalizing L B with
 | zero =>
   let k := ⌈Real.log B/Real.log p⌉₊
   have hp:(0:ℝ)<p:=by exact_mod_cast p.property.pos
   have cut:(B:ℝ)≤(p:ℝ)^k:=by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
     Real.log_pow, ← div_le_iff₀ (Ink.logp_pos p)]
    exact Nat.le_ceil _
   have val i:x i % (p.val^k:ℕ)=x i:=
    Int.emod_eq_of_lt (small i).1 ((small i).2.trans_le (by exact_mod_cast cut))
   have iff i j:(x i:ZMod (p.val^k))=x j ↔ x i=x j:=by
    rw [ZMod.intCast_eq_intCast_iff,Int.ModEq,val,val]
   have fee:=hx.residue_fee hi u k
   rw [Reel.record_congr _ iff] at fee
   rw [pow_zero]
   exact fee.trans (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by exact_mod_cast hB))
     (Ink.logp_pos p).le)).le (deficit_nonneg _))
 | succ n ih =>
   have pair:=hx.good.prod hx.good
   have hy:=(hx.pull pair.1 Prod.fst (dvd_mul_right ..)).add
    ((hx.pull pair.1 Prod.snd (dvd_mul_left ..)).nsmul B)
   let y:=x∘Prod.fst+B•(x∘Prod.snd)
   have small' (i:L×L):y i∈Set.Ico 0 ((B^2:ℕ):ℤ):=by
    obtain ⟨a1,b1⟩:=small i.1
    obtain ⟨a2,b2⟩:=small i.2
    change x i.1+B•x i.2∈_
    rw [nsmul_eq_mul,Nat.cast_pow]
    exact ⟨by positivity,by nlinarith [show x i.2+1≤B from by omega]⟩
   have iff i j:y i=y j ↔ (x i.1,x i.2)=(x j.1,x j.2):=by
    have mod i:y i % B=x i.1:=by
     change (x i.1+B•x i.2) % B=_
     rw [nsmul_eq_mul,Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (small _).1 (small _).2]
    constructor
    · intro e
      have t:x i.1=x j.1:=by rw [← mod i, ← mod j,e]
      change x i.1+B•x i.2=x j.1+B•x j.2 at e
      rw [t,add_right_inj] at e
      exact Prod.ext t (nsmul_right_injective hB.ne' e)
    · simp [y]; grind
   have fee:=ih hy (pow_pos hB 2) small'
   have pair':=((hx.safe u).prod (hx.safe u)).2
   rw [map_mul,map_mul,mul_mul_mul_comm,Reel.pull_record,Reel.pull_record] at pair'
   rw [Reel.record_congr _ iff,Reel.record_zip,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,
    inc,pair.2] at fee
   rw [pair'] at fee
   rw [inc,pow_succ]
   linear_combination fee/2
lemma fee (hx:l.Stored F c x P s h) (hi:Integrable h s.μ)
  (u:Base) {B:ℕ} (hB:0<B) (small : ∀ i,x i∈Set.Ico 0 (B:ℤ)):
  l.inc F (Reel.record (locs (jog c u)) x) ≤
   Real.log B/Real.log p*deficit s h u:=by
 have t:=tendsto_pow_atTop_nhds_zero_of_lt_one
  (by norm_num:(0:ℝ)≤1/2) (by norm_num)
 rw [← add_zero (Real.log _/_)]
 exact ge_of_tendsto ((t.const_add _).mul_const _) (.of_forall (hx.fee_aux hi u hB small))
lemma quotient_fee (hx:l.Stored F c x P s h) (hi:Integrable h s.μ)
  (u:Base) {m B:ℕ} (hB:0<B)
  (small : ∀ i,x i∈Set.Ico 0 ((p.val^m*B:ℕ):ℤ))
  (low:l.Holds F (locs (jog c u)) (fun i => (x i:ZMod (p.val^m)))):
  l.inc F (Reel.record (locs (jog c u)) x) ≤
   Real.log B/Real.log p*deficit s h u:=by
 let y i:=x i/(p.val^m:ℕ)
 let z i:=x i % (p.val^m:ℕ)
 have hp:(0:ℤ)<(p.val^m:ℕ):=by exact_mod_cast pow_pos p.property.pos _
 have eq i:x i=z i + ↑(p.val^m:ℕ)*y i:=(Int.emod_add_mul_ediv ..).symm
 have sub:x-z=p.val^m•y:=by
  funext i; rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul]; linarith only [eq i]
 have rz:l.Holds F (locs (jog c u)) z:=
  low.of fun _ _ e => (ZMod.intCast_eq_intCast_iff ..).mp e
 have hz:=pitch_from (P:=P) (s:=s) hx.good (hx.held.comp (· % (p.val^m:ℕ))) rz
 have hy:l.Stored F c y P s (h⊓pitch u):=by
  refine cancel_pow (m:=m) ?_
  rw [← sub]
  exact (hx.mono inf_le_left).sub (hz.mono inf_le_right)
 have cut i:y i∈Set.Ico 0 (B:ℤ):=by
  refine ⟨Int.ediv_nonneg (small i).1 hp.le,(Int.ediv_lt_iff_lt_mul hp).mpr ?_⟩
  rw [mul_comm, ← Nat.cast_mul]
  exact (small i).2
 have gap:deficit s (h⊓pitch u) u=deficit s h u:=by
  unfold deficit; congr 1; ext; simp [posPart_def]; clear * -; grind
 have iff i j:x i=x j ↔ (z i,y i)=(z j,y j):=by
  simp only [Prod.mk.injEq]
  exact ⟨fun e => by simp [z,y,e],fun ⟨a,b⟩ => by rw [eq i,eq j,a,b]⟩
 have fee:=hy.fee (hi.inf (s.integrable_pitch u)) u hB cut
 rw [gap] at fee
 rw [Reel.record_congr _ iff,Reel.record_zip,inc, ← mul_assoc,
  press_congr (rz.mul_record.mul (EventuallyEq.refl ..))]
 exact fee
lemma tuple_fee [Fintype I] (good:l.Good F) {x:L → I → ℤ}
  (hx : ∀ j,l.Stored F c (fun i => x i j) P s h) (hi:Integrable h s.μ)
  (u:Base) {m B:ℕ} (hB:0<B)
  (small : ∀ i j,x i j∈Set.Ico 0 ((p.val^m*B:ℕ):ℤ))
  (low : ∀ j,l.Holds F (locs (jog c u)) (fun i => (x i j:ZMod (p.val^m)))):
  l.inc F (Reel.record (locs (jog c u)) x) ≤
   Fintype.card I*(Real.log B/Real.log p*deficit s h u):=by
 classical
 rw [Reel.record_tuple, ← Finset.card_univ]
 generalize (Finset.univ:Finset I)=t
 induction t using Finset.induction_on generalizing F with
 | empty => simp
 | insert i t n ih =>
   have g:=(hx i).safe u
   have f:=(hx i).quotient_fee hi u hB (fun a => small a i) (low i)
   rw [Finset.prod_insert n,inc_mul,Finset.card_insert_of_notMem n,Nat.cast_add,
    Nat.cast_one,add_comm _ (1:ℝ),add_mul,one_mul]
   exact add_le_add f (ih g (fun j => (hx j).mul g) (fun j => (low j).mul _))
end Stored
end Lens
namespace RecordImpl
open NumberField Front Lens.Stored
variable {K:Type} [Field K] [NumberField K] {a:BoxShape p K}
  {b:Module.Basis I ℤ (𝓞 K)} {r:L → 𝓞 K} {x:Stain}
variable {l:Lens ι (CPlus p)} {F:Reel ι (CPlus p) L} {c:ι → Base}
lemma residual (u:Base)
  (good:l.Good F) (held:l.Holds F (locs c) r)
  (old:l.Bounds F c r a x) (fit:x.Fit a.shell)
  {B:ℕ} (hB:0<B) (cube : ∀ i,InCube b (p.val^a.m*B) (r i))
  (low:l.Holds F (locs (jog c u)) (fun i => residue b (p.val^a.m) (r i))):
  l.inc F (Reel.record (locs (jog c u)) r) ≤
   Module.finrank ℚ K * (Real.log B/Real.log p*Lens.Stored.deficit a.shell x.h u):=by
 have:=Module.Finite.finite_basis b
 let:=Fintype.ofFinite I
 have store j:l.Stored F c (fun i => b.equivFun (r i) j) a.page a.shell x.h:=by
  refine ⟨good,held.comp (fun x => b.equivFun x j),fun k => ?_⟩
  filter_upwards [clear old held] with q d
  have t:=d.full b j k
  rw [Zoom.mic_readK,Listener.coeff_readK] at t
  exact t
 have fee:=tuple_fee good store fit.ih u hB (fun i j => cube i j)
  (fun j => low.comp (fun v => v j))
 rwa [Reel.record_congr _ (fun _ _ => b.equivFun.injective.eq_iff),
  ← Module.finrank_eq_card_basis b,RingOfIntegers.rank] at fee
lemma short (u:Base)
  (good:l.Good F) (held:l.Holds F (locs c) r)
  (old:l.Bounds F c r a x) (fit:x.Fit a.shell) (nn:0 ≤ᵐ[a.shell.μ] x.h)
  {N:ℕ} (hN:a.Width N) (cube : ∀ i,InCube b N (r i)):
  l.inc F (Reel.record (locs (jog c u)) r) ≤
   a.diff N x (.linear u)+tail a u:=by
 obtain ⟨B,rfl⟩:=hN.dvd
 have hB:=(Nat.mul_pos_iff_of_pos_left (pow_pos p.property.pos _)).mp hN.pos
 let z:=residue b (p.val^a.m)
 let Y:Reel _ (CPlus p) L:=Reel.record (locs (jog c u)) (fun i => z (r i))
 have g:l.Good (F*Y):=
  (good.record_safe (v:=0) (by rw [jog_zero]; exact held.comp z) u).1
 have eq:Y*Reel.record (locs (jog c u)) r=Reel.record (locs (jog c u)) r:=by
  rw [mul_comm]
  funext i
  exact Factor.Holds.mul_record (fun _ _ h => congrArg z (Factor.holds_record _ _ h))
 conv_lhs => rw [← eq,Lens.inc_mul]
 refine (add_le_add (low_fee b u good held old fit nn)
  (residual u g (held.mul _) (old.mul g.live) fit hB cube ((l.holds_record ..).mul_left _))).trans ?_
 rw [add_right_comm,add_le_add_iff_right]
 rw [BoxShape.diff,Lens.Stored.deficit, ← mul_assoc, ← integral_const_mul,
  ← integral_add (a.integrable_diff _ fit .linear)]
 swap; · exact (((a.shell.integrable_pitch u).sub fit.ih).pos_part).const_mul _
 have hp:(0:ℝ) < ↑(p.val^a.m:ℕ):=by exact_mod_cast pow_pos p.property.pos a.m
 apply le_of_eq; apply integral_congr_ae; apply Eventually.of_forall
 intro q
 dsimp only
 rw [Stain.linear_h,BoxShape.γ,BoxShape.γ,Nat.cast_mul,
   Real.log_mul hp.ne' (by positivity),posPart_def]
 ring
variable {N:ℕ}
private lemma split (fit:x.Fit a.shell)
  {v:Base} (floor:pitch v ≤ᵐ[a.shell.μ] x.h) (u:Base):
  let y:=Stain.linear ((1/2:ℝ)•(v+u))
  a.diff N x y+a.diff N (x.join y) (.linear u)=a.diff N x (.linear u):=by
 intro y
 rw [a.diff_eq _ fit .linear,a.diff_eq _ (fit.join .linear) .linear,
  a.diff_eq _ fit .linear,add_comm,sub_add_sub_cancel,sub_left_inj]
 apply integral_congr_ae
 filter_upwards [floor,fit.le] with q f d
 have eq (h:ℝ) (hh:pitch v q≤h):
   max (max h ((1/2)*(pitch v q+pitch u q))) (pitch u q)=max h (pitch u q):=by
  clear * - hh
  grind
 simp only [Stain.join_h,Stain.join_j,Stain.linear_h,Stain.linear_j,
  pitch_smul,pitch_add,eq _ f,eq _ (f.trans d)]
private lemma steps
  (good:l.Good F) (old:l.Bounds F c r a x) (fit:x.Fit a.shell)
  {v:Base} (held:l.Holds F (locs (jog c v)) r)
  (floor:pitch v ≤ᵐ[a.shell.μ] x.h)
  (hN:a.Width N) (cube : ∀ i,InCube b N (r i)) (u:Base) (n:ℕ):
  l.inc F (Reel.record (locs (jog c u)) r)≤a.diff N x (.linear u) +
   2^n*tail a (((2:ℝ)^n)⁻¹•(u-v)):=by
 induction n generalizing F x u v with
 | zero =>
   have nn:0 ≤ᵐ[a.shell.μ] (x.shift (-v)).h:=by
    filter_upwards [floor] with q h
    simpa using h
   have fee:=short (u-v) good held (old.recenter v) (fit.shift _) nn hN cube
   rw [jog_jog, ← a.diff_shift _ _ _ v,Stain.shift_shift,neg_add_cancel,
    Stain.shift_zero,Stain.shift_linear,sub_add_cancel] at fee
   simpa
 | succ n ih =>
   let w:=(1/2:ℝ)•(v+u)
   let R (v:Base):Reel ι (CPlus p) L:=Reel.record (locs (jog c v)) r
   have g:=(good.record_safe held w).1
   have k:l.Holds (F*R w) (locs (jog c w)) r:=(l.holds_record ..).mul_left _
   have left:=ih good old fit held floor w
   have right:=ih g ((old.mul g.live).join (.linear g.live k))
    (fit.join .linear) k (.of_forall fun _ => le_max_right ..) u
   have drop:=((good.record_safe held u).1.record_safe (held.mul _) w).2
   calc
    _≤l.inc F (R u*R w):=by rw [Lens.inc_mul]; exact le_add_of_nonneg_right drop
    _≤_:=by
     rw [mul_comm,Lens.inc_mul]
     refine (add_le_add left right).trans (le_of_eq ?_)
     rw [add_add_add_comm,split fit floor u,
      show w-v=u-w by unfold w; module,
      show u-w=(1/2:ℝ)•(u-v) by unfold w; module,
      smul_smul,pow_succ,mul_inv,one_div]
     ring
omit [NumberField K] in
private lemma vanishes (a:BoxShape p K) (u:Base):
  Tendsto (fun n:ℕ => 2^n*tail a (((2:ℝ)^n)⁻¹•u)) atTop (𝓝 0):=by
 have hp:=Ink.logp_pos p
 let f (n:ℕ) (q:Plane):=(pitch u q-2^n*Real.log p)⁺
 have t:Tendsto (fun n => ∫ q,f n q ∂a.shell.μ) atTop (𝓝 0):=by
  rw [← integral_zero (G:=ℝ) (μ:=a.shell.μ)]
  refine tendsto_integral_of_dominated_convergence _
   (fun n => (((a.shell.integrable_pitch u).sub (integrable_const _)).pos_part).1)
   (a.shell.integrable_pitch u).pos_part ?_ ?_
  · intro n; filter_upwards with q
    rw [Real.norm_of_nonneg (posPart_nonneg _)]
    exact max_le_max (sub_le_self _ (by positivity)) le_rfl
  · filter_upwards with q
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num:(1:ℝ)<2)).atTop_mul_const hp).eventually_ge_atTop (pitch u q)]
     with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
 rw [← mul_zero (a.m:ℝ)]
 refine (t.const_mul _).congr (fun n => ?_)
 rw [tail,mul_left_comm ((2:ℝ)^n), ← integral_const_mul ((2:ℝ)^n)]
 congr 2; ext q
 have hn:(0:ℝ)<2^n:=by positivity
 rw [posPart_def,mul_max_of_nonneg _ _ hn.le,mul_sub,pitch_smul,
   mul_inv_cancel_left₀ hn.ne',mul_zero]
 rfl
lemma record_fee
  (good:l.Good F) (old:l.Bounds F c r a x) (fit:x.Fit a.shell)
  (hN:a.Width N) (cube : ∀ i,InCube b N (r i)) (u:Base):
  l.inc F (Reel.record (locs (jog c u)) r)≤a.diff N x (.linear u):=by
 obtain ⟨v,held⟩:=old.somewhere
 have fee:=steps good (old.join (.linear good.live held))
  (fit.join .linear) held (.of_forall fun _ => le_max_right ..) hN cube u
 have bnd:=ge_of_tendsto ((vanishes a (u-v)).const_add _) (.of_forall fee)
 rw [add_zero] at bnd
 refine bnd.trans (integral_mono (a.integrable_diff _ (fit.join .linear) .linear)
  (a.integrable_diff _ fit .linear) ?_)
 intro q
 have:=hN.gamma_nonneg
 dsimp only
 gcongr <;> exact le_max_left ..
end RecordImpl
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open NumberField MeasureTheory Filter
open scoped Topology
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
variable {ι L D E I:Type} [Finite L] [Nonempty L]
variable {a:BoxShape p K} {z:D → 𝓞 K} {u v:Base} {x y:Stain} {M:ℕ}
  {b:Module.Basis I ℤ (𝓞 K)} {X Y:Reel Temp (CPlus p) D}
  {l:Lens ι (CPlus p)} {F:Reel ι (CPlus p) L} {c:ι → Base} {s:L → D}
lemma Lens.record_fee {r:L → 𝓞 K}
  (h:l.Good F) (old:l.Bounds F c r a x) (fx:x.Fit a.shell)
  (hM:a.Width M) (cube : ∀ i,InCube b M (r i)) (u:Base):
  l.inc F (Reel.record (locs (jog c u)) r)≤a.diff M x (.linear u):=by
 exact RecordImpl.record_fee h old fx hM cube u
lemma Detector.branch_fee {f j:Plane → ℝ}
  (hx:Detector (a.gaze z f) X)
  (hf:LowerSemicontinuousOn f a.shell.region)
  {B:ℝ} (hb : ∀ q∈a.shell.region,f q∈Set.Icc 0 B)
  (hi:Integrable f a.shell.μ) (hj:Integrable j a.shell.μ)
  (h:l.Good F) (hs:l.Holds F (locs c) s)
  (old:a.gaze z j _ (l.mic F c s)):
  l.inc F (l.play c s X) ≤
   ∫ q,(a.m*max (f q-j q) 0) ∂a.shell.μ:=by
 exact RecordImpl.branch_fee hx hf hb hi hj h hs old
namespace BoxOp
omit [Finite L] [Nonempty L] in
lemma held_play (hx:BoxOp a z X u x)
  (Z:Zoom ι) (c:ι → Base) (s:L → D):
  Z.Holds (Z.play c s X) (locs (jog c u)) s:=by
 exact .of_forall fun i => ((hx.held _).pull s).map _
lemma safe_bounds (hx:BoxOp a z X u x)
  (h:l.Good F) (old:l.Bounds F c (fun i => z (s i)) a y):
  l.Good (F*l.play c s X)∧0≤l.inc F (l.play c s X):=by
 obtain ⟨v,hs⟩:=old.somewhere
 exact hx.safe h (hs.of fun _ _ e => hx.injective e)
lemma enforces (hx:BoxOp a z X u x) {Z:Zoom ι} {F:Reel ι (CPlus p) L}
  (live:Z.Live (F*Z.play c s X)):
  Z.Bounds (F*Z.play c s X) c (fun i => z (s i)) a x:=
 hx.enforce live (.of_forall fun _ => dvd_mul_left ..)
lemma range (hx:BoxOp a z X u x)
  (h:l.Good F) (old:l.Bounds F c (fun i => z (s i)) a y)
  (fy:y.Fit a.shell)
  (hM:a.Width M) (cube : ∀ i,InCube b M (z (s i))):
  l.Range F (l.play c s X) 0 (a.diff M y x):=
 ⟨(hx.safe_bounds h old).1,(hx.safe_bounds h old).2,hx.fee h old fy hM cube⟩
lemma mul (hx:BoxOp a z X u x) (hy:BoxOp a z Y v y):
  BoxOp a z (X*Y) u (x.join y) where
 injective:=hx.injective
 fit:=hx.fit.join hy.fit
 floor:=hx.floor.mono fun _ h => h.trans (le_max_left ..)
 held t:=(hx.held t).mul _
 enforce live dvd:=by
  rw [map_mul] at dvd
  exact (hx.enforce live (dvd.mono fun _ d => dvd_of_mul_right_dvd d)).join
   (hy.enforce live (dvd.mono fun _ d => dvd_of_mul_left_dvd d))
 safe h hs:=by
  rw [map_mul, ← mul_assoc,Lens.inc_mul]
  have fx:=hx.safe h hs
  have fy:=hy.safe fx.1 (hs.mul _)
  exact ⟨fy.1,add_nonneg fx.2 fy.2⟩
 fee h old f _ hM _ _ cube:=by
  rw [map_mul,Lens.inc_mul]
  have g:=(hx.safe_bounds h old).1
  have bnd:=(old.mul g.live).join (hx.enforces g.live)
  refine (add_le_add (hx.fee h old f hM cube)
   (hy.fee g bnd (f.join hx.fit) hM cube)).trans ?_
  rw [a.diff_eq _ f hx.fit,a.diff_eq _ (f.join hx.fit) hy.fit,
   a.diff_eq _ f (hx.fit.join hy.fit),Stain.join_assoc]
  linarith
lemma shift (hx:BoxOp a z X u x) (v:Base):
  BoxOp a z (Reel.shift (fun _ => v) X) (u+v) (x.shift v) where
 injective:=hx.injective
 fit:=hx.fit.shift v
 floor:=hx.floor.mono fun _ h => by
  rw [Stain.shift_h,pitch_add]
  exact add_le_add h le_rfl
 held t:=(hx.held t).map _
 enforce live dvd:=by
  rw [Zoom.play_shift] at dvd
  exact (hx.enforce live dvd).shift
 safe {_ _} _ _ {_ _ c _ w} h hs:=by
  rw [Zoom.play_shift]
  refine hx.safe (v:=w-v) h ?_
  change Zoom.Holds _ _ (locs (jog (jog c v) (w-v))) _
  simpa
 fee h old f _ hM _ _ cube:=by
  rw [Zoom.play_shift]
  have ub:=hx.fee h (old.recenter v) (f.shift (-v)) hM cube
  rw [← a.diff_shift _ _ _ v,Stain.shift_shift,neg_add_cancel,Stain.shift_zero] at ub
  exact ub
end BoxOp
lemma Lens.Good.record_bound {r:L → 𝓞 K}
  (h:l.Good F) (old:l.Bounds F c r a x) (fx:x.Fit a.shell)
  (hM:a.Width M) (cube : ∀ i,InCube b M (r i)) (u:Base):
  l.Range F (Reel.record (locs (jog c u)) r) 0 (a.diff M x (.linear u)):=
 let ⟨_,hs⟩:=old.somewhere
 ⟨(h.record_safe hs u).1,(h.record_safe hs u).2,Lens.record_fee h old fx hM cube u⟩
namespace BoxOp
lemma record (hz:Function.Injective z) (u):
  BoxOp a z (Reel.record (locs fun _ => u) id) u (.linear u) where
 injective:=hz
 fit := .linear
 floor := .of_forall fun _ => le_rfl
 held t:=Factor.holds_record ..
 enforce live dvd:=by
  rw [Zoom.play_record] at dvd
  exact .linear live (((Zoom.holds_record ..).of_dvd dvd).comp z)
 safe h hs:=by rw [Zoom.play_record]; exact h.record_safe hs _
 fee h old f _ hM _ _ cube:=by
  have ub:=Lens.record_fee h old f hM cube u
  rw [Zoom.play_record]
  rwa [Reel.record_congr _ (fun _ _ => hz.eq_iff)] at ub
lemma record_zero (hz:Function.Injective z):
  BoxOp a z (Reel.record 0 id) 0 0:=by
 rw [← Stain.linear_zero]; exact record hz 0
lemma branch (hz:Function.Injective z) {f:Plane → ℝ}
  (det:Detector (a.gaze z f) X)
  (hf:LowerSemicontinuousOn f a.shell.region)
  {B:ℝ} (hb : ∀ q∈a.shell.region,f q∈Set.Icc 0 B)
  (hi:Integrable f a.shell.μ):
  BoxOp a z (Reel.record 0 id*X) 0 (.branch f) where
 injective:=hz
 fit := .branch hi (a.shell.ae_region.mono fun _ m => (hb _ m).1)
 floor:=by rw [Stain.branch_h,pitch_zero]
 held t:=(Factor.holds_record ..).mul _
 enforce live dvd:=by
  rw [map_mul,Zoom.play_record_zero] at dvd
  have hs:=(Zoom.holds_record ..).of_dvd (dvd.mono fun _ e => dvd_of_mul_right_dvd e)
  have r:=det.enforce live hs (dvd.mono fun _ e => dvd_of_mul_left_dvd e)
  rw [BoxShape.gaze_branch,Zoom.mic_readK] at r
  exact .of_center live (hs.comp z) r
 safe h hs:=by
  have p:=(record_zero (a:=a) hz).safe h hs
  rw [Zoom.play_record_zero] at p
  rw [map_mul,Zoom.play_record_zero, ← mul_assoc,Lens.inc_mul]
  have d:=det.safe p.1 ((Zoom.holds_record ..).mul_left _)
  exact ⟨d.1,add_nonneg p.2 (sub_nonneg.mpr d.2)⟩
 fee {_ _} _ _ {l F c s y} h old fy M hM _ _ cube:=by
  rw [map_mul,Lens.inc_mul]
  let A:=l.play (K:=CPlus p) c s (Reel.record 0 id)
  have op:=record_zero (a:=a) hz
  have r:=op.range h old fy hM cube
  have held:l.Holds (F*A) (locs c) s:=by
   simpa only [jog_zero] using (op.held_play l.toZoom c s).mul_left F
  have bnd:=(old.mul r.1.live).join (op.enforces r.1.live)
  have g:=bnd.mic (u:=0) (s:=s) (z:=z) (by rw [jog_zero]; exact held)
  rw [jog_zero] at g
  have e:a.gaze z (y.join 0).j _ (l.mic (F*A) c s):=by
   filter_upwards [g] with q g
   simpa only [pitch_zero,Pi.zero_apply,sub_zero] using g.tint
  have ij:=(fy.join .zero).ij
  refine (add_le_add r.hi (det.branch_fee hf hb hi ij r.1 held e)).trans ?_
  rw [BoxShape.diff, ← integral_add (a.integrable_diff M fy .zero)]
  swap; · exact ((hi.sub ij).sup (integrable_zero ..)).const_mul _
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [a.shell.ae_region] with q m
  have hp:=(hb q m).1
  have alg:max (f q-y.j q) 0=max (0-y.j q) 0+max (f q-max (y.j q) 0) 0:=by
   clear * - hp
   grind
  simp only [Stain.zero_h,Stain.zero_j,Stain.join_j,Stain.branch_h,
   Stain.branch_j,Pi.zero_apply,alg]
  ring
end BoxOp
lemma BoxShape.diff_small (hM:a.Width M) (fx:x.Fit a.shell)
  {ε:ℝ} (he:0<ε):
  ∃ u v,a.diff M ((Stain.linear u).join (.linear v)) x<ε:=by
 obtain ⟨d,hd⟩:=a.shell.exists_opposites
 let S (n:ℕ):=(Stain.linear (d n)).join (.linear (-d n))
 have hm:=hM.gamma_nonneg
 have ht:Tendsto (fun n => a.diff M (S n) x) atTop (𝓝 0):=by
  rw [← integral_zero (G:=ℝ) (μ:=a.shell.μ)]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
   (a.integrable_diff M (.join .linear .linear) fx).aestronglyMeasurable)
   (a.integrable_diff M .zero fx) ?_ ?_
  · refine fun n => .of_forall fun q => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have h : 0 ≤ max (pitch (d n) q) (pitch (-d n) q) := by
     rw [pitch_neg, ← abs_eq_max_neg]; exact abs_nonneg _
    gcongr <;> exact h
  · filter_upwards [a.shell.ae_region] with q hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hd q hq).eventually_ge_atTop (x.h q),
     (hd q hq).eventually_ge_atTop (x.j q)] with n h j
    change _≤(S n).h q at h
    change _≤(S n).j q at j
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr j)]
    simp
 obtain ⟨n,hn⟩:=(ht.eventually (gt_mem_nhds he)).exists
 exact ⟨_,_,hn⟩
namespace BoxOp
variable [Finite D] [Nonempty D]
variable (l c)
lemma good_alone (hx:BoxOp a z X u x):
  l.Good (l.play c id X):=by
 have g:=(hx.safe (l.record_id _).1 (v:=u) (c:=c) (l.holds_record ..)).1
 rw [mul_comm] at g
 exact g.congr (hx.held_play l.toZoom c id).mul_record
lemma press_alone_le (hx:BoxOp a z X u x)
  (hM:a.Width M) (cube : ∀ i,InCube b M (z i)):
  l.press (l.play c id X)≤a.area M x:=by
 have r:=l.record_id (L:=D) (locs (jog c u))
 have ub:=hx.fee r.1 (s:=id) (.linear r.1.live ((l.holds_record ..).comp z))
  .linear hM cube
 rw [Lens.inc,r.2,sub_zero,mul_comm,
  Lens.press_congr (hx.held_play l.toZoom c id).mul_record,
  a.diff_eq_of_le M .linear hx.fit hx.floor (hx.floor.trans hx.fit.le),
  a.area_linear,sub_zero] at ub
 exact ub
lemma compare_alone (hx:BoxOp a z X u x) (hy:BoxOp a z Y v y)
  (hM:a.Width M) (cube : ∀ i,InCube b M (z i)):
  l.press (l.play c id Y)-l.press (l.play c id X)≤a.diff M x y:=by
 have gx:=hx.good_alone l c
 refine le_trans ?_ (hy.fee gx (hx.enforce gx.live (.of_forall fun _ => dvd_refl _)) hx.fit hM cube)
 rw [Lens.inc,mul_comm]
 exact sub_le_sub_right (sub_nonneg.mp (hx.safe
  (hy.good_alone l c) (hy.held_play l.toZoom c id)).2) _
lemma price_alone (hx:BoxOp a z X u x)
  (hM:a.Width M) (cube : ∀ i,InCube b M (z i))
  (size:Real.log (Nat.card D)=Module.finrank ℚ K * Real.log M):
  l.press (l.play c id X)=a.area M x:=by
 apply (hx.press_alone_le l c hM cube).antisymm
 refine le_of_forall_pos_le_add fun ε he => ?_
 obtain ⟨v,w,hvw⟩:=BoxShape.diff_small hM hx.fit he
 have hy:=(record (a:=a) hx.injective v).mul (record hx.injective w)
 have ub:=hx.compare_alone l c hy hM cube
 rw [map_mul,Zoom.play_record,Zoom.play_record] at ub
 have pair:=l.record_pair (L:=D) (x:=locs (jog c v)) (y:=locs (jog c w))
  (d:=dist v w) (by simp only [dist_jog]; exact tendsto_const_nhds)
 rw [size, ← a.area_pair] at pair
 rw [a.diff_eq M hx.fit hy.fit,x.join_comm] at ub
 rw [a.diff_eq M hy.fit hx.fit] at hvw
 have p:=pair.2
 change l.press (Reel.record (locs (jog c v)) id*Reel.record (locs (jog c w)) id)-_≤_ at ub
 linarith
end BoxOp
end CurveBSD.BSD.H
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
private def pairDiff (f:X ⟶ Z) (g:Y ⟶ Z):X ⊞ Y ⟶ Z:=
 biprod.fst ≫ f-biprod.snd ≫ g
open FM in
private lemma pairDiff_image (f:X ⟶ Z) (g:Y ⟶ Z):
  (kernelSubobject (pairDiff f g)).push biprod.fst=(imageSubobject g).pull f:=by
 apply FM.ext_iff.mpr
 simp [pairDiff]
 intro x
 constructor
 · rintro ⟨y,h,rfl⟩
   exact ⟨_,(sub_eq_zero.mp h).symm⟩
 · rintro ⟨y,h⟩
   exact ⟨biPair x y,by simp [h]⟩
open FM in
private lemma pairDiff_inj (f:X ⟶ Z) (g:Y ⟶ Z) [Mono g]:
  kernelSubobject (pairDiff f g)⊓kernelSubobject biprod.fst=⊥:=by
 apply le_bot_iff.mp
 apply FM.le_iff.mpr
 simp [pairDiff,sub_eq_zero]
 intro x h k
 refine biprod_ext (by simpa) (injective_ap g ?_)
 rw [← h,k,map_zero,map_zero,map_zero]
variable {S:A.C}
private lemma sat_pull_pair [Bundle S] (f:X ⟶ Z) (g:Y ⟶ Z) (e:Z ⟶ S):
  sat (pullCut (pairDiff f g) (pullCut e ⊥)) =
   kernelSubobject (pairDiff (f ≫ e) (g ≫ e)):=by
 rw [← pullCut_comp,(rational_bot S).sat_pull,sat_bot,Subobject.pull_bot]
 rw [pairDiff,Preadditive.sub_comp,Category.assoc,Category.assoc]
 rfl
lemma stitch [Shifts A] [H.Good A] {T:Tape A} [T.Good]
  [Neutral X] [Neutral Z] {s:Cut Z} (hs:T.Core F s)
  (f g:X ⟶ Z) [Bundle S] (e:Z ⟶ S) (he:pullCut e ⊥=s)
  [Mono (g ≫ e)]:
  ∃ P:T.Shuttle F X,P.Paired ∧
   ∀ y:TimeAxis, ∀ (W:A.C) [Bundle W] (j:Z ⟶ W),pullCut j ⊥=T.tr y s →
    P.thread y=(imageSubobject (g ≫ j)).pull (f ≫ j):=by
 have r:Rational s:=he ▸ (rational_bot _).pull e
 have inj:pullCut (pairDiff f g) s⊓pullCut biprod.fst ⊥=⊥:=by
  rw [pullCut_bot, ← (r.pull (pairDiff f g)).liftCut_sat, ← he,sat_pull_pair,
   ← liftCut_inf,pairDiff_inj,liftCut_bot]
 refine ⟨⟨_,inferInstance,_,_,hs.pull _,r.pull _,inj⟩,⟨Iso.refl _,Category.id_comp _⟩,
  fun y W _ j hj => ?_⟩
 change (sat (T.tr y (pullCut (pairDiff f g) s))).push biprod.fst=_
 rw [hs.tr_pull, ← hj,sat_pull_pair,pairDiff_image]
private lemma full (f:X ⟶ S) [Mono f] (m:P2.H.mass S=P2.H.mass X):
  liftCut (imageSubobject f)=⊤:=by
 apply eq_of_le_of_size_eq le_top
 rw [← Subobject.push_top,liftCut_push,liftCut_top,size_pushCut_mono,
  size_cut_top,size_cut_top,m]
private lemma free [Neutral X] (f:X ⟶ S) [Mono f]:subdeg (imageSubobject f)=0:=by
 rw [imageSubobject_mono,subdeg_mk,deg_eq_zero]
variable [Neutral X] [Bundle S]
private lemma losses (d:Depth A) (f:X ⟶ S) (m:P2.H.mass S=P2.H.mass X):
  d.gap ⊤ (imageSubobject f) =
   P2.H.mass X*d.cost-dgap (imageSubobject f) (d.down S) ∧
  d.gap ⊤ (imageSubobject f) =
   dgap ((d.down S).pull f) (d.down X):=by
 have h:d.gap ⊤ (imageSubobject f) =
   P2.H.mass X*d.cost-dgap (imageSubobject f) (d.down S):=by
  rw [d.gap_eq,top_inf_eq,sup_comm,subdeg_top,dgap,d.subdeg_down,m]
  ring
 refine ⟨h, ?_⟩
 have le:d.down X≤(d.down S).pull f:=by
  rw [← Subobject.push_le_iff_le_pull, ← d.onSub_top, ← d.onSub_top, ← d.onSub_push]
  exact d.onSub_mono le_top
 rw [h, ← Subobject.push_top,dgap_push,dgap_of_le le_top,dgap_of_le le,
  subdeg_top,d.subdeg_down]
 ring
lemma pair_near {d v:Depth A} (hd:d.Coprm v) (hv:v.cost=d.cost)
  {b:ℝ} (hb:0≤b)
  (m:P2.H.mass S=P2.H.mass X)
  (cost : deg S ≤ P2.H.mass X * d.cost + b)
  (f g:X ⟶ S) [Mono f] [Mono g]
  (hf:dgap (imageSubobject f) (d.down S)≤b)
  (hg:dgap (imageSubobject g) (v.down S)≤b):
  DNear ((imageSubobject g).pull f) (v.down X) (4*b):=by
 have k:GapLE ((v.down S).pull f) (v.down X) (2*b):=by
  refine ⟨by rw [v.liftCut_down]; exact le_top, ?_⟩
  have p:=(d+v).gap_le ⊤ _ (le_top.trans_eq (full f m).symm)
  rw [hd.gap_add,top_sup_eq,subdeg_top,free,(losses d f m).1,
   (losses v f m).2] at p
  linarith only [hf,p,cost]
 have u:GapLE (imageSubobject g) (v.down S) b:=
  ⟨by rw [v.liftCut_down]; exact le_top,hg⟩
 have p:=(u.pull f).trans k
 refine ⟨p.weaken (by linarith only [hb]),⟨?_, ?_⟩⟩
 · rw [liftCut_pull,full g m,pullCut_top]
   exact le_top
 have pr:=dgap_pull_le f ((le_top (a:=liftCut ⊤)).trans_eq (full g m).symm)
 rw [Subobject.pull_top,dgap_of_le le_top,dgap_of_le le_top,
  subdeg_top,subdeg_top,free,deg_eq_zero (X:=X)] at pr
 have t:=subdeg_sub (v.down X) ((imageSubobject g).pull f)
 rw [v.subdeg_down,deg_eq_zero,hv] at t
 linarith only [p.le,cost,t,pr]
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
private lemma dome (T : Tape A) [T.Base] {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
  ∃ Y:A.C,Neutral Y∧P2.H.mass Y=2^k∧Nonempty (Y ⊗ T.obj m ≅ T.obj (2^k*m)):=by
 induction k with
 | zero =>
   rw [pow_zero,one_mul]
   exact ⟨𝟙_ _,inferInstance,mass_unit,⟨λ_ _⟩⟩
 | succ k ih =>
   obtain ⟨Y,n,h,⟨e⟩⟩:=ih
   let w:=2^k*m
   have hw:0≤w:=by unfold w; positivity
   obtain ⟨p,q,pq⟩:=exists_pair_ne Nat.Primes
   have:=T.iso_desc_radix pq hw hw rfl
   have:=preservesBinaryBiproducts_of_preservesBiproducts (tensorRight (T.obj m))
   rw [pow_succ',mul_assoc,two_mul,two_mul]
   refine ⟨Y ⊞ Y,inferInstance,by rw [mass_biprod,h],⟨?_⟩⟩
   exact (tensorRight _).mapBiprod Y Y ≪≫ biprod.mapIso e e ≪≫
    asIso (biprod.desc (T.radix p w (w+w)) (T.radix q w (w+w)))
open FreqBox
lemma dyadic (T:Tape A) [T.Base] (F:Level):
  ∃ B:ℕ → FreqBox,ThinBox 0 B ∧ ∀ n, ∃ Y:A.C,Neutral Y ∧
   P2.H.mass Y*((B n).pulse F 1).mu=1 ∧
   Nonempty (Y ⊗ T.obj ((B n).pulse F 1).mu ≅ T.obj 1):=by
 have hd:0<(F.degree:ℝ):=by exact_mod_cast F.degree_pos
 let x (n:ℕ):ℝ:=(1/2)^(n+1)
 have p (n):0<x n:=by unfold x; positivity
 have h (n):x n≤0.54:=by
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega:1≤n+1)).trans ?_
  norm_num
 let B (n):=ofLen 0 (x n) ((x n)^2*F.degree) (p n) (h n)
  (mul_pos (sq_pos_of_pos (p n)) hd)
 have t:Tendsto x atTop (𝓝 0):=(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  (by norm_num)).comp (tendsto_add_atTop_nat 1)
 refine ⟨B,⟨tendsto_const_nhds,by simpa [B], ?_⟩, ?_⟩
 · have r:=t.mul_const (F.degree:ℝ)
   rw [zero_mul] at r
   refine r.congr fun n => ?_
   simp only [B,ofLen_len,ofLen_h]
   exact (eq_div_iff (p n).ne').mpr (by ring)
 · intro n
   obtain ⟨Y,a,b,c⟩:=T.dome (mu_pulse_pos (B n) F 1).le ((n+1)*3)
   have z:2^((n+1)*3)*((B n).pulse F 1).mu=1:=by
    simp only [B,mu_pulse,μ,ofLen_len,ofLen_h,x,pow_mul,one_div,inv_pow]
    field_simp
   rw [z] at c
   exact ⟨Y,a,b.symm ▸ z,c⟩
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable (T:Tape A) [T.Base] {P Q R:Pole} {m w:ℝ}
lemma mono_wing [Neutral X] (h:P.Drop m w) (r:0≤R) (e:R.width=m)
  (a:P⊓R=0)
  (i:X ⟶ T.obj w) (mh:P2.H.mass X=m)
  (hi:pushCut i ⊤=T.cut w P)
  (f:T.obj w ⟶ Y) (hf:pullCut f ⊥=T.cut w R):Mono (i ≫ f):=by
 have l:T.cut w P⊓T.cut w R=⊥:=by
  rw [← T.cut_sup w h.nonneg r]
  apply T.cut_eq_bot (show 0≤P⊔R from h.nonneg.trans le_sup_left)
  rw [← zero_add (P⊔R), ← a,inf_add_sup,Pole.width_add,e]
  linarith only [h.eq]
 have k:pullCut (i ≫ f) ⊥=⊥:=by
  have z:=size_pushCut (i ≫ f) ⊤
  rw [pushCut_comp,hi,size_pushCut,hf,l,size_bot,
   T.size_cut _ h.nonneg,sub_eq_iff_eq_add.mpr h.eq,
   posPart_of_nonneg (mh ▸ mass_nonneg X),size_cut_top,mh,top_inf_eq] at z
  symm
  apply eq_of_le_of_size_eq bot_le
  rw [size_bot]
  linarith only [z]
 rw [pullCut,Subobject.pull_bot,Subobject.kernel_eq_bot_iff,mono_generic_iff] at k
 exact k
private lemma proj_iso (r:0≤R) (hr:R.IsPin) (e:R.width=m)
  [Neutral X] (h:P.Drop m w) (a:P⊓R=0)
  (i:X ⟶ T.obj w) (mh:P2.H.mass X=m)
  (hi:pushCut i ⊤=T.cut w P):
  IsIso (i ≫ faceπ (T.cut w R)):=by
 have c:=T.clear_cut_pin w r hr
 have:Neutral (face (T.cut w R)):=c.quot
 have:=T.mono_wing h r e a i mh hi _ c.rational.pull_faceπ_bot
 exact isIso_of_mono_of_deg_le _ (by
  rw [T.mass_face_cut_of_le r (e.le.trans h.le),e,mh]) (by rw [deg_eq_zero,deg_eq_zero])
private lemma apart_BX4f27c4df3adb (p : 0 ≤ P) {q : Place ℚ} (hq : q ∉ P.baseSupport) (hm : 0 ≤ m) :
  P⊓(m•Pole.atBase q)=0:=by
 refine le_antisymm ?_ (le_inf p (smul_nonneg hm (Pole.atBase_nonneg _)))
 rintro (x|y)
 · by_cases h:x.base=q
   · apply inf_le_of_left_le
     by_contra! g
     exact hq (h ▸ Pole.mem_baseSupport g.ne')
   · apply inf_le_of_right_le
     simp [Pole.atBase_inl,h]
 · apply inf_le_of_right_le
   simp
lemma wings (h : P.Drop m w) (k : Q.Drop m w) (hm : 0 ≤ m) :
  ∃ i j:T.obj m ⟶ T.obj w,pushCut i ⊤=T.cut w P∧pushCut j ⊤=T.cut w Q:=by
 have hi:Function.Injective (fun q:Nat.Primes => Place.finite (ratPlace q)):=
  fun _ _ e => Place.finite.inj e
 obtain ⟨q,hq⟩:=((P.finite_baseSupport.union Q.finite_baseSupport).preimage
  hi.injOn).exists_notMem
 let R:=m•Pole.atBase (.finite q)
 have r:0≤R:=smul_nonneg hm (Pole.atBase_nonneg _)
 have hr:R.IsPin:=(Pole.isPin_atBase _).smul _
 have e:R.width=m:=by simp [R]
 obtain ⟨p,hp⟩:=exists_ne q
 have:=T.proj_iso r hr e (Pole.radix_drop p h.le)
  (Pole.disjoint_smul_atBase (sub_nonneg.mpr h.le) hm (fun h => hp (Place.finite.inj h)))
  _ ((T.mass_obj m).trans (posPart_of_nonneg hm)) (T.push_radix_top p h.le)
 let ι:=asIso (T.radix p m w ≫ faceπ (T.cut w R))
 have wing (U:Pole) (hu:U.Drop m w) (a:U⊓R=0):
   ∃ i:T.obj m ⟶ T.obj w,pushCut i ⊤=T.cut w U:=by
  let f:=(sat (T.cut w U)).arrow
  have c:=T.clear_cut_pin w hu.nonneg hu.isPin
  have:=c.neutral
  have eq:pushCut f ⊤=T.cut w U:=by
   rw [pushCut_top,imageSubobject_mono,Subobject.mk_arrow,c.rational.liftCut_sat]
  have:=T.proj_iso r hr e hu a f (by
   rw [← size_liftCut,c.rational.liftCut_sat,T.size_cut _ hu.nonneg,
    sub_eq_iff_eq_add.mpr hu.eq,posPart_of_nonneg hm]) eq
  let i:=ι ≪≫ (asIso (f ≫ faceπ (T.cut w R))).symm
  exact ⟨i.hom ≫ f,by rw [pushCut_comp,pushCut_top_of_epi,eq]⟩
 obtain ⟨i,hi⟩:=wing P h (apart_BX4f27c4df3adb h.nonneg (fun g => hq (.inl g)) hm)
 obtain ⟨j,hj⟩:=wing Q k (apart_BX4f27c4df3adb k.nonneg (fun g => hq (.inr g)) hm)
 exact ⟨i,j,hi,hj⟩
variable [Shifts A] {v:Place F} {s:ℝ}
lemma cost_wind (hs : 0 ≤ s) (y : TimeAxis) :
  (wind A F v s y).cost=y.R*(F.mass v*s):=by
 rw [wind,Shift.cost_apply _ (mul_nonneg y.R_pos.le hs),A.weight_shiftAt,Level.mass_smul]
 ring
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open Filter Filter Topology CategoryTheory MonoidalCategory CAT H2
variable {R:Rig} {A B C:R}
structure Bowl (R:Rig) where
 I:Type
 Ω:Type
 u:Ultrafilter I
 X:I → Ω → Raw R
 [geo (i w):(X i w).Geo]
 [factor (i w):(X i w).Factor]
namespace Bowl
noncomputable instance projection2464L42p1:BsdAux.TypeOf (@geo) := @geo
noncomputable instance projection2464L42p2:BsdAux.TypeOf (@factor) := @factor
variable (D:Bowl R)
abbrev Ink:=D.I → Ash D.Ω
abbrev Choir (A:R) := ∀ i w,(D.X i w).pt A
variable (m:D.Ink)
def mixSpace:Raw R:=Raw.ul D.u fun i => (m i).product (D.X i)
instance:(D.mixSpace m).Geo:=inferInstanceAs (Raw.ul _ _).Geo
lemma obeys {L:Law} (h : ∀ i w,(D.X i w).Obeys L):
  (D.mixSpace m).Obeys L:=
 Raw.obeys_ul (.of_forall fun i => (m i).product_obeys (h i))
def blend (x:D.Choir A):(D.mixSpace m).pt A:=
 Raw.mkUL D.u _ fun i => (m i).pile _ (x i)
variable {D m}
def Sung (a:(D.mixSpace m).pt A) (x:D.Choir A):Prop:=
 Raw.Seat a fun i => (m i).pile _ (x i)
variable {a a':(D.mixSpace m).pt A} {b:(D.mixSpace m).pt B}
 {x x':D.Choir A} {y:D.Choir B}
lemma sung_zero:Sung (0:(D.mixSpace m).pt A) (fun _ _ => 0):=Raw.seat_zero
lemma exists_sung (a:(D.mixSpace m).pt A) : ∃ x,Sung a x:=by
 choose x hx using fun i => (m i).pile_surj (Raw.row a i)
 exact ⟨x,(Raw.seat a).congr (.of_forall fun i => (hx i).symm)⟩
def voices (a:(D.mixSpace m).pt A):=(exists_sung a).choose
lemma sung (a:(D.mixSpace m).pt A):Sung a (voices a):=(exists_sung a).choose_spec
lemma sung_of_bound {c:ℝ}
  (h : ∀ᶠ i in (D.u:Filter D.I),m i (fun w => dist 0 (x i w)^2)≤c):
  Sung (D.blend m x) x:=by
 refine Raw.seat_mk ⟨√c,h.mono fun i hi => ?_⟩
 rw [dist_comm]
 exact Real.le_sqrt_of_sq_le
  (((m i).pile_dist (fun _ => 0) (x i)).trans_le hi)
namespace Sung
variable (h:Sung a x)
include h
lemma seat:Raw.Seat a fun i => (m i).pile _ (x i):=h
lemma unique (k:Sung a' x):a=a':=h.seat.unique k
lemma congr (e : ∀ᶠ i in (D.u:Filter D.I), ∀ w∈(m i).support,x i w=x' i w):Sung a x':=
 h.seat.congr (e.mono fun _ g => Ash.Bin.ext fun w => g _ w.2)
lemma eq_of_ae (k:Sung a' x')
  (e : ∀ᶠ i in (D.u:Filter D.I), ∀ w∈(m i).support,x i w=x' i w):a=a':=
 (h.congr e).unique k
lemma dist_lim (k:Sung a' x'):
  Tendsto (fun i => m i (fun w => dist (x i w) (x' i w)^2)) D.u
   (𝓝 (dist a a'^2)):=
 ((h.seat.dist_lim k.seat).pow 2).congr' (.of_forall fun _ => Ash.pile_dist ..)
lemma vol_lim:
  Tendsto (fun i => m i (fun w => vol (x i w))) D.u (𝓝 (vol a)):=
 h.seat.vol_lim.congr' (.of_forall fun _ => Ash.pile_vol ..)
lemma cross_lim (k:Sung b y):
  Tendsto (fun i => m i (fun w => vol (x i w)*vol (y i w))) D.u (𝓝 (cross 0 a 0 b)):=by
 refine (sung_zero.seat.cross_lim h.seat sung_zero.seat k.seat).congr' ?_
 filter_upwards with i
 simp only [Ash.pile_cross,Raw.Factor.eq,vol_zero,sub_zero]
lemma act (e:A ≅ B):Sung ((BSD.H2.Device.act _ e a)) (fun i w => (BSD.H2.Device.act _ e (x i w))):=h.seat.act e
lemma ten (k:Sung b y):Sung ((BSD.H2.Device.ten _ a b)) (fun i w => (BSD.H2.Device.ten _ (x i w) (y i w))):=by
 have g:=h.seat.ten k.seat
 exact g
lemma blk (k:Sung b y) (s:SumFrame A B C):
  Sung (BSD.H2.Raw.blk _ s a b) (fun i w => (BSD.H2.Raw.blk _ s (x i w) (y i w))):=h.seat.blk k.seat s
lemma sup (k:Sung a' x'):Sung (a⊔a') (fun i w => x i w⊔x' i w):=by
 have g:=h.seat.sup k.seat
 exact g
lemma inf (k:Sung a' x'):Sung (a⊓a') (fun i w => x i w⊓x' i w):=by
 have g:=h.seat.inf k.seat
 exact g
lemma shift (t):Sung (shift t a) (fun i w => shift t (x i w)):=h.seat.shift t
lemma mix (k:Sung a' x') (t):Sung (mix t a a') (fun i w => mix t (x i w) (x' i w)):=
 (h.seat.mix k.seat t).congr (.of_forall fun i => (Ash.pile_mix _ t (x i) (x' i)).symm)
lemma crop (k:Sung a' x') (t):
  Sung (crop a t a') (fun i w => crop (x i w) t (x' i w)):=
 (k.sup (h.shift _)).inf (h.shift _)
end Sung
structure Shade (D:Bowl R) (m:D.Ink) where
 ink:D.Ink
 sub : ∃ c, ∀ i,(m i).Under (ink i) c
namespace Shade
variable (s:D.Shade m)
lemma complement : ∃ (t:D.Shade m) (c:ℝ),0<c ∧
  ∀ i f,s.ink i f+c*t.ink i f=(c+1)*m i f:=by
 obtain ⟨c,h⟩:=s.sub
 choose p hp he using fun i => Ash.Under.complement (@h i)
 have:Nonempty D.I:=(eventually_true (f:=D.u)).exists.nonempty
 exact ⟨⟨p,_,hp⟩,c,Ash.Under.pos (@h (Classical.arbitrary _)),he⟩
private lemma exists_image (h:Sung a x):Sung (D.blend s.ink x) x:=by
 obtain ⟨c,hc⟩:=s.sub
 refine sung_of_bound (c:=c*(dist 0 a^2+1)) ?_
 filter_upwards [(sung_zero.dist_lim h).eventually (ge_mem_nhds (lt_add_one _))] with i hi
 exact ((hc i) (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hi (Ash.Under.pos (@hc i)).le)
private lemma bound_image {c} (hc : ∀ i,(m i).Under (s.ink i) c)
  (h:Sung a x) (k:Sung a' x'):
  dist (D.blend s.ink x) (D.blend s.ink x') ≤ √c*dist a a':=by
 apply le_of_sq_le_sq _ (by positivity)
 rw [mul_pow]
 exact le_of_tendsto_of_tendsto' ((s.exists_image h).dist_lim (s.exists_image k))
  ((h.dist_lim k).const_mul _) (fun i => by
   rw [Real.sq_sqrt (Ash.Under.pos (@hc i)).le]
   exact hc i (fun _ => sq_nonneg _))
def fade (a:(D.mixSpace m).pt A):(D.mixSpace s.ink).pt A:=
 D.blend s.ink (voices a)
lemma fade_sung (h:Sung a x):Sung (s.fade a) x:=by
 obtain ⟨c,hc⟩:=s.sub
 have eq:=s.bound_image hc (sung a) h
 rw [dist_self,mul_zero,dist_le_zero] at eq
 rw [fade,eq]
 exact s.exists_image h
def project:(D.mixSpace m).FilterMap (D.mixSpace s.ink) where
 map:=s.fade
 bound:=by
  obtain ⟨c,hc⟩:=s.sub
  exact ⟨_,fun a b => s.bound_image hc (sung a) (sung b)⟩
 map_zero _:=(s.fade_sung sung_zero).unique sung_zero
 map_act e a:=(s.fade_sung ((sung a).act e)).unique ((s.fade_sung (sung a)).act e)
 map_shift t a:=(s.fade_sung ((sung a).shift t)).unique ((s.fade_sung (sung a)).shift t)
 map_blk p a b:=(s.fade_sung ((sung a).blk (sung b) p)).unique
  ((s.fade_sung (sung a)).blk (s.fade_sung (sung b)) p)
 map_ten a b:=(s.fade_sung ((sung a).ten (sung b))).unique
  ((s.fade_sung (sung a)).ten (s.fade_sung (sung b)))
 map_sup a b:=(s.fade_sung ((sung a).sup (sung b))).unique
  ((s.fade_sung (sung a)).sup (s.fade_sung (sung b)))
 map_inf a b:=(s.fade_sung ((sung a).inf (sung b))).unique
  ((s.fade_sung (sung a)).inf (s.fade_sung (sung b)))
 map_mix t a b:=(s.fade_sung ((sung a).mix (sung b) t)).unique
  ((s.fade_sung (sung a)).mix (s.fade_sung (sung b)) t)
end Shade
lemma Sung.project (h:Sung a x) (s:D.Shade m):
  Sung (s.project.map a) x:=s.fade_sung h
section Center
variable (h:vol a=0) (k : ∀ s:D.Shade m,vol (s.project.map a)=0)
include h k
private lemma cross_bounded (hx:Sung a x) (hy:Sung b y)
  {c:ℝ} (hc:0<c) (r : ∀ i w, |vol (y i w)| ≤ c):
  cross 0 a 0 b=0:=by
 choose n hsub he using fun i => (m i).tilt hc (r i)
 let s:D.Shade m:=⟨n,_,hsub⟩
 have e:=((((hx.project s).vol_lim.sub hx.vol_lim).const_mul (2*c)).add
  (hx.vol_lim.mul hy.vol_lim))
 rw [h,k,sub_self,mul_zero,zero_mul,add_zero] at e
 exact tendsto_nhds_unique_of_eventuallyEq (hx.cross_lim hy) e
  (.of_forall fun i => he i _)
lemma centered (ha:Near 0 a):Centered a:=by
 have hlim:=((show Continuous (fun z:(D.mixSpace m).pt A => cross 0 a 0 z) by
    exact CurveBSD.Continuous.hCross continuous_const continuous_const continuous_const continuous_id').tendsto a).comp ha.tendsto_crop
 refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds ?_
 filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
 refine cross_bounded h k (sung a) (sung_zero.crop (sung a) t) ht fun i w => ?_
 rw [abs_le]
 have lo:shift (-t) 0≤crop 0 t (voices a i w):=
  le_inf le_sup_right (shift_mono (neg_le_self ht.le) le_rfl)
 have hi : crop 0 t (voices a i w) ≤ shift t 0 := inf_le_right
 exact ⟨by simpa using vol_mono lo,by simpa using vol_mono hi⟩
end Center
end Bowl
end CurveBSD.BSD.H.Sync
end
section
open Filter
namespace CurveBSD
open Set Filter Topology
namespace BSD.H.Restrict.Microscope
open SharedCat P2 P2.Score P2.Primary
abbrev oneLens (L:Type) [CompleteLattice L]:Lens L where
 w:=1
 w_pos:=zero_lt_one
 C:=⊤
 Δ:=1
 Δ_pos:=zero_lt_one
section
variable {L:Type} [CompleteLattice L]
variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]
lemma oneLens_sample (f:Score L):
  (oneLens L).sample f=f.restrict ⊤:=by
 simp [Lens.sample,Lens.zoom,oneLens]
lemma restrict_low {f:Score L} {a} (h:const a≤f) (x):const a≤f.restrict x:=by
 simpa [Score.restrict] using Score.map_mono _ (isMap_restrict x) h
lemma restrict_high {f:Score L} {b} (h:f≤const b) (x):f.restrict x≤const b:=by
 simpa [Score.restrict] using Score.map_mono _ (isMap_restrict x) h
private lemma oneLoss {f:Score L} {a} (h:const a≤f):
  (oneLens L).loss f a=0:=by
 rw [Lens.loss,oneLens_sample, ← Frame.negative_sq]
 have hb:0≤(f.restrict ⊤).shift (-a):=by
  simpa [zero_eq] using shift_mono (restrict_low h ⊤) (le_refl (-a))
 rw [inf_eq_right.mpr hb,d₂_self]; norm_num
private lemma oneCross {f g:Score L} {a t b} (hb:t≤b)
  (hf:const a≤f∧f≤const b) (hg:const a≤g∧g≤const b):
  (oneLens L).cross f g a t b≤(f⊔g).trace:=by
 have bf:f.Bounded:=⟨_,_,hf⟩
 have bg:g.Bounded:=⟨_,_,hg⟩
 have ff:=bf.l1.restrict ⊤
 have gg:=bg.l1.restrict ⊤
 let k:=(f⊔g).restrict ⊤
 have hk:k.L1:=(bf.sup bg).l1.restrict ⊤
 have fk:f.restrict ⊤≤k:=Score.map_mono _ _ le_sup_left
 have gk:g.restrict ⊤≤k:=Score.map_mono _ _ le_sup_right
 rw [Lens.cross,show (oneLens L).w=1 from rfl,one_mul,oneLens_sample,oneLens_sample,
  sup_eq_left.mpr (restrict_low hf.1 ⊤),
  inf_eq_left.mpr (sup_le (restrict_high hg.2 ⊤) (const_mono hb)),
  trace_shift (gg.sup (.const t))]
 refine le_trans (add_le_add
  (trace_mono (ff.inf (.const t)) (hk.inf (.const t)) (inf_le_inf fk le_rfl))
  (add_le_add (trace_mono (gg.sup (.const t)) (hk.sup (.const t))
   (sup_le_sup gk le_rfl)) le_rfl)) ?_
 have hr:k.trace=(f⊔g).trace:=by simp [k,trace]
 rw [← hr, ← add_assoc,add_comm (k⊓const t).trace,trace_sup_add_inf hk (.const t),
  trace_const,neg_mul,add_neg_cancel_right]
end
abbrev page (u:Ultrafilter ℕ):Plate u:=⟨ℕ,id,u,tendsto_id⟩
abbrev unit (u:Ultrafilter ℕ) (X:ℕ → Type) [∀ n,CompleteLattice (X n)]:Microscope X (page u):=
 ⟨fun n => oneLens (X n)⟩
section
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)]
def pack {u:Ultrafilter ℕ} (x : ∀ n,X n) : ∀ i,(unit u X).Piece i:=
 fun i => ⟨x i,le_top⟩
end
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
variable {u:Ultrafilter ℕ} {π:Plate u} {M:Microscope Y π}
 {h : ∀ n,X n → WithTop ℝ}
 {G : ∀ n,Score (X n) → Score (Y n)} {k : ∀ n,Y n → WithTop ℝ}
abbrev Base (u:Ultrafilter ℕ) (h : ∀ n,X n → WithTop ℝ):=
 (unit u X).Frame (fun _ f => f) h
lemma base (hu : ↑u≤(atTop:Filter ℕ)) {W:ℝ}
  (hr:Tendsto (fun n => size (⊤:X n)) ↑u (𝓝 W)) (ht : ∀ n,h n ⊤≤0):
  Nonempty (Base u h):=by
 refine Frame.make hu hr
  ⟨fun _ _ hf => hf.l2,fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩ ⟨?_,?_,?_,?_⟩
 · exact hr.congr fun _ => (one_mul _).symm
 · refine ⟨fun _ => 0,fun i => ?_,fun d hd => .of_forall fun _ => by rwa [mul_zero]⟩
   rw [zero_mul]
   exact ht _
 · intro f a b _ hf
   exact tendsto_const_nhds.congr fun n => (oneLoss (hf n).1).symm
 · intro f g a t b _ hb hf hg ε hε
   exact .of_forall fun n => (oneCross hb (hf n) (hg n)).trans (le_add_of_nonneg_right hε.le)
namespace Frame
variable (D:Base u h) (F:M.Frame G k)
 {f g : ∀ n,Score (X n)}
def cut:BoundedLatticeHom (∀ n,X n) D.T where
 toFun x:=D.q (pack x)
 map_bot':=BotHomClass.map_bot D.q
 map_top':=TopHomClass.map_top D.q
 map_inf' x y:=D.q.map_inf' (pack x) (pack y)
 map_sup' x y:=D.q.map_sup' (pack x) (pack y)
lemma cut_mono {x y} (h : ∀ᶠ n in u,x n≤y n):D.cut x≤D.cut y:=
 D.mono (x:=pack x) (y:=pack y) h
lemma cut_size (x):
  Tendsto (fun n => size (x n)) ↑u (𝓝 (size (D.cut x))):=
 (D.size_limit (pack x)).congr fun _ => one_mul _
lemma cut_tracks (hf:Uniform u f):Tracks D.cut f (D.record f):=by
 apply Tracks.of_level
 intro a
 rw [(D.tracks hf).level]
 refine iInf_congr fun b => iInf_congr fun _ => congrArg D.q (funext fun i => Subtype.ext ?_)
 change (((oneLens _).sample (f i)).level b:X i)=_
 rw [oneLens_sample,level_restrict,coe_restrictMap,inf_top_eq]
 rfl
lemma cut_trace (hf:Uniform u f):
  Tendsto (fun n => (f n).trace) ↑u (𝓝 (D.record f).trace):=by
 have tr:=D.cut_tracks hf
 obtain ⟨_,_,h⟩:=hf
 exact tr.tendsto_trace D.cut_size h
lemma mass_eq:size (⊤:D.T)=size (⊤:F.T):=
 tendsto_nhds_unique D.rank F.rank
private lemma cross_box {a t b} (ha:a≤t) (hb:t≤b)
  (hf:Box f a b) (hg:Box g a b):
  (F.record f⊓const t).trace +
   ((F.record g⊔const t).trace-t*size (⊤:F.T))
   ≤ (D.record f⊔D.record g).trace:=by
 have tr:=(D.cut_tracks hf.uniform).sup (D.cut_tracks hg.uniform)
 have ht:=tr.tendsto_trace D.cut_size (.of_forall fun n =>
  ⟨le_sup_of_le_left (hf n).1,sup_le (hf n).2 (hg n).2⟩)
 exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto
  (F.cross_limit hf hg ha hb) ((ht.comp π.tendsto).add_const ε)
  (F.sharp.cross _ _ _ _ _ ha hb hf hg ε hε)
lemma cross (hf:Uniform u f) (hg:Uniform u g) (t):
  (F.record f⊓const t).trace +
   ((F.record g⊔const t).trace-t*size (⊤:F.T))
   ≤ (D.record f⊔D.record g).trace:=by
 obtain ⟨f',A,hf,_,bf⟩:=uniform_patch hf
 obtain ⟨g',B,hg,_,bg⟩:=uniform_patch hg
 rw [D.record_congr hf,D.record_congr hg,F.record_congr hf,F.record_congr hg]
 let C:=max (max A B) |t|
 have ht:=abs_le.mp (show |t| ≤ C from le_max_right ..)
 have h₁:A≤C:=(le_max_left ..).trans (le_max_left ..)
 have h₂:B≤C:=(le_max_right ..).trans (le_max_left ..)
 exact cross_box D F ht.1 ht.2 (bf.mono (neg_le_neg h₁) h₁) (bg.mono (neg_le_neg h₂) h₂)
lemma call_le (hf:Uniform u f) (t):
  (F.record f⊔const t).trace≤(D.record f⊔const t).trace:=by
 have h:=cross D F (.const t) hf t
 rwa [record_const,record_const,inf_idem,trace_const,add_sub_cancel,sup_comm (const t)] at h
lemma op_bounds {L:Type} [CompleteLattice L] {x:Score L} {a b}
  (h:const a≤x∧x≤const b):
  const (-b)≤x.op∧x.op≤const (-a):=by
 rw [← op_const, ← op_const,op_le_op,op_le_op]
 exact h.symm
section
variable {X':ℕ → Type} [∀ n,CompleteLattice (X' n)]
abbrev emit (p : ∀ n,Score (X' n)ᵒᵈ) : ∀ n,Score (X' n):=
 fun n => (p n).op
lemma emit_op (f : ∀ n,Score (X' n)):emit (fun n => (f n).op)=f:=
 funext fun _ => op_op _
lemma emit_uniform {p : ∀ n,Score (X' n)ᵒᵈ} (hp:Uniform u p):Uniform u (emit p):=
 let ⟨a,b,hp⟩:=hp
 ⟨-b,-a,hp.mono fun _ => op_bounds⟩
end
open OrderDual
def transport:Transport u (fun n => (X n)ᵒᵈ) F.Tᵒᵈ where
 Z:=D.Tᵒᵈ
 latticeZ:=(inferInstance:CompleteLattice D.Tᵒᵈ)
 metricZ:=(inferInstance:MetricSpace D.Tᵒᵈ)
 lengthZ:=(inferInstance:LengthLattice D.Tᵒᵈ)
 completeZ:=(inferInstance:CompleteSpace D.Tᵒᵈ)
 cut x:=toDual (D.cut (fun n => ofDual (x n)))
 cut_mono h:=D.cut_mono h
 cut_inf x y:=D.cut.map_sup' (fun n => ofDual (x n)) (fun n => ofDual (y n))
 cut_sup x y:=D.cut.map_inf' (fun n => ofDual (x n)) (fun n => ofDual (y n))
 cut_bot:=D.cut.map_top'
 cut_top:=D.cut.map_bot'
 tendsto x:=by
  simp only [size_dual]
  exact D.rank.sub (D.cut_size (fun n => ofDual (x n)))
 bar p:=(D.record (emit p)).op
 level_bar {p} hp:=by
  have ht:=(D.cut_tracks (emit_uniform hp)).op
  rw [show (fun n => (emit p n).op)=p from funext fun n => op_op (p n)] at ht
  exact ht.level
 mass:=by simp [size_dual,D.mass_eq F]
 send p:=(F.record (emit p)).op
 send_congr h:=congrArg _ (F.record_congr (h.mono fun _ => congrArg Score.op))
 send_bounds {a b p} hp:=by
  have hb:=F.record_bounds (f:=emit p) (hp.mono fun _ => op_bounds)
  simpa using op_bounds hb
 send_shift {p} hp c:=by
  rw [show emit (fun n => (p n).shift c)=fun n => (emit p n).shift (-c) from
   funext fun n => op_shift (p n) c,F.record_shift (emit_uniform hp),op_shift,neg_neg]
 send_scale {p} hp c:=by
  rw [show emit (fun n => (p n).scale c)=fun n => (emit p n).scale c from
   funext fun n => op_scale (p n) c,F.record_scale (emit_uniform hp),op_scale]
 send_add_le {p q} hp hq:=by
  rw [show emit (fun n => p n+q n)=fun n => emit p n+emit q n from
   funext fun n => op_add (p n) (q n), ← op_add,op_le_op]
  exact F.record_add (emit_uniform hp) (emit_uniform hq)
 send_mono {p q} hp hq hs h:=by
  rw [op_le_op]
  exact F.record_mono (emit_uniform hq) (emit_uniform hp)
   (hs.mono fun n hn => (hasOpp_op (q n)).mpr ((hasOpp_iff_level _).mpr hn))
   (h.mono fun _ => (op_le_op ..).mpr)
 le_trace_send_inf {p} hp b:=by
  simpa only [← trace_op,op_sup,op_const,neg_neg] using
   neg_le_neg (call_le D F (emit_uniform hp) (-b))
def relay:Relay X u where
 S:=F.T
 tr:=D.transport F
lemma cut_good (x : ∀ n,X n) (b:ℝ)
  (hx : ∀ d:ℝ,b<d → ∀ᶠ n in u,h n (x n)≤(d:WithTop ℝ)):
  D.Good h (D.cut x) b:=by
 classical
 apply Film.Good.closed
 intro ε hε
 let d:=b+ε/2
 let P (n):=h n (x n)≤(d:WithTop ℝ)
 have hp : ∀ᶠ n in u,P n:=hx d (lt_add_of_pos_right b (half_pos hε))
 obtain ⟨r,hr,_⟩:=D.sharp.cost
 refine ⟨D.cut x,by rwa [dist_self],fun i => if P i then pack x i else ⊤,?_,
  fun i => if P i then d else r i,?_,?_⟩
 · exact D.congr (hp.mono fun _ hi => ite_eq_left hi)
 · intro i
   dsimp only
   split
   · rename_i hi
     rw [mul_one]; exact hi
   · exact hr i
 · intro c hc
   filter_upwards [hp] with n hn
   rwa [one_mul,ite_eq_left hn]
structure Agrees (f : ∀ n,Score (X n)):Prop where
 uniform:Uniform u f
 law:(D.record f).law=(F.record f).law
def Match (x:D.T) (y:F.T):Prop:=
 ∃ f t,Agrees D F f∧x=(D.record f).strict t∧y=(F.record f).strict t
lemma agrees {p} (hp:(D.relay F).tr.Rec p):Agrees D F (emit p):=
 ⟨emit_uniform hp.uniform,law_op_eq_iff.mp hp.law.symm⟩
namespace Agrees
variable {D F}
lemma trace (hf:Agrees D F f):(D.record f).trace=(F.record f).trace:=by
 simp [Score.trace,hf.law]
lemma congr (hf:Agrees D F f) (he : ∀ᶠ n in u,f n=g n):Agrees D F g:=
 ⟨hf.uniform.congr he,by rw [← D.record_congr he, ← F.record_congr he,hf.law]⟩
lemma shift (hf:Agrees D F f) (c):Agrees D F (fun n => (f n).shift c):=by
 refine ⟨hf.uniform.shift c,?_⟩
 rw [D.record_shift hf.uniform,F.record_shift hf.uniform,law_shift,law_shift,hf.law]
lemma scale (hf:Agrees D F f) {c} (hc:0≤c):
  Agrees D F (fun n => (f n).scale c):=by
 refine ⟨hf.uniform.scale c,?_⟩
 rw [D.record_scale hf.uniform,F.record_scale hf.uniform,
  law_scale _ hc,law_scale _ hc,hf.law]
lemma zero:Agrees D F (fun _ => 0):=by
 refine ⟨.zero,?_⟩
 rw [record_zero,record_zero,zero_eq,zero_eq,law_const,law_const,D.mass_eq F]
end Agrees
private lemma call_op_op {L:Type} [CompleteLattice L] [MetricSpace L]
  [LengthLattice L] [CompleteSpace L] (z:Score L) (t):
  z.op.op.call t=z.call t:=by
 have eq:=(show (z⊔const t).op.op=z.op.op⊔const t by
  rw [op_sup,op_const,op_inf,op_const,neg_neg])
 rw [call,call, ← eq,trace_op,trace_op]
 simp [size_dual]
lemma sees:(D.relay F).Sees M G:=by
 intro f a b hab hf t
 change Tendsto _ _ (𝓝 ((F.record (emit (fun n => (f n).op))).op.op.call t))
 rw [emit_op,call_op_op,call]
 have tr:=((F.tracks (Box.uniform hf)).sup (.const a)).inf (.const b)
 rw [sup_eq_left.mpr (F.bounds hf).1,inf_eq_left.mpr (F.bounds hf).2] at tr
 have h:=F.trace_limit (tr.sup (.const t)) (a:=t) (b:=max b t)
  (fun _ => ⟨le_sup_right,sup_le
   (inf_le_of_right_le (const_mono (le_max_left ..)))
   (const_mono (le_max_right ..))⟩)
 refine (h.sub (F.mass.const_mul t)).congr fun i => ?_
 rw [Lens.reading,call,mul_sub,rank_eq,mul_left_comm t]
end Frame
end BSD.H.Restrict.Microscope
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open CategoryTheory MonoidalCategory
variable {P:Places} {G:Rig}
structure Stable (S:HSystem P G):Prop where
 prox_ten {A:G} (B:G) (T:Finset P) (z : ∀ v,(S.loc v).pt A)
  {ι:Type} [Fintype ι] (f:ι → S.gen.pt A):
  prox (expenses P.weight (S.solar (A ⊗ B)) S.h T
    (fun v => (Device.ten _ (z v) 0)) (fun i => (Device.ten _ (f i) 0))) =
   (Device.ten _ (prox (expenses P.weight (S.solar A) S.h T z f)) 0)
 indicator {A:G} (B:G) (T:Finset P) (z : ∀ v,(S.loc v).pt A)
  {ι:Type} [Fintype ι] (f:ι → S.gen.pt A) (t:ℝ):
  ∃ y:S.gen.pt A,IsInd y ∧ ∀ x:S.gen.pt (A ⊗ B),IsInd x →
   expenses P.weight (S.solar A) S.h T z f y + ↑(t*vol y:ℝ) ≤
   expenses P.weight (S.solar (A ⊗ B)) S.h T
    (fun v => (Device.ten _ (z v) 0)) (fun i => (Device.ten _ (f i) 0)) x + ↑(t*vol x:ℝ)
end CurveBSD.BSD.H2
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter Topology
namespace BSD.Common
open Sch
open scoped PowerSeries
noncomputable local instance projection1906L23p1:BsdAux.TypeOf (@proper_curve) := @proper_curve
noncomputable local instance projection1906L23p2:BsdAux.TypeOf (@integral_curve) := @integral_curve
noncomputable local instance projection1906L23p3:BsdAux.TypeOf (@smooth_dim_curve) := @smooth_dim_curve
variable {K F:Type} [Field K] [Field F]
variable {X Y Z:Sch K} [X.IsCurve] [Y.IsCurve] [Z.IsCurve]
namespace Sch
lemma infinite_points_impl [IsAlgClosed K]:Infinite (X.pts K):=by
 exact infinite_points_smooth
lemma param_nonempty_impl (x:X.pts K):Nonempty (X.Param x):=by
 exact X.nonempty_param x
lemma Param.exists_bc_impl {x:X.pts K} (p:X.Param x) (i:K →+* F):
  ∃ t:(X.bc i).Param (X.bcPoint i x),t.arc=X.bcArc i p.arc:=by
 exact ⟨p.baseChange i,rfl⟩
namespace NatHom
end NatHom
end Sch
namespace LineBundle
variable {L M:LineBundle X}
lemma Section.order_param_impl (s:L.Section) {x:X.pts K} (p:X.Param x)
  (e:(L.fiber p.arc).Frame):
  s.order x=(L.taylor p.arc e s).order:=by
 exact s.order_param_smooth p e
lemma Section.order_ne_top_impl {s:L.Section} (hs:s≠0) (x:X.pts K):
  s.order x≠⊤:=by
 exact order_ne_top_integral hs x
lemma finite_sections_impl (L:LineBundle X):FiniteDimensional K L.Section:=by
 let i:=algebraMap K (AlgebraicClosure K)
 have:=finite_sections_ac (L.bc i)
 exact finite_of_bc L i
noncomputable local instance projection1906L72p1:BsdAux.TypeOf (@finite_sections_impl) := @finite_sections_impl
lemma exists_basis_bc_impl (i:K →+* F) {ι:Type} (b:Module.Basis ι K L.Section):
  ∃ b':Module.Basis ι F (L.bc i).Section, ∀ j,b' j=(b j).bc i:=by
 exact ⟨L.bcBasis i b,L.bcBasis_apply i b⟩
omit [X.IsCurve] in
private lemma bc_ne {s:L.Section} (hs:s≠0) (i:K →+* F):s.bc i≠0:=
 (map_ne_zero_iff _ (L.bcSection_injective' i)).mpr hs
section Closed
variable [IsAlgClosed K]
private lemma Section.bc_count {s:L.Section} (hs:s≠0) (i:K →+* F):
  (s.bc i).zeroCount=s.zeroCount:=by
 have supp (x:X.pts K):
   X.support (f:=i) (X.bcPoint i x)=X.support x:=support_map i rfl _
 have inj:Function.Injective (X.bcPoint i):=fun x y e =>
  support_inj_rational (by rw [← supp x,← supp y,e])
 have eq:(s.bc i).zeros=s.zeros.mapDomain (X.bcPoint i):=by
  ext y
  suffices (s.bc i).order y = ↑(s.zeros.mapDomain (X.bcPoint i) y) by
   rwa [order_zeros_curve (bc_ne hs i),Nat.cast_inj] at this
  by_cases h:y∈Set.range (X.bcPoint i)
  · obtain ⟨x,rfl⟩:=h
    rw [order_bc_smooth,order_zeros_curve hs,Finsupp.mapDomain_apply_of_injective inj]
  rw [Finsupp.mapDomain_of_notMem_range _ _ h,Nat.cast_zero,order_eq_zero]
  change s.app (f:=i) y≠0
  rw [← mem_basicOpen_field,OpenSub.contains_local, ← cDiv_apply_zero hs]
  have:X.support (f:=i) y=genericPoint _:=by
   by_contra a
   obtain ⟨x,e⟩:=exists_support_nongeneric a
   exact h ⟨x,map_rational_support e.symm⟩
  rw [this,Cartier.generic_zero]
 rw [zeroCount,eq,Finsupp.sum_mapDomain_index (by simp) (by simp)]
 rfl
private lemma rationalDegree_bc [IsAlgClosed F] (L:LineBundle X) (i:K →+* F):
  (L.bc i).rationalDegree=L.rationalDegree:=by
 obtain ⟨M,s,t,h,k⟩:=L.exists_fraction_pair
 have e:=rationalDegree_section (bc_ne h i)
 change (L.bc i*M.bc i).rationalDegree=_ at e
 rw [rationalDegree_mul] at e
 rw [rationalDegree_section (bc_ne k i),Section.bc_count h,Section.bc_count k,
  ← rationalDegree_section h,rationalDegree_mul,rationalDegree_section k] at e
 exact add_right_cancel e
lemma degree_eq_rational (L:LineBundle X):
  L.degree=L.rationalDegree:=
 rationalDegree_bc L _
lemma Section.degree_eq_zeroCount_impl {s:L.Section} (h:s≠0):
  L.degree=s.zeroCount:=by
 rw [degree_eq_rational,rationalDegree_section h]
lemma Section.order_eq_zeros_impl {s:L.Section} (h:s≠0) (x:X.pts K):
  s.order x = ↑(s.zeros x):=by
 have _ := ‹IsAlgClosed K›
 exact order_zeros_curve h x
lemma Section.divides_impl {s:L.Section} (t:(L*M).Section)
  (h : ∀ x,s.order x≤t.order x):
  ∃ u:M.Section,t=s.mul u:=by
 exact divides_ac t h
end Closed
lemma degree_mul_impl (L M:LineBundle X):
  (L*M).degree=L.degree+M.degree:=by
 exact rationalDegree_mul (L.bc (algebraMap K (AlgebraicClosure K))) (M.bc _)
lemma Iso.degree_eq_impl (f:Iso L M):L.degree=M.degree:=by
 exact (f.bc (algebraMap K (AlgebraicClosure K))).rationalDegree_eq
private lemma via_closure [IsAlgClosed F] (i:K →+* F):
  ∃ j:AlgebraicClosure K →+* F,j.comp (algebraMap K (AlgebraicClosure K))=i:=by
 let:=i.toAlgebra
 exact ⟨_,(IsAlgClosed.lift (M:=F) (R:=K) (S:=AlgebraicClosure K)).comp_algebraMap⟩
lemma degree_via_ac [IsAlgClosed F] (L:LineBundle X) (i:K →+* F):
  (L.bc i).rationalDegree=L.degree:=by
 obtain ⟨j,rfl⟩:=via_closure i
 exact rationalDegree_bc (L.bc _) j
lemma degree_bc_impl (L:LineBundle X) (i:K →+* F):
  (L.bc i).degree=L.degree:=by
 exact degree_via_ac L ((algebraMap F (AlgebraicClosure F)).comp i)
open Cartier
private lemma ac_lower [IsAlgClosed K] (L:LineBundle X):
  L.degree+1-g X≤(Module.finrank K L.Section:ℤ):=by
 let s:L.RFrame:=Classical.ofNonempty
 rw [← ell_div s,degree_eq_rational,rationalDegree_eq s]
 exact rr_lower _
private lemma ac_large [IsAlgClosed K] (h:2*(g X:ℤ)-2<L.degree):
  (Module.finrank K L.Section:ℤ)=L.degree+1-g X:=by
 let s:L.RFrame:=Classical.ofNonempty
 rw [degree_eq_rational,rationalDegree_eq s] at h ⊢
 rw [← ell_div s]
 exact rr_large h
lemma exists_degree_ac [IsAlgClosed K] (n:ℤ):
  ∃ L:LineBundle X,L.degree=n:=by
 have:=infinite_points_impl (X:=X)
 let x:X.pts K:=Classical.ofNonempty
 exact ⟨(n•point x).line,by rw [degree_eq_rational,degree_line];simp⟩
private lemma ac_genus [IsAlgClosed K]:X.rationalGenus=g X:=by
 let d (L:LineBundle X):=
  (L.degree+1-Module.finrank K L.Section:ℤ).toNat
 have h (L):d L≤g X:=by
  dsimp [d]
  have:=ac_lower L
  omega
 obtain ⟨L,e⟩:=exists_degree_ac (X:=X) (2*(g X:ℤ))
 have k:g X≤d L:=by
  dsimp [d]
  rw [ac_large (by omega)]
  omega
 have:Nonempty (LineBundle X):=⟨L⟩
 exact le_antisymm (ciSup_le h) (k.trans (le_ciSup (f:=d)
  ⟨_,by rintro _ ⟨_,rfl⟩; exact h _⟩ L))
private lemma g_bc [IsAlgClosed K] [IsAlgClosed F] (i:K →+* F):g (X.bc i)=g X:=by
 obtain ⟨M,e⟩:=exists_degree_ac (X:=X) (2*((g X:ℤ)+g (X.bc i)))
 have h:=ac_large (L:=M.bc i) (by rw [degree_bc_impl];omega)
 rw [degree_bc_impl,finrank_bc',ac_large (by omega)] at h
 omega
lemma genus_ac [IsAlgClosed F] (i:K →+* F):g (X.bc i)=X.genus:=by
 obtain ⟨j,rfl⟩:=via_closure i
 rw [genus,ac_genus]
 exact g_bc (X:=X.bc _) j
lemma finrank_large_impl (h:2*(X.genus:ℤ)-2<L.degree):
  (Module.finrank K L.Section:ℤ)=L.degree+1-X.genus:=by
 let i:=algebraMap K (AlgebraicClosure K)
 rw [← genus_ac i, ← L.degree_bc_impl i] at h ⊢
 rw [← L.finrank_bc' i]
 exact ac_large h
private lemma ac_finrank_one [IsAlgClosed K]:
  Module.finrank K (1:LineBundle X).Section=1:=by
 have h:=ell_div (L:=(1:LineBundle X)) .o
 rw [div_o,ell_zero] at h
 omega
lemma finrank_one_impl:
  Module.finrank K (1:LineBundle X).Section=1:=by
 let i:=algebraMap K (AlgebraicClosure K)
 rw [← finrank_bc' _ i]
 exact ac_finrank_one (X:=X.bc i)
end LineBundle
namespace Sch
open LineBundle
namespace NatHom
end NatHom
end Sch
namespace LineBundle
end LineBundle
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory AlgebraicGeometry
open scoped PowerSeries
namespace BSD.Common
variable {K F:Type} [Field K] [Field F]
variable {X Y Z:Sch K} [X.IsCurve] [Y.IsCurve] [Z.IsCurve]
namespace Sch
lemma infinite_points [IsAlgClosed K]:Infinite (X.pts K):=by
 exact infinite_points_impl (X:=X)
lemma param_nonempty (x:X.pts K):Nonempty (X.Param x):=by
 exact param_nonempty_impl x
lemma Param.exists_bc {x:X.pts K} (p:X.Param x) (i:K →+* F):
  ∃ t:(X.bc i).Param (X.bcPoint i x),t.arc=X.bcArc i p.arc:=by
 exact Param.exists_bc_impl p i
end Sch
namespace LineBundle
variable {L M:LineBundle X}
lemma Section.order_param (s:L.Section) {x:X.pts K} (p:X.Param x)
  (e:(L.fiber p.arc).Frame):
  s.order x=(L.taylor p.arc e s).order:=by
 exact Section.order_param_impl s p e
lemma Section.order_ne_top {s:L.Section} (hs:s≠0) (x:X.pts K):
  s.order x≠⊤:=by
 exact Section.order_ne_top_impl hs x
lemma finite_sections (L:LineBundle X):FiniteDimensional K L.Section:=by
 exact finite_sections_impl L
lemma exists_basis_bc (i:K →+* F) {ι:Type} (b:Module.Basis ι K L.Section):
  ∃ b':Module.Basis ι F (L.bc i).Section, ∀ j,b' j=(b j).bc i:=by
 exact exists_basis_bc_impl i b
lemma degree_mul (L M:LineBundle X):
  (L*M).degree=L.degree+M.degree:=by
 exact degree_mul_impl L M
lemma Iso.degree_eq (f:Iso L M):L.degree=M.degree:=by
 exact Iso.degree_eq_impl f
lemma finrank_one:
  Module.finrank K (1:LineBundle X).Section=1:=by
 exact finrank_one_impl (X:=X)
lemma finrank_large (h:2*(X.genus:ℤ)-2<L.degree):
  (Module.finrank K L.Section:ℤ)=L.degree+1-X.genus:=by
 exact finrank_large_impl h
section Closed
variable [IsAlgClosed K]
lemma Section.order_eq_zeros {s:L.Section} (h:s≠0) (x:X.pts K):
  s.order x = ↑(s.zeros x):=by
 exact Section.order_eq_zeros_impl h x
lemma Section.degree_eq_zeroCount {s:L.Section} (h:s≠0):
  L.degree=s.zeroCount:=by
 exact Section.degree_eq_zeroCount_impl h
lemma Section.divides {s:L.Section} (t:(L*M).Section)
  (h : ∀ x,s.order x≤t.order x):
  ∃ u:M.Section,t=s.mul u:=by
 exact Section.divides_impl t h
end Closed
end LineBundle
namespace Sch.NatHom
end Sch.NatHom
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
open scoped PowerSeries
namespace BSD.Common
variable {K F:Type} [Field K] [Field F]
variable {X Y:Sch K} [X.IsCurve] [Y.IsCurve]
namespace Sch
noncomputable instance projection1908L25p1:BsdAux.TypeOf (@param_nonempty) := @param_nonempty
noncomputable instance projection1908L25p2:BsdAux.TypeOf (@infinite_points) := @infinite_points
abbrev Param.bc {x:X.pts K} (p:X.Param x) (i:K →+* F):
  (X.bc i).Param (X.bcPoint i x) where
 arc:=X.bcArc i p.arc
 center:=by rw [center_bcArc,p.center]
 nondeg:=by
  obtain ⟨t,ht⟩:=p.exists_bc i
  rw [← ht]
  exact t.nondeg
@[simp] theorem Param.arc_bc {x:X.pts K} (p:X.Param x) (i:K →+* F):
  (p.bc i).arc=X.bcArc i p.arc:=rfl
end Sch
namespace LineBundle
variable {L M:LineBundle X}
noncomputable instance projection1908L45p1:BsdAux.TypeOf (@finite_sections) := @finite_sections
def basisBC (i:K →+* F) {ι:Type} (b:Module.Basis ι K L.Section):
  Module.Basis ι F (L.bc i).Section:=
 (exists_basis_bc i b).choose
@[simp] theorem basisBC_apply (i:K →+* F) {ι:Type}
  (b:Module.Basis ι K L.Section) (j:ι):
  basisBC i b j=(b j).bc i:=
 (exists_basis_bc i b).choose_spec j
lemma degree_one:(1:LineBundle X).degree=0:=by
 have h:=(Iso.lid (1:LineBundle X)).degree_eq
 rw [degree_mul] at h
 linarith
lemma degree_pow (L:LineBundle X) (n:ℕ):(L^n).degree=n*L.degree:=by
 induction n with
 | zero => simp [pow_zero,degree_one]
 | succ n ih => simp [pow_succ,degree_mul,ih,add_mul]
lemma taylor_injective (L:LineBundle X) {x:X.pts K} (p:X.Param x)
  (e:(L.fiber p.arc).Frame):Function.Injective (L.taylor p.arc e):=by
 rw [injective_iff_map_eq_zero]
 intro s hs
 by_contra h
 exact s.order_ne_top h x (by rw [s.order_param p e,hs,PowerSeries.order_zero])
namespace Section
lemma order_eq_top (s:L.Section) (x:X.pts K):s.order x=⊤ ↔ s=0:=
 ⟨fun h => of_not_not fun hs => order_ne_top hs x h,by rintro rfl; simp⟩
lemma order_mul (s:L.Section) (t:M.Section) (x:X.pts K):
  (s.mul t).order x=s.order x+t.order x:=by
 let p:X.Param x:=Classical.ofNonempty
 let e:(L.fiber p.arc).Frame:=Classical.ofNonempty
 let d:(M.fiber p.arc).Frame:=Classical.ofNonempty
 rw [(s.mul t).order_param p (e.mul d),s.order_param p e,t.order_param p d,
  ← PowerSeries.order_mul]
 exact congrArg _ (e.coord_mul d (s.app _) (t.app _))
end Section
lemma repr_bc (i:K →+* F) {ι:Type} (b:Module.Basis ι K L.Section)
  (s:L.Section) (j:ι):
  (basisBC i b).repr (s.bc i) j=i (b.repr s j):=by
 classical
 have h:s∈Submodule.span K (Set.range b):=by rw [b.span_eq]; trivial
 induction h using Submodule.span_induction with
 | zero =>
   change (basisBC i b).repr 0 j=_
   simp
 | add s t _ _ hs ht =>
   change (basisBC i b).repr (s.bc i+t.bc i) j=_
   simp [hs,ht]
 | smul r s _ hs =>
   change (basisBC i b).repr (i r•s.bc i) j=_
   simp [hs]
 | mem s hs =>
   obtain ⟨k,rfl⟩:=hs
   rw [← basisBC_apply,(basisBC i b).repr_self,b.repr_self]
   simp [Finsupp.single_apply]
lemma bcSection_injective (L:LineBundle X) (i:K →+* F):
  Function.Injective (L.bcSection i):=by
 intro s t (h:s.bc i=t.bc i)
 apply (Module.finBasis K L.Section).ext_elem
 intro j
 exact i.injective (by rw [← repr_bc, ← repr_bc,h])
@[simp] theorem Section.bc_eq_zero (s:L.Section) (i:K →+* F):
  s.bc i=0 ↔ s=0:=by
 change L.bcSection i s=L.bcSection i 0 ↔ _
 exact (L.bcSection_injective i).eq_iff
lemma Section.mul_eq_zero (s:L.Section) (t:M.Section):
  s.mul t=0 ↔ s=0∨t=0:=by
 let i:=algebraMap K (AlgebraicClosure K)
 have:=Sch.infinite_points (X:=X.bc i)
 let x:(X.bc i).pts (AlgebraicClosure K):=Classical.ofNonempty
 rw [← Section.bc_eq_zero _ i, ← s.bc_eq_zero i, ← t.bc_eq_zero i]
 change (s.bc i).mul (t.bc i)=0 ↔ _
 rw [← Section.order_eq_top _ x,Section.order_mul,ENat.add_eq_top,
  Section.order_eq_top,Section.order_eq_top]
end LineBundle
variable [IsAlgClosed K]
namespace LineBundle
variable {L:LineBundle X}
lemma Section.exists_zero (s:L.Section) (h:0<L.degree):
  ∃ x:X.pts K,s.app x=0:=by
 by_cases hs:s=0
 · subst s; exact ⟨Classical.ofNonempty,rfl⟩
 by_contra! he
 have:s.zeros=0:=by
  ext x
  have hx:=Section.order_eq_zero.mpr (he x)
  rw [order_eq_zeros hs] at hx
  simpa using hx
 rw [degree_eq_zeroCount hs,zeroCount,this] at h
 simp at h
end LineBundle
namespace Sch.NatHom
end Sch.NatHom
namespace LineBundle.Section
end LineBundle.Section
namespace Sch.NatHom
end Sch.NatHom
end BSD.Common
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Adapt
open Filter Matrix Real CurveBSD.BSD.P2.Count
open scoped Classical
abbrev Label (P:Pencil) (F:Level):={x // P.Based x F}
variable {F:Level} {P:Pencil} {a:ℚ}
def labelField {E} (e:E≤F) (x:Label P F):Shire where
 L:=F
 K:=E.toIntermediateField⊔home x.val
 le:=sup_le (Level.le_iff.mp e) (home_le x.prop)
lemma finite_above (K:Type) [Field K] [NumberField K] [Places K] (p:Nat.Primes):
  Set.Finite {v:FPlace K | v.below ℚ=ratPlace p}:=
 Set.finite_coe_iff.mp (inferInstance:Finite {v:FPlace K // v.below ℚ=ratPlace p})
def targets (K:Shire) (S:Finset Nat.Primes):=
 (S.finite_toSet.biUnion (fun p _ ↦ finite_above K p)).toFinset
lemma targeted (K:Shire) {S:Finset Nat.Primes} {p} (hp:p∈S)
  (v:AbsPlace) (hv:v.base = .finite (ratPlace p)):
  Target (targets K S) v:=by
 obtain ⟨w,hw⟩:=K.finite (show ¬v.IsArch by simp [AbsPlace.IsArch,hv])
 refine ⟨w,?_,hw⟩
 rw [← K.below v,hw,Place.below_finite] at hv
 rw [targets,Set.Finite.mem_toFinset,Set.mem_iUnion₂]
 exact ⟨p,hp,Place.finite.inj hv⟩
def base (h:P.IsFull):=(prices h).choose
def coeff (h:P.IsFull):=(prices h).choose_spec.choose
lemma fixed (h:P.IsFull):Etalon P (base h) (coeff h):=
 (prices h).choose_spec.choose_spec
def quoteRate (h:P.IsFull) (x:P.Point) (a:ℚ) (y:ℝ):=
 a*P.ht x+(a*y)*((P.omegaHt x)⁺ + coeff h+1-log y)
def rate (x:P.Point) (a:ℚ) (C δ:ℝ):=a*P.ht x+δ*C*(1+P.ht x)
lemma rate_nonneg {x:P.Point} {C δ:ℝ} (ha:0≤a) (hC:0≤C) (hδ:0≤δ):
  0≤rate x a C δ:=by
 have:=P.ht_nonneg' x; unfold rate; positivity
def Markup (h:P.IsFull) (a:ℚ) (C:ℝ):=
 ∀ x, ∀ δ∈Set.Ioc (0:ℝ) 1,quoteRate h x a (δ^2)≤rate x a C δ
lemma markup (h:P.IsFull) (ha:0<a) : ∃ C,0<C∧Markup h a C:=by
 obtain ⟨B,p,b⟩:=h.omegaHt_le
 have:=(fixed h).nonneg
 refine ⟨a*(B+coeff h+2),by positivity,fun x δ hδ ↦ ?_⟩
 rw [quoteRate,rate,log_pow]
 have hl:δ * -log δ≤1-δ:=by
  have t:=mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hδ.1)) hδ.1.le
  rwa [log_inv,mul_sub,mul_inv_cancel₀ hδ.1.ne',mul_one] at t
 have u:=mul_le_of_le_one_left (posPart_nonneg (P.omegaHt x)) hδ.2
 have v:=mul_le_of_le_one_left this hδ.2
 rw [add_le_add_iff_left]
 push_cast
 rw [pow_two, ← mul_assoc,mul_assoc (_*δ),mul_comm (_:ℝ) δ, ← mul_assoc δ,mul_assoc (δ*_)]
 refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hδ.1.le (by positivity))
 linarith [b x,hδ.1,P.ht_nonneg' x,mul_nonneg this (P.ht_nonneg' x)]
structure Drum (P:Pencil) (a:ℚ) (C:ℝ) (F:Level) (σ:Scale) (S:Finset Nat.Primes) where
 full:P.IsFull
 apos:0<a
 Cpos:0<C
 markup:Markup full a C
 le:base full≤F
 many:Nontrivial (Label P F)
 D:Label P F → ℕ
 R:Label P F → ℝ
 J:Label P F → ∀ n,Square P (P.power a (σ.k n))
 pos (x):0<D x
 data (x n):Engraved x.val (coeff full) (targets (labelField le x) S) (D x) (R x) (J x n)
lemma ready (h:P.IsFull) (ha:0<a):
  ∃ C:ℝ,0<C ∧ ∀ᶠ F in atTop, ∀ σ S,Nonempty (Drum P a C F σ S):=by
 obtain ⟨x,y,ne⟩:=exists_pair_ne P.Point
 obtain ⟨C,p,m⟩:=markup h ha
 refine ⟨C,p,?_⟩
 filter_upwards [eventually_ge_atTop (base h),P.eventually_based x,P.eventually_based y]
  with F le hx hy σ S
 choose D R pos get using fun z:Label P F ↦
  (fixed h).engrave (labelField le z) (targets _ S)
 choose J data using fun z n ↦ get z z.val le_rfl (P.power a (σ.k n))
 refine ⟨⟨h,ha,p,m,le,?_,D,R,J,pos,data⟩⟩
 exact ⟨⟨⟨x,hx⟩,⟨y,hy⟩,fun e ↦ ne (congrArg Subtype.val e)⟩⟩
namespace Drum
variable {σ:Scale} {C:ℝ} {S:Finset Nat.Primes} (d:Drum P a C F σ S)
def reel:Reel where
 a:=a
 Label:=Label P F
 many:=d.many
 A n:=P.HMon (P.power a (σ.k n))
 order _:=Fintype.equivFin _
 J:=d.J
lemma defined (x n):Defined F.toIntermediateField (d.J x n):=
 fun i j ↦ (labelField d.le x).le ((d.data x n).aboveData i j)
lemma unit (x n) {p} (hp:p∈S) (v:AbsPlace) (hv:v.base = .finite (ratPlace p)):
  v.abs (d.J x n).det=1:=(d.data x n).unit v (targeted _ hp v hv)
lemma unimodular {p} (hp:p∈S):d.reel.Unimodular σ p:=
 fun x ↦ .of_forall (fun n ↦ d.unit x n hp)
lemma room {t:ℝ} (ht:t<a):
  ∀ᶠ n in σ.f,σ.k n*t+(P.jetCost:ℝ)≤P.power a (σ.k n)*(P.deg:ℝ):=by
 filter_upwards [(tendsto_natCast_atTop_atTop.comp σ.k_top).eventually
  (eventually_ge_atTop ((P.jetCost+(P.deg:ℝ))/(a-t)))]
  with n hn
 rw [Function.comp_apply,div_le_iff₀ (sub_pos.mpr ht)] at hn
 linarith [P.power_lower a (σ.k n)]
lemma safe {t:ℝ} (ht:t<a):
  ∀ᶠ n in σ.f, ⌊(σ.k n:ℝ)*t⌋₊ ≤ throughRows P (P.power a (σ.k n)):=by
 filter_upwards [room ht] with n hn
 unfold throughRows
 by_cases u:(σ.k n:ℝ)*t<0
 · simp [Nat.floor_of_nonpos u.le]
 · exact Nat.le_sub_of_add_le (by
    exact_mod_cast (add_le_add (Nat.floor_le (le_of_not_gt u)) le_rfl).trans hn)
lemma picked (x:Label P F) {δ y:ℝ} (hδ:δ∈Set.Ioc (0:ℝ) 1) (hy:y≤δ∨δ=1):
  ∀ᶠ n in σ.f, ∀ i,d.reel.Pick σ y (n:=n) i →
   (rung x.val i:ℝ)≤σ.k n*(a*δ):=by
 rcases hδ.2.eq_or_lt with rfl | lt
 · simp only [mul_one]
   exact .of_forall (fun n i _ ↦ calc
    _≤(P.power a (σ.k n):ℝ)*P.deg:=by exact_mod_cast (hit_rung _ _).le
    _≤_:=(P.power_upper d.apos.le _).trans_eq (mul_comm ..))
 have le:=hy.resolve_right lt.ne
 have ha:0<(a:ℝ):=by exact_mod_cast d.apos
 filter_upwards [safe (mul_lt_of_lt_one_right ha lt)] with n hn i pick
 have hi:index i < ⌊(σ.k n:ℝ)*((a:ℝ)*δ)⌋₊ :=
  lt_of_lt_of_le (pick.resolve_left (le.trans_lt lt).not_ge)
   (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left le ha.le) (Nat.cast_nonneg _)))
 rw [rung_eq d.full _ _ (hi.trans_le hn)]
 exact (Nat.cast_le.mpr hi.le).trans (Nat.floor_le (by have:=hδ.1; positivity))
lemma rank_overhead (ha:0<a) (R ε:ℝ) (hε:0<ε):
  ∀ᶠ n in σ.f,2*logRank P (P.power a (σ.k n))+R≤σ.k n*ε:=by
 obtain ⟨b,hb⟩:=exists_nat_gt (a:ℝ)
 have sl:Slow σ (fun n ↦ Fintype.card (P.HMon (P.power a (σ.k n)))):=by
  refine ((Slow.const σ b).mul σ.slow_k).mono ?_
  filter_upwards [(P.tendsto_card_hMon ha.le σ.k_top).eventually_le_const hb]
   with n hn
  rw [div_le_iff₀ (by exact_mod_cast σ.k_pos n)] at hn
  exact_mod_cast hn
 have t:=((Slow.iff_tendsto.mp sl).const_mul 2).add
  ((tendsto_const_nhds (x:=R)).div_atTop σ.k_real)
 filter_upwards [t.eventually_le_const (show _<ε by simpa)] with n hn
 rw [← mul_div_assoc, ← add_div,div_le_iff₀ (by exact_mod_cast σ.k_pos n),
  mul_comm ε] at hn
 exact hn
lemma principal_le (x:Label P F) {δ:ℝ} (Pδ:0≤δ) (k:ℕ):
  principal x.val (coeff d.full) (P.power a k) (k*(a*δ)) δ ≤
  k*quoteRate d.full x.val a δ:=by
 have b:=P.power_upper d.apos.le k
 have le:=(le_mul_of_one_le_right (Nat.cast_nonneg _)
  (show (1:ℝ)≤P.deg by exact_mod_cast P.deg_pos)).trans b
 rw [principal,quoteRate]
 linarith [mul_le_mul_of_nonneg_right b (P.ht_nonneg' x.val),mul_le_mul_of_nonneg_right le Pδ]
lemma costs_exact (x:Label P F) (y) {δ:ℝ} (hδ:δ∈Set.Ioc (0:ℝ) 1) (hy:y≤δ∨δ=1):
  d.reel.Costs σ F x y (quoteRate d.full x.val a δ):=by
 let M:=d.reel.head σ x y
 have whole (n i j) (v:AbsPlace) (hv : ¬v.IsArch):v.abs (M n i j)≤1:=by
  unfold M Reel.head; rw [of_apply]
  split
  · exact (d.data x n).whole v hv i j
  · simp
 refine ⟨⟨.of_forall (fun n z ↦ ?_), ?_,⟨{.infinite ratInf},.of_forall (fun n z w hw ↦
  whole _ _ _ _ (by simpa [AbsPlace.IsArch] using hw))⟩⟩,
  .of_forall (fun n i j ↦ isIntegral_of_abs_le_one (whole n i j))⟩
 · change M n _ _∈_
   unfold M Reel.head; rw [of_apply]
   split
   · exact d.defined ..
   · simp
 intro v ε hε
 rw [Pole.smul_apply,Pole.H_inl]
 split
 · rw [mul_one]
   filter_upwards [d.picked x hδ hy,rank_overhead (P:=P) d.apos (d.R x) ε hε] with n hn he z
   change v.abs (M n z.1 z.2)≤_
   unfold M Reel.head; rw [of_apply]
   split
   · rename_i hv hp
     refine ((d.data x n).price _ _ v hv _ (hn _ hp) δ hδ).trans (exp_le_exp.mpr ?_)
     linarith [d.principal_le x hδ.1.le (σ.k n)]
   · rw [map_zero]
     exact (σ.rad_pos ..).le
 · rename_i hv
   rw [mul_zero,zero_add]
   filter_upwards [σ.le_rad hε 1] with n hn z
   exact (whole _ _ _ _ hv).trans hn
lemma costs (x:Label P F) (y) {δ:ℝ} (hδ:δ∈Set.Ioc (0:ℝ) 1)
  (hy:y≤δ^2∨δ=1):
  d.reel.Costs σ F x y (rate x.val a C δ):=
 Allowed.mono (d.costs_exact x y ⟨pow_pos hδ.1 _,pow_le_one₀ hδ.1.le hδ.2⟩
  (hy.imp_right (fun h ↦ by rw [h,one_pow]))) (d.markup x.val _ hδ)
lemma costs_all (x:Label P F) (y):
  d.reel.Costs σ F x y (rate x.val a C 1):=
 d.costs x y ⟨zero_lt_one,le_rfl⟩ (.inr rfl)
lemma good:d.reel.Good σ F where
 pos:=by change (0:ℝ)<a; exact_mod_cast d.apos
 card:=P.tendsto_card_hMon d.apos.le σ.k_top
 allow x:=by
  refine ⟨_,rate_nonneg (x:=x.val) d.apos.le d.Cpos.le zero_le_one, ?_⟩
  rw [show d.reel.J x=d.reel.head σ x 1 by ext; simp [Reel.head,Reel.Pick]]
  exact d.costs_all x 1
 unit x := .of_forall (fun n ↦ (d.data x n).ne)
 free {ι} _ x y hx hy lt:=by
  have ha:(0:ℝ)<a:=by exact_mod_cast d.apos
  have sm (i):y i<1:=
   lt_of_le_of_lt (Finset.single_le_sum (f:=y) (fun j _ ↦ hy j) (Finset.mem_univ i)) lt
  filter_upwards [room (P:=P) (mul_lt_of_lt_one_right ha lt)] with n bound z
  let r (i:ι) := ⌊(σ.k n:ℝ)*((a:ℝ)*y i)⌋₊
  have cap : ∑ i,r i+P.jetCost≤P.power a (σ.k n)*P.deg:=by
   have h : ∑ i,(r i:ℝ)≤(σ.k n:ℝ)*((a:ℝ)*∑ i,y i):=by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Nat.floor_le (by have:0≤y i:=hy i; positivity)
   exact_mod_cast (add_le_add h le_rfl).trans bound
  obtain ⟨c,hc⟩:=interpolate d.full (Subtype.val_injective.comp hx)
   (fun i ↦ (d.data (x i) n).toFlag) r cap z
  exact ⟨c,fun i j hj ↦ hc _ _ (hj.resolve_left (sm i).not_ge)⟩
end CurveBSD.BSD.P2.Primary.Adapt.Drum
end
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology CAT SharedCat MeasureTheory P2
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
variable [CAT0 X] [Zero X] [IsCone X] [Based X] [CompleteSpace X]
private lemma tendsto_size (x:X) {l:Filter ℝ} [l.IsCountablyGenerated]
  {S:Set ℝ} (mS:MeasurableSet S) (h : ∀ a, ∀ᶠ t in l,t≤a ↔ a∈S):
  Tendsto (fun t => size (threshold t x)) l (𝓝 ((disp 0 x).real S)):=by
 have k:Tendsto (fun t => ∫ a,(Ici t).indicator (fun _ => (1:ℝ)) a ∂disp 0 x)
   l (𝓝 (∫ a,S.indicator (fun _ => (1:ℝ)) a ∂disp 0 x)):=by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
   (Eventually.of_forall fun t => aestronglyMeasurable_const.indicator measurableSet_Ici)
   (Eventually.of_forall fun t => Eventually.of_forall fun a => ?_) (integrable_const _)
   (Eventually.of_forall fun a => tendsto_const_nhds.congr' ?_)
  · simp [indicator]; split <;> norm_num
  · exact (h a).mono fun t ht => by
     dsimp only
     by_cases hy:a∈S
     · rw [indicator_of_mem hy,indicator_of_mem (mem_Ici.mpr (ht.mpr hy))]
     · rw [indicator_of_notMem hy,indicator_of_notMem (mt (mem_Ici.trans ht).mp hy)]
 simpa only [size_threshold,integral_indicator_const _ measurableSet_Ici,
  integral_indicator_const _ mS,smul_eq_mul,mul_one] using k
lemma valid_threshold (x:X):Score.Valid (fun t => threshold t x):=by
 refine Score.valid_of_limits (antitone_threshold x) ?_ ?_ ?_
 · intro a
   have h:Tendsto (fun t => size (threshold t x)) (𝓝[<] a) (𝓝 (size (threshold a x))):=by
    rw [size_threshold]
    refine tendsto_size x measurableSet_Ici (fun b => ?_)
    simp only [mem_Ici]
    rcases lt_or_ge b a with h|h
    · exact (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds h)).mono
       fun _ ht => iff_of_false ht.not_ge h.not_ge
    · exact (eventually_mem_nhdsWithin).mono fun _ ht => iff_of_true ((mem_Iio.mp ht).le.trans h) h
   have k:=h.sub_const (size (threshold a x))
   rw [sub_self] at k
   exact tendsto_iff_dist_tendsto_zero.mpr (k.congr' (eventually_mem_nhdsWithin.mono
    fun _ ht => (dist_eq_size_sub (antitone_threshold x (mem_Iio.mp ht).le)).symm))
 · rw [tendsto_iff_dist_tendsto_zero]
   have h:=tendsto_size x MeasurableSet.univ (l:=atBot)
    (fun a => by simpa using eventually_le_atBot a)
   simpa [dist_comm _ ⊤,dist_eq_size_sub le_top] using h.const_sub (mass X)
 · rw [tendsto_iff_dist_tendsto_zero]
   simpa using tendsto_size x MeasurableSet.empty (l:=atTop)
    (fun a => by simpa using eventually_gt_atTop a)
def score (x:X):Score (Inds X):=Score.ofValid _ (valid_threshold x)
lemma level_score (x:X) (t:ℝ):(score x).level t=threshold t x:=rfl
@[simp] theorem score_zero:score (0:X)=0:=Score.ext threshold_zero
lemma score_mono:Monotone (score (X:=X)):=
 fun _ _ h _ => threshold_mono le_rfl h
@[simp] theorem score_shift (t:ℝ) (x:X):
  score (shift t x)=(score x).shift t:=
 Score.ext fun a => threshold_shift a t x
lemma score_scalar (t:ℝ):score (shift t (0:X))=Score.const t:=by simp
@[simp] theorem score_scale (t:ℝ) (x:X):
  score (scale t x)=(score x).scale t:=by
 rcases lt_or_ge 0 t with h|h
 · exact Score.ext fun a => by rw [Score.level_scale _ h]; exact threshold_scale _ h _
 · rw [scale_nonpos h,Score.scale_of_nonpos _ h,score_zero]
@[simp] theorem score_ind (u:Inds X):score u.val=Score.ind u:=
 Score.ext (threshold_ind u)
@[simp] theorem law_score (x:X):(score x).law=disp 0 x:=
 Score.ext_real_Ici fun _ => by rw [Score.law_Ici,level_score,size_threshold]
@[simp] theorem score_l2 (x:X):(score x).L2:=by
 rw [Score.L2,law_score]
 exact disp_memLp ..
@[simp] theorem score_l1 (x:X):(score x).L1:=(score_l2 x).l1
@[simp] theorem trace_score (x:X):(score x).trace=vol x:=by
 rw [Score.trace,law_score,disp_zero_mean]
variable [Tight X]
@[simp] theorem score_inf (x y:X):score (x⊓y)=score x⊓score y:=
 Score.ext fun _ => threshold_inf ..
@[simp] theorem score_sup (x y:X):score (x⊔y)=score x⊔score y:=
 Score.ext fun _ => threshold_sup ..
@[simp] theorem excess_score (x y:X) (t:ℝ):
  (score x).excess (score y) t=gap x (shift t y):=by
 rw [Score.excess, ← score_shift, ← score_sup,trace_score,trace_score,gap]
lemma disp_eq_pair' (x y:X):
  disp y x=((score x).pair (score y)).map (fun p => p.1-p.2):=
 disp_eq_map (((score_l1 x).fst _).sub ((score_l1 y).snd _))
  (fun t => (Score.excess_pair (score_l1 x) (score_l1 y) t).symm.trans (excess_score x y t))
@[simp] theorem d₂_score (x y:X):(score x).d₂ (score y)=dist x y:=by
 rw [← sq_eq_sq₀ (Score.d₂_nonneg ..) dist_nonneg,Score.d₂_sq,dist_comm,
  ← (near y x).disp_sq,disp_eq_pair',integral_map (by fun_prop) (by fun_prop)]
lemma score_injective:Function.Injective (score (X:=X)):=by
 intro x y h
 rw [← dist_eq_zero, ← d₂_score,h,Score.d₂_self]
@[simp] theorem score_inj:score x=score y ↔ x=y:=score_injective.eq_iff
@[simp] theorem score_le_score : score x ≤ score y ↔ x ≤ y := by
 rw [← inf_eq_left, ← score_inf,score_inj,inf_eq_left]
@[simp] theorem score_nonneg : 0 ≤ score x ↔ 0 ≤ x := by rw [← score_zero,score_le_score]
@[simp] theorem score_nonpos:score x≤0 ↔ x≤0:=by rw [← score_zero,score_le_score]
@[simp] theorem score_eq_zero:score x=0 ↔ x=0:=by rw [← score_zero,score_inj]
@[simp] theorem score_le_const : score x ≤ Score.const t ↔ x ≤ shift t 0 := by
 rw [← score_scalar,score_le_score]
@[simp] theorem const_le_score : Score.const t ≤ score x ↔ shift t 0 ≤ x := by
 rw [← score_scalar,score_le_score]
@[simp] theorem bounded_score:(score x).Bounded ↔ Bound 0 x:=by
 simp only [Score.Bounded,score_le_const,const_le_score]
 exact ⟨by rintro ⟨_,_,h,k⟩; exact Bound.of_window h k,
  by rintro ⟨_,-,h,k⟩; exact ⟨_,_,h,k⟩⟩
lemma inner_self_score (x:X):(score x).inner (score x)=dist 0 x^2:=by
 rw [Score.inner_self,law_score,(near 0 x).disp_sq]
@[simp] theorem inner_score (x y:X):(score x).inner (score y)=pair x y:=by
 have h:=Score.d₂_sq_inner (score_l2 x) (score_l2 y)
 rw [d₂_score,inner_self_score,inner_self_score] at h
 unfold pair
 linarith only [h]
@[simp] theorem deg_score (x:X) (u:Inds X):
  (score x).deg u=pair x u.val:=by
 rw [← Score.inner_ind (score_l2 x), ← score_ind,inner_score]
@[simp] theorem score_plus (x y:X):score (plus x y)=score x+score y:=by
 symm
 rw [Score.add_eq_iff_inner (score_l2 x) (score_l2 y) (score_l2 _)]
 simp only [inner_score,pair_self,dist_zero_plus_sq,pair_plus_same]
 rw [plus_comm,pair_plus_same,CAT.pair_comm y x]
 exact le_of_eq (by ring)
lemma score_mix (ht:t∈Icc (0:ℝ) 1) (x y:X):
  score (mix t x y)=(score x).scale (1-t)+(score y).scale t:=by
 rw [mix_eq_plus ht,score_plus,score_scale,score_scale]
variable {f:Score (Inds X)}
lemma lipschitz_d₂_score (hf:f.L2):
  LipschitzWith 1 (fun x => (score x).d₂ f):=by
 refine LipschitzWith.of_dist_le_mul fun x y => ?_
 rw [Real.dist_eq,abs_sub_le_iff,NNReal.coe_one,one_mul]
 constructor
 · rw [sub_le_iff_le_add, ← d₂_score]
   exact Score.d₂_triangle (score_l2 _) (score_l2 _) hf
 · rw [sub_le_iff_le_add,dist_comm, ← d₂_score]
   exact Score.d₂_triangle (score_l2 _) (score_l2 _) hf
private lemma exists_proj (hf:f.L2):
  ∃ z, ∀ x,(score z).d₂ f^2+dist z x^2≤(score x).d₂ f^2:=
 exists_strong_min ((lipschitz_d₂_score hf).continuous.pow 2)
  ⟨0,by rintro _ ⟨_,rfl⟩; exact sq_nonneg _⟩ fun x y t ht => by
   simpa only [score_mix ht,d₂_score] using Score.cat (score_l2 x) (score_l2 y) hf ht
lemma exists_score (hf:f.L2) : ∃ x:X,score x=f:=by
 obtain ⟨z,hz⟩:=exists_proj hf
 let g:=score z
 have hg:=score_l2 z
 have hp (x):
   f.inner (score x)-g.inner (score x)≤f.inner g-g.inner g:=by
  have h:=hz x
  rw [← d₂_score,Score.d₂_comm (score z) f,Score.d₂_comm (score x) f,
   Score.d₂_sq_inner hf hg,Score.d₂_sq_inner hg (score_l2 _),
   Score.d₂_sq_inner hf (score_l2 _)] at h
  unfold g
  linarith only [h]
 have he:f.inner g-g.inner g=0:=by
  apply le_antisymm
  · have h:=hp (scale 2 z)
    rw [score_scale,Score.inner_scale _ _ (by norm_num),
     Score.inner_scale _ _ (by norm_num)] at h
    change 2*f.inner g-2*g.inner g≤_ at h
    linarith only [h]
  · simpa only [score_zero,Score.inner_zero,sub_self] using hp 0
 have hi (x):f.inner (score x)≤g.inner (score x):=
  sub_nonpos.mp ((hp x).trans_eq he)
 have hd (u:Inds X):f.deg u≤g.deg u:=by
  rw [← Score.inner_ind hf, ← Score.inner_ind hg, ← score_ind]
  exact hi _
 have ht:f.trace=g.trace:=by
  apply le_antisymm
  · simpa only [Score.deg_top] using hd ⊤
  · simpa using hi (shift (-1) 0)
 have hh:f.inner f≤g.inner f:=by
  rw [Score.inner_layer hf hf,Score.inner_layer hg hf]
  refine integral_mono (hf.integrable_layer hf) (hg.integrable_layer hf) fun t => ?_
  exact sub_le_sub (hd _) (by rw [ht])
 suffices f=g from ⟨z,this.symm⟩
 refine Score.eq_of_inner hf hg ?_
 linarith only [he,hh,Score.inner_comm f g]
def scoreEquiv (X:Type*) [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [CAT0 X]
  [Zero X] [IsCone X] [Based X] [CompleteSpace X] [Tight X]:
  X ≃o {f:Score (Inds X) // f.L2} where
 toFun x:=⟨score x,score_l2 x⟩
 invFun f:=(exists_score f.property).choose
 left_inv x:=score_injective (exists_score (score_l2 x)).choose_spec
 right_inv f:=Subtype.ext (exists_score f.property).choose_spec
 map_rel_iff':=score_le_score
@[simp] lemma scoreEquiv_apply (x:X):
  scoreEquiv X x=⟨score x,score_l2 x⟩:=rfl
@[simp] lemma score_symm (f:{f:Score (Inds X) // f.L2}):
  score ((scoreEquiv X).symm f)=f.val:=
 congrArg Subtype.val ((scoreEquiv X).apply_symm_apply f)
end CurveBSD.BSD.H2
end
namespace CurveBSD.BSD.H.Restrict.Body
section
open SharedCat CAT P2
open H2 hiding score
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ} (A:Body X wt)
def cuts:X ≃o Inds A.C:=
 OrderIso.ofSurjective
  (OrderEmbedding.ofMapLEIff (fun x => ⟨A.χ x,A.χ_ind x⟩) (fun _ _ => A.χ_le))
  (fun u =>
   let ⟨x,h⟩:=A.χ_onto u.isInd
   ⟨x,Inds.ext h⟩)
@[simp] theorem val_cuts (x):(A.cuts x).val=A.χ x:=rfl
@[simp] theorem size_cuts (x):size (A.cuts x)=size x:=A.χ_vol x
@[simp] theorem size_rev (u):size (A.cuts.symm u)=size u:=by
 simpa using (A.size_cuts (A.cuts.symm u)).symm
@[simp] theorem χ_rev (u):A.χ (A.cuts.symm u)=u.val:=by
 rw [← A.val_cuts,A.cuts.apply_symm_apply]
@[simp] theorem dist_cuts (x y):dist (A.cuts x) (A.cuts y)=dist x y:=by
 rw [LengthLattice.dist_eq, ← map_sup, ← map_inf,
  size_cuts,size_cuts, ← LengthLattice.dist_eq]
lemma continuous_χ:Continuous A.χ:=
 Inds.continuous_val.comp (isometry_iff_dist_eq.mpr A.dist_cuts).continuous
include A in
lemma cut_complete:CompleteSpace X:=
 IsometryEquiv.completeSpace
  ⟨A.cuts.toEquiv,isometry_iff_dist_eq.mpr A.dist_cuts⟩
@[simp] theorem mass_eq:mass A.C=size (⊤:X):=by simpa using A.size_cuts ⊤
@[simp] theorem χ_bot:A.χ ⊥=0:=by
 rw [← A.val_cuts,map_bot,Inds.val_bot]
@[simp] theorem χ_top:A.χ ⊤=shift 1 0:=by
 rw [← A.val_cuts,map_top,Inds.val_top]
@[simp] theorem χ_inf (x y):A.χ (x⊓y)=A.χ x⊓A.χ y:=by
 rw [← A.val_cuts,map_inf,Inds.val_inf,A.val_cuts,A.val_cuts]
@[simp] theorem χ_sup (x y):A.χ (x⊔y)=A.χ x⊔A.χ y:=by
 rw [← A.val_cuts,map_sup,Inds.val_sup,A.val_cuts,A.val_cuts]
def score (c:A.C):Score X:=
 (H2.score c).map A.cuts.symm (.of_orderIso _)
@[simp] theorem cuts_level (c) (t):
  A.cuts ((A.score c).level t)=threshold t c:=A.cuts.apply_symm_apply _
lemma χ_level (c) (t):A.χ ((A.score c).level t)=(threshold t c).val:=by
 rw [← A.val_cuts,A.cuts_level]
@[simp] theorem score_le {c d}:A.score c≤A.score d ↔ c≤d:=by
 simpa only [score,Score.le_def,Score.level_map,
  OrderIso.le_iff_le] using (score_le_score (x:=c) (y:=d))
lemma score_injective:Function.Injective A.score:=
 fun _ _ h => (A.score_le.mp h.le).antisymm (A.score_le.mp h.ge)
@[simp] theorem score_eq {c d}:A.score c=A.score d ↔ c=d:=A.score_injective.eq_iff
@[simp] theorem score_zero:A.score 0=0:=by simp [score]
@[simp] theorem score_shift (t:ℝ) (c):A.score (shift t c)=(A.score c).shift t:=by
 simp [score]
@[simp] theorem score_scale (t:ℝ) (c):A.score (scale t c)=(A.score c).scale t:=by
 simp [score]
lemma score_const (t:ℝ):A.score (shift t 0)=Score.const t:=by simp
@[simp] theorem score_nonneg {c}:0≤A.score c ↔ 0≤c:=by rw [← A.score_zero,score_le]
@[simp] theorem score_nonpos {c}:A.score c≤0 ↔ c≤0:=by rw [← A.score_zero,score_le]
@[simp] theorem score_le_const {c t} : A.score c ≤ Score.const t ↔ c ≤ shift t 0 := by
 rw [← A.score_const,score_le]
@[simp] theorem const_le_score {c t}:Score.const t≤A.score c ↔ shift t 0≤c:=by
 rw [← A.score_const,score_le]
@[simp] theorem bounded_score {c}:(A.score c).Bounded ↔ Bound 0 c:=by
 rw [← H2.bounded_score]
 simp [Score.Bounded]
@[simp] theorem score_χ (x):A.score (A.χ x)=Score.ind x:=by
 rw [score, ← A.val_cuts,score_ind,Score.map_ind,A.cuts.symm_apply_apply]
variable [CompleteSpace X]
@[simp] theorem score_inf (c d):A.score (c⊓d)=A.score c⊓A.score d:=by
 rw [score,H2.score_inf]
 exact Score.map_inf_of _ _ _ _ (map_inf _)
@[simp] theorem score_sup (c d):A.score (c⊔d)=A.score c⊔A.score d:=by
 rw [score,H2.score_sup]
 exact Score.map_sup_of _ _ _ _ (map_sup _)
@[simp] theorem score_plus (c d):A.score (plus c d)=A.score c+A.score d:=by
 rw [score,H2.score_plus]
 exact Score.map_add_of _ _ _ _ (map_inf _) (map_sup _)
@[simp] theorem law_score (c):(A.score c).law=disp 0 c:=by
 rw [← H2.law_score]
 exact Score.ext_real_Ici fun a => by simp [score, -H2.law_score]
lemma pair_score (c d):
  (A.score c).pair (A.score d)=(H2.score c).pair (H2.score d):=
 Score.ext_real_rect fun a b => by
  rw [Score.pair_rect,Score.pair_rect,score,score,Score.level_map,Score.level_map,
   ← map_inf,A.size_rev]
@[simp] theorem inner_score (c d):(A.score c).inner (A.score d)=pair c d:=by
 rw [← H2.inner_score]
 rw [Score.inner,A.pair_score]; rfl
@[simp] theorem score_l2 (c):(A.score c).L2:=by
 rw [Score.L2,A.law_score]
 exact disp_memLp ..
@[simp] theorem score_l1 (c):(A.score c).L1:=(A.score_l2 c).l1
@[simp] theorem trace_score (c):(A.score c).trace=vol c:=by
 rw [Score.trace,A.law_score,disp_zero_mean]
@[simp] theorem d₂_score (c d):(A.score c).d₂ (A.score d)=dist c d:=by
 rw [← H2.d₂_score,Score.d₂,A.pair_score]; rfl
@[simp] theorem deg_score (c x):(A.score c).deg x=pair c (A.χ x):=by
 rw [← A.inner_score,A.score_χ,Score.inner_ind (A.score_l2 _)]
lemma exists_score {f:Score X} (hf:f.L2) : ∃ c,A.score c=f:=by
 let g:=f.map A.cuts (.of_orderIso _)
 have hg:g.law=f.law:=Score.ext_real_Ici fun a => by simp [g]
 obtain ⟨c,hc⟩:=H2.exists_score (f:=g) (by rwa [Score.L2,hg])
 refine ⟨c,Score.ext fun a => ?_⟩
 simp [score,hc,g]
def point:Score X → A.C:=Function.invFun A.score
omit [CompleteSpace X] in
@[simp] theorem point_score (c):A.point (A.score c)=c:=
 Function.leftInverse_invFun A.score_injective c
variable {f g:Score X}
lemma score_point (hf:f.L2):A.score (A.point f)=f:=
 Function.invFun_eq (A.exists_score hf)
lemma point_add (hf:f.L2) (hg:g.L2):
  A.point (f+g)=plus (A.point f) (A.point g):=by
 obtain ⟨c,rfl⟩:=A.exists_score hf
 obtain ⟨d,rfl⟩:=A.exists_score hg
 rw [← A.score_plus]
 simp only [point_score]
lemma point_scale (hf:f.L2) (t):A.point (f.scale t)=scale t (A.point f):=by
 obtain ⟨c,rfl⟩:=A.exists_score hf
 rw [← A.score_scale,A.point_score,A.point_score]
lemma vol_point (hf:f.L2):vol (A.point f)=f.trace:=by
 rw [← A.trace_score,A.score_point hf]
lemma norm_sq_point (hf:f.L2):dist 0 (A.point f)^2=f.inner f:=by
 rw [← pair_self, ← A.inner_score,A.score_point hf]
lemma bound_point (hf:f.Bounded):Bound 0 (A.point f):=by
 rwa [← A.bounded_score,A.score_point hf.l2]
omit [CompleteSpace X] in
@[simp] theorem point_ind (x):A.point (Score.ind x)=A.χ x:=by
 rw [← A.score_χ,A.point_score]
omit [CompleteSpace X] in
@[simp] theorem point_zero:A.point 0=0:=by rw [← A.score_zero,A.point_score]
end
section
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
@[simp] theorem cost_bot:A.cost ⊥=0:=by simp [cost,A.ar.zero]
@[simp] theorem cost_top:A.cost ⊤=0:=by simp [cost,A.ar.map_shift,A.ar.zero]
lemma cost_nonneg (x):0≤A.cost x:=A.ar.nonneg _
lemma cost_submod (x y):A.cost (x⊓y)+A.cost (x⊔y)≤A.cost x+A.cost y:=by
 simp only [cost,A.χ_inf,A.χ_sup]
 exact A.ar.isExpense.submod _ _
lemma χ_nonneg (x):0≤A.χ x:=(A.χ_ind x).nonneg
@[simp] theorem gap_χ (x y):gap (A.χ x) (A.χ y)=dirDist x y:=by
 rw [gap_inf, ← A.χ_inf,A.χ_vol,A.χ_vol]; rfl
variable (v:V) {s t:ℝ}
lemma vol_red (ht:0≤t) (x):vol (A.red v t x)=t*size x:=by
 simp [red,vol_scale ht]
@[simp] theorem red_bot (t):A.red v t ⊥=0:=by simp [red]
lemma red_top (ht:0≤t):A.red v t ⊤=shift t 0:=by simp [red,scale_shift ht]
lemma red_mono (t):Monotone (A.red v t):=
 fun _ _ h => (A.R v).monotone (scale_mono t (A.χ_le.mpr h))
lemma red_duration (h:s≤t) (x):A.red v s x≤A.red v t x:=
 (A.R v).monotone (scale_mono_nonneg (A.χ_nonneg x) h)
lemma red_nonneg (t x):0≤A.red v t x:=by
 simpa using A.red_mono v t (bot_le (a:=x))
theorem red_le (ht : 0 ≤ t) (x) : A.red v t x ≤ shift t 0 := by
 rw [← A.red_top v ht]; exact A.red_mono v t le_top
@[simp] theorem mass_L:mass (A.L v)=size (⊤:X):=
 (A.R v).mass_eq.trans A.mass_eq
lemma gap_red (ht:0≤t) (x y):
  gap (A.red v t x) (A.red v t y)≤t*dirDist x y:=by
 rw [← A.gap_χ, ← gap_scale_scale ht]
 exact (A.R v).gap_le _ _
def charge₁ (x:X) (z:Score X):ℝ:=
 (A.R v).J (A.χ x) (A.R v (A.point z))
def charge (S:Finset V) (x:X) (z:Score X):ℝ:=
 ∑ v∈S,wt v*A.charge₁ v x z
variable (S:Finset V)
@[simp] theorem charge₁_zero (x):A.charge₁ v x 0=0:=by simp [charge₁]
@[simp] theorem charge₁_bot (z):A.charge₁ v ⊥ z=0:=by simp [charge₁]
@[simp] theorem charge_zero (x):A.charge S x 0=0:=by simp [charge]
@[simp] theorem charge_bot (z):A.charge S ⊥ z=0:=by simp [charge]
@[simp] theorem charge_empty (x z):A.charge ∅ x z=0:=Finset.sum_empty
variable [CompleteSpace X] {z:Score X}
lemma charge₁_top (hz:z.L2):A.charge₁ v ⊤ z=z.trace:=by
 simp [charge₁,Solar.J_shift_left,A.vol_point hz]
lemma charge_top (hz:z.L2):
  A.charge S ⊤ z=(∑ v∈S,wt v)*z.trace:=by
 simp only [charge,A.charge₁_top _ hz,Finset.sum_mul]
lemma deg_le_charge₁ (hz:z.L2) (x):z.deg x≤A.charge₁ v x z:=by
 obtain ⟨c,rfl⟩:=A.exists_score hz
 rw [A.deg_score,pair_comm,charge₁,A.point_score]
 exact (A.R v).pair_le_map _ _
end
end CurveBSD.BSD.H.Restrict.Body
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory
open Filter Filter Topology
namespace BSD.H2.Raw
open CAT SharedCat
variable {G:Rig} {A B C:G} {X:Raw G}
section Any
private lemma ind_char (x:X.pt A):
  IsInd x ↔ 0 ≤ x ∧ x ≤ shift 1 0 ∧ dist 0 x ^ 2 = vol x :=
 ⟨fun h => ⟨h.nonneg,h.le,h.dist_sq⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
@[simp] lemma isInd_act (e:A ≅ B) (x:X.pt A):IsInd ((Device.act _ e x)) ↔ IsInd x:=by
 rw [ind_char,ind_char, ← X.act_zero e, ← X.act_shift]
 simp only [act_le_iff,Device.dist_act,vol_act]
@[simp] lemma isInd_ten_zero (B:G) (x:X.pt A):
  IsInd ((Device.ten _ x (0:X.pt B))) ↔ IsInd x:=by
 rw [ind_char,ind_char, ← X.ten_zero_zero A B, ← X.shift_ten]
 simp only [ten_le_right,Device.dist_ten_right,vol_ten,vol_zero,add_zero]
@[simp] lemma isInd_zero_ten (A:G) (y:X.pt B):
  IsInd ((Device.ten _ (0:X.pt A) y)) ↔ IsInd y:=by
 rw [← isInd_act (β_ _ _),Device.act_braid,isInd_ten_zero]
@[simp] lemma isInd_blk (s:SumFrame A B C) (x:X.pt A) (y:X.pt B):
  IsInd (Raw.blk _ s x y) ↔ IsInd x∧IsInd y:=by
 rw [ind_char,ind_char,ind_char, ← X.blk_zero s, ← X.blk_shift]
 simp only [blk_le_iff,dist_blk_sq,vol_blk]
 constructor
 · rintro ⟨⟨hx,hy⟩,⟨hx',hy'⟩,h⟩
   obtain ⟨h₁,h₂⟩:=(add_eq_add_iff_eq_and_eq
    (mul_le_mul_of_nonneg_left (dist_sq_le_vol_unit hx hx') (share_pos A B).le)
    (mul_le_mul_of_nonneg_left (dist_sq_le_vol_unit hy hy') (share_pos B A).le)).mp h
   exact ⟨⟨hx,hx',mul_left_cancel₀ (share_pos _ _).ne' h₁⟩,
    hy,hy',mul_left_cancel₀ (share_pos _ _).ne' h₂⟩
 · rintro ⟨⟨hx,hx',ex⟩,⟨hy,hy',ey⟩⟩
   exact ⟨⟨hx,hy⟩,⟨hx',hy'⟩,by rw [ex,ey]⟩
def indAct (e:A ≅ B) (x:Inds (X.pt A)):Inds (X.pt B):=
 ⟨(Device.act _ e x.val),(isInd_act ..).mpr x.isInd⟩
def indBlk (s:SumFrame A B C) (x:Inds (X.pt A)) (y:Inds (X.pt B)):Inds (X.pt C):=
 ⟨(Raw.blk _ s x.val y.val),(isInd_blk ..).mpr ⟨x.isInd,y.isInd⟩⟩
def indTenZero (B:G) (x:Inds (X.pt A)):Inds (X.pt (A ⊗ B)):=
 ⟨(Device.ten _ x.val 0),(isInd_ten_zero ..).mpr x.isInd⟩
def indZeroTen (A:G) (y:Inds (X.pt B)):Inds (X.pt (A ⊗ B)):=
 ⟨(Device.ten _ 0 y.val),(isInd_zero_ten ..).mpr y.isInd⟩
@[simp] lemma val_indAct (e:A ≅ B) (x:Inds (X.pt A)):
  (indAct e x).val=(Device.act _ e x.val):=rfl
@[simp] lemma val_indBlk (s:SumFrame A B C) (x:Inds (X.pt A)) (y:Inds (X.pt B)):
  (indBlk s x y).val=(Raw.blk _ s x.val y.val):=rfl
@[simp] lemma val_indTenZero (B:G) (x:Inds (X.pt A)):
  (indTenZero B x).val=(Device.ten _ x.val 0):=rfl
@[simp] lemma val_indZeroTen (A:G) (y:Inds (X.pt B)):
  (indZeroTen A y).val=(Device.ten _ 0 y.val):=rfl
def indPred (X:Raw G):Pred (fun A => Inds (X.pt A)):=
 X.pred.reindex (𝟭 G) (fun A => show Inds (X.pt A) ↪o X.pt A from
  ⟨⟨Inds.val,Inds.val_injective⟩,Iff.rfl⟩)
lemma indPred_carry (x:Inds (X.pt A)) (f:A ⟶ B) (y:Inds (X.pt B)):
  X.indPred.carry x f y ↔ Carry x.val f y.val:=Iff.rfl
lemma ind_trans (e:A ≅ B) (x:Inds (X.pt A)):
  X.indPred.Trans x e (indAct e x):=
 Pred.Trans.reindex (trans e x.val)
lemma ind_split (s:SumFrame A B C) (x:Inds (X.pt A)) (y:Inds (X.pt B)):
  X.indPred.Split s x y (indBlk s x y):=
 Pred.Split.reindex (split s x.val y.val)
def fiberPred (X:Raw G) (g:Grade G):Pred (fun a:Fiber g => Inds (X.pt a.obj)):=
 X.indPred.reindex (Fiber.ι g) (fun _ => RelEmbedding.refl _)
variable {g:Grade G} {a b c:Fiber g}
lemma fiber_split (s:SumFrame a b c) (x:Inds (X.pt a.obj)) (y:Inds (X.pt b.obj)):
  (X.fiberPred g).Split s x y (indBlk (s.image (Fiber.ι _)) x y):=
 Pred.Split.reindex (ind_split _ x y)
lemma fiber_sums (X:Raw G) (g:Grade G):(X.fiberPred g).Sums:=by
 intro a b x y
 obtain ⟨_,⟨s⟩⟩:=Fiber.frame a b
 exact ⟨_,s,_,fiber_split s x y⟩
end Any
variable [X.Geo] [X.Conical]
lemma isInd_grade (s:SumFrame A B C) {z:X.pt C} (hz:IsInd z):
  IsInd ((Raw.proj _) s z)∧IsInd ((Raw.restr _) s z):=by
 have low:X.blk s 0 0≤z:=by simpa using hz.nonneg
 have high:z≤X.blk s (shift 1 0) (shift 1 0):=by simpa [blk_shift] using hz.le
 obtain ⟨h₁,h₂⟩:=window s low high
 have hw:IsInd (X.blk s 0 (shift 1 0)):=
  (isInd_blk ..).mpr ⟨isInd_zero,isInd_top⟩
 have up:=hz.sup hw
 have down:=hz.inf hw
 rw [h₁,isInd_blk] at up
 rw [h₂,isInd_blk] at down
 exact ⟨up.1,down.2⟩
def indProj (s:SumFrame A B C) (z:Inds (X.pt C)):Inds (X.pt A):=
 ⟨_,(isInd_grade s z.isInd).1⟩
def indRestr (s:SumFrame A B C) (z:Inds (X.pt C)):Inds (X.pt B):=
 ⟨_,(isInd_grade s z.isInd).2⟩
@[simp] lemma val_indProj (s:SumFrame A B C) (z:Inds (X.pt C)):
  (indProj s z).val=(Raw.proj _) s z.val:=rfl
@[simp] lemma val_indRestr (s:SumFrame A B C) (z:Inds (X.pt C)):
  (indRestr s z).val=(Raw.restr _) s z.val:=rfl
section Realization
variable (X)
lemma ind_ranked:X.indPred.Ranked (fun {A} x => wt A*size x) where
 bot f y:=(X.carry_origin f).right y.nonneg
 top x f:=((X.carry_origin f).shift 1).left x.le
 strictMono {_} _ _ h:=mul_lt_mul_of_pos_left (Inds.isSize.strictMono h) (wt_pos _)
 len_bot _:=by simp
 sorts x f y:=by
  by_cases hf:f=0
  · subst f; exact ⟨x,y,⟨by simp,by simp⟩,rfl⟩
  obtain ⟨_,⟨s⟩⟩:=(gd_of_ne_zero hf).sum
  let z:=indAct (s.shearIso f) (indBlk s x y)
  have h:=shear_sorts s x.val f y.val
  exact ⟨indRestr s.swap z,indProj s.swap z,Pred.Sorts.reindex h,wt_vol_sorts h⟩
variable (g:Grade G)
lemma fiber_ranked:(X.fiberPred g).Ranked (fun {a} x => wt a.obj*size x) where
 bot f y:=X.ind_ranked.bot f.hom y
 top x f:=X.ind_ranked.top x f.hom
 strictMono h:=X.ind_ranked.strictMono h
 len_bot _:=X.ind_ranked.len_bot _
 sorts x f y:=by
  obtain ⟨k,i,h,h'⟩:=X.ind_ranked.sorts x f.hom y
  exact ⟨k,i,Pred.Sorts.reindex h,h'⟩
def indModel:Pred.Model.{0} (X.fiberPred g) (fun {a} x => wt a.obj*size x):=
 ((X.fiber_ranked g).realize (X.fiber_sums g)).some
instance:Length.Complete (X.indModel g).C:=by
 refine (X.indModel g).complete (fun a => continuous_const.mul continuous_size) ?_
 intro a ε he
 refine ⟨wt a.obj*ε,mul_pos (wt_pos _) he,fun x y h k => ?_⟩
 rw [dist_comm,dist_eq_size_sub h, ← mul_lt_mul_iff_right₀ (wt_pos a.obj),mul_sub]
 exact k
end Realization
@[simp] lemma size_indAct (e:A ≅ B) (x:Inds (X.pt A)):
  size (indAct e x)=size x:=vol_act e x.val
@[simp] lemma size_indTenZero (B:G) (x:Inds (X.pt A)):
  size (indTenZero B x)=size x:=by rw [Inds.size_eq_vol]; simp
@[simp] lemma size_indZeroTen (A:G) (y:Inds (X.pt B)):
  size (indZeroTen A y)=size y:=by rw [Inds.size_eq_vol]; simp
def indRect (x:Inds (X.pt A)) (y:Inds (X.pt B)):Inds (X.pt (A ⊗ B)):=
 indTenZero B x⊓indZeroTen A y
@[simp] lemma val_indRect (x:Inds (X.pt A)) (y:Inds (X.pt B)):
  (indRect x y).val=(Device.ten _ x.val 0)⊓(Device.ten _ 0 y.val):=rfl
@[simp] lemma size_indRect [X.Factor] (x:Inds (X.pt A)) (y:Inds (X.pt B)):
  size (indRect x y)=size x*size y:=by
 rw [indRect, ← Inds.pair_val,val_indTenZero,val_indZeroTen,pair_ten]
 simp
lemma ramp_act (e:A ≅ B) (n t:ℝ) (x:X.pt A):
  ramp n t ((Device.act _ e x))=(Device.act _ e (ramp n t x)):=by
 simp only [ramp,act_sup,act_inf,act_shift,act_zero,act_scale]
lemma ramp_ten_zero (B:G) (n t:ℝ) (x:X.pt A):
  ramp n t ((Device.ten _ x (0:X.pt B)))=(Device.ten _ (ramp n t x) 0):=by
 have k:=ten_scale n (shift (-t) x) (0:X.pt B)
 simp [shift_ten] at k
 simp only [ramp,sup_ten,inf_ten,shift_ten,ten_zero_zero,k]
lemma threshold_act (e:A ≅ B) (t:ℝ) (x:X.pt A):
  threshold t ((Device.act _ e x))=indAct e (threshold t x):=by
 apply Inds.val_injective
 apply tendsto_nhds_unique (tendsto_ramp _ _)
 simp only [ramp_act]
 exact ((X.continuous_act e).tendsto _).comp (tendsto_ramp t x)
lemma threshold_ten_zero (B:G) (t:ℝ) (x:X.pt A):
  threshold t ((Device.ten _ x (0:X.pt B)))=indTenZero B (threshold t x):=by
 apply Inds.val_injective
 apply tendsto_nhds_unique (tendsto_ramp _ _)
 simp only [ramp_ten_zero]
 exact ((Device.isometry_ten_right A (0:X.pt B)).continuous.tendsto _).comp (tendsto_ramp t x)
lemma threshold_zero_ten (A:G) (t:ℝ) (y:X.pt B):
  threshold t ((Device.ten _ (0:X.pt A) y))=indZeroTen A (threshold t y):=by
 rw [← Device.act_braid,threshold_act,threshold_ten_zero]
 exact Inds.val_injective (Device.act_braid ..)
variable [X.AllTight]
end BSD.H2.Raw
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P7.Energy.Studio
open P2 SharedCat MeasureTheory Set
section Extend
open scoped symmDiff
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsFiniteMeasure μ]
omit [CompleteSpace L] in
private lemma gap_iff {s t:Set α} (hs:MeasurableSet s) (ht:MeasurableSet t)
  {x y:L} (hx:size x=μ.real s) (hy:size y=μ.real t):
  dist x y=μ.real (s ∆ t) ↔ size (x⊔y)=μ.real (s∪t):=by
 rw [LengthLattice.dist_eq,show s ∆ t=(s∪t) \ (s∩t) by ext; simp [mem_symmDiff]; tauto,
  measureReal_sdiff (inter_subset_left.trans subset_union_left) (hs.inter ht)]
 have h:=measureReal_union_add_inter (μ:=μ) (s:=s) ht
 constructor <;> intro e <;> linarith [size_inf_add_size_sup x y]
private lemma extend (R:Set α → L → Prop)
  (dense:Dense {s:MeasuredSets μ | ∃ x,R s x})
  (total:R univ ⊤) (meas : ∀ {s x},R s x → MeasurableSet s)
  (vol : ∀ {s x},R s x → size x=μ.real s)
  (union : ∀ {s t x y},R s x → R t y → R (s∪t) (x⊔y)):
  ∃ A:Studio L μ, ∀ {s x},R s x → A.event s=x:=by
 classical
 have gap {s t x y} (hs:R s x) (ht:R t y):dist x y=μ.real (s ∆ t):=
  (gap_iff (meas hs) (meas ht) (vol hs) (vol ht)).mpr (vol (union hs ht))
 let D:={s:MeasuredSets μ | ∃ x,R s x}
 choose f hf using (fun s:D => s.property)
 have iso:Isometry f:=Isometry.of_dist_eq fun s t => gap (hf s) (hf t)
 let g:=dense.extend f
 have cont:Continuous g:=(dense.uniformContinuous_extend iso.uniformContinuous).continuous
 have lift (s:D):R s.val (g s.val):=by
  rw [show g s.val=f s from dense.extend_eq iso.continuous s]
  exact hf s
 have mass (s):size (g s)=μ.real s:=dense.denseRange_val.induction_on s
  (isClosed_eq (continuous_size.comp cont) MeasuredSets.lipschitzWith_measureReal.continuous)
  fun a => vol (lift a)
 have dist : ∀ s t,dist (g s) (g t)=dist s t:=
  dense.denseRange_val.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
   fun a b => gap (lift a) (lift b)
 let e (s):=if hs:MeasurableSet s then g ⟨s,hs⟩ else ⊥
 have eq {s x} (hs:R s x):e s=x:=by
  rw [show e s=g ⟨s,meas hs⟩ from dite_eq_left _]
  have hl:R s _:=lift ⟨⟨s,meas hs⟩,x,hs⟩
  simpa using gap hl hs
 have m {s} (hs:MeasurableSet s):size (e s)=μ.real s:=by
  rw [show e s=g _ from dite_eq_left hs]; exact mass _
 have u {s t} (hs:MeasurableSet s) (ht:MeasurableSet t):
   size (e s⊔e t)=μ.real (s∪t):=by
  apply (gap_iff hs ht (m hs) (m ht)).mp
  unfold e
  rw [dite_eq_left hs,dite_eq_left ht]
  exact dist ⟨s,hs⟩ ⟨t,ht⟩
 have mo {s t} (hs:MeasurableSet s) (ht:MeasurableSet t) (h:s⊆t):e s≤e t:=by
  rw [← dirDist_eq_zero,dirDist_eq_size_sup_sub,u hs ht,m ht,
   union_eq_self_of_subset_left h,sub_self]
 refine ⟨⟨e,eq total,m, ?_, ?_⟩,eq⟩
 all_goals intro s t hs ht
 · have i:=hs.inter ht
   apply eq_of_le_of_size_eq
    (le_inf (mo i hs inter_subset_left) (mo i ht inter_subset_right))
   linarith only [m i,m hs,m ht,u hs ht,size_inf_add_size_sup (e s) (e t),
    measureReal_union_add_inter (μ:=μ) (s:=s) ht]
 · have i:=hs.union ht
   symm
   exact eq_of_le_of_size_eq
    (sup_le (mo hs i subset_union_left) (mo ht i subset_union_right))
    ((u hs ht).trans (m i).symm)
end Extend
open H CategoryTheory CategoryTheory MonoidalCategory
open scoped Score
variable {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {μ:Measure α} {ν:Measure β}
  {A:Arith} {X Y:A.C}
  (S:Studio (Cut X) μ) (T:Studio (Cut Y) ν)
namespace Fuse
private def rect (a:Set α) (b:Set β):=
 (a ×ˢ b,(BSD.P2.H.tensorCut (S.event a) (T.event b)))
private inductive Tiles:(Set α → (Set (α×β)×Cut (X ⊗ Y))) → Prop
 | empty:Tiles ⊥
 | insert {a b f}:MeasurableSet a → MeasurableSet b → Tiles f →
    Tiles (fun s => f s⊔(rect S T) (s∩a) b)
private lemma merge {a c:Set α} (ha:MeasurableSet a) (hc:MeasurableSet c) (b):
  (rect S T) (a∪c) b=(rect S T) a b⊔(rect S T) c b:=
 Prod.ext (union_prod ..) (by simp only [rect,S.union ha hc,sup_tensorCut]; rfl)
private lemma join (a) {b d:Set β} (hb:MeasurableSet b) (hd:MeasurableSet d):
  (rect S T) a (b∪d)=(rect S T) a b⊔(rect S T) a d:=
 Prod.ext (prod_union ..) (by simp only [rect,T.union hb hd,tensorCut_sup]; rfl)
variable {S T} {f g:Set α → Set (α×β)×Cut (X ⊗ Y)} {s t:Set α}
private lemma Tiles.sup (hf:Tiles S T f) (hg:Tiles S T g):Tiles S T (f⊔g):=by
 induction hg with
 | empty => simpa
 | insert ha hb _ ih =>
   convert ih.insert ha hb using 1
   funext s; exact (sup_assoc ..).symm
private lemma Tiles.merge (hf:Tiles S T f) (hs:MeasurableSet s) (ht:MeasurableSet t):
  f (s∪t)=f s⊔f t:=by
 induction hf with
 | empty => exact (sup_idem _).symm
 | insert ha _ _ ih =>
   dsimp only
   rw [ih,union_inter_distrib_right,Fuse.merge S T (hs.inter ha) (ht.inter ha)]
   ac_rfl
private lemma Tiles.bound (hf:Tiles S T f) (hs:MeasurableSet s):f s≤(rect S T) s univ:=by
 induction hf with
 | empty => exact bot_le
 | insert ha _ _ ih =>
   refine sup_le ih ⟨prod_mono inter_subset_left (subset_univ _), ?_⟩
   exact tensorCut_mono (S.mono (hs.inter ha) hs inter_subset_left) (T.total.symm ▸ le_top)
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
private def gridMeasure (μ:Measure α) (ν:Measure β):Measure (α×β):=
 open scoped Classical in
 let f:=fun x ↦ ν.map (Prod.mk x)
 Measure.join (if h:AEMeasurable f μ then Measure.mapₗ (h.mk f) μ else 0)
private def good (μ:Measure α) (ν:Measure β) (x:(Set (α×β)×Cut (X ⊗ Y))):=
 MeasurableSet x.1∧size x.2=(gridMeasure μ ν).real x.1
omit [IsFiniteMeasure μ] in
private lemma good_iff (x:(Set (α×β)×Cut (X ⊗ Y))):
  good μ ν x ↔ MeasurableSet x.1∧size x.2=(μ.prod ν).real x.1:=by
 have h:AEMeasurable (fun x ↦ ν.map (Prod.mk x)) μ:=
  Measurable.map_prodMk_left.aemeasurable
 simp only [good,gridMeasure,dite_eq_left h,
  Measure.mapₗ_mk_apply_of_aemeasurable h,Measure.prod_eq_of_sfinite,Measure.bind]
private lemma glue (hs:MeasurableSet s) (ht:MeasurableSet t) (hd:Disjoint s t)
  {x y} (hx:good μ ν x) (hy:good μ ν y)
  (lx:x≤(rect S T) s univ) (ly:y≤(rect S T) t univ):good μ ν (x⊔y):=by
 rw [good_iff] at hx hy ⊢
 refine ⟨hx.1.union hy.1, ?_⟩
 change size (x.2⊔y.2)=(μ.prod ν).real (x.1∪y.1)
 have d:x.2⊓y.2=⊥:=by
  apply bot_unique ((inf_le_inf lx.2 ly.2).trans _)
  simp [rect, ← inf_tensorCut, ← S.inter hs ht,hd.inter_eq,S.empty]
 have h:=size_inf_add_size_sup x.2 y.2
 rw [d,size_bot,zero_add] at h
 rw [measureReal_union _ hy.1, ← hx.2, ← hy.2,h]
 exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd (lx.1 ha).1 (ly.1 hb).1
private lemma Tiles.volume (hf:Tiles S T f) (hs:MeasurableSet s)
  {u} (hu:MeasurableSet u):good μ ν (f s⊔(rect S T) s u):=by
 induction hf generalizing s u with
 | empty =>
   change good _ _ (⊥⊔_)
   rw [bot_sup_eq]
   rw [good_iff]
   exact ⟨hs.prod hu,by simp [rect,S.mass hs,T.mass hu,Measure.real]⟩
 | @insert a b f ha hb hf ih =>
   have bound {m} (hm:MeasurableSet m) (n):f m⊔(rect S T) m n≤(rect S T) m univ:=
    sup_le (hf.bound hm)
     ⟨prod_mono Subset.rfl (subset_univ _),
      tensorCut_mono le_rfl (T.total.symm ▸ le_top)⟩
   have hi:=hs.inter ha
   have hj:=hs.diff ha
   have h:(s∩a)∪(s \ a)=s:=inter_union_sdiff _ _
   have e:=hf.merge hi hj
   have d:=Fuse.merge S T hi hj u
   rw [h] at e d
   dsimp only
   rw [e,d]
   convert glue hi hj (by exact disjoint_left.mpr fun _ h k => k.2 h.2)
    (ih hi (hb.union hu)) (ih hj hu) (bound hi _) (bound hj _) using 1
   rw [join S T _ hb hu]
   ac_rfl
private lemma semiring:IsSetSemiring (image2 (· ×ˢ ·)
  {a:Set α | MeasurableSet a} {b:Set β | MeasurableSet b}) where
 empty_mem:=⟨_,MeasurableSet.empty,_,MeasurableSet.empty,empty_prod⟩
 inter_mem:=by
  rintro _ ⟨a,ha,b,hb,rfl⟩ _ ⟨c,hc,d,hd,rfl⟩
  exact ⟨_,MeasurableSet.inter ha hc,_,MeasurableSet.inter hb hd,prod_inter_prod.symm⟩
 sdiff_eq_sUnion':=by
  classical
  rintro _ ⟨a,ha,b,hb,rfl⟩ _ ⟨c,hc,d,hd,rfl⟩
  use {(a \ c) ×ˢ b,(a∩c) ×ˢ (b \ d)}
  rw [Finset.coe_insert,Finset.coe_singleton,insert_subset_iff,singleton_subset_iff]
  refine ⟨⟨⟨_,MeasurableSet.diff ha hc,_,hb,rfl⟩,
   ⟨_,MeasurableSet.inter ha hc,_,MeasurableSet.diff hb hd,rfl⟩⟩, ?_, ?_⟩
  · have h:Disjoint ((a \ c) ×ˢ b) ((a∩c) ×ˢ (b \ d)):=
     disjoint_left.mpr fun _ h k => h.1.2 k.1.2
    rintro _ (rfl | rfl) _ (rfl | rfl) ne
    exacts [absurd rfl ne,h,h.symm,absurd rfl ne]
  · ext; simp; tauto
end Fuse
open Fuse
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
lemma fuse:
  ∃ F:Studio (Cut (X ⊗ Y)) (μ.prod ν), ∀ {a b},MeasurableSet a → MeasurableSet b →
   F.event (a ×ˢ b)=(BSD.P2.H.tensorCut (S.event a) (T.event b)):=by
 let P s x := ∃ f,Tiles S T f∧f univ=(s,x)
 have vol {s x} (h:P s x):good μ ν (s,x):=by
  obtain ⟨f,hf,e⟩:=h
  have z:rect S T univ ∅ = ⊥:=Prod.ext prod_empty (by simp [rect,T.empty])
  simpa only [e,z,sup_bot_eq] using hf.volume .univ .empty
 have base {a b} (ha:MeasurableSet a) (hb:MeasurableSet b):
   P (a ×ˢ b) ((BSD.P2.H.tensorCut (S.event a) (T.event b))):=
  ⟨_,Tiles.insert ha hb .empty,by simp [rect]⟩
 have add {s t x y} (h:P s x) (k:P t y):P (s∪t) (x⊔y):=by
  obtain ⟨f,hf,e⟩:=h
  obtain ⟨g,hg,d⟩:=k
  exact ⟨_,hf.sup hg,by rw [Pi.sup_apply,e,d]; rfl⟩
 have dense:Dense {s:MeasuredSets (μ.prod ν) | ∃ x,P s x}:=by
  apply (dense_of_generateFrom_isSetSemiring semiring
   ⟨{univ},countable_singleton _,singleton_subset_iff.mpr
    ⟨_,MeasurableSet.univ,_,MeasurableSet.univ,univ_prod_univ⟩,by simp⟩
   generateFrom_prod.symm).mono
  intro s hs
  refine supClosure_min (t:={s | ∃ x,P s x}) ?_ ?_ (mem_preimage.mp hs)
  · rintro _ ⟨_,ha,_,hb,rfl⟩; exact ⟨_,base ha hb⟩
  · rintro _ ⟨_,ha⟩ _ ⟨_,hb⟩; exact ⟨_,add ha hb⟩
 have total:P univ ⊤:=by simpa [S.total,T.total] using base .univ .univ
 simp only [good_iff] at vol
 obtain ⟨F,h⟩:=extend P dense total (fun p => (vol p).1) (fun p => (vol p).2) add
 exact ⟨F,fun ha hb => h (base ha hb)⟩
lemma fuse_flag:
  ∃ F:Studio (Cut (X ⊗ Y)) (μ.prod ν), ∀ {f:α → ℝ} {g:β → ℝ},
   Measurable f → Measurable g →
   F.flag (fun z => f z.1+g z.2)=(BSD.P2.Score.boxtimes (S.flag f) (T.flag g)):=by
 obtain ⟨F,h⟩:=fuse S T
 refine ⟨F,fun {f g} hf hg => ?_⟩
 have hf':Measurable ((f∘Prod.fst):α×β → ℝ):=hf.comp measurable_fst
 have hg':Measurable ((g∘Prod.snd):α×β → ℝ):=hg.comp measurable_snd
 refine (F.flag_add hf' hg').trans ?_
 rw [Score.boxtimes]
 congr 1
 · apply Score.ext; intro r
   rw [F.level hf',Score.level_leftCy,S.level hf,preimage_comp, ← prod_univ,
    h (hf measurableSet_Ici) .univ,T.total]
 · apply Score.ext; intro r
   rw [F.level hg',Score.level_rightCy,T.level hg,preimage_comp, ← univ_prod,
    h .univ (hg measurableSet_Ici),S.total]
end CurveBSD.BSD.P7.Energy.Studio
end
end
