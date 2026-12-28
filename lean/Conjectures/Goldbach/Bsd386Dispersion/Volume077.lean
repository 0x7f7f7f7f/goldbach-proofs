import Conjectures.Goldbach.Bsd386Dispersion.Volume069
import Conjectures.Goldbach.Bsd386Dispersion.Volume071
import Conjectures.Goldbach.Bsd386Dispersion.Volume075
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H
open NumberField Filter
namespace Zoom
variable {K ι L D:Type} [Finite L] [Nonempty L]
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
lemma Live.moves {z:Zoom ι} {F:Reel ι K L} {c c':ι → Base} {d:Base} {s:L → D}
  (v:z.Live F) (h:z.Holds F (locs c) s) (k:z.Holds F (locs c') s)
  (e : ∀ᶠ i in z.ul,c' i=c i+d):
  Listener.Moves (Base.plane d) (z.mic F c s) (z.mic F c' s):=
 (v.shuttle e).imp (fun _ r x P _ _ => r (h.comp x) (k.comp x) P)
variable {p:Nat.Primes} (z:Zoom ι) (F:Reel ι (CPlus p) L) (c:ι → Base) (s:L → D)
variable {M:Type} [Field M] [NumberField M]
lemma mic_font (x:D → Ink p):
  (z.mic F c s).font x=(z.eval F c).font (fun l => x (s l)):=by simp [mic]
lemma mic_readZ (x:D → ℤ):
  (z.mic F c s).readZ x=(z.eval F c).readZ (fun l => x (s l)):=by simp [mic]
lemma mic_readK (x:D → 𝓞 M):
  (z.mic F c s).readK x=(z.eval F c).readK (fun l => x (s l)):=by simp [mic]
end Zoom
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {ι K D L:Type} [Finite L]
private lemma range_sandwich [NormedField K]
  {l:Lens ι K} {F A B:Reel ι K L} (hF:l.Good F)
  (h:l.Range F B 0 0) {e:ℝ}
  (lo:l.Each fun i p => (F i).price p≤(F i*A i).price p)
  (hi:l.Each fun i p => (F i*A i).price p≤(F i*B i).price p+e):
  l.Range F A 0 e:=by
 let C:=F*B*Reel.cash (fun _ => e)
 have c:l.Each fun i p => (F i*A i).price p≤(C i).price p:=by
  filter_upwards [hi] with i hi j
  change _≤(F i*B i*Factor.cash e).price _
  rw [Factor.price_mul_cash]
  exact hi j
 have ce:=h.good.cash (tendsto_const_nhds (x:=e))
 have g:=hF.sandwich ce.good (Q:=F*A) lo c
 refine ⟨g,sub_nonneg.mpr (hF.mono g lo), ?_⟩
 rw [Lens.inc]
 apply (sub_le_sub_right (g.mono ce.good c) _).trans_eq
 rw [← sub_add_sub_cancel (l.press _) (l.press (F*B))]
 exact (congrArg₂ (· + ·) ce.eq h.eq).trans (add_zero _)
private lemma Keypad.readout [Finite D]
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Nonempty L]
  (k:Keypad D K) {z:L → D} {l:Lens ι K} {F:Reel ι K L}
  {c:ι → Base} {P:Page} {d:Plane} {r:ℝ} (hr:0<r)
  (hF:l.Good F) (hz:l.Holds F (locs c) z)
  (depth : ∀ᵐ q ∂Lam,
   (l.alg F c).DeepAt P q (min ⟪d,q⟫ r) (l.eval F c (k.key∘z))):
  l.Range F (Reel.record (fun i => P.place (d+(c i).plane)) z) 0 0:=by
 let:=Fintype.ofFinite D
 obtain ⟨B,hB⟩:=k.recovery (P:=Point) z d 0 hr
 suffices est : ∀ h:ℝ,0<h →
   l.Range F (Reel.record (fun i => P.place (d+(c i).plane)) z) 0 (B*h) by
  have a:=est 1 zero_lt_one
  refine ⟨a.good,a.lo, ?_⟩
  have lim:Tendsto (fun h => B*h) (𝓝[>] (0:ℝ)) (𝓝 0):=by
   simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    (s:=Set.Ioi (0:ℝ)) (a:=0)).const_mul B
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun h hh => (est h hh).hi)
 intro h hh
 let M:=Mask.tent (d,-h) (0,r)
 have hp:M.Proper:=
  (Mask.tent_proper ..).mpr (Or.inl (by change -h<r; linarith))
 have bound (q):M.profile q≤min ⟪d,q⟫ r:=by
  simp only [M,Mask.tent_profile,Pair.eval,inner_zero_left]
  exact min_le_min (by linarith) (by linarith)
 have free:l.Range F (l.mask c P M (k.key∘z)) 0 0:=by
  refine hF.mask_free (hz.comp _) (fun _ => Deep.zero_iff.mpr (k.bound _))
   hp (Mask.integrable_excess ?_ (fun q => (bound q).trans (min_le_right ..))) ?_
  · simp [M,hh]
  · exact depth.mono fun q h => h.mono (bound q)
 refine range_sandwich hF free
  (.of_forall fun i j => Factor.le_price_record ..) ?_
 apply Lens.each_of
 filter_upwards [l.grow.eventually hB] with i hi p hp
 exact hi h hh.le p hp.realizes hp.temp _
  (P.isometry.comp (isometry_add_right _)) _
namespace Copy
private def numeric (p:Nat.Primes):Keypad (ZMod p) (CPlus p) where
 key z:=z.val
 bound z:=IsUltrametricDist.norm_natCast_le_one _ _
 sep:=by
  intro a b h
  have t : ‖(((a.val:ℤ)-b.val:ℤ):ℚ_[p])‖ = 1:=by
   apply Padic.norm_intCast_eq_one_iff.mpr
   apply IsCoprime.symm
   apply (Nat.prime_iff_prime_int.mp p.2).coprime_iff_not_dvd.mpr
   rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
   simpa using sub_ne_zero.mpr h
  rw [← norm_algebraMap' (CPlus p)] at t
  simpa only [map_sub,map_natCast,Int.cast_sub,Int.cast_natCast] using t
omit [Finite L] in
private lemma pairRecord [CommMonoidWithZero K] {D₁ D₂:Type}
  (c:ι → Point) (x:L → D) (y:L → D₁) (z:L → D₂)
  (h : ∀ a b,x a=x b ↔ y a=y b∧z a=z b):
  Reel.record c x=Reel.record c y*(Reel.record c z:Reel ι K L):=by
 funext i
 let r:{E:Type} → (L → E) → Factor Point K L:=
  fun {_} => Factor.record (c i)
 have holds {E:Type} (u:L → E):(r u).Holds (c i) u:=
  Factor.holds_record _ u
 have hxy:(r x).Holds (c i) y:=fun _ _ e => ((h _ _).mp (holds x e)).1
 have hxz:(r x).Holds (c i) z:=fun _ _ e => ((h _ _).mp (holds x e)).2
 have hy:(r y*r z).Holds (c i) y:=(holds y).mul _
 have hz:(r y*r z).Holds (c i) z:=(holds z).dvd (dvd_mul_left ..)
 have hyz:(r y*r z).Holds (c i) x:=fun _ _ e => (h _ _).mpr ⟨hy e,hz e⟩
 calc
  r x=(r x*r y)*r z:=by
   rw [show r x*r y=_ from hxy.mul_record]
   exact hxz.mul_record.symm
  _=(r y*r z)*r x:=by rw [mul_assoc,mul_comm]
  _=_:=hyz.mul_record
private lemma digits (p:Nat.Primes) (k:ℕ) (a b:ℤ):
  (a:ZMod ((p:ℕ)^(k+1)))=(b:ℤ) ↔
   (a:ZMod p)=(b:ℤ) ∧
   ((a/(p:ℕ):ℤ):ZMod ((p:ℕ)^k))=(b/(p:ℕ):ℤ):=by
 have pn:((p:ℕ):ℤ)≠0:=by exact_mod_cast p.2.ne_zero
 rw [ZMod.intCast_eq_intCast_iff,ZMod.intCast_eq_intCast_iff,
  ZMod.intCast_eq_intCast_iff,pow_succ',Nat.cast_mul]
 by_cases h:a ≡ b [ZMOD (p:ℕ)]
 · have eq:b-a=(p:ℕ)*(b/(p:ℕ)-a/(p:ℕ)):=by
    unfold Int.ModEq at h
    linear_combination Int.emod_add_mul_ediv a ((p:ℕ):ℤ) -
     Int.emod_add_mul_ediv b ((p:ℕ):ℤ)-h
   rw [and_iff_right h,Int.modEq_iff_dvd,eq,mul_dvd_mul_iff_left pn,Int.modEq_iff_dvd]
 · exact iff_of_false (fun e => h (e.of_dvd (dvd_mul_right ..))) (fun e => h e.1)
open BandAlg Font
variable {p:Nat.Primes} {P:Page} {q:Plane} {b:ℝ} {k:ℕ}
section
variable {A:BandAlg (CPlus p)} (m:Listener D A) {x y:D → ℤ}
lemma same_mod (h : ∀ i,(x i:ZMod ((p:ℕ)^k))=y i):
  A.GDepth P q k b (m.readZ x) ↔ A.GDepth P q k b (m.readZ y):=by
 apply GDepth.iff_of_sub
 apply GDepth.of_total
 rw [← map_sub,m.readZ_eq]
 apply m.depth_font
 intro i
 apply Depth.of_pow_dvd
 have e:=Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp (h i).symm)
 simpa only [Pi.sub_apply,Int.cast_sub,Int.cast_natCast,Nat.cast_pow,Int.cast_pow] using
  (Int.cast_dvd_cast (α:=Ink p) _ _ e)
private lemma first
  (h:A.GDepth P q 1 b (m.readZ x)):
  A.DeepAt P q (min b (Real.log p)) (m (fun i => x i)):=by
 rw [← m.ghost_readZ 0 x]
 intro a ha
 obtain ⟨U,hU,g⟩:=h a (lt_min_iff.mp ha).1
 exact ⟨U,hU,by rw [← ghost_zero_fontProj]; exact
  (Depth.ghost_zero (lt_min_iff.mp ha).2.le).mpr g⟩
end
variable [Nonempty L] {z:Zoom ι} {F:Reel ι (CPlus p) L}
  {c:ι → Base} {d:Base} {x:L → ℤ}
lemma of_copy
  (v:z.Live F)
  (h:z.Holds F (locs c) (fun i => (x i:ZMod ((p:ℕ)^k))))
  (g:z.Holds F (locs (fun i => c i+d)) (fun i => (x i:ZMod ((p:ℕ)^k)))):
  (z.alg F c).GDepth P q k (pitch d q) ((z.eval F c).readZ x):=by
 let r:=fun i => (x i:ZMod ((p:ℕ)^k))
 apply (same_mod (y:=fun i => (r i).val) (z.eval F c)
  (fun i => by simp [r])).mpr
 rw [← z.mic_readZ F c r (fun u => u.val),Listener.readZ_eq]
 have e:pitch d q=0-⟪Base.plane (-d),q⟫:=by
  simp [pitch,inner_neg_left]
 rw [e]
 apply (v.moves g h (.of_forall (by intro; simp))).gDepth
 exact GDepth.zero_bound
private lemma persist {G:Reel ι (CPlus p) L}
  (v:z.Live F) (w:z.Live (F*G))
  (h:z.Holds F (locs c) x)
  (g:(z.alg F c).GDepth P q k b ((z.eval F c).readZ x)):
  (z.alg (F*G) c).GDepth P q k b ((z.eval (F*G) c).readZ x):=by
 rw [← z.mic_readZ F c x (fun i => i),Listener.readZ_eq] at g
 rw [← z.mic_readZ (F*G) c x (fun i => i),Listener.readZ_eq]
 exact (v.refines_dvd w h (.of_forall (fun _ => dvd_mul_right ..))).gDepth g
omit [Finite L] [Nonempty L] in
private lemma tail {A:BandAlg (CPlus p)} (m:Listener L A)
  (hx:A.GDepth P q (k+1) b (m.readZ x))
  (hy:A.GDepth P q (k+1) b (m.readZ (fun i => (x i:ZMod p).val))):
  A.GDepth P q k b (m.readZ (fun i => x i/(p:ℕ))):=by
 apply GDepth.p_mul.mp
 rw [Algebra.smul_def,map_natCast,← map_natCast m.readZ,← map_mul]
 have e:(p:ℕ)*(fun i => x i/(p:ℕ)) =
   x-(fun i => ((x i:ZMod p).val:ℤ)):=by
  ext i
  simp only [Pi.mul_apply,Pi.natCast_apply,Pi.sub_apply,ZMod.val_intCast]
  exact (eq_sub_iff_add_eq'.mpr (Int.emod_add_mul_ediv ..))
 rw [e,map_sub]
 exact hx.sub hy
variable {l:Lens ι (CPlus p)}
private lemma first_copy
  (v:l.Good F) (h:l.Holds F (locs c) x)
  (g : ∀ᵐ q ∂Lam,(l.alg F c).GDepth P q 1 (pitch d q) ((l.eval F c).readZ x)):
  l.Range F (Reel.record (locs (fun i => c i+d)) (fun i => (x i:ZMod p))) 0 0:=by
 have place:locs (fun i => c i+d)=(fun i => P.place (d.plane+(c i).plane)):=by
  ext1 i
  rw [← map_add,add_comm d]
  exact (P.place_ofBase _).symm
 rw [place]
 apply (numeric p).readout (Ink.logp_pos p) v (h.comp _)
 let y:=fun i => ((x i:ZMod p).val:ℤ)
 have ey:(numeric p).key∘(fun i => (x i:ZMod p)) =
   (fun i => (y i:CPlus p)):=by
  ext i
  exact (Int.cast_natCast _).symm
 filter_upwards [g] with q g
 rw [ey]
 apply first
 apply (same_mod (x:=x) (l.eval F c) ?_).mp g
 intro i
 simp [y]
private lemma full
  (v:l.Good F) (h:l.Holds F (locs c) x)
  (g : ∀ᵐ q ∂Lam,(l.alg F c).GDepth P q k (pitch d q) ((l.eval F c).readZ x)):
  l.Range F (Reel.record (locs (fun i => c i+d))
   (fun i => (x i:ZMod ((p:ℕ)^k)))) 0 0:=by
 induction k generalizing F x with
 | zero =>
   have e:(fun i => (x i:ZMod 1))=fun _ => 0:=
    funext (fun _ => Subsingleton.elim ..)
   rw [pow_zero,e,Reel.record_const]
   exact v.one
 | succ k ih =>
   let c':=locs (fun i => c i+d)
   let r:=fun i => (x i:ZMod p)
   let u:=fun i => x i/(p:ℕ)
   rw [pairRecord _ _ r (fun i => (u i:ZMod ((p:ℕ)^k)))
    (fun _ _ => digits p k _ _)]
   let G:=Reel.record c' r (K:=CPlus p)
   have a:l.Range F G 0 0:=
    first_copy v h (g.mono fun _ t => t.mono (by omega) le_rfl)
   rw [← add_zero (0:ℝ)]
   apply a.mul
   apply ih a.good ((h.mul G).comp (· / (p:ℕ)))
   filter_upwards [g] with q g
   have hr:l.Holds (F*G) c' r:=(l.holds_record c' r).mul_left F
   let n:=fun z:ZMod p => ((z.val:ℤ):ZMod ((p:ℕ)^(k+1)))
   exact tail _ (persist v.live a.good.live h g)
    (of_copy a.good.live ((h.mul G).comp (fun i => n i)) (hr.comp n))
lemma extend (S:Shell p) {A:BandAlg (CPlus p)} (m:Listener D A)
  {y:D → ℤ}
  (g : ∀ᵐ q ∂S.μ,A.GDepth P q k (pitch d q) (m.readZ y)):
  ∀ᵐ q ∂Lam,A.GDepth P q k (pitch d q) (m.readZ y):=by
 apply (S.ae_shell_iff _).mpr
 intro j
 filter_upwards [g] with q g
 simpa only [m.phi_readZ,pitch,real_inner_smul_right] using (GDepth.phi j).mpr g
lemma free (S:Shell p)
  (v:l.Good F)
  (h:l.Holds F (locs c) (fun i => (x i:ZMod ((p:ℕ)^k))))
  (g : ∀ᵐ q ∂S.μ,(l.alg F c).GDepth P q k (pitch d q) ((l.eval F c).readZ x)):
  l.Range F (Reel.record (locs (fun i => c i+d))
   (fun i => (x i:ZMod ((p:ℕ)^k)))) 0 0:=by
 let y:=fun i => ((x i:ZMod ((p:ℕ)^k)).val:ℤ)
 have e (i):(x i:ZMod ((p:ℕ)^k))=y i:=by simp [y]
 rw [funext e]
 apply full v (h.comp (fun z => (z.val:ℤ)))
 exact extend S _ (g.mono fun _ t => (same_mod _ e).mp t)
end Copy
end CurveBSD.BSD.H
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
namespace SmPoint
variable {W:WeierstrassCurve R}
abbrev Coords (p:SmPoint W) (v:Fin 3 → R):=p.val.proj.Coords v
lemma coords_ext {p q:SmPoint W} {v:Fin 3 → R}
  (h:p.Coords v) (k:q.Coords v):p=q:=
 ext (Point.ext (h.unique k))
open WeierstrassCurve.Projective
lemma map_coords {p:SmPoint W} {v} (h:p.Coords v) (i:R →+* S)
  {V:WeierstrassCurve S} (e:W.map i=V):
  (p.map i e).Coords (i∘v):=h.map i
section
variable {V:WeierstrassCurve K} {p q:SmPoint V} {x y:Fin 3 → K}
lemma nonsing (h:p.Coords x):V.toProjective.Nonsingular x:=
 (Point.regular_field_iff h).mp p.property
def read (p:SmPoint V):V.toAffine.Point:=(interp V).symm p
private lemma read_coords (h:p.Coords x):
  Point.toAffine V.toProjective x=read p:=by
 obtain ⟨a,rfl⟩:=(interp V).surjective p
 rw [read,Equiv.symm_apply_apply]
 cases a with
 | zero =>
   have c:(interp V 0).Coords ![0,1,0]:=Point.coords_origin _
   obtain ⟨u,k,rfl⟩:=c.smul_eq h
   rw [Point.toAffine_smul _ k,Point.toAffine_zero]; rfl
 | some a b n =>
   have c:(interp V (.some _ _ n)).Coords ![a,b,1]:=Point.coords_affine _ _ n.1
   obtain ⟨u,k,rfl⟩:=c.smul_eq h
   rw [Point.toAffine_smul _ k,Point.toAffine_some (nonsing c)]
private lemma of_nonsing (h:V.toProjective.Nonsingular x):
  (interp V (Point.toAffine V.toProjective x)).Coords x:=by
 have s:Ideal.span (Set.range x)=⊤:=by
  by_cases e:x 2=0
  · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1,rfl⟩) (isUnit_Y_of_Z_eq_zero h e)
  · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨2,rfl⟩) (isUnit_iff_ne_zero.mpr e)
 let t:=Point.mkCoords x s h.1
 have c:t.proj.Coords x:=PS.Point.coords_mkPts _ s
 let z:SmPoint V:=⟨t,(Point.regular_field_iff c).mpr h⟩
 rw [read_coords (p:=z) c,read,Equiv.apply_symm_apply]
 exact c
private lemma neg_coords (h:p.Coords x):
  (interp V (-read p)).Coords (V.toProjective.neg x):=by
 have a:=of_nonsing (nonsingular_neg (nonsing h))
 rwa [Point.toAffine_neg (nonsing h),read_coords h] at a
private lemma add_coords [DecidableEq K] (h:p.Coords x) (k:q.Coords y) (e:p≠q):
  (interp V (read p+read q)).Coords (V.toProjective.addXYZ x y):=by
 have a:=of_nonsing (nonsingular_add (nonsing h) (nonsing k))
 rw [Point.toAffine_add (nonsing h) (nonsing k),read_coords h,read_coords k] at a
 rwa [add_of_not_equiv] at a
 intro u
 apply e
 apply (interp V).symm.injective
 exact (read_coords h).symm.trans ((Point.toAffine_of_equiv u).trans (read_coords k))
lemma read_origin:read (origin V)=0:=(interp V).symm_apply_apply 0
lemma read_injective:Function.Injective (read (V:=V)):=(interp V).symm.injective
end
def value (p:SmPoint W) (i:R →+* K):(W.map i).toAffine.Point:=
 read (p.map i rfl)
def IsSum (p q r:SmPoint W):Prop:=
 ∀ {K:Type} [Field K] [DecidableEq K] (i:R →+* K),
  r.value i=p.value i+q.value i
def IsNeg (p q:SmPoint W):Prop:=
 ∀ {K:Type} [Field K] (i:R →+* K),q.value i = -p.value i
private lemma value_eq {x:Fin 3 → R} {p:SmPoint W} (h:p.Coords x) (i:R →+* K)
  {r:(W.map i).toAffine.Point} (k:(interp _ r).Coords (i∘x)):
  p.value i=r:=
 (interp _).eq_symm_apply.mpr (coords_ext k (map_coords h i rfl)) |>.symm
variable [IsLocalRing R] [IsDomain R]
open IsLocalRing
lemma of_fieldwise (x:Fin 3 → R)
  (h : ∀ {K:Type} [Field K] (i:R →+* K), ∃ p:SmPoint (W.map i),p.Coords (i∘x)):
  ∃ p:SmPoint W,p.Coords x:=by
 obtain ⟨z,c⟩:=h (residue R)
 obtain ⟨j,k⟩:=z.val.proj.exists_inChart
 have s:=Ideal.eq_top_of_isUnit_mem (Ideal.span (Set.range x))
  (Ideal.subset_span ⟨j,rfl⟩) (isUnit_of_map_unit (residue R) _ ((c.inChart_iff _).mp k))
 have e:W.toProjective.Equation x:=by
  obtain ⟨p,g⟩:=h (algebraMap R (FractionRing R))
  exact (map_equation _ (IsFractionRing.injective R (FractionRing R)) x).mp (nonsing g).1
 let t:=Point.mkCoords x s e
 have a:t.proj.Coords x:=PS.Point.coords_mkPts _ s
 refine ⟨⟨t,?_⟩,a⟩
 exact (Point.regular_map_iff W (residue R) rfl t).mp
  ((Point.regular_field_iff (p:=t.map (residue R) rfl) (a.map (residue R))).mpr (nonsing c))
lemma exists_neg (p:SmPoint W) : ∃ q,IsNeg p q:=by
 obtain ⟨_,h⟩:=p.val.proj.exists_inChart
 have k {K:Type} [Field K] (i:R →+* K):
   (interp _ (-p.value i)).Coords (i∘W.toProjective.neg h.normed):=by
  rw [← WeierstrassCurve.Projective.map_neg]
  exact neg_coords (map_coords (p:=p) h.coords i rfl)
 obtain ⟨q,c⟩:=of_fieldwise _ (fun i => ⟨_,k i⟩)
 exact ⟨q,fun i => value_eq c i (k i)⟩
lemma sum_of_coords (p q:SmPoint W) (x:Fin 3 → R)
  (h : ∀ {K:Type} [Field K] [DecidableEq K] (i:R →+* K),
   (interp _ (p.value i+q.value i)).Coords (i∘x)):
  ∃ r,IsSum p q r:=by
 classical
 obtain ⟨r,c⟩:=of_fieldwise _ (fun i => ⟨_,h i⟩)
 exact ⟨r,fun i => value_eq c i (h i)⟩
omit [IsDomain R] in
private lemma map_ne (X:Sch R) [IsSeparated X.scheme.hom] (p q:X.pt (.id R))
  (h:X.map (residue R) rfl p≠X.map (residue R) rfl q) (i:R →+* K):
  X.map i rfl p≠X.map i rfl q:=by
 intro e
 let g:=Ideal.Quotient.mk (RingHom.ker i)
 have u:X.map g rfl p=X.map g rfl q:=by
  apply X.map_injective_sep i.kerLift_injective (show i.kerLift.comp _=i from rfl)
  rw [Sch.map_map,Sch.map_map]
  exact e
 have m : RingHom.ker i ≤ maximalIdeal R := le_maximalIdeal (RingHom.ker_ne_top _)
 let j:=Ideal.Quotient.lift (RingHom.ker i) (residue R) (fun x hx =>
  (residue_eq_zero_iff x).mpr (m hx))
 have k:=congrArg (X.map j (show j.comp (g.comp (.id R))=residue R from rfl)) u
 rw [Sch.map_map,Sch.map_map] at k
 exact h k
def red (p:SmPoint W):=p.map (residue R) rfl
lemma sum_of_ne (p q:SmPoint W) (h:p.red≠q.red):
  ∃ r,IsSum p q r:=by
 obtain ⟨_,c⟩:=p.val.proj.exists_inChart
 obtain ⟨_,d⟩:=q.val.proj.exists_inChart
 refine sum_of_coords p q (W.toProjective.addXYZ c.normed d.normed) ?_
 intro K _ _ i
 rw [← map_addXYZ]
 exact add_coords (map_coords (p:=p) c.coords i rfl) (map_coords (p:=q) d.coords i rfl)
  (map_ne (smSpace W) p q h i)
omit [IsDomain R] in
lemma value_residue_ne_iff (p:SmPoint W):
  p.value (residue R)≠0 ↔ p.val.proj.InChart 2:=by
 have k:=((Plane.xy.chart W).contains_map_local_iff (f := .id R) p.val (residue R) rfl)
 rw [Plane.xy_contains] at k
 erw [Plane.chart_contains] at k
 rw [show p.value (residue R)=p.red.read from rfl, ← read_origin,Ne,read_injective.eq_iff]
 refine Iff.trans ?_ k
 constructor
 · intro h
   exact p.red.val.cases_field.resolve_left (fun e => h (ext e))
 · rintro ⟨x,y,e,k'⟩ q
   exact Point.affine_ne_origin _ _ _ (k'.symm.trans (congrArg Subtype.val q))
lemma sum_of_shift
  (aff : ∀ x y:SmPoint W,x.red=y.red →
   x.val.proj.InChart 2 → y.val.proj.InChart 2 → ∃ z,IsSum x y z)
  (r:SmPoint W) (hr:r.val.proj.InChart 2) (p q:SmPoint W):
  ∃ z,IsSum p q z:=by
 classical
 let i:=residue R
 have trySum (x y:SmPoint W) (h:x.value i≠0∨y.value i≠0) : ∃ z,IsSum x y z:=by
  by_cases e:x.red=y.red
  · have k:x.value i=y.value i:=congrArg read e
    apply aff x y e <;> rw [← value_residue_ne_iff]
    · exact h.elim id (fun H => k.trans_ne H)
    · exact h.elim (fun H => k.symm.trans_ne H) id
  · exact sum_of_ne _ _ e
 by_cases hp:p.value i=0
 · obtain ⟨s,hs⟩:=exists_neg r
   have h:=(value_residue_ne_iff r).mpr hr
   obtain ⟨u,hu⟩:=trySum p r (.inr h)
   obtain ⟨v,hv⟩:=trySum q s (.inr (by rw [hs i]; exact neg_ne_zero.mpr h))
   obtain ⟨z,hz⟩:=trySum u v (.inl (by rw [hu i,hp,zero_add]; exact h))
   exact ⟨z,fun j => by rw [hz j,hu j,hv j,hs j]; abel⟩
 · exact trySum p q (.inl hp)
end SmPoint
namespace Chord
open WeierstrassCurve.Affine
variable (W:WeierstrassCurve R)
def M (x y u:R):=x^2+x*u+u^2+W.a₂*(x+u)+W.a₄-W.a₁*y
def N (y u v:R):=y-W.toAffine.negY u v
def third (x y u m n:R):Fin 3 → R:=
 let b:=m^2+W.a₁*m*n-(W.a₂+x+u)*n^2
 ![n*b,-(W.a₁*n+m)*b+(x*m-(y+W.a₃)*n)*n^2,n^3]
variable (i:R →+* S) (x y u v m n:R)
lemma map_M:i (M W x y u)=M (W.map i) (i x) (i y) (i u):=by simp [M]
lemma map_N:i (N W y u v)=N (W.map i) (i y) (i u) (i v):=by simp [N,negY]
lemma map_third:
  i∘third W x y u m n=third (W.map i) (i x) (i y) (i u) (i m) (i n):=by
 simp [third,WeierstrassCurve.Projective.comp_fin3]
lemma tangent (h:W.toAffine.Nonsingular x y):M W x y x≠0∨N W y x y≠0:=by
 rcases ((nonsingular_iff ..).mp h).2 with a|a
 · left; rw [M]; intro e; apply a; linear_combination -e
 · right; exact sub_ne_zero.mpr a
lemma relation (h:W.toAffine.Equation x y) (k:W.toAffine.Equation u v):
  N W y u v*(y-v)=M W x y u*(x-u):=by
 rw [equation_iff] at h k
 rw [M,N,negY]
 linear_combination h-k
lemma third_of_slope (L:R) (e:m=n*L):
  third W x y u m n =
   (n^3) • ![W.toAffine.addX x u L,W.toAffine.addY x u y L,1]:=by
 rw [WeierstrassCurve.Projective.smul_fin3,third,e,addY,negAddY,negY,addX]
 simp; constructor <;> ring
end Chord
end Cubic
section
open CurveBSD.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
open CurveBSD.BSD.Common.Cubic.Chord
open WeierstrassCurve.Affine
variable (W:WeierstrassCurve R)
variable (i:R →+* S) (x y u v m n:R)
lemma PS.Point.Coords.smul
  {ι:Type} {p:PS.Point ι R} {v:ι → R} (h:p.Coords v)
  {a:R} (ha:IsUnit a):p.Coords (a•v):=by
 obtain ⟨e,k⟩:=h
 exact ⟨ha.unit•e,fun i => by simp [k]⟩
end
namespace Cubic
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {K:Type} [Field K]
namespace Chord
open WeierstrassCurve.Affine
variable (W:WeierstrassCurve R)
variable (i:R →+* S) (x y u v m n:R)
lemma coords_third [DecidableEq K] (V:WeierstrassCurve K) (x y u v:K)
  (h:V.toAffine.Nonsingular x y) (k:V.toAffine.Nonsingular u v)
  (good:M V x y u≠0∨N V y u v≠0):
  (SmPoint.interp V (Point.some _ _ h+Point.some _ _ k)).Coords
   (third V x y u (M V x y u) (N V y u v)):=by
 have e:=relation _ _ _ _ _ h.1 k.1
 by_cases n:N V y u v=0
 · have g:=good.resolve_right (not_not.mpr n)
   rw [n,zero_mul,eq_comm,mul_eq_zero] at e
   rw [Point.add_of_Y_eq (sub_eq_zero.mp (e.resolve_left g)) (sub_eq_zero.mp n),n]
   rw [show third V x y u (M V x y u) 0=(-(M V x y u)^3) • ![0,1,0] by
    rw [third,WeierstrassCurve.Projective.smul_fin3]
    simp; ring]
   exact (Point.coords_origin V).smul ((isUnit_iff_ne_zero.mpr g).pow _).neg
 have l:=sub_ne_zero.mp n
 rw [Point.add_some (not_and_of_not_right _ l)]
 rw [third_of_slope _ _ _ _ _ _ (V.toAffine.slope x u y v)]
 · rw [SmPoint.Coords,SmPoint.val_interp_some]
   exact (Point.coords_affine ..).smul ((isUnit_iff_ne_zero.mpr n).pow _)
 · by_cases a:x=u
   · have b:=Y_eq_of_Y_ne h.1 k.1 a l
     subst u; subst v
     rw [slope_of_Y_ne rfl l,N,mul_div_cancel₀ _ (sub_ne_zero.mpr l),M]
     ring
   · rw [slope_of_X_ne a, ← mul_div_assoc,e,mul_div_cancel_right₀ _ (sub_ne_zero.mpr a)]
end Chord
namespace SmPoint
variable {W:WeierstrassCurve R}
lemma aff_specialize (p:SmPoint W) {x y h} (e:p.val=Point.affine x y h) (i:R →+* K):
  ∃ g,p.value i = .some (i x) (i y) g:=by
 let V:=W.map i
 have k:(p.map i rfl).val=Point.affine _ _ (h.map i):=by
  rw [val_map,e,Point.map_affine]
 have g:=(Point.regular_affine (h.map i)).mp (k ▸ (p.map i rfl).property)
 exact ⟨g,(interp V).symm_apply_eq.mpr (ext k)⟩
open IsLocalRing Chord
variable [IsLocalRing R] [IsDomain R]
lemma sum_of_aff (p q:SmPoint W) (e:p.red=q.red)
  (hp:p.val.proj.InChart 2) (hq:q.val.proj.InChart 2):
  ∃ z,IsSum p q z:=by
 let i:=residue R
 obtain ⟨x,y,h,a⟩:=p.val.inChart_iff.mp hp
 obtain ⟨u,v,g,b⟩:=q.val.inChart_iff.mp hq
 have r:p.value i=q.value i:=congrArg read e
 obtain ⟨d,d'⟩:=p.aff_specialize a i
 obtain ⟨k,k'⟩:=q.aff_specialize b i
 rw [d',k',WeierstrassCurve.Affine.Point.some.injEq] at r
 have redGood:i (M W x y u)≠0∨i (N W y u v)≠0:=by
  rw [map_M,map_N,r.1,r.2]
  exact tangent _ _ _ k
 apply sum_of_coords p q (third W x y u (M W x y u) (N W y u v))
 intro K _ _ j
 obtain ⟨_,cp⟩:=p.aff_specialize a j
 obtain ⟨_,cq⟩:=q.aff_specialize b j
 rw [map_third,map_M,map_N,cp,cq]
 apply coords_third
 have t {x:R} (h:i x≠0):j x≠0:=
  ((isUnit_of_map_unit i _ (isUnit_iff_ne_zero.mpr h)).map j).ne_zero
 rw [← map_M, ← map_N]
 exact redGood.imp t t
lemma exists_sum (r:SmPoint W) (hr:r.val.proj.InChart 2) (p q:SmPoint W):
  ∃ z,IsSum p q z:=
 sum_of_shift sum_of_aff r hr p q
end SmPoint
end CurveBSD.BSD.Common.Cubic
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Mat Filter Topology
open scoped Classical
variable {J K I α β:Type} [Field K] {m:Hub J K}
 {A B A' B':Shape J}
namespace Pulse
variable {r:Pulse m}
structure Port (m:Hub J K) (A:Shape J) where
 {side:Shape J}
 {bank:Shape J}
 F:Col m side
 G:Col m bank
 head:Mat A side K
 check:Mat bank side K
variable {X:Port m A} {X':Port m A'}
structure Plug (X:Port m A) (X':Port m A') where
 map:Mat A' A K
 side:Mat X'.side X.side K
 bank:Mat X'.bank X.bank K
 free:X'.F.Free X.F side
 spare:X'.G.Free X.G bank
 main:(Mat.mm X'.head side)=(Mat.mm map X.head)
 sq:(Mat.mm X'.check side)=(Mat.mm bank X.check)
structure Circuit (r:Pulse m) (A B:Shape J) where
 x:Port m A
 y:Port m B
 hx:r.FiniteBid x.G x.F x.check
 hy:r.FiniteBid y.F y.G y.check.tr
namespace Circuit
variable (z:r.Circuit A B)
def lift (L:Mat B A K):=(Mat.mm z.y.head.tr (Mat.mm L z.x.head))
def debt (L:Mat B A K) (τ:ℝ):=
 r.oldResidual z.y.F z.x.F z.x.G z.y.G (z.lift L) (m.cash τ•z.x.check) (m.cash τ•z.y.check.tr)
structure Rank (L:Mat B A K) (c:ℝ):Prop where
 finite:r.FiniteBid z.y.F z.x.F (z.lift L)
 tendsto:Tendsto (z.debt L) atTop (𝓝 c)
end Circuit
structure Mono (r:Pulse m) (I:Type) where
 ink:I → J → K
 ok (i:I):m.OK (ink i•(1:Mat (1:Shape J) 1 K))
def Mono.scalar (T:r.Mono I) (i:I):Mat (1:Shape J) 1 K:=T.ink i•1
lemma Mono.sound (T:r.Mono I):r.Sound (root m) (root m) T.scalar:=r.sound T.ok
variable [Fintype I]
def reed (r:Pulse m) (I α:Type) [Fintype I] [Fintype α]:r.Pen I:=
 ⟨m.here (gray α*gray I),m.here (gray α),slot (gray α),
  r.sound (α:=α×I) (fun _ => m.ok_slot _)⟩
def whistle (r:Pulse m) (I β:Type) [Fintype I] [Fintype β]:r.Pen I:=
 ⟨m.here (gray β),m.here (gray β*gray I),fun i => (slot (gray β) i).tr,
  r.sound (fun _ => (m.ok_slot _).tr)⟩
variable [Fintype α] [Fintype β]
lemma reed_arrow {s:I → Mat (gray β:Shape J) (gray α) K} (h : ∀ i,m.OK (s i)):
  (r.reed I α).Arrow (r.whistle I β) s:=by
 have ha (i):=(h i).mm (m.ok_slot i).tr
 have hb (i):=(m.ok_slot i).mm (h i)
 refine ⟨r.sound h,_,_,(Hub.OK.sum ha Finset.univ).free.bdd,
  (Hub.OK.sum hb Finset.univ).free.bdd, ?_, ?_⟩
 · simp [reed,whistle,apply_ite (mm _)]
 · simp [reed,whistle, ← mm_assoc,apply_ite mm,ite_apply]
namespace Circuit
variable (z:r.Circuit A B)
abbrev host (X:Port m A) (α:Type) [Fintype α]:=X.F.prod (m.here (gray α))
abbrev annex (X:Port m A) (I α:Type) [Fintype I] [Fintype α]:=
 X.G.prod (m.here (gray α*gray I))
def b (z:r.Circuit A B) (α:Type) [Fintype α] (i:I):=
 (Mat.kron z.x.check (slot (gray α) i))
def c (z:r.Circuit A B) (β:Type) [Fintype β] (i:I):=
 (Mat.kron z.y.check.tr ((slot (gray β) i).tr))
lemma hb (α:Type) [Fintype α]:
  r.Sound (annex z.x I α) (host z.x α) (z.b α):=
 z.hx.cross (r.reed I α).ok
lemma hc (β:Type) [Fintype β]:
  r.Sound (host z.y β) (annex z.y I β) (z.c β):=
 z.hy.cross (r.whistle I β).ok
def cost (z:r.Circuit A B) (t:r.Tune I) (α β:Type) [Fintype α] [Fintype β] (x):=
 t.depth (host z.y β) (host z.x α) (annex z.x I α) (annex z.y I β)
  x (z.b α) (z.c β)
variable {z} (t:r.Tune I)
lemma paid {L v} (h:z.Rank L v)
  {s:I → Mat (gray β:Shape J) (gray α) K} (hs : ∀ i,m.OK (s i)):
  z.cost t α β (fun i => (Mat.kron (z.lift L) (s i))) =
   v*t.price (m.here (gray β)) (m.here (gray α)) s:=by
 let d:r.Deal:=⟨z.y.F,z.x.F,z.x.G,z.y.G,z.lift L,z.x.check,z.y.check.tr,
  v,h.finite,z.hx,z.hy,h.tendsto⟩
 have k:=d.arrow t (reed_arrow hs)
 exact k
def corner (z:r.Circuit A B) (w:I → Mat B A K) (i:I):=
 (Mat.kron (z.lift (w i)) ((1:Mat (1:Shape J) 1 K)))
structure Quote (z:r.Circuit A B) (t:r.Tune I) (w:I → Mat B A K) (v:ℝ):Prop where
 sound:r.Sound (host z.y Unit) (host z.x Unit) (z.corner w)
 bound:z.cost t Unit Unit (z.corner w)≤v
namespace Quote
variable {t} {w w':I → Mat B A K} {v v':ℝ}
lemma zero:z.Quote t 0 0:=by
 have e:(z.corner 0:I → _)=0:=by funext i; simp [corner,lift]
 constructor <;> rw [e]
 · exact r.sound_zero ..
 · exact (t.depth_le (r.sound_zero ..) (z.hb _) (z.hc _)).trans_eq t.zero
lemma add (h:z.Quote t w v) (g:z.Quote t w' v'):
  z.Quote t (w+w') (v+v'):=by
 have e:z.corner (w+w')=z.corner w+z.corner w':=by funext i; simp [corner,lift]
 constructor <;> rw [e]
 · exact h.sound.add g.sound
 · exact (t.depth_add h.sound g.sound (z.hb _) (z.hc _)).trans (add_le_add h.bound g.bound)
lemma sum {f:α → I → Mat B A K} {b:α → ℝ}
  (h : ∀ i,z.Quote t (f i) (b i)):z.Quote t (∑ i,f i) (∑ i,b i):=by
 generalize (Finset.univ:Finset α)=s
 induction s using Finset.induction_on with
 | empty => simpa using (show z.Quote t 0 0 from zero)
 | @insert i s hi ih => simpa [hi] using (h i).add ih
lemma collect {L c} (hr:z.Rank L c) (T:r.Mono I)
  (h:z.Quote t (fun i => T.ink i•L) v):
  c*t.price (root m) (root m) T.scalar≤v:=by
 refine le_trans ?_ h.bound
 rw [show z.corner (fun i => T.ink i•L)=fun i => (Mat.kron (z.lift L) (T.scalar i)) by
  funext i; simp [corner,lift,Mono.scalar]]
 exact (paid t hr T.ok).ge
end Quote
end Circuit
def key (j i:I):Mat (1:Shape J) 1 K:=if j=i then 1 else 0
omit [Fintype I] in
lemma ok_key (m:Hub J K) (j i:I):m.OK (key j i):=by
 rw [key]; split
 · exact m.ok_one ..
 · exact m.ok_zero ..
def Tune.note (t:r.Tune I) (j:I):=t.price (root m) (root m) (key j)
namespace Circuit
lemma harvest_key {z:r.Circuit A B} (t:r.Tune I) {W c} (h:z.Rank W c) (j:I):
  z.Quote t (fun i => if j=i then -W else 0) (c*t.note j):=by
 have e:z.corner (fun i => if j=i then -W else 0)=fun i => (Mat.kron (z.lift W) (-key j i)):=by
  funext i
  by_cases a:j=i <;> simp [key,corner,lift,a]
 constructor <;> rw [e]
 · exact h.finite.cross (r.sound (ok_key m j)).neg
 · exact le_of_eq ((paid t h (fun i => (ok_key m j i).neg)).trans
    (congrArg (c * ·) (t.price_neg (r.sound (ok_key m j)))))
end Circuit
section
variable (p:α → Plug X X')
def spring := ∑ j,(Mat.kron ((p j).side) (stem j))
def wire (I:Type) [Fintype I] := ∑ j,(Mat.kron ((p j).bank) (((Mat.kron (stem j) ((1:Mat (gray I) (gray I) K))))))
lemma free_spring:
  (Circuit.host X' α).Free (Circuit.host X Unit) (spring p):=
 Col.Free.sum (fun j => (p j).free.kron (m.ok_stem j).free) _
lemma free_wire:
  (Circuit.annex X' I α).Free (Circuit.annex X I Unit) (wire p I):=
 Col.Free.sum (fun j => (p j).spare.kron ((m.ok_stem j).kron (m.ok_one _)).free) _
lemma spring_wire (i:I):
  (Mat.mm ((Mat.kron X'.check (slot (gray α) i))) (spring p)) =
   (Mat.mm (wire p I) ((Mat.kron X.check (slot (gray Unit) i)))):=by
 rw [spring,mm_sum,wire,sum_mm]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [kron_mm,kron_mm,slot_kron,(p j).sq]
lemma wire_spring (i:I):
  (Mat.mm ((spring p).tr) ((Mat.kron X'.check.tr ((slot (gray α) i).tr)))) =
   (Mat.mm ((Mat.kron X.check.tr ((slot (gray Unit) i).tr))) ((wire p I).tr)):=by
 simpa using congrArg tr (spring_wire p i)
end
def catchMat (p:α → Mat A' A K) (q:β → Mat B' B K) (L:Mat B' A' K)
  (s:Mat (gray β:Shape J) (gray α) K):=
 ∑ k, ∑ j,ink s k j•((Mat.mm ((q k).tr) ((Mat.mm L (p j)))))
namespace Circuit
variable (z:r.Circuit A B) (z':r.Circuit A' B')
 (p:α → Plug z.x z'.x) (q:β → Plug z.y z'.y) (L:Mat B' A' K)
lemma attach (P:Plug z.x z'.x) (Q:Plug z.y z'.y):
  (Mat.mm Q.side.tr ((Mat.mm (z'.lift L) P.side)))=z.lift ((Mat.mm Q.map.tr (Mat.mm L P.map))):=by
 have h:=congrArg tr Q.main
 rw [tr_mm,tr_mm] at h
 rw [lift,mm_assoc,← mm_assoc Q.side.tr,h]
 simp [lift,P.main]
lemma strikes (s:Mat (gray β:Shape J) (gray α) K):
  (Mat.mm ((spring q).tr) ((Mat.mm ((Mat.kron (z'.lift L) s)) (spring p)))) =
   (Mat.kron (z.lift (catchMat (fun j => (p j).map) (fun k => (q k).map) L s)) ((1:Mat (1:Shape J) 1 K))):=by
 rw [spring,tr_sum,sum_mm,spring]
 unfold catchMat
 conv_rhs =>
  rw [lift,sum_mm,mm_sum,sum_kron]
 refine Finset.sum_congr rfl fun k _ => ?_
 rw [mm_sum,mm_sum,sum_mm,mm_sum,sum_kron]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [tr_kron,kron_mm,kron_mm,mark,attach,kron_smul,smul_mm,mm_smul,smul_kron]
 rfl
variable {z z' L} (t:r.Tune I)
lemma harvest {c:ℝ} (h:z'.Rank L c)
  {s:I → Mat (gray β:Shape J) (gray α) K} (g : ∀ i,m.OK (s i)):
  z.Quote t (fun i => catchMat (fun j => (p j).map) (fun k => (q k).map) L (s i))
   (c*t.price (m.here (gray β)) (m.here (gray α)) s):=by
 have k:z.corner (fun i => catchMat (fun j => (p j).map) (fun k => (q k).map) L (s i)) =
   (fun i => (Mat.mm ((spring q).tr) ((Mat.mm ((Mat.kron (z'.lift L) (s i))) (spring p))))):=
  funext (fun i => (strikes z z' p q L (s i)).symm)
 have u:=h.finite.cross (r.sound g)
 constructor
 · rw [k]
   exact (u.right (free_spring p)).left (free_spring q).tr
 · rw [← paid t h g]
   exact t.depth_compress u (z'.hb _) (z'.hc _) (z.hb _) (z.hc _)
    (free_spring q).tr (free_spring p) (free_wire p).bdd (free_wire q).tr.bdd
    (spring_wire p) (wire_spring q) (congrFun k.symm)
variable (T:r.Mono I)
lemma yield_bound {z':r.Circuit A' B'} (p:α → Plug z.x z'.x)
  (q:β → Plug z.y z'.y)
  {W l} (h:z.Rank W l) {L n} (k:z'.Rank L n)
  {d:I → Mat B A K} {v:I → ℝ} (hd : ∀ i,z.Rank (d i) (v i))
  {s:I → Mat (gray β:Shape J) (gray α) K} (g : ∀ i,m.OK (s i))
  (eq : ∀ i,
   catchMat (fun j => (p j).map) (fun j => (q j).map) L (s i) =
    d i+T.ink i•W):
  l*t.price (root m) (root m) T.scalar ≤
   n*t.price (m.here (gray β)) (m.here (gray α)) s + ∑ i,v i*t.note i:=by
 have b:=(harvest (z:=z) p q t k g).add
  (Quote.sum (fun i => harvest_key t (hd i) i))
 apply Quote.collect h T
 convert b using 1
 funext i; simp [eq]
end Circuit
end Pulse
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open H SharedCat
open scoped NNReal
variable {A:Arith}
open Set MeasureTheory
variable {p f g:Profile}
private structure Chip (F:Level) (f q:Profile):Prop where
 packet:q.IsPacket
 level:q.AtLevel F
 witness x:0<q x → ∃ y,F.resTime x=F.resTime y∧q x<f y
private lemma chip (F:Level) (hf:f.Basic) {r:ℝ} (hr:0<r):
  ∃ q:ℕ → Profile,(∀ n,Chip F f (q n)) ∧
   ∀ᵐ x ∂volume,r<f x → ∃ n,r≤q n x:=by
 classical
 let S:={x | r<f x}
 have s:MeasurableSet S:=measurableSet_lt measurable_const f.measurable
 obtain ⟨L,hL⟩:=hf.compact
 have b (x) (hx:x∈S) : |x.t| ≤ L:=hL x (hr.trans hx).ne'
 have sf:volume S≠⊤:=
  ((measure_mono (fun x h => abs_le.mp (b x h))).trans_lt
   (TimeType.isCompact_preimage_t isCompact_Icc).measure_lt_top).ne
 suffices h : ∀ ε:ENNReal,ε≠0 →
   ∃ q,Chip F f q∧volume {x∈S | ¬ r≤q x}<ε by
  obtain ⟨d,_,pos,lim⟩:=exists_seq_strictAnti_tendsto (0:NNReal)
  choose q c l using fun n => h (d n) (by simp [(pos n).ne'])
  refine ⟨q,c,ae_iff.mpr ?_⟩
  simp only [not_forall,not_exists]
  apply le_antisymm _ zero_le
  have lim':=ENNReal.tendsto_coe.mpr lim
  exact ge_of_tendsto' lim' (fun n => (measure_mono (by grind)).trans (l n).le)
 intro ε he
 haveI:Measure.Regular (volume:Measure TimeAxis):=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
 obtain ⟨K,k,c,m⟩:=s.exists_isCompact_sdiff_lt sf he
 let U:=F.resTime ⁻¹' (F.resTime '' K)
 have bu : ∀ x∈U, |x.t| ≤ L:=by
  rintro x ⟨y,hy,e⟩
  rw [← show y.t=x.t by simpa using congrArg TimeType.t e]
  exact b y (k hy)
 have cu:IsCompact U:=
  (TimeType.isCompact_preimage_t isCompact_Icc).of_isClosed_subset
   ((c.image F.continuous_resTime).isClosed.preimage F.continuous_resTime)
   (fun x h => abs_le.mp (bu x h))
 let a:=U.indicator (fun _ => r)
 have fac:Function.FactorsThrough a F.resTime:=fun _ _ e => by simp [a,U,indicator,e]
 have iff (x):a x≠0 ↔ x∈U:=by simp [a,indicator,hr.ne']
 let q:Profile:=⟨a,⟨F,fac⟩,fun g₀ =>
  (measurable_const.indicator cu.measurableSet).comp (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g₀) continuous_id continuous_const).measurable,
  Profile.Tail.of_compact ⟨L,fun x h => bu x ((iff x).mp h)⟩
   ⟨r,fun x => by by_cases h:x∈U <;> simp [a,h,abs_of_pos hr,hr.le]⟩⟩
 have high x (h:x∈U):q x=r:=indicator_of_mem h (fun _ => r)
 refine ⟨q,⟨⟨⟨r,hr,fun x h => high x ((iff x).mp h)⟩, ?_⟩,fac,?_⟩,
  (measure_mono (s:={x∈S | ¬ r≤q x}) (fun x ⟨hx,l⟩ => (show x∈S \ K from
   ⟨hx,fun hx => l (high x ⟨x,hx,rfl⟩).ge⟩))).trans_lt m⟩
 · rwa [show {x | q x≠0}=U from Set.ext iff]
 · intro x hx
   have u:=(iff x).mp hx.ne'
   rw [high x u]
   obtain ⟨y,hy,e⟩:=u
   exact ⟨y,e.symm,k hy⟩
lemma exhaust_mass {q:ℕ → Profile} (h : ∀ n,0≤q n) (le : ∀ n,q n≤f)
  (lim : ∀ᵐ x ∂volume,Tendsto (fun n => q n x) atTop (𝓝 (f x))):
  Tendsto (fun n => |q n-f|.mu) atTop (𝓝 0):=by
 rw [← integral_zero TimeAxis ℝ (μ:=volume)]
 refine tendsto_integral_of_dominated_convergence f
  (fun n => (Profile.measurable _).aestronglyMeasurable) f.integrable
  (fun n => .of_forall fun x => ?_) ?_
 · simp [abs_of_nonpos (sub_nonpos.mpr (le n x)),abs_of_nonneg (sub_nonneg.mpr (le n x)),show 0≤q n x from h n x]
 · filter_upwards [lim] with x l
   simpa using (l.sub_const (f x)).abs
variable {T:Tape A} [T.Base]
private lemma gen (F:Level) (hf:f.Basic)
  {a:ℝ} (P:Set (Cut (T.obj a))) (cl:IsClosed P)
  (up : ∀ {x y},x≤y → x∈P → y∈P)
  (inf : ∀ {x y},x∈P → y∈P → x⊓y∈P)
  (pkt : ∀ q,Chip F f q → T.kernel a q∈P):
  T.kernel a f∈P:=by
 let R:={r:ℚ // 0<r}
 have:Nonempty R:=⟨1,one_pos⟩
 choose q c h using fun r:R => chip F hf (Rat.cast_pos.mpr r.2)
 obtain ⟨i,sur⟩:=exists_surjective_nat (R×ℕ)
 let d k:=q (i k).1 (i k).2
 let e n:=(Finset.range (n+1)).sup' ⟨n,by simp⟩ d
 have he n:0≤e n∧T.kernel a (e n)∈P:=by
  refine Finset.sup'_induction (p:=fun x => 0≤x∧T.kernel a x∈P) _ _ ?_
   (fun k _ => ⟨(c ..).packet.basic.nonneg,pkt _ (c ..)⟩)
  rintro x ⟨hx,h1⟩ y ⟨hy,h2⟩
  rw [T.kernel_sup _ hx hy]
  exact ⟨hx.trans le_sup_left,inf h1 h2⟩
 have nn n:0≤f⊓e n:=le_inf hf.nonneg (he n).1
 refine cl.mem_of_tendsto (T.tendsto_kernel _ hf.nonneg (.of_forall nn)
  (exhaust_mass nn (fun _ => inf_le_left) ?_)) (.of_forall fun n =>
   up (T.kernel_antitone _ (nn n) inf_le_right) (he n).2)
 filter_upwards [ae_all_iff.mpr h] with x hx
 refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb =>
  .of_forall fun _ => lt_of_le_of_lt inf_le_left hb⟩
 rcases lt_or_ge b 0 with hb'|hb'
 · exact .of_forall fun n => hb'.trans_le (nn n x)
 obtain ⟨r,br,rx⟩:=exists_rat_btwn hb
 let s:R:=⟨r,Rat.cast_pos.mp (hb'.trans_lt br)⟩
 obtain ⟨l,hl⟩:=hx s rx
 obtain ⟨k,hk⟩:=sur (s,l)
 filter_upwards [eventually_ge_atTop k] with n hn
 have h:q s l≤e n:=by
  rw [← show d k=q s l by simp [d,hk]]
  exact Finset.le_sup' _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
 exact lt_min hb (br.trans_le (hl.trans (h x)))
structure FramePair (p:Profile) where
 f:Profile
 g:Profile
 first:f.Basic
 second:g.Basic
 test:p.TestPair f g
variable (T) (a b:ℝ)
def frame (m:FramePair p):=
 box (T.kernel a m.f) (T.kernel b m.g)
def wall (p:Profile) := ⨅ m:FramePair p,frame T a b m
omit [T.Base] in
lemma wall_le (hf:f.Basic) (hg:g.Basic) (t:p.TestPair f g):
  wall T a b p≤box (T.kernel a f) (T.kernel b g):=
 iInf_le (frame T a b) (⟨f,g,hf,hg,t⟩:FramePair p)
lemma packets {F:Level} (hF:p.AtLevel F) {Z}
  (h : ∀ f g:Profile,f.AtLevel F → g.AtLevel F → f.IsPacket → g.IsPacket →
   p.StrictPair f g → Z≤box (T.kernel a f) (T.kernel b g)):
  Z≤wall T a b p:=by
 have cont:=box_continuous (X:=T.obj a) (Y:=T.obj b)
 have l (x:Cut (T.obj a)):=cont.comp ((continuous_const (y:=x)).prodMk continuous_id)
 have r (y:Cut (T.obj b)):=cont.comp (continuous_id.prodMk (continuous_const (y:=y)))
 refine le_iInf fun m => gen (T:=T) (a:=a) F m.first {X | Z≤box X (T.kernel b m.g)}
  (isClosed_le continuous_const (r (T.kernel b m.g)))
  (fun e x => le_trans x (box_mono e le_rfl)) ?_ ?_
 · intro x y hx hy
   exact (le_inf hx hy).trans_eq (inf_box ..).symm
 intro u hu
 refine gen (T:=T) (a:=b) F m.second {Y | Z≤box (T.kernel a u) Y}
  (isClosed_le continuous_const (l (T.kernel a u)))
  (fun e x => le_trans x (box_mono le_rfl e)) ?_ ?_
 · intro x y hx hy
   exact (le_inf hx hy).trans_eq (box_inf ..).symm
 intro v hv
 refine h _ _ hu.level hv.level hu.packet hv.packet ?_
 intro x y hx hy
 obtain ⟨s,e,l⟩:=hu.witness x hx
 obtain ⟨t,d,k⟩:=hv.witness y hy
 rw [show x.R=s.R by simpa using congrArg TimeType.R e,
   show y.R=t.R by simpa using congrArg TimeType.R d,
   show p (y*x⁻¹)=p (t*s⁻¹) from hF (by simp [d,e])]
 exact (add_lt_add (mul_lt_mul_of_pos_left l s.R_pos)
  (mul_lt_mul_of_pos_left k t.R_pos)).trans_le (m.test s t (hx.trans l) (hy.trans k))
omit [T.Base] in
lemma wall_anti:Antitone (wall T a b):=by
 intro p q le
 refine le_iInf fun m => wall_le T a b m.first m.second ?_
 exact fun x y hx hy => (m.test x y hx hy).trans
  (mul_le_mul_of_nonneg_left (le _) y.R_pos.le)
lemma wall_limit {q:ℕ → Profile} (mono:Monotone q) (le : ∀ n,q n≤p)
  (l : ∀ n,(q n).Lsc) (lim : ∀ z,Tendsto (fun n => q n z) atTop (𝓝 (p z))):
  Tendsto (fun n => wall T a b (q n)) atTop (𝓝 (wall T a b p)):=by
 suffices e:(⨅ n,wall T a b (q n))=wall T a b p by
  rw [← e]
  exact tendsto_atTop_iInf (fun _ _ h => wall_anti T a b (mono h))
 obtain ⟨F,hF⟩:=p.level
 refine le_antisymm (packets T a b hF ?_) (le_iInf fun n => wall_anti T a b (le n))
 intro f g _ _ hf hg h
 suffices t : ∃ n,(q n).TestPair f g by
  obtain ⟨n,t⟩:=t
  exact iInf_le_of_le n (wall_le T a b hf.basic hg.basic t)
 obtain ⟨r,pr,er⟩:=hf.height
 obtain ⟨s,ps,es⟩:=hg.height
 let z (x:TimeAxis×TimeAxis):=x.2*x.1⁻¹
 let U n:={x:TimeAxis×TimeAxis |
  x.1.R*r+x.2.R*s<x.2.R*q n (z x)}
 have ho n:IsOpen (U n):=by
  have k:LowerSemicontinuous (fun x => (x:TimeAxis×TimeAxis).2.R*q n (z x)):=
   Profile.lsc_mul_left (TimeType.continuous_R.comp continuous_snd) (fun x => x.2.R_pos) ((l n).lsc.comp (by unfold z; fun_prop))
  have c:Continuous (fun x => (x:TimeAxis×TimeAxis).1.R*r+x.2.R*s):=((TimeType.continuous_R.comp continuous_fst).mul continuous_const).add ((TimeType.continuous_R.comp continuous_snd).mul continuous_const)
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  simp only [U,Set.mem_ofPred] at hx
  obtain ⟨u,d,e⟩:=exists_between hx
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds d),k x u e] with y d' e'
  exact d'.trans e'
 have cover:{x | f x≠0} ×ˢ {x | g x≠0} ⊆ ⋃ n,U n:=by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have t:=h x y ((er _ hx).symm ▸ pr) ((es _ hy).symm ▸ ps)
  rw [er _ hx,es _ hy] at t
  exact mem_iUnion.mpr (((lim _).const_mul _).eventually_const_lt t).exists
 obtain ⟨s,k⟩:=(hf.compact.prod hg.compact).elim_finite_subcover U ho cover
 refine ⟨s.sup id,fun x y hx hy => ?_⟩
 rw [er _ hx.ne',es _ hy.ne']
 obtain ⟨i,hi,t⟩:=mem_iUnion₂.mp (@k (x,y) ⟨hx.ne',hy.ne'⟩)
 exact le_trans (le_of_lt t) (mul_le_mul_of_nonneg_left (mono (Finset.le_sup (f:=id) hi) _) y.R_pos.le)
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter Topology CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
variable {A:Arith} {X:A.C} [Shifts A] [H.Good A]
open Lens
variable {T:Tape A} [T.Good] {w:ℝ} {z:TimeAxis}
 {q:Lens T w z} [Neutral X]
namespace Test
variable (t:Test X) {d:Depth A} {x y:Cut (q.glass ⊗ X)}
private def delta (q:Lens T w z) (d:Depth A) (x:Cut (q.glass ⊗ X)):=
 t.b*dirDist x (cylR _ (t.target.f z)) -
  d.fee x (cylR _ (t.target.f z))/z.R
omit [H.Good A] [T.Good] in
private lemma vis (q:Lens T w z):
  Visible (cylR q.glass (t.target.f z)):=
 (rational_top _).visible.tensor (t.target.act.visible _)
omit [T.Good] in
private lemma lower (cost:d.cost/z.R≤t.b) (hx:Rational x):
  0≤t.delta q d x:=by
 rw [delta,sub_nonneg]
 refine (div_le_div_of_nonneg_right (d.fee_le hx.visible (t.vis _)) z.R_pos.le).trans ?_
 rw [mul_div_assoc,mul_comm]
 exact mul_le_mul_of_nonneg_right cost (dirDist_nonneg ..)
omit [T.Good] in
private lemma excess (cost:d.cost/z.R≤t.b) (hx:Rational x) (hy:Rational y):
  let u:=cylR q.glass (t.target.f z)
  d.excess x u/z.R≤d.excess y u/z.R+t.radius*dist x y:=by
 intro u
 unfold radius
 split
 · rename_i h
   have:u=⊥:=by simp [u,h,cylR]
   simp [this,Depth.excess,Depth.fee,d.sp_eq (rational_bot _),Depth.spec_bot,
    d.size_sp hx.visible,d.size_sp hy.visible]
 · rw [← sub_le_iff_le_add', ← sub_div]
   refine le_trans ?_ (mul_le_mul_of_nonneg_right cost dist_nonneg)
   rw [div_mul_eq_mul_div,dist_eq_dirDist_add]
   refine div_le_div_of_nonneg_right ?_ z.R_pos.le
   unfold Depth.excess
   have h:d.fee y u≤d.fee y x+d.fee x u:=dirDist_triangle ..
   linarith only [h,
    d.fee_le hy.visible hx.visible,mul_le_mul_of_nonneg_right (dirDist_triangle x y u) d.cost_nonneg]
private lemma upper {δ:ℝ} (cost:d.cost/z.R∈Set.Icc (t.b-δ) t.b)
  (hx:Rational x) (hy:Rational y):
  t.delta q d x ≤
   q.m*(δ*P2.H.mass X)+d.excess y (cylR _ (t.target.f z))/z.R +
    t.radius*dist x y:=by
 rw [add_assoc]
 refine le_trans ?_ (add_le_add le_rfl (t.excess cost.2 hx hy))
 let u:=cylR q.glass (t.target.f z)
 have c:dirDist x u≤q.m*P2.H.mass X:=by
  simpa [mass_tensor,q.glass_mass] using (dirDist_le_size x u).trans (size_cut_le _)
 have b:=mul_le_mul (show t.b-d.cost/z.R≤δ by linarith only [cost.1]) c
  (dirDist_nonneg ..) (by linarith only [cost.1,cost.2])
 change t.b*dirDist x u-d.fee x u/z.R≤_+d.excess x u/_
 unfold Depth.excess
 linear_combination b
end Test
private def now (p:q.Pair X) (b:Tilt (Cut X)):Game (q.glass ⊗ X):=
 ⟨z,b.via (cylR q.glass),p.dest⟩
private structure StepOK (g f:Game (q.glass ⊗ X)) (p:q.Pair X)
  (ts:List (Test X)) (η:ℝ) (C:Cut (q.glass ⊗ X)):Prop where
 bounded:Bounded p.dest.depth
 area:Game.Area ⊤ g f (q.m*η) (variance ts)
 lower s x:Rational x → g.score s x≤f.score s x
 point s:f.score s C≤g.score s C+q.m*η
 chosen : ∃ U,Solution T w ts U ∧ ∃ Y,Rational Y∧dist U Y≤q.m*η ∧
  -cutDeg Y/z.R≤q.m*η ∧
  p.source.due Y/z.R≤q.m*(loss ts+η)
private lemma StepOK.append {g f k:Game (q.glass ⊗ X)} {p r:q.Pair X}
  {ts us:List (Test X)} {C} {ε η:ℝ}
  (h:StepOK g f p ts ε C) (h':StepOK f k r us η C)
  (c:p.dest.depth.Coprm r.dest.depth):
  StepOK g k (p.plus r c) (us ++ ts) (ε+η) C where
 bounded:=h.bounded.add h'.bounded
 area:=by
  rw [mul_add,var_append,add_comm (variance us)]
  exact h.area.trans h'.area
 lower s x hx:=(h.lower s x hx).trans (h'.lower s x hx)
 point s:=by linarith only [h.point s,h'.point s]
 chosen:=by
  obtain ⟨U,u,Y,hy,dy,cy,py⟩:=h.chosen
  obtain ⟨V,v,Z,hz,dz,cz,pz⟩:=h'.chosen
  rw [loss_append,add_comm ε,mul_add]
  refine ⟨_,v.append u,_,hz.inf hy,(dist_inf_le_add ..).trans (add_le_add dz dy),?_,?_⟩
  · have c : -cutDeg (Z⊓Y) ≤ -cutDeg Z + -cutDeg Y:=by
     linarith only [hz.supermodular hy,cutDeg_nonpos (Z⊔Y)]
    exact (div_le_div_of_nonneg_right c z.R_pos.le).trans
     (by rw [add_div]; exact add_le_add cz cy)
  · simp only [Lens.Pair.plus,Fees.plus]
    rw [add_div,add_add_add_comm,mul_add,add_comm (q.m*_)]
    have m:=hz.inf hy
    exact add_le_add
     ((div_le_div_of_nonneg_right (p.source.mono m hy inf_le_right) z.R_pos.le).trans py)
     ((div_le_div_of_nonneg_right (r.source.mono m hz inf_le_left) z.R_pos.le).trans pz)
namespace Test
variable (t:Test X) (p:q.Pair X) (b:Tilt (Cut X))
private lemma change_eq (d:Depth A) (h:p.dest.depth.Coprm d)
  (s:ℝ) (x:Cut (q.glass ⊗ X)):
  (now (p.plus (q.single d (t.target.act.visible z)) h) b).score s x -
   (now p (b ++ [t.charge z])).score s x=t.delta q d x:=by
 simp [Game.score,now,Lens.Pair.plus,Fees.plus,Lens.single,Fees.single,charge,
  delta,Depth.fee]
 ring!
variable {δ:ℝ}
private lemma fixed (slot:Slots q t.target.f t.p t.e δ) {y} (hy:Rational y):
  Tendsto (fun n => (slot.d n).excess y (cylR q.glass (t.target.f z))) atTop (𝓝 0):=by
 let u:=cylR q.glass (t.target.f z)
 refine (slot.fixed (hy.visible.pull (q.arrow X)) ((t.vis q).pull (q.arrow X))).congr fun n => ?_
 rw [Depth.excess,Depth.excess,Depth.fee_pull _ _ hy.visible (t.vis q)]
 suffices dirDist (q.pull y) (q.pull u)=dirDist y u by rw [← this]
 refine le_antisymm (dirDist_pullCut_le ..) ?_
 simpa [pushCut_pullCut,pushCut_top_of_epi] using
  dirDist_pushCut_le (q.arrow X) (q.pull y) (q.pull u)
private lemma approx (slot:Slots q t.target.f t.p t.e δ) {ε} (he:0<ε):
  ∀ᶠ n in atTop, ∃ Y,Rational Y∧dist (t.rect T w (low n)) Y≤ε ∧
   -cutDeg Y/z.R≤ε ∧
   (slot.d n).fee Y (box q.k (t.target.f z))/z.R≤q.m*t.loss+ε:=by
 obtain ⟨y,hy,d⟩:=((t.rect_act T w).cheap 1).approx
 simp only [lo,one_mul] at d
 have s:=d.mul_const (z.R*t.b)
 rw [zero_mul] at s
 have a:=mul_pos he z.R_pos
 filter_upwards [d.eventually (ge_mem_nhds he),s.eventually (ge_mem_nhds (half_pos a)),
  hy.cheap.eventually (le_mem_nhds (neg_lt_zero.mpr a)),slot.cost,
  slot.mark _ (half_pos a)] with n dy s c cost mark
 refine ⟨_,hy.rat n,dy,(div_le_iff₀ z.R_pos).mpr (neg_le.mp c),(div_le_iff₀ z.R_pos).mpr ?_⟩
 have cost':(slot.d n).cost≤z.R*t.b:=by
  rw [mul_comm]
  exact (div_le_iff₀ z.R_pos).mp cost.2
 have i:(slot.d n).fee (y n) (t.rect T w (low n))≤ε*z.R/2:=by
  refine (Depth.fee_le _ (hy.rat n).visible ((t.rect_act T w).visible _)).trans
   ((mul_le_mul ((dirDist_le_dist ..).trans_eq (dist_comm ..)) cost'
    (Depth.cost_nonneg _) dist_nonneg).trans s)
 refine le_trans (show _≤_+_ from dirDist_triangle ..)
  ((add_le_add i mark).trans_eq ?_)
 unfold loss b
 ring
private lemma replace (bp:Bounded p.dest.depth) {η δ:ℝ} (he:0<η)
  (slot:Slots q t.target.f t.p t.e δ) (de:δ*P2.H.mass X≤η/3)
  {C:Cut (q.glass ⊗ X)} (hc:Rational C):
  ∃ r:q.Pair X, ∃ c:p.dest.depth.Coprm r.dest.depth,
   StepOK (now p (b ++ [t.charge z])) (now (p.plus r c) b) r [t] η C:=by
 have tiny:0<q.m*(η/3):=mul_pos q.pos (by positivity)
 have raw:=mul_pos tiny z.R_pos
 obtain ⟨τ,hτ,τe⟩:=shrink t.radius tiny
 obtain ⟨N,fin,rat,k⟩:=(now p (b ++ [t.charge z])).net ⊤ hτ
 obtain ⟨n,cop,cost,pt,net,Y,rY,dy,cheap,fee⟩:=
  ((slot.disjoint bp).and (slot.cost.and
   (((t.fixed slot hc).eventually (ge_mem_nhds raw)).and
    (((eventually_all_finite fin).mpr fun y hy =>
     (t.fixed slot (rat y hy)).eventually (ge_mem_nhds raw)).and
     (t.approx slot (mul_pos q.pos he)))))).exists
 let d:=slot.d n
 refine ⟨q.single d (t.target.act.visible z),cop,slot.bounded n, ?_, ?_, ?_, ?_⟩
 · rw [var_cons,var_nil,add_zero]
   refine k _ _ (q.m*(δ*P2.H.mass X)+q.m*(η/3)) _ t.rad.1
    (by linarith only [τe,mul_le_mul_of_nonneg_left de q.pos.le]) fun s x hx y hy => ?_
   rw [change_eq]
   exact (t.upper cost hx (rat y hy)).trans
    (add_le_add (add_le_add le_rfl ((div_le_iff₀ z.R_pos).mpr (net y hy))) le_rfl)
 · intro s x hx
   linarith only [t.lower cost.2 hx,t.change_eq p b d cop s x]
 · intro s
   rw [← sub_le_iff_le_add',change_eq]
   refine (t.upper cost hc hc).trans ?_
   rw [dist_self,mul_zero]
   linarith only [tiny,mul_le_mul_of_nonneg_left de q.pos.le,(div_le_iff₀ z.R_pos).mpr pt]
 · refine ⟨_,.cons _ (low n) .nil,Y,rY,by simpa using dy,cheap,?_⟩
   rw [loss_cons,loss_nil,add_zero,mul_add]
   exact fee
variable (T w z) in
private lemma reserve (lsc:t.p.Lsc) (hd:0<δ):
  ∀ᶠ q in deep T w z,Nonempty (Slots q t.target.f t.p t.e δ):=by
 obtain ⟨F,hF⟩:=t.p.level
 refine (slots T w z lsc hF t.target.act t.price ?_ hd).filter_mono (deeper _)
 intro G b hb le
 obtain ⟨F,h,safe⟩:=t.margin
 let x:=z*G.θ⁻¹
 obtain ⟨_,_,lt,r⟩:=safe.height
 have pos:0<t.p x:=pos_of_mul_pos_left (hb.trans_le le) z.R_pos.le
 have test:=safe.test G z 1 x pos (by simp [x]; constructor <;> simp [safe.pos.le]) b hb
  (le.trans (mul_le_mul_of_nonneg_right ((r x).trans
   (by linarith only [lt,safe.pos])) z.R_pos.le))
 refine (dirDist_le_dist ..).trans ?_
 rw [dist_comm]
 simpa only [lo_def,one_mul] using test
end Test
variable (T w z)
private lemma all_steps (ts:List (Test X)) (lsc : ∀ t∈ts,t.p.Lsc) {η} (he:0<η):
  ∀ᶠ q in deep T w z, ∀ C,Rational C → ∀ b, ∃ p:q.Pair X,
   StepOK (now 0 (b ++ bill ts z)) (now p b) p ts η C:=by
 induction ts generalizing η with
 | nil =>
   filter_upwards with q C _ b
   simp only [bill_nil,CurveBSD.BSD.H.Bundles.Tilt,List.append_nil]
   have m:=(mul_pos q.pos he).le
   refine ⟨0,Bounded.zero,Game.area_refl _ _ m,by simp,by simpa using m,
    _, .nil,_,rational_top _,by simpa using m,by simpa [deg_eq_zero] using m, ?_⟩
   change 0/_≤_
   simpa using m
 | cons t ts ih =>
   simp only [List.forall_mem_cons] at lsc
   have h:=half_pos he
   obtain ⟨δ,hd,de⟩:=shrink (P2.H.mass X) (div_pos h (by norm_num:(0:ℝ)<3))
   filter_upwards [ih lsc.2 h,t.reserve T w z lsc.1 hd] with q g ⟨slot⟩ C hc b
   obtain ⟨p,hp⟩:=g C hc (b ++ [t.charge z])
   obtain ⟨r,c,k⟩:=t.replace p b hp.bounded h slot de hc
   exact ⟨_,by simpa using hp.append k c⟩
variable (ts:List (Test X))
def error:=loss ts+P2.H.mass X * √(variance ts)
lemma upper (lsc : ∀ t∈ts,t.p.Lsc) {x:Cut X} (hx:Rational x)
  {ε:ℝ} (he:0<ε):
  ∀ᶠ q in deep T w z,
   let g:=offer z (bill ts z)
   ∃ (f:Game (q.glass ⊗ X)), ∃ U Y,Solution T w ts U∧Rational Y ∧
    dist U Y≤q.m*ε ∧
    q.m*(size U-loss ts-ε)≤f.score 0 (q.proj Y) ∧
    (∀ s, |f.value ⊤ s-q.m*g.value ⊤ (w+s)| ≤
     q.m*(P2.H.mass X * √(variance ts)+ε)) ∧
    |f.score 0 (cylR _ x)-q.m*g.score w x| ≤ q.m*ε:=by
 let η:=ε/4
 have hη:0<η:=by unfold η; positivity
 filter_upwards [Lens.sharp T w z X hη,all_steps T w z ts lsc hη]
  with q hs steps g
 let C:=cylR q.glass x
 have rc:Rational C:=(rational_top _).tensor hx
 obtain ⟨p,hp⟩:=steps C rc []
 let f:=now p []
 let b:=bill ts z
 let g₀:=offer z (b.via (cylR q.glass))
 change StepOK g₀ f p ts η C at hp
 obtain ⟨U,r,Y,hy,d,cost,fee⟩:=hp.chosen
 have m:=mul_pos q.pos hη
 have eq:ε=η*4:=by unfold η; ring
 rw [eq]
 refine ⟨f,U,Y,r,hy,d.trans (by linarith only [m]), ?_,fun s => ?_, ?_⟩
 · have a:size U-size Y≤η:=
    (size_sub_le_dist ..).trans (d.trans (mul_le_of_le_one_left hη.le hs.small))
   simp [Game.score,f,now]
   refine le_trans ?_ (hs.chi p hy)
   linear_combination cost+fee+mul_le_mul_of_nonneg_left a q.pos.le
 · have peak:=hp.area.peak (var_nn ts) s
   have low:g₀.value ⊤ s≤f.value ⊤ s:=
    g₀.value_le fun y ok => (hp.lower s y ok.rat).trans (f.score_le ok s)
   have v:=(value_lift_bound z b q.glass w s).trans hs.err
   rw [mass_tensor,q.glass_mass] at peak
   rw [q.glass_mass,abs_le] at v
   have nn:=mul_nonneg q.pos.le
    (mul_nonneg (mass_nonneg X) (Real.sqrt_nonneg (variance ts)))
   rw [abs_le]
   constructor <;> linarith only [peak,low,v,nn,m]
 · have u:=(score_lift z b q.glass hx w 0).trans hs.err
   rw [add_zero,q.glass_mass,abs_le] at u
   rw [abs_le]
   constructor <;> linarith only [u,m,hp.lower 0 C rc,hp.point 0]
omit [H.Good A] in
lemma error_nn:0≤error ts:= add_nonneg (loss_nn _) (mul_nonneg (mass_nonneg _) (Real.sqrt_nonneg _))

lemma rank_upper {ε:ℝ} (he:0<ε):
  ∃ U,Solution T w ts U ∧
   size U≤(offer z (bill ts z)).value ⊤ w+error ts+ε:=by
 rcases le_or_gt w 0 with hw|hw
 · have h : ∃ U,Solution T w ts U:=by
    induction ts with
    | nil => exact ⟨_,.nil⟩
    | cons t ts ih =>
      obtain ⟨_,u⟩:=ih
      exact ⟨_,.cons _ 1 u⟩
   obtain ⟨U,u⟩:=h
   refine ⟨_,u,(size_cut_le _).trans ?_⟩
   rw [mass_tensor,T.mass_obj,posPart_eq_zero.mpr hw,zero_mul]
   refine add_nonneg (add_nonneg ?_ (error_nn _)) he.le
   simpa [offer_score] using
    (offer z (bill ts z)).score_le (Arena.allows_top (rational_bot _)) w
 · have:=deep_ne T z hw
   have hp:0<ε/3:=by positivity
   obtain ⟨us,lsc,loss',var',bill',approx⟩:=polish_tests T w ts hp
   obtain ⟨q,f,U,Y,u,y,-,val,v,-⟩:=(upper T w z us lsc (rational_bot _) hp).exists
   obtain ⟨Z,s,d⟩:=approx _ u
   specialize v 0
   rw [bill',var',add_zero,abs_le] at v
   rw [loss'] at val
   have h:=val.trans (f.score_le (Arena.allows_top (y.push _)) 0)
   refine ⟨_,s,le_of_mul_le_mul_left ?_ q.pos⟩
   unfold error
   linarith only [v.2,h,mul_le_mul_of_nonneg_left ((size_sub_le_dist ..).trans d) q.pos.le]
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter Topology CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
variable {A:Arith} {X:A.C} [Shifts A] {F:Level} [Neutral X]
lemma error_lower (ts:List (Test X)):loss ts≤error ts:=
 le_add_of_nonneg_right (mul_nonneg (mass_nonneg _) (Real.sqrt_nonneg _))
lemma error_append (ts us:List (Test X)):
  error (ts ++ us)≤error ts+error us:=by
 rw [error,error,error,loss_append,var_append,add_add_add_comm (loss ts) (_ * √_),
  ← mul_add (P2.H.mass X)]
 refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
  ⟨by positivity, ?_⟩) (mass_nonneg _))
 rw [add_sq,Real.sq_sqrt (var_nn _),Real.sq_sqrt (var_nn _)]
 gcongr
 exact le_add_of_nonneg_right (by positivity)
open FreqBox
private lemma small (F:Level) {d:ℝ} (hd:0<d):
  ∃ c>0, ∀ s∈Set.Icc 0 c, ∃ p:Profile,p.Lsc∧p.AtLevel F ∧
   p.Within F 1 d∧p.mu=s:=by
 obtain ⟨i,h⟩:=((testBox_thin 0).within_pulse (z:=1) F hd).exists
 let p:=(testBox 0 i).pulse F (F.res (1:TimeAxis).g)
 have pos:0<p.mu:=mu_pulse_pos ..
 refine ⟨_,pos, ?_⟩
 rintro s ⟨nn,le⟩
 let a:=s/p.mu
 have bp:p.Lsc:=lsc_pulse ..
 have lev:p.AtLevel F:=atLevel_pulse ..
 have nz x (ne:(a•p) x≠0):p x≠0:=right_ne_zero_of_mul ne
 refine ⟨a•p,⟨⟨fun x => mul_nonneg (div_nonneg nn pos.le) (bp.nonneg x), ?_⟩, ?_⟩,
  (fun _ _ e => congrArg (a * ·) (lev e)),
  ⟨fun x => (mul_le_of_le_one_left (bp.nonneg x) ((div_le_one pos).mpr le)).trans (h.height x),
   fun x e => h.radius x (nz x e),fun x e => h.colour x (nz x e)⟩, ?_⟩
 · obtain ⟨L,hL⟩:=bp.compact
   exact ⟨L,fun x e => hL x (nz x e)⟩
 · exact (continuous_id.const_mul a).comp_lowerSemicontinuous bp.lsc
    (fun _ _ le => mul_le_mul_of_nonneg_left le (div_nonneg nn pos.le))
 · rw [Profile.mu_smul]; exact div_mul_cancel₀ _ pos.ne'
def weight (ts:List (Test X)):=(ts.map Test.b).sum
def Targets (ts:List (Test X)) (f:Target X) := ∀ t∈ts,t.target=f
lemma Targets.toll_eq {ts:List (Test X)} {f} (h:Targets ts f) (z:TimeAxis) (x:Cut X):
  toll (bill ts z) x=weight ts*dirDist x (f.f z):=by
 induction ts with
 | nil => simp [weight]
 | cons t ts ih =>
   rw [toll_bill,h _ (List.mem_cons_self ..),ih (fun u k => h u (by simp [k]))]
   exact (add_mul ..).symm
private lemma repeat_with (f:Target X) (b:ℝ≥0) (P:Profile → Prop)
  (s : ∀ η>0, ∃ F:Level, ∃ δ>0, ∀ p:Profile,
   p.AtLevel F → p.Within F 1 δ → Margin f.f p η∧P p)
  {ε} (he:0<ε):
  ∃ ts,Targets ts f∧weight ts=b∧error ts≤ε ∧
   ∀ t∈ts,t.p.Lsc∧P t.p:=by
 obtain ⟨η,hη,eh⟩:=shrink b (half_pos he)
 obtain ⟨F,δ,hδ,k⟩:=s η hη
 obtain ⟨c,hc,h⟩:=small F hδ
 have lim:Tendsto (fun n:ℕ => (b:ℝ)/n) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
 have err:Tendsto (fun n:ℕ => P2.H.mass X * √(b*((b:ℝ)/n))) atTop (𝓝 0):=by
  simpa using ((lim.const_mul (b:ℝ)).sqrt.const_mul (P2.H.mass X))
 obtain ⟨n,pos,sm,er⟩:=((eventually_gt_atTop 0).and
  ((lim.eventually_le_const hc).and (err.eventually_le_const (half_pos he)))).exists
 have pn:(0:ℝ)<n:=by exact_mod_cast pos
 obtain ⟨p,bp,lev,w,eq⟩:=h _ ⟨by positivity,sm⟩
 obtain ⟨m,hp⟩:=k p lev w
 let t:Test X:=⟨f,p,bp.toBasic,η,hη.le,m⟩
 have e:t.e=η:=rfl
 have target:t.target=f:=rfl
 change t.b=_ at eq
 have mass:n*t.b=(b:ℝ):=by rw [eq,mul_div_cancel₀ _ pn.ne']
 refine ⟨List.replicate n t,fun u h => (List.eq_of_mem_replicate h).symm ▸ target,
  by simpa [weight], ?_,fun u h => ?_⟩
 · simp only [error,loss,variance,List.map_replicate,List.sum_replicate,nsmul_eq_mul,
    Test.loss,e,← mul_assoc (n:ℝ) t.b,mass]
   have v:n*(t.radius^2)≤(b:ℝ)*((b:ℝ)/n):=by
    calc
     _≤n*(t.b^2):=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ t.rad.1 t.rad.2 _) pn.le
     _=_:=by rw [sq, ← mul_assoc,mass,eq]
   linarith only [eh,er,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt v) (mass_nonneg X)]
 · rw [List.eq_of_mem_replicate h]
   exact ⟨bp,hp⟩
variable [H.Good A]
lemma repeat_one (f:Target X) (b:ℝ≥0) {ε} (he:0<ε):
  ∃ ts,Targets ts f∧weight ts=b∧error ts≤ε ∧ ∀ t∈ts,t.p.Lsc:=by
 simpa using repeat_with f b (fun _ => True) (fun η hη => by
  obtain ⟨F,d,hd,k⟩:=f.act.thin hη
  exact ⟨F,d,hd,fun p _ h => ⟨k p h,trivial⟩⟩) he
lemma repeat_level (f:Target X) (lev:Function.FactorsThrough f.f F.resTime)
  (b:ℝ≥0) {ε d} (he:0<ε) (hd:0<d):
  ∃ ts,Targets ts f∧weight ts=b∧error ts≤ε ∧
   ∀ t∈ts,t.p.Lsc∧t.p.AtLevel F∧t.p.Within F 1 d:=by
 refine repeat_with f b (fun p => p.AtLevel F∧p.Within F 1 d) (fun η hη => ?_) he
 obtain ⟨δ,hδ,k⟩:=f.act.thin_level lev hη
 exact ⟨F,_,lt_min hδ hd,fun p l h =>
  ⟨k p (h.mono (min_le_left ..)),l,h.mono (min_le_right ..)⟩⟩
def Demand (X:A.C) [Neutral X]:=Tilt (Target X)
namespace Demand
def empty:Demand X:=([]:Tilt (Target X))
def add (d:Demand X) (f:Target X) (b:ℝ≥0):Demand X:=
 (f,b) :: (d:Tilt (Target X))
def atZ (d:Demand X) (z:TimeAxis):Tilt (Cut X):=
 Tilt.via d (fun t => t.f z)
def bid (d:Demand X) (z:TimeAxis):=offer z (d.atZ z)
lemma repeats (d:Demand X) {ε:ℝ} (he:0<ε):
  ∃ ts:List (Test X),error ts≤ε∧(∀ t∈ts,t.p.Lsc) ∧
   ∀ z,toll (bill ts z)=toll (d.atZ z):=by
 induction d generalizing ε with
 | nil =>
   refine ⟨[], ?_,by simp,fun _ => rfl⟩
   simpa [error] using he.le
 | cons r d ih =>
   obtain ⟨ts,h,e,et,lt⟩:=repeat_one r.1 r.2 (half_pos he)
   obtain ⟨us,eu,lu,k⟩:=ih (half_pos he)
   refine ⟨ts ++ us,(error_append ..).trans ((add_le_add et eu).trans_eq
    (add_halves ε)),by simpa [or_imp,forall_and] using And.intro lt lu,fun z => ?_⟩
   funext x
   rw [bill_append,toll_append,k,h.toll_eq,e]
   exact (toll_cons _ (r.1.f z,r.2) _).symm
end Demand
variable (T:Tape A) [T.Good] {w:ℝ}
lemma value_zero (z:TimeAxis) (b:Tilt (Cut X)) (t:Cut X) (hw:w≤0):
  (offer z b).value (Arena.cap t) w=0:=by
 apply le_antisymm
 · refine Game.value_le _ fun x _ => ?_
   rw [offer_score]
   exact (sub_le_self _ (toll_nonneg ..)).trans (add_nonpos
    (div_nonpos_of_nonpos_of_nonneg (cutDeg_nonpos _) z.R_pos.le)
    (mul_nonpos_of_nonpos_of_nonneg hw (size_nonneg _)))
 · simpa [offer_score] using
    (offer z b).score_le (Arena.allows_cap (rational_bot _) (bot_le (a:=t))) w
omit [Shifts A] [H.Good A] [Neutral X] in
lemma score_congr (z:TimeAxis) {b c:Tilt (Cut X)} (h:toll b=toll c):
  (offer z b).score=(offer z c).score:=by
 funext w x; rw [offer_score,offer_score,h]
lemma value_congr (z:TimeAxis) {b c:Tilt (Cut X)} (h:toll b=toll c):
  (offer z b).value=(offer z c).value:=by
 funext d w
 apply le_antisymm
 · exact Game.value_le _ fun _ hx => by rw [score_congr z h]; exact Game.score_le _ hx w
 · exact Game.value_le _ fun _ hx => by rw [score_congr z h.symm]; exact Game.score_le _ hx w
include T in
lemma Demand.same (d:Demand X) (z u:TimeAxis):
  (d.bid z).value ⊤=(d.bid u).value ⊤:=by
 funext w
 unfold Demand.bid
 suffices ∀ y v,(offer y (d.atZ y)).value ⊤ w≤(offer v (d.atZ v)).value ⊤ w from
  (this z u).antisymm (this u z)
 refine fun y v => le_of_forall_pos_le_add fun ε he => ?_
 have h:0<ε/3:=by positivity
 obtain ⟨ts,err,-,eq⟩:=d.repeats h
 obtain ⟨U,s,b⟩:=rank_upper T w v ts h
 rw [← value_congr y (eq y), ← value_congr v (eq v)]
 linarith only [b,s.lower y,error_lower ts,err]
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] [H.Good A] {X:A.C} [Neutral X]
lemma Act.inf_low {f:TimeAxis → Cut X} (hf:Act f)
  {B} (hB:Visible B) (u:TimeAxis):
  Tendsto (fun n => size (lo f u n⊓B)) atTop (𝓝 (⨅ z,size (f z⊓B))):=by
 let x n:=lo f u n⊓B
 change Tendsto (fun n => size (x n)) _ _
 have vf:=(hf.cheap u).visible
 have vx n:Visible (x n):=(vf n).inf hB
 refine (tendsto_iff_ultrafilter ..).mpr fun ω hω => ?_
 suffices e:meanRank ω x = ⨅ z,size (f z⊓B) by rw [← e]; exact lim_rank ..
 refine le_antisymm (le_ciInf fun z => ?_) (ge_of_tendsto' (lim_rank ..) fun _ =>
  ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => size_nonneg _⟩ _)
 obtain ⟨G,theta,rfl⟩:=exists_germ (u⁻¹*z) ω hω
 refine le_of_forall_pos_le_add fun ε he => ?_
 obtain ⟨δ,pos,k⟩:=hf.match' ε he
 let b:=δ*z.R
 have hb:=mul_pos pos z.R_pos
 specialize k G z b hb (mul_div_cancel_right₀ _ z.R_pos.ne').le
 rw [theta,mul_inv_rev,inv_inv,mul_inv_cancel_left,dist_comm] at k
 have vz:=hf.visible z
 apply le_of_mul_le_mul_left _ hb
 rw [mul_add, ← G.size_bar hb.le vx (lim_rank ..),
  ← G.size_bar hb.le (fun _ => vz.inf hB) tendsto_const_nhds,
  G.bar_const_inf hb.le vz hB]
 refine (size_mono (le_inf (G.bar_mono b vx vf (fun _ => inf_le_left))
  (G.bar_mono b vx (fun _ => hB) (fun _ => inf_le_right)))).trans ?_
 rw [← sub_le_iff_le_add']
 exact (size_sub_le_dist ..).trans ((dist_inf_le_add ..).trans (by rwa [dist_self,add_zero]))
variable {T:Tape A} [T.Good] {w:ℝ}
lemma Solution.visible {ts:List (Test X)} {U}
  (s:Solution T w ts U):Visible U:=by
 obtain ⟨_,h,rfl,_⟩:=s.orbit
 exact h.visible _
private lemma place {ts:List (Test X)} {U B} (s:Solution T w ts U) (hB:Visible B)
  (t:Test X) (z:TimeAxis) {ε} (he:0<ε):
  ∀ᶠ n in atTop,size (U⊓(t.rect T w (low n)⊓B)) ≤
   size (t.rect T w z⊓U⊓B)+ε:=by
 have a:=(t.rect_act T w).inf_low (s.visible.inf hB) 1
 simp only [lo,one_mul] at a
 filter_upwards [a.eventually (ge_mem_nhds
  ((ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => size_nonneg _⟩ z).trans_lt
   (lt_add_of_pos_right _ he)))] with n h
 rw [inf_left_comm U,inf_assoc]
 exact h
lemma simultaneous {ts:List (Test X)} {U V B C}
  (s:Solution T w ts U) (r:Solution T w ts V)
  (hb:Visible B) (hc:Visible C)
  {ε} (he:0<ε):
  ∃ Y, Solution T w ts Y ∧ size (Y ⊓ B) ≤ size (U ⊓ B) + ε ∧
   size (Y ⊓ C) ≤ size (V ⊓ C) + ε := by
 induction ts generalizing U V B C ε with
 | nil =>
   cases s; cases r
   exact ⟨_,.nil,by simp [he.le],by simp [he.le]⟩
 | cons t ts ih =>
   cases s; cases r
   rename_i x _ s y _ r
   obtain ⟨n,h,k⟩:=((place s hb t x (half_pos he)).and
    (place r hc t y (half_pos he))).exists
   have v:=(t.rect_act T w).visible (low n)
   obtain ⟨Y,e,b,c⟩:=ih s r (v.inf hb) (v.inf hc) (half_pos he)
   refine ⟨_,.cons t (low n) e, ?_, ?_⟩ <;>
    rw [inf_assoc,inf_left_comm]
   · linarith only [b,h]
   · linarith only [c,k]
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
variable {A B:Arith} {P U V Z:Glass A}
namespace Link
def Spectator (L:Link U V B) (K:Link ((pair P U)) ((pair P V)) B):Prop:=
 ∀ x a y b,dirDist (K.src ((rect x a))) (K.tgt ((plus y b))) =
  dirDist x y*dirDist (L.src a) (L.tgt b)
namespace Spectator
variable {L:Link U V B} {K:Link ((pair P U)) ((pair P V)) B} (h:L.Spectator K)
include h
variable {a:Cut U} {b:Cut V}
lemma rc_sends (g:L.Sends a b):K.Sends (rc P a) (rc P b):=by
 rw [Sends,← dirDist_eq_zero,← top_rect,rc,h,dirDist_of_le g.le,mul_zero]
lemma lc_sends (x:Cut P):K.Sends (lc x U) (lc x V):=by
 rw [Sends,← dirDist_eq_zero,← rect_top,lc,h,dirDist_self,zero_mul]
lemma rect_sends (x:Cut P) (g:L.Sends a b):K.Sends ((rect x a)) ((rect x b)):=
 (h.lc_sends x).inf (h.rc_sends g)
lemma img_rect (x a):K.img ((rect x a))=size x*L.img a:=by
 simpa [img,ker] using h x a ⊥ ⊥
lemma lc_onto (x:Cut P):K.Onto (lc x U) (lc x V):=
 (h.lc_sends x).onto (by rw [← rect_top,h.img_rect,L.img_top,size_lc])
lemma rect_defc (x:Cut P) (g:L.Sends a b):
  K.defc ((rect x a)) ((rect x b))=size x*L.defc a b:=by
 rw [(h.rect_sends x g).defc,h.img_rect,size_rect,g.defc,mul_sub]
lemma rc_back (g:L.Back a b):K.Back (rc P a) (rc P b):=
 (h.rc_sends g.sends).back (by rw [cod_rc,g.cod,cod_rc])
lemma rc_kernel (g:L.Back a ⊥):K.Back (rc P a) ⊥:=by
 simpa using h.rc_back g
end Spectator
end Link
variable {m:Scale} (S:Seam m U V)
namespace Frame
def watch (P:Glass A):Seam m ((Opp.pair P U)) V where
 d n:=rass ((rect (⊤:Cut P) (S.d n)))
 free n:=(free_top.rect (S.free n)).rass
 small:=by
  obtain ⟨r,h⟩:=S.small
  simp only [size_rass,size_rect]
  exact ⟨_,h.const_mul _⟩
variable [Gigs A]
lemma watch_dr (z:Cut P) (x y:Series ((Opp.pair U V))):
  dirDist (res (S.watch P) (fun n => rass ((plus z (x n)))))
    (res (S.watch P) (fun n => rass ((plus z (y n))))) =
   cod z*dirDist (res S x) (res S y):=by
 apply ((S.watch P).dr _ _).eq
 refine ((S.dr x y).const_mul _).congr ?_
 filter_upwards with n
 dsimp only [watch]
 rw [← rass_inf,dirDist_rass,rect_inf_plus,top_inf_eq,sup_comm,
  dirDist_sup_of_le _ (rect_le_plus_of_left le_rfl),dirDist_rect_plus,top_dirDist]
lemma watch_eq (z:Cut P) {x y} (e:res S x=res S y):
  res (S.watch P) (fun n => rass ((plus z (x n)))) =
    res (S.watch P) (fun n => rass ((plus z (y n)))):=by
 rw [← dist_eq_zero,dist_eq_dirDist_add,watch_dr,watch_dr,e,
  dirDist_self,mul_zero,add_zero]
lemma watch_rect (w z:Cut P) (x y:Series ((Opp.pair U V))):
  dirDist (res (S.watch P) (fun n => rass ((rect w (x n)))))
    (res (S.watch P) (fun n => rass ((plus z (y n))))) =
   dirDist w z*dirDist (res S x) (res S y):=by
 apply ((S.watch P).dr _ _).eq
 refine ((S.dr x y).const_mul _).congr ?_
 filter_upwards with n
 dsimp only [watch]
 rw [← rass_inf,dirDist_rass, ← rect_inf,top_inf_eq,dirDist_rect_plus]
lemma LFill.watch {S:Seam m U V} {r} (h:S.LFill r) (P:Glass A):
  (S.watch P).LFill r:=by
 refine ⟨h.scale, ?_⟩
 have e:=S.watch_dr (⊥:Cut P) (fun _ => ⊤) (fun n => (plus ⊥ (r n)))
 rw [dim_pair,← h.fill]
 simpa [res_top,Lc,cap] using e
end Frame
lemma pre_watch (f:Drop U Z) (x:Cut ((pair Z V))) (z:Cut P):
  pre (across ((pairDrop (reflDrop P) f)) V) (rass ((plus z x))) =
   rass ((plus z (pre (across f V) x))):=by
 rw [across, ← rass_pre_pair,pre_pair_plus,pre_refl]
variable [Gigs A] {S} {T:Seam m Z V} {r:Series V} {f:Drop U Z}
namespace Dup
variable (D:Dup S T r f)
include D
lemma watch (P:Glass A):
  Dup (S.watch P) (T.watch P) r ((pairDrop (reflDrop P) f)) where
 fill:=D.fill.watch P
 cheap:=D.cheap
 onto n:=by
  dsimp only [Frame.watch]
  simp only [top_rect,rc,pre_watch,D.onto n,plus_sup_right,rass_sup]
  congr 1
  simpa using (pre_watch (V:=V) f ⊥ (⊥:Cut P)).symm
 kernel:=by
  have e:=S.watch_eq (⊥:Cut P) D.kernel
  rw [pre_pair_bot,pre_refl]
  simpa [Frame.Lc,Frame.cap] using e
lemma watch_plus (z:Cut P) {x p} (e:D.chart x=res T p):
  (D.watch P).chart ((plus z x))=res (T.watch P) (fun n => rass ((plus z (p n)))):=by
 rw [← pre_eq_pre (D.watch P).onto.drop,(D.watch P).pre_chart,(D.watch P).onto.pre_res]
 rw [← pre_eq_pre D.onto.drop,D.pre_chart,D.onto.pre_res] at e
 simp only [pre_watch]
 simpa only [rass_plus,Frame.Lc,Frame.cap] using S.watch_eq z e
lemma watch_rect (z:Cut P) {x p} (e:D.chart x=res T p):
  (D.watch P).chart ((rect z x))=res (T.watch P) (fun n => rass ((rect z (p n)))):=by
 have b:D.chart ⊥=res T (fun _ => ⊥):=by rw [D.full,res_bot]
 simp only [rect,lc,rc,rass_inf,res_inf]
 rw [Lens.inf,D.watch_plus _ e,D.watch_plus _ b]
lemma spectator {k} (h:T.LFill k) (P:Glass A):
  (D.link h).Spectator ((D.watch P).link (h.watch P)):=by
 intro z x w y
 obtain ⟨p,e,-⟩:=D.represent (x:=x) (z:=fun _ => ⊤) (by rw [res_top]; exact le_top)
 change dirDist ((D.watch P).chart _) ((T.watch P).Lc k _) =
  _*dirDist (D.chart x) (T.Lc k y)
 rw [D.watch_rect z e,e]
 simpa only [rass_plus,Frame.Lc,Frame.cap] using T.watch_rect z w p (fun n => (plus y (k n)))
end Dup
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.P2.Edges.Opp
open SharedCat
def zz (t:ℝ):TimeAxis:=⟨t,1⟩
@[simp] theorem t_zz (t:ℝ):(zz t).t=t:=rfl
@[simp] theorem R_zz (t:ℝ):(zz t).R=Real.exp t:=rfl
variable {O:H.Arith}
structure Grid where
 frac:ℕ → ℝ
 pos (n):0<frac n
 bound (n):frac n≤4
namespace Grid
variable (G:Grid)
def radius (n:ℕ):ℝ:=(1/((n:ℝ)+1))/16
lemma radius_pos (n:ℕ):0<radius n:=by unfold radius; positivity
lemma radius_le (n:ℕ):radius n≤1/16:=
 div_le_div_of_nonneg_right ((div_le_self zero_le_one (by simp))) (by norm_num)
lemma small:Tendsto radius atTop (𝓝 0):=by
 have h:=tendsto_one_div_add_atTop_nhds_zero_nat.div_const (16:ℝ)
 rwa [zero_div] at h
def r (n:ℕ):=G.frac n*radius n
lemma rpos (n:ℕ):0<G.r n:=mul_pos (G.pos n) (radius_pos n)
lemma rbound (n:ℕ):G.r n≤1/4:=by
 apply (mul_le_mul (G.bound n) (radius_le n) (radius_pos n).le (by norm_num)).trans
 norm_num
lemma lim:Tendsto G.r atTop (𝓝 0):=by
 have h:=small.const_mul (4:ℝ)
 rw [mul_zero] at h
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  (fun n => (G.rpos n).le)
  (fun n => mul_le_mul_of_nonneg_right (G.bound n) (radius_pos n).le)
def box (n:ℕ):FreqBox where
 x := -G.r n
 y:=G.r n
 h:=G.r n*radius n
 xy:=by linarith only [G.rpos n]
 len_le:=by linarith only [G.rbound n]
 pos:=mul_pos (G.rpos n) (radius_pos n)
lemma thin:ThinBox 0 G.box where
 tendsto_x:=by simpa [box] using G.lim.neg
 tendsto_len:=by simpa [FreqBox.len,box] using G.lim.add G.lim
 tendsto_ratio:=by
  have h:=small.div_const 2
  rw [zero_div] at h
  refine h.congr fun n => (eq_div_iff (G.box n).len_pos.ne').mpr ?_
  simp only [FreqBox.len,box]
  ring
variable (S:Stage O)
def seq:S.Needle 1:=⟨G.box,G.thin⟩
lemma mass (n:ℕ):(G.seq S).m n=(G.frac n)^2*(2*(radius n)^3)/S.F.degree:=by
 rw [← Stage.Needle.mass,Stage.Needle.pulse,FreqBox.mu_pulse]
 simp only [seq,box,r,FreqBox.μ,FreqBox.len]
 ring
lemma test_pair (A B:Grid) (n:ℕ)
  (hc:2*A.frac n+B.frac n≤G.frac n):
  ((G.seq S).pulse n).TestPair ((A.seq S).pulse n) ((B.seq S).pulse n):=by
 have sp:2*A.r n+B.r n≤G.r n:=by
  unfold r
  linarith only [mul_le_mul_of_nonneg_right hc (radius_pos n).le]
 have hc:A.r n+B.r n≤G.r n:=by linarith only [sp,A.rpos n]
 simp only [Stage.Needle.pulse,seq,TimeType.one_g,map_one]
 intro x y hx hy
 have hx:=(FreqBox.pulse_ne_iff ..).mp hx.ne'
 have hy:=(FreqBox.pulse_ne_iff ..).mp hy.ne'
 rw [FreqBox.pulse_apply,ite_eq_left hx,FreqBox.pulse_apply,ite_eq_left hy,
  FreqBox.pulse_apply,ite_eq_left]
 all_goals simp only [box,Set.mem_Ioo] at hx hy ⊢
 · have h:x.R≤2*y.R:=by
    rw [TimeType.R,TimeType.R, ← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub,
     ← Real.le_log_iff_exp_le (by norm_num:(0:ℝ)<2)]
    linarith only [hx.1.2,hy.1.1,hc,G.rbound n,FreqBox.log_two]
   have:0<y.R:=y.R_pos
   have:0<A.r n:=A.rpos n
   have:0<radius n:=radius_pos n
   linear_combination A.r n*radius n*h+y.R*radius n*sp
 · rw [TimeType.mul_t,TimeType.inv_t]
   exact ⟨⟨by linarith only [hx.1.2,hy.1.1,hc],by linarith only [hx.1.1,hy.1.2,hc]⟩,
    by simp [hx.2,hy.2]⟩
def test:Grid where
 frac n:=1-radius n
 pos n:=by linarith only [radius_le n]
 bound n:=by linarith only [radius_pos n]
def twin:Grid where
 frac n:=4*test.frac n
 pos n:=mul_pos (by norm_num) (test.pos n)
 bound n:=by simp only [test]; linarith only [radius_pos n]
def filler:Grid where
 frac n:=radius n/4
 pos n:=div_pos (radius_pos n) (by norm_num)
 bound n:=by linarith only [radius_le n]
def horizontal:Grid where
 frac _:=1
 pos _:=one_pos
 bound _:=by norm_num
end Grid
open Grid
namespace Stage
variable (S:Stage O)
abbrev twinSeq:=twin.seq S
abbrev horizSeq:=horizontal.seq S
abbrev testMass:=(test.seq S).m
lemma twin_mass (n:ℕ):S.twinSeq.m n=16*S.testMass n:=by
 unfold twinSeq testMass
 rw [Grid.mass,Grid.mass]
 simp only [twin]
 ring
lemma lim_test:S.twinSeq.m.Goes S.testMass (1/16):=by
 simpa using (S.twinSeq.m.goes_self.const_mul (1/16)).congr
  (g:=S.testMass) (Eventually.of_forall fun n => by beta_reduce; rw [S.twin_mass]; ring)
lemma ratio_test:S.horizSeq.m.Goes S.testMass 1:=by
 have h:=(small.const_sub 1).pow 2
 rw [sub_zero,one_pow] at h
 refine Tendsto.mono_left (h.congr fun n => ?_) ultra_le
 rw [eq_div_iff (S.horizSeq.m.pos n).ne']
 unfold horizSeq testMass
 rw [Grid.mass,Grid.mass]
 simp only [horizontal,test]
 ring
end Stage
variable {F:Level} {p q:Profile}
def far:Filter TimeAxis:=comap (fun z => |z.t|) atTop
lemma far_zz:Tendsto zz atBot far:=tendsto_comap_iff.mpr tendsto_abs_atBot_atTop
instance:far.NeBot:=far_zz.neBot
lemma apart (hp:p.Phase F) (hq:q.Phase F):
  ∀ᶠ z in far,p⊓q.right z=0:=by
 obtain ⟨a,ha⟩:=hp.compact
 obtain ⟨b,hb⟩:=hq.compact
 have hz:Tendsto (fun z:TimeAxis => |z.t|) far atTop:=tendsto_comap
 filter_upwards [hz.eventually (eventually_gt_atTop (a+b))] with z hz
 refine le_antisymm ?_ (le_inf hp.nonneg (hq.right _).nonneg)
 intro x
 change p x⊓q (x*z⁻¹)≤0
 by_contra! h
 rw [lt_inf_iff] at h
 have hx:=abs_le.mp (ha x h.1.ne')
 have hy:=abs_le.mp (hb _ h.2.ne')
 rw [TimeType.mul_t,TimeType.inv_t] at hy
 exact hz.not_ge (abs_le.mpr ⟨by linarith only [hx,hy],by linarith only [hx,hy]⟩)
lemma list_seq {T:Type*} {F:Filter T} {P:T → Prop} (hp : ∃ᶠ t in F,P t)
  (R:T → T → Prop) (h : ∀ t, ∀ᶠ s in F,R t s):
  ∃ g:ℕ → T,(∀ n,P (g n)) ∧ ∀ i j,i<j → R (g i) (g j):=by
 choose f hf using fun n (a:Fin n → T) =>
  (hp.and_eventually (eventually_all.mpr fun i => h (a i))).exists
 let g:ℕ → T:=Nat.strongRec fun n u => f n fun i => u i i.isLt
 have step (n):P (g n) ∧ ∀ i:Fin n,R (g i) (g n):=by
  have e:g n=f n (fun i => g i):=Nat.strongRec_eq ..
  rw [e]
  exact hf _ _
 exact ⟨g,fun n => (step n).1,fun i j h => (step j).2 ⟨i,h⟩⟩
namespace Stage
variable (S:Stage O) [S.Laws]
lemma slot_pack (p:ℕ → Profile) (hp : ∀ i,0≤p i)
  {t} (hm : ∀ i,(p i).mu=t)
  (apart : ∀ i j,i<j → p i⊓p j=0)
  (w:ℝ) (s:Finset ℕ):
  ∃ q:Profile,0≤q∧q.mu=s.card*t ∧
   (∀ j,j∉s → q⊓p j=0) ∧
   s.sup (fun i => S.slot w (p i))=S.slot w q:=by
 induction s using Finset.induction_on with
 | empty => exact ⟨0,le_rfl,by simp,fun j _ => inf_of_le_left (hp j),by simp⟩
 | @insert i s hi ih =>
   obtain ⟨q,hq,e,d,a⟩:=ih
   refine ⟨p i⊔q,hq.trans le_sup_right,?_,?_,?_⟩
   · rw [sup_comm]
     simpa [hi,d i hi,e,hm,add_mul] using mu_mod q (p i)
   · intro j hj
     simp only [Finset.mem_insert,not_or] at hj
     rw [inf_sup_right,d j hj.2]
     rcases (show j≠i from hj.1).lt_or_gt with h|h
     · rw [inf_comm,apart _ _ h,sup_idem]
     · rw [apart _ _ h,sup_idem]
   · rw [Finset.sup_insert,a,S.slot_sup _ (hp i) hq]
lemma spans_range (p:ℕ → Profile) (hp : ∀ i,0≤p i)
  {t} (hm : ∀ i,(p i).mu=t)
  (apart : ∀ i j,i<j → p i⊓p j=0)
  {w} (n:ℕ) (hn:w≤n*t):
  (Finset.range n).sup (fun i => S.slot w (p i))=⊤:=by
 obtain ⟨q,hq,e,-,a⟩:=S.slot_pack p hp hm apart w (Finset.range n)
 rw [Finset.card_range] at e
 exact a.trans ((S.slot_top hq).mpr (hn.trans e.ge))
lemma basis (hp:p.Phase S.F) (hm:0<p.mu) (w:ℝ)
  (hq:q.Phase S.F) (pq:p≤q)
  {P:ℝ → Prop} (freq : ∃ᶠ t in atBot,P t):
  ∃ s:Finset ℝ,(∀ t∈s,P t) ∧ ∃ A,s.sup A=⊤ ∧
   (∑ t∈s,size (A t))=dim (S.T w) ∧
   ∀ t,A t≤S.slot w (p.right (zz t)):=by
 classical
 obtain ⟨g,hg,d⟩:=list_seq freq _ fun t => (eventually_lt_atBot t).and
  (far_zz.eventually (apart (hq.right (zz t)) hq))
 have inj:StrictAnti g:=fun _ _ h => (d _ _ h).1
 obtain ⟨n,hn⟩:=exists_nat_gt (max 1 (w⁺ / p.mu))
 obtain ⟨n1,b⟩:=max_lt_iff.mp hn
 have np:=zero_lt_one.trans n1
 let x:=w⁺ / n
 have xp:0≤x:=div_nonneg (posPart_nonneg _) np.le
 let f t:=(x/p.mu)•p.right (zz t)
 have hf t:0≤f t:=smul_nonneg (div_nonneg xp hm.le) (hp.right _).nonneg
 have e t:(f t).mu=x:=by simp [f,div_mul_cancel₀ x hm.ne']
 have weak t:f t≤p.right (zz t):=by
  have xa:x≤p.mu:=(div_le_iff₀' np).mpr ((div_lt_iff₀ hm).mp b).le
  exact fun _ => mul_le_of_le_one_left (hp.nonneg _) ((div_le_one hm).mpr xa)
 have weak' t:f t≤q.right (zz t):=(weak t).trans fun _ => pq _
 have xn:n*x=w⁺ := mul_div_cancel₀ _ np.ne'
 refine ⟨(Finset.range n).image g, ?_,fun t => S.slot w (f t), ?_, ?_,
  fun t => S.slot_mono _ (hf t) (weak t)⟩
 · simp [hg]
 · rw [Finset.sup_image]
   exact S.spans_range _ (fun _ => hf _) (fun _ => e _)
    (fun i j h => ((inf_le_inf (weak' _) (weak' _)).trans (d _ _ h).2.le).antisymm
     (le_inf (hf _) (hf _))) _ ((le_posPart w).trans xn.ge)
 · have xw:x≤w⁺ := div_le_self (posPart_nonneg _) n1.le
   simp only [S.size_slot w (hf _),e,min_eq_right xw,Finset.sum_const,
    Finset.card_image_of_injective _ inj.injective,Finset.card_range,
    nsmul_eq_mul,xn,S.dim_T]
def atGrid (G:Grid) (w:ℝ) (n:ℕ) (t:ℝ):=
 S.slot w (((G.seq S).pulse n).right (zz t))
abbrev testSlot:=S.atGrid test
lemma spans (G:Grid) (w:ℝ) (n:ℕ):Spans atBot (S.atGrid G w n):=
 by
  intro P freq
  have hp:=(G.seq S).phase n
  obtain ⟨s,h,A,e,-,b⟩:=S.basis hp ((G.seq S).m.pos n) w hp le_rfl freq
  exact ⟨s,h,top_unique (e.ge.trans (Finset.sup_mono_fun fun t _ => b t))⟩
variable {w c:ℝ}
lemma slot_clean (hp:0≤p) (h:c≤w) (hm:p.mu≤c):
  S.slot w p⊓pre (S.rad h) ⊥=⊥:=by
 rw [← size_eq_zero]
 have e:=dirDist_pre_bot (S.rad h) (S.slot c p)
 rw [S.pre_slot h hp,sup_dirDist_right,dirDist,S.size_slot_of_le hp (hm.trans h),
  S.size_slot_of_le hp hm,sub_eq_self] at e
 exact e
variable [S.Local]
lemma grid_rect (G A B:Grid) (w c:ℝ) (n:ℕ)
  (hc:2*A.frac n+B.frac n≤G.frac n) (t:ℝ):
  (rect (S.atGrid A w n t) (S.atGrid B c n t))≤((G.seq S).frame w c).d n:=by
 apply (((S.shift_slot (zz t) w ((A.seq S).phase n)).rect
  (S.shift_slot _ c ((B.seq S).phase n))).le_iff
   (S.shift_free _ ((G.seq S).free w c n))).mpr
 exact S.rect_le_tri w c (FreqBox.lsc_pulse ..) ((A.seq S).phase n).basic
  ((B.seq S).phase n).basic (G.test_pair S A B n hc)
omit [S.Local] [S.Laws] in
private lemma thinner (A B:Grid) (n:ℕ) (h:A.frac n≤B.frac n):
  (A.seq S).pulse n≤(B.seq S).pulse n:=by
 have d:A.r n≤B.r n:=mul_le_mul_of_nonneg_right h (radius_pos n).le
 intro z
 simp only [Needle.pulse,Grid.seq,FreqBox.pulse_apply]
 split
 · rename_i h
   rw [ite_eq_left ⟨⟨(neg_le_neg d).trans_lt h.1.1,h.1.2.trans_le d⟩,h.2⟩]
   exact mul_le_mul_of_nonneg_right d (radius_pos n).le
 · split
   · exact (FreqBox.pos _).le
   · exact le_rfl
lemma fillers (w c:ℝ):Tests.Fillers atBot (S.testSlot c) (S.horizSeq.frame w c):=by
 apply Eventually.of_forall
 intro n P h
 have d:=S.thinner filler test n (by simp only [filler,test]; linarith only [radius_le n])
 obtain ⟨s,g,A,e,a,r⟩:=S.basis ((filler.seq S).phase n) ((filler.seq S).m.pos n)
  w ((test.seq S).phase n) d h.frequently
 exact ⟨s,g,A,e,a,fun t _ => (rect_mono (r t) le_rfl).trans
  (S.grid_rect horizontal filler test w c n
   (by simp only [horizontal,filler,test]; linarith only [radius_pos n]) t)⟩
lemma light_test (w:ℝ) {c:ℝ} (hc:0<c) (n:ℕ):
  ∀ᶠ t in atBot,Light c (S.testSlot w n t):=by
 have hp:=(test.seq S).phase n
 have hr:=S.rat_slot w hp
 let x:=S.slot w ((test.seq S).pulse n)
 have hs (t):S.Shift (zz t) x (S.testSlot w n t):=S.shift_slot _ w hp
 rcases (size_nonneg x).eq_or_lt with he | he
 · apply Eventually.of_forall
   intro t
   rw [size_eq_zero.mp ((hs t).size.trans he.symm)]
   exact free_bot.light hc.le
 · have h:=Real.tendsto_exp_atBot.mul_const (cost x)
   rw [zero_mul] at h
   filter_upwards [h.eventually (ge_mem_nhds (mul_pos hc he))] with t ht
   exact ⟨(hs t).rat hr,by rw [(hs t).size,(hs t).cost_eq hr,R_zz]; exact ht⟩
variable [Gigs O]
def Sync {a:ℝ} (x:Cut (S.T a)):=
 ∀ N:S.Needle 1,(N.frame a a).Compatible (N.k a) x
lemma sync_slot (hp:p.Phase S.F) (hw:0<w):S.Sync (S.slot w p):=
 fun N => N.twin_slot hw hp
lemma test_sync (hw:0<w) (n:ℕ) (t:ℝ):S.Sync (S.testSlot w n t):=
 S.sync_slot (((test.seq S).phase n).right _) hw
lemma tests (hw:0<w):
  Tests (S.twinSeq.frame w w) (S.twinSeq.k w) atBot S.testMass (S.testSlot w) where
 twin:=S.twinSeq.twin hw
 small:=(test.seq S).small.mono_left ultra_le
 enough:=⟨_,by norm_num,S.lim_test⟩
 spans:=S.spans test w
 compat n t:=S.test_sync hw n t _
 valid:=by
  apply ultra_le
  filter_upwards [S.twinSeq.small.eventually (ge_mem_nhds hw)] with n hn t
  have hp:=((test.seq S).phase n).right (zz t)
  have em:(((test.seq S).pulse n).right (zz t)).mu=S.testMass n:=
   Profile.mu_right ..
  have hm:=em.le.trans (show S.testMass n≤S.twinSeq.m n by
   rw [S.twin_mass]; linarith only [S.testMass.pos n])
  have h2:=S.slot_clean hp.nonneg (min_le_right _ _) (le_min hm (hm.trans hn))
  exact ⟨(S.size_slot_of_le hp.nonneg (hm.trans hn)).trans em,h2,
   S.grid_rect twin test test w w n (by simp only [twin]; linarith only [test.pos n]) t⟩
lemma transverse_slot {x:Cut (S.T w)} (hx:S.Sync x) (hc:0<c) (hc':c≤cod x)
  (cb:c<w)
  {ε:ℝ} (hε:0<ε):
  ∃ p:Profile,p.Phase S.F∧p.mu=c∧size (x⊓S.slot w p)<ε:=by
 have hw:=hc.trans cb
 let a:=dim (S.T w)-c
 have ha:size x≤a:=le_sub_comm.mp hc'
 have ha':a≤cod (⊥:Cut (S.T w)):=
  (sub_le_self _ hc.le).trans cod_bot.ge
 let P y := ∃ p:Profile,p.Phase S.F∧y=S.slot w p
 have fl:Flexible atBot (S.testSlot w) P:=by
  refine ⟨Eventually.of_forall fun n => Eventually.of_forall fun t => ?_⟩
  rintro _ ⟨p,hp,rfl⟩ _
  have h:=((test.seq S).phase n).right (zz t)
  exact ⟨_,h.sup hp,(S.slot_sup w h.nonneg hp.nonneg).symm⟩
 have T:=S.tests hw
 obtain ⟨k,-,hk,-,hcod,h⟩:=T.enlarge ((size_nonneg x).trans ha) ha' T.twin.bot
  fl ⟨0,.zero,(S.slot_zero w).symm⟩
  (fun _:Unit => x) (fun _ => hx _) (half_pos hε)
 specialize h ()
 rw [dirDist_bot,min_eq_right ha,dirDist] at h
 have hopen:IsOpen {y | size (x⊓y)+c-size y<ε}:=
  isOpen_lt (((continuous_size.comp (continuous_const.inf continuous_id)).add
   continuous_const).sub continuous_size) continuous_const
 have hk':size (x⊓k)+c-size k<ε:=by
  linarith only [sub_right_inj.mp hcod,h,hε]
 obtain ⟨y,hy,⟨p,hp,rfl⟩,b⟩:=mem_closure_iff.mp hk _ hopen hk'
 have hc':=(sub_le_sub_iff_left _).mp b
 rw [S.size_slot _ hp.nonneg,posPart_of_nonneg hw.le,min_le_iff] at hc'
 have pc:=hc'.resolve_left cb.not_ge
 have hn:=((test.seq S).phase 0)
 let m:=(test.seq S).m 0
 have pos : 0 < m := (test.seq S).m.pos 0
 have r:=hn.smul (div_nonneg (sub_nonneg.mpr pc) pos.le)
 obtain ⟨t,d⟩:=(apart hp r).exists
 have q:=r.right t
 let g:=(((c-p.mu)/m)•(test.seq S).pulse 0).right t
 have v:=mu_mod p g
 unfold g at v
 rw [d,Profile.mu_zero,add_zero,Profile.mu_right,Profile.mu_smul,
  Needle.mass,div_mul_cancel₀ _ pos.ne',add_sub_cancel] at v
 change (p⊔g).mu=c at v
 refine ⟨_,hp.sup q,v, ?_⟩
 change size (x ⊓ S.slot w p)+c-size (S.slot w p)<ε at hy
 apply lt_of_le_of_lt _ hy
 have s:=size_sub_le_dirDist (x⊓S.slot w (p⊔g)) (x⊓S.slot w p) |>.trans
  (dirDist_inf_left_le ..)
 rw [dirDist_of_ge (S.slot_mono w hp.nonneg le_sup_left),
  S.size_slot_of_le (hp.nonneg.trans le_sup_left) (v.le.trans cb.le),v] at s
 exact (sub_le_iff_le_add'.mp s).trans_eq (add_sub_assoc ..).symm
end Stage
end BSD.P2.Edges.Opp
end CurveBSD
end
section
namespace CurveBSD.BSD.P2.Score
open SharedCat MeasureTheory Set
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {Ω:Type*} [MeasurableSpace Ω]
lemma pair_of_combo (f g:Score L) (ν:Measure (ℝ×ℝ)) [IsFiniteMeasure ν]
  (he : ∀ t:ℝ,Integrable (fun x => Real.exp (t*x.1)) ν)
  (h : ∀ a b:ℝ,0≤a → 0≤b → (f.scale a+g.scale b).law =
   ν.map (fun x => a*x.1+b*x.2)):
  f.pair g=ν:=by
 have e:f.law=ν.map Prod.fst:=by simpa using h 1 0 zero_le_one le_rfl
 refine H2.AR.planar_ext (fun t => ?_) he (fun a b ha hb => ?_)
 · change Integrable ((fun x => Real.exp (t*x))∘Prod.fst) _
   rw [← integrable_map_measure (by fun_prop) (by fun_prop),pair_fst,e,
    integrable_map_measure (by fun_prop) (by fun_prop)]
   exact he t
 · rw [← h a b ha hb,law_add]
   rw [pair_scale _ _ ha, ← pair_swap (g.scale b) f,pair_scale _ _ hb, ← pair_swap f g]
   rw [Measure.map_map,Measure.map_map,Measure.map_map,Measure.map_map]
   all_goals first | rfl | fun_prop
structure Models (R:Score L → (Ω → ℝ) → Prop) (μ:Measure Ω):Prop where
 zero:R 0 0
 add {f g X Y}:R f X → R g Y → R (f+g) (X+Y)
 scale {f X}:R f X → ∀ a:ℝ,0≤a → R (f.scale a) (a•X)
 ae {f X}:R f X → AEMeasurable X μ
 exp {f X}:R f X → ∀ t:ℝ,Integrable (fun ω => Real.exp (t*X ω)) μ
 law {f X}:R f X → f.law=μ.map X
namespace Models
variable {R:Score L → (Ω → ℝ) → Prop} {μ:Measure Ω}
variable {f g:Score L} {X Y:Ω → ℝ}
lemma integrable (H:Models R μ) (hf:R f X):Integrable X μ:=by
 refine ((H.exp hf 1).add (H.exp hf (-1))).mono' (H.ae hf).aestronglyMeasurable
  (.of_forall fun ω => ?_)
 simp only [Pi.add_apply,Real.norm_eq_abs,one_mul,neg_mul]
 exact abs_le.mpr ⟨by linarith [Real.exp_pos (X ω),Real.add_one_le_exp (-X ω)],
  by linarith [Real.exp_pos (-X ω),Real.add_one_le_exp (X ω)]⟩
lemma l1 (H:Models R μ) (hf:R f X):f.L1:=by
 rw [L1,H.law hf,integrable_map_measure (by fun_prop) (H.ae hf)]
 exact H.integrable hf
private structure Valid (R:Score L → (Ω → ℝ) → Prop)
  (a b:L) [Fact (a≤b)] (ν:Measure Ω):Prop where
 law {f:_} {X:_}:open scoped Classical in
  R f X → (f.grade a b).law =
   if h:AEMeasurable X ν then Measure.mapₗ (h.mk X) ν else 0
 add {f g:_} {X Y:_}:R f X → R g Y →
  (f+g).grade a b=f.grade a b+g.grade a b
variable {a b c:L} [hab:Fact (a≤b)]
private lemma law_eq {ν:Measure Ω} (d:Valid R a b ν) (H:Models R μ)
  (h:ν≤μ) (hf:R f X):(f.grade a b).law=ν.map X:=by
 have hm:=(H.ae hf).mono_measure h
 rw [d.law hf,dite_eq_left hm,Measure.mapₗ_mk_apply_of_aemeasurable hm]
private lemma root (H:Models R μ) [Fact ((⊥:L)≤⊤)]:
  Valid R ⊥ ⊤ μ where
 law {f X} h:=by
  rw [dite_eq_left (H.ae h),Measure.mapₗ_mk_apply_of_aemeasurable (H.ae h)]
  simpa [H.law h] using f.law_grade ⊥ ⊤
 add _ _:=map_add_of _ _ _ _
  (fun x y => by ext; simp) (fun x y => by ext; simp)
private lemma pair_grade {ν:Measure Ω} [IsFiniteMeasure ν]
  (H:Models R μ) (d:Valid R a b ν) (h:ν≤μ)
  (hf:R f X) (hg:R g Y):
  (f.grade a b).pair (g.grade a b)=ν.map (fun ω => (X ω,Y ω)):=by
 have hm:=((H.ae hf).prodMk (H.ae hg)).mono_measure h
 refine pair_of_combo _ _ _ (fun t => ?_) (fun t s ht hs => ?_)
 · rw [integrable_map_measure (by fun_prop) hm]
   exact (H.exp hf t).mono_measure h
 · have e:=d.add (H.scale hf t ht) (H.scale hg s hs)
   have k (u:Score L) (r):(u.scale r).grade a b=(u.grade a b).scale r:=
    map_scale ..
   rw [k,k] at e
   rw [← e,law_eq d H h (H.add (H.scale hf t ht) (H.scale hg s hs)),
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm]
   rfl
section Refine
variable [Fact (a≤c)] [Fact (c≤b)]
private lemma lo (f:Score L) (t:ℝ):
  ↑((f.grade a c).level t)=(↑((f.grade a b).level t):L)⊓c:=by
 have hac:a≤c:=Fact.out
 have hcb:c≤b:=Fact.out
 simp only [level_grade,coe_gradeMap]
 rw [sup_comm _ a,sup_comm (_⊓b) a,sup_inf_assoc_of_le _ hac,inf_assoc,
  inf_eq_right.mpr hcb]
private lemma hi (f:Score L) (t:ℝ):
  ↑((f.grade c b).level t)=(↑((f.grade a b).level t):L)⊔c:=by
 have hac:a≤c:=Fact.out
 simp [sup_assoc,hac]
private lemma lo_add
  (e:(f+g).grade a b=f.grade a b+g.grade a b):
  f.grade a c+g.grade a c≤(f+g).grade a c:=by
 rw [add_le_iff']
 intro x y
 change ((_:Icc a c):L)≤_
 rw [Icc.coe_inf,lo (b:=b) (c:=c),lo (b:=b) (c:=c),lo (b:=b) (c:=c),e]
 refine le_inf ?_ (inf_le_left.trans inf_le_right)
 refine le_trans (inf_le_inf inf_le_left inf_le_left) ?_
 rw [← Icc.coe_inf]
 change (_:Icc a b)≤(_:Icc a b)
 exact inf_le_level_add le_rfl
private lemma hi_add
  (e:(f+g).grade a b=f.grade a b+g.grade a b):
  (f+g).grade c b≤f.grade c b+g.grade c b:=by
 rw [le_add_iff']
 intro x y
 change ((_:Icc c b):L)≤_
 simp only [Icc.coe_sup,hi (a:=a) (c:=c),e]
 refine sup_le ?_ (le_sup_right.trans le_sup_left)
 refine le_trans ?_ (sup_le_sup le_sup_left le_sup_left)
 rw [← Icc.coe_sup]
 change (_:Icc a b)≤(_:Icc a b)
 exact level_add_le_sup le_rfl
private lemma laws_add (f:Score L):
  (f.grade a c).law+(f.grade c b).law=(f.grade a b).law:=by
 apply (Measure.add_left_inj (f.restrict a).law _ _).mp
 rw [law_grade,add_right_comm,law_grade,add_comm,law_grade]
end Refine
private lemma valid_of_law {ν:Measure Ω}
  (H:Models R μ) (h:ν≤μ)
  (hl : ∀ {f:_} {X:_},R f X → (f.grade a b).law=ν.map X)
  (hc : ∀ {f g:_} {X Y:_},R f X → R g Y →
   f.grade a b+g.grade a b≤(f+g).grade a b ∨
   (f+g).grade a b≤f.grade a b+g.grade a b):
  Valid R a b ν:=by
 have tr {f X} (hf:R f X):(f.grade a b).trace = ∫ ω,X ω ∂ν:=by
  rw [trace,hl hf,integral_map ((H.ae hf).mono_measure h) (by fun_prop)]
 constructor
 · intro f X hf
   have hm:=(H.ae hf).mono_measure h
   rw [dite_eq_left hm,Measure.mapₗ_mk_apply_of_aemeasurable hm]
   exact hl hf
 intro f g X Y hf hg
 have lf:=(H.l1 hf).grade a b
 have lg:=(H.l1 hg).grade a b
 have l:=(H.l1 (H.add hf hg)).grade a b
 have eq:((f+g).grade a b).trace=(f.grade a b+g.grade a b).trace:=by
  rw [trace_add lf lg,tr hf,tr hg,tr (H.add hf hg)]
  exact integral_add ((H.integrable hf).mono_measure h) ((H.integrable hg).mono_measure h)
 rcases hc hf hg with c|c
 · exact (eq_of_le_of_trace (lf.add lg) l c eq.le).symm
 · exact eq_of_le_of_trace l (lf.add lg) c eq.ge
private lemma fork {ν:Measure Ω} [IsFiniteMeasure ν]
  (H:Models R μ) (d:Valid R a b ν) (h:ν≤μ)
  (hg:R g Y) (t:ℝ)
  [Fact (a≤c)] [Fact (c≤b)]
  (ec:c = ↑((g.grade a b).level t)):
  Valid R a c (ν.restrict {ω | t≤Y ω}) ∧
  Valid R c b (ν.restrict {ω | Y ω<t}):=by
 let s:={ω | t≤Y ω}
 have hs:NullMeasurableSet s ν:=((H.ae hg).mono_measure h).nullMeasurable measurableSet_Ici
 have lawL {f X} (hf:R f X):(f.grade a c).law=(ν.restrict s).map X:=by
  have hf':=(H.ae hf).mono_measure h
  have e:=pair_grade H d h hf hg
  apply Measure.ext_of_Ici
  intro r
  rw [Measure.map_apply_of_aemeasurable hf'.restrict measurableSet_Ici,
   Measure.restrict_apply₀' hs]
  have p:ν (X ⁻¹' Ici r∩s) =
    (f.grade a b).pair (g.grade a b) (Ici r ×ˢ Ici t):=by
   rw [e,Measure.map_apply_of_aemeasurable
    (hf'.prodMk ((H.ae hg).mono_measure h)) (measurableSet_Ici.prod measurableSet_Ici)]
   rfl
  rw [p, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
   ← measureReal_def, ← measureReal_def,law_Ici,pair_rect,size_Icc,size_Icc,Icc.coe_inf,
   lo (b:=b)]
  rw [ec]
 have lawR {f X} (hf:R f X):(f.grade c b).law=(ν.restrict sᶜ).map X:=by
  apply (Measure.add_right_inj (f.grade a c).law _ _).mp
  rw [laws_add,law_eq d H h hf,lawL hf]
  have hf':=(H.ae hf).mono_measure h
  ext r hr
  rw [Measure.add_apply,Measure.map_apply_of_aemeasurable hf' hr,
   Measure.map_apply_of_aemeasurable hf'.restrict hr,
   Measure.map_apply_of_aemeasurable hf'.restrict hr,
   Measure.restrict_apply₀' hs,Measure.restrict_apply₀' hs.compl]
  exact (measure_inter_add_sdiff₀ _ hs).symm
 rw [show {ω | Y ω<t}=sᶜ by ext; simp [s]]
 exact ⟨valid_of_law H ((Measure.restrict_le_self).trans h) lawL
   (fun hf hk => .inl (lo_add (d.add hf hk))),
  valid_of_law H ((Measure.restrict_le_self).trans h) lawR
   (fun hf hk => .inr (hi_add (d.add hf hk)))⟩
variable {ι:Type*} {f₀:ι → Score L} {X₀:ι → Ω → ℝ}
private lemma valid [IsFiniteMeasure μ]
  (H:Models R μ) (k : ∀ i,R (f₀ i) (X₀ i)) {s:Set Ω} (h:Node f₀ X₀ a b s):
  Valid R a b (μ.restrict s):=by
 revert hab
 induction h with
 | root => intro hab; rw [Measure.restrict_univ]; exact root H
 | @hit a b s h i t ih =>
   intro hchild
   have:Fact (a≤b):=⟨h.le⟩
   have:Fact (_≤b):=⟨(h.miss i t).le⟩
   rw [inter_comm, ← Measure.restrict_restrict₀ (s:={ω | t≤X₀ i ω})
    ((H.ae (k i)).restrict.nullMeasurable measurableSet_Ici)]
   exact (fork (c:=((f₀ i).level t⊓b)⊔a) H ih Measure.restrict_le_self (k i) t rfl).1
 | @miss a b s h i t ih =>
   intro hchild
   have:Fact (a≤b):=⟨h.le⟩
   have:Fact (a≤_):=⟨(h.hit i t).le⟩
   rw [inter_comm, ← Measure.restrict_restrict₀ (s:={ω | X₀ i ω<t})
    ((H.ae (k i)).restrict.nullMeasurable measurableSet_Iio)]
   exact (fork (c:=((f₀ i).level t⊓b)⊔a) H ih Measure.restrict_le_self (k i) t rfl).2
lemma coherent [IsFiniteMeasure μ]
  (H:Models R μ) (k : ∀ i,R (f₀ i) (X₀ i)):
  Coherent f₀ X₀ μ:=by
 intro x y s h
 have:Fact (x≤y):=⟨h.le⟩
 have e:=law_univ ((0:Score L).grade x y)
 rw [law_eq (valid H k h) H Measure.restrict_le_self H.zero,size_Icc,measureReal_def,
  Measure.map_apply (show Measurable (0:Ω → ℝ) from measurable_const) MeasurableSet.univ] at e
 simpa [measureReal_def] using e.symm
end CurveBSD.BSD.P2.Score.Models
end
namespace CurveBSD.BSD.P2.Score
section
open SharedCat MeasureTheory Set
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
namespace IsFlatSet
variable {s:Set L} {f g h:Score L}
lemma restrict_add (hs:IsFlatSet s) (rf:RunsIn s f) (rg:RunsIn s g)
  {x:L} (hx:x∈s):
  (f+g).restrict x=f.restrict x+g.restrict x:=by
 refine le_antisymm (map_add_le_levels f g _ (isMap_restrict x) ?_) (restrict_add_ge f g x)
 intro a b
 ext
 simpa [inf_comm x] using hs.dist hx (rf a) (rg b)
lemma add_inner (hs:IsFlatSet s)
  (rf:RunsIn s f) (rg:RunsIn s g) (rh:RunsIn s h)
  (hf:f.L2) (hg:g.L2) (hh:h.L2):
  (f+g).inner h=f.inner h+g.inner h:=by
 rw [inner_layer hf hh,inner_layer hg hh,inner_layer (hf.add hg) hh,
  ← integral_add (hf.integrable_layer hh) (hg.integrable_layer hh)]
 refine integral_congr_ae (.of_forall fun t => ?_)
 dsimp [deg]
 rw [hs.restrict_add rf rg (rh t),trace_add (hf.l1.restrict _) (hg.l1.restrict _),
  trace_add hf.l1 hg.l1]
 split <;> ring
end IsFlatSet
variable {ι:Type*}
lemma IsFlatSet.represent {s:Set L} (hs:IsFlatSet s) (hc:IsClosed s)
  {f:ι → Score L} (hf : ∀ i,RunsIn s (f i)) (hL : ∀ i,(f i).L2)
  (t:Finset ι) (c:ι → ℝ) (hw : ∀ i,0≤c i):
  ∃ v,RunsIn s v∧v.L2 ∧
   ∀ z,RunsIn s z → z.L2 → v.inner z = ∑ i∈t,c i*(f i).inner z:=by
 classical
 induction t using Finset.induction_on with
 | empty => exact ⟨0,hs.zero,.zero,by simp⟩
 | @insert i t hi ih =>
   obtain ⟨v,rv,hv,e⟩:=ih
   have r:=hs.scale (hf i) (c i)
   have l:=(hL i).scale (c i)
   refine ⟨_,hs.add hc r rv,l.add hv,fun z rz hz => ?_⟩
   rw [hs.add_inner r rv rz l hv hz,Finset.sum_insert hi,scale_inner _ _ (hw i),e z rz hz]
lemma Flat.posSemidef {f:ι → Score L} (hf:Flat f) (hL : ∀ i,(f i).L2):
  (Matrix.of (fun i j => (f i).inner (f j))).PosSemidef:=by
 constructor
 · ext i j
   simpa using inner_comm (f j) (f i)
 intro x
 obtain ⟨s,hs,hc,h⟩:=hf.closed
 obtain ⟨v,rv,hv,ev⟩:=hs.represent hc h hL x.support _ (fun i => posPart_nonneg (x i))
 obtain ⟨w,rw,hw,ew⟩:=hs.represent hc h hL x.support _ (fun i => negPart_nonneg (x i))
 have e (z:Score L) (rz:RunsIn s z) (hz:z.L2):
   v.inner z-w.inner z = ∑ i∈x.support,x i*(f i).inner z:=by
  rw [ev z rz hz,ew z rz hz, ← Finset.sum_sub_distrib]
  simp [← sub_mul]
 simp only [Finsupp.sum,Matrix.of_apply,star_trivial]
 calc
  0≤v.d₂ w^2:=sq_nonneg _
  _=(v.inner v-w.inner v)-(v.inner w-w.inner w):=by
   rw [d₂_sq_inner hv hw,inner_comm w v]
   ring
  _=_:=by
   rw [e _ rv hv,e _ rw hw, ← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [← mul_sub,inner_comm (f i) v,inner_comm (f i) w,e _ (h i) (hL i),Finset.mul_sum]
   refine Finset.sum_congr rfl fun j _ => ?_
   rw [inner_comm (f j) (f i)]
   ring
open scoped BigOperators
lemma posSemidef_expect {I:Type*} [Fintype I] (f:ι → I → Score L)
  (hf : ∀ i,Flat (fun j => f j i)) (hL : ∀ j i,(f j i).L2):
  (Matrix.of (fun j k => 𝔼 i,(f j i).inner (f k i))).PosSemidef:=by
 have h:(∑ i,Matrix.of fun j k => (f j i).inner (f k i)).PosSemidef:=
  Matrix.posSemidef_sum _ fun i _ => (hf i).posSemidef (fun j => hL j i)
 convert h.smul (show 0≤(Fintype.card I:ℝ)⁻¹ by positivity) using 1
 ext
 simp [Finset.expect_eq_sum_div_card,Matrix.sum_apply,div_eq_inv_mul]
end
section
open BSD.SharedCat Set
variable {L:Type*} [CompleteLattice L]
def ind (U:L):Score L where
 level t:=if t≤0 then ⊤ else if t≤1 then U else ⊥
 left a:=by
  apply le_antisymm
  · refine le_iInf₂ fun b hb => ?_
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | linarith
  · split
    · exact le_top
    · rename_i h
      split
      · obtain ⟨b,hb,hba⟩:=exists_between (lt_of_not_ge h)
        apply iInf₂_le_of_le b hba
        rw [ite_eq_right hb.not_ge,ite_eq_left (by linarith)]
      · rename_i ha
        obtain ⟨b,hb,hba⟩:=exists_between (lt_of_not_ge ha)
        apply iInf₂_le_of_le b hba
        rw [ite_eq_right (by linarith),ite_eq_right hb.not_ge]
 exhaustive:=top_unique <| le_iSup_of_le 0 <| by simp
 separates:=bot_unique <| iInf_le_of_le 2 <| by norm_num
@[simp] theorem level_ind (U:L) (t):
  (ind U).level t=if t≤0 then ⊤ else if t≤1 then U else ⊥:=rfl
@[simp] theorem strict_ind (U:L) (t):
  (ind U).strict t=if t<0 then ⊤ else if t<1 then U else ⊥:=by
 apply le_antisymm
 · refine iSup₂_le fun b hb => ?_
   rw [level_ind]
   split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | linarith
 · split
   · exact le_trans (by simp) ((ind U).level_le_strict ‹t<0›)
   · split
     · exact le_trans (by norm_num) ((ind U).level_le_strict ‹t<1›)
     exact bot_le
@[simp] theorem ind_top:ind (⊤:L)=const 1:=ext fun t => by
 rw [level_ind,level_const]; split_ifs <;> first | rfl | linarith
@[simp] theorem ind_bot:ind (⊥:L)=0:=ext fun _ => by simp
lemma ind_mono:Monotone (ind (L:=L)):=fun _ _ h _ => by
 rw [level_ind,level_ind]; split_ifs; exacts [le_rfl,h,le_rfl]
@[simp] theorem ind_nonneg (U : L) : 0 ≤ ind U := by
 rw [←ind_bot]; exact ind_mono bot_le
@[simp] theorem ind_le_one (U:L):ind U≤const 1:=by
 rw [←ind_top]; exact ind_mono le_top
@[simp] theorem ind_bounded (U:L):(ind U).Bounded:=⟨0,1,ind_nonneg _,ind_le_one _⟩
@[simp] theorem ind_le_ind {U V : L} : ind U ≤ ind V ↔ U ≤ V := by
 refine ⟨fun h => ?_,fun h => ind_mono h⟩
 have:=h 1
 norm_num at this
 exact this
theorem ind_injective : Function.Injective (ind (L := L)) :=
  fun _ _ h => le_antisymm (ind_le_ind.mp h.le) (ind_le_ind.mp h.ge)
@[simp] theorem ind_inj {U V:L}:ind U=ind V ↔ U=V:=
 ind_injective.eq_iff
lemma ind_inf [HasGap L] (U V:L):ind (U⊓V)=ind U⊓ind V:=
 ext fun _ => by simp only [level_inf,level_ind]; split_ifs <;> simp
lemma ind_sup [HasGap L] (U V:L):ind (U⊔V)=ind U⊔ind V:=
 ext fun _ => by simp only [level_sup,level_ind]; split_ifs <;> simp
@[simp] theorem map_ind {K:Type*} [CompleteLattice K] (φ:L → K) (h:IsMap φ) (U:L):
  (ind U).map φ h=ind (φ U):=
 ext fun _ => by simp only [level_map,level_ind]; split_ifs <;> simp [h.bot,h.top]
@[simp] theorem grade_ind [HasGap L] (a b:L) [Fact (a≤b)] (U:L):
  (ind U).grade a b=ind (gradeMap a b U):=map_ind _ _ _
@[simp] theorem restrict_ind [HasGap L] (U x:L):
  (ind U).restrict x=ind (restrictMap x U):=map_ind _ _ _
lemma scale_ind_level {a} (ha:0≤a) (U:L) (t):
  ((ind U).scale a).level t=if t≤0 then ⊤ else if t≤a then U else ⊥:=by
 rcases ha.eq_or_lt with rfl | h
 · rw [scale_zero,level_zero]; split_ifs <;> rfl
 rw [level_scale _ h,level_ind]
 simp only [div_le_iff₀ h,one_mul,zero_mul]
lemma scale_ind_strict {a} (ha:0≤a) (U:L) (t):
  ((ind U).scale a).strict t=if t<0 then ⊤ else if t<a then U else ⊥:=by
 rcases ha.eq_or_lt with rfl | h
 · rw [scale_zero,strict_zero]; split_ifs <;> rfl
 rw [strict_scale _ h,strict_ind]
 simp only [div_lt_iff₀ h,one_mul,zero_mul]
lemma scale_ind_le_iff {a} (ha:0≤a) (U:L) (f:Score L):
  (ind U).scale a≤f ↔ 0≤f∧U≤f.level a:=by
 constructor
 · intro h
   constructor
   · intro t
     exact le_trans (by rw [level_zero,scale_ind_level ha]; split <;> simp) (h t)
   exact le_trans (by rw [scale_ind_level ha]; split <;> simp) (h a)
 · rintro ⟨h,hU⟩ t
   rw [scale_ind_level ha]
   split
   · exact le_trans (by simp [*]) (h t)
   split
   · exact hU.trans (f.antitone ‹_›)
   exact bot_le
lemma le_scale_ind_iff {a} (ha:0≤a) (f:Score L) (U:L):
  f≤(ind U).scale a ↔ f≤const a∧f.strict 0≤U:=by
 constructor
 · intro h
   constructor
   · intro t
     exact le_trans (h t) (by
      rw [scale_ind_level ha,level_const]; split_ifs <;> first | exact le_top | exact bot_le | linarith)
   exact le_trans (strict_mono h _) (by rw [scale_ind_strict ha]; simp; split <;> simp)
 · rintro ⟨h,hU⟩ t
   rw [scale_ind_level ha]
   split
   · exact le_top
   split
   · exact (f.level_le_strict (lt_of_not_ge ‹_›)).trans hU
   exact le_trans (h t) (by simp [*])
variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]
@[simp] theorem ind_L1 (U:L):(ind U).L1:=(ind_bounded U).l1
@[simp] theorem ind_L2 (U:L):(ind U).L2:=(ind_bounded U).l2
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
private lemma ind_layer (U:L) (G:L → ℝ):
  ∫ t in (0:ℝ)..1,G ((ind U).level t)=G U:=by
 have step : ∫ t in (0:ℝ)..1,G ((ind U).level t) = ∫ _ in (0:ℝ)..1,G U:=by
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [uIoc_of_le zero_le_one] at ht
  rw [level_ind,ite_eq_right ht.1.not_ge,ite_eq_left ht.2]
 rw [step]
 simp
@[simp] theorem trace_ind (U:L):(ind U).trace=size U:=by
 rw [trace_interval zero_le_one (ind_nonneg U) (ind_le_one U),zero_mul,zero_add]
 exact ind_layer _ _
@[simp] theorem ind_deg (U x:L):(ind U).deg x=size (U⊓x):=by
 rw [deg_interval zero_le_one (ind_nonneg U) (ind_le_one U),zero_mul,zero_add]
 exact ind_layer _ (fun z => size (z⊓x))
lemma inner_ind {f:Score L} (hf:f.L2) (U:L):
  f.inner (ind U)=f.deg U:=by
 rw [inner_interval hf zero_le_one (ind_nonneg U) (ind_le_one U),zero_mul,zero_add]
 exact ind_layer _ _
lemma ind_inner {f:Score L} (hf:f.L2) (U:L):
  (ind U).inner f=f.deg U:=by rw [inner_comm,inner_ind hf]
@[simp] theorem ind_inner_ind (U V:L):
  (ind U).inner (ind V)=size (U⊓V):=by rw [inner_ind (ind_L2 U),ind_deg]
@[simp] theorem d₁_ind (U V:L):(ind U).d₁ (ind V)=dist U V:=by
 rw [d₁_trace (ind_L1 U) (ind_L1 V), ←ind_sup, ←ind_inf,trace_ind,trace_ind,LengthLattice.dist_eq]
end
end Score
namespace Primary.Chart
open SharedCat Score Set
variable {ι:Type} [Fintype ι] {I:Ink ι}
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {g:Layout I X} {W:ℝ}
variable {tint:Finset I.Color} {B:FreqBox} (C:Chart g W tint B)
def flat:Set X:=insert ⊤ {x | ∃ s,C.R x s}
variable [CompleteSpace X]
lemma isFlatSet:IsFlatSet C.flat:=by
 apply isFlatSet_insert_top
 · exact ⟨_,.bot⟩
 · rintro _ ⟨_,h⟩ _ ⟨_,k⟩
   exact ⟨_,h.inf k⟩
 · rintro _ ⟨_,h⟩ _ ⟨_,k⟩
   exact ⟨_,h.sup k⟩
 · rintro _ ⟨_,h⟩ _ ⟨_,k⟩ _ ⟨_,l⟩
   refine (h.inf (k.sup l)).eq ((h.inf k).sup (h.inf l)) ?_
   rw [inter_union_distrib_left]
omit [CompleteSpace X]
lemma runs_simplex' {a:Blob I} (hk:0≤a.k)
  (he:a.tint=tint) (hb:a.B≤B) (d:ι → Bool)
  (hp:a.paint=C.paint d):
  RunsIn C.flat (g.simplex a):=by
 intro t
 rcases lt_or_ge 0 t with ht|ht
 · exact mem_insert_of_mem _ ⟨_,C.R_level hk hb he d hp ht⟩
 · have e:(g.simplex a).level t=⊤:=
    top_unique (le_trans (by simp [ht]) (g.simplex_nonneg a t))
   rw [e]
   exact mem_insert ..
lemma runs_simplex {a:Blob I} (ha:a.OK W)
  (he:a.tint=tint) (hb:a.B≤B) (hp:a.paint=C.P):
  RunsIn C.flat (g.simplex a):=
 C.runs_simplex' ha.nn he hb (fun _ => false) hp
end CurveBSD.BSD.P2.Primary.Chart
section
private alias linearMapZero:=map_zero
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
structure LinearFunctor (R:Type) [CommRing R] where
 point (T:Test R):Type 1
 [add (T):AddCommGroup (point T)]
 [module' (T:Test R):Module T (point T)]
 map {S T} (i:S ⟶ T):point S → point T
 map_zero {S T} (i:S ⟶ T):map i 0=0
namespace LinearFunctor
noncomputable local instance projection463L30p1:BsdAux.TypeOf (@Test.algebra) := @Test.algebra
variable {R:Type} [CommRing R]
noncomputable instance projection463L34p1:BsdAux.TypeOf (@add) := @add
noncomputable instance projection463L34p2:BsdAux.TypeOf (@module') := @module'
instance:CoeFun (LinearFunctor R) (fun _ => Test R → Type 1):=⟨point⟩
variable (F G:LinearFunctor R)
variable {S T:Test R}
def forms:Submodule R (∀ T:Test R,F T →ₗ[T] T) :=
 { carrier:={d | ∀ {S T} (i:S ⟶ T) (x:F S),d T (F.map i x)=i.φ (d S x)}
 , zero_mem':=fun i _ => (linearMapZero i.φ).symm
 , add_mem':=by
    intro d e hd he S T i x
    simp [hd i x,he i x]
 , smul_mem':=by
    intro r d hd S T i x
    simp [hd i x]
    exact (map_smul i.alg r _).symm }
abbrev Forms := ↥F.forms
def eval (T:Test R):F T →ₗ[T] (F.Forms →ₗ[R] T) where
 toFun x:={
  toFun d:=d.val T x
  map_add' _ _:=rfl
  map_smul' _ _:=rfl }
 map_add' _ _:=LinearMap.ext fun d => map_add (d.val T) _ _
 map_smul' _ _:=LinearMap.ext fun d => map_smul (d.val T) _ _
lemma eval_map (i:S ⟶ T) (x:F S) (d:F.Forms):
  F.eval T (F.map i x) d=i.φ (F.eval S x d):=d.property i x
lemma eval_smul (t:T) (x:F T) (d:F.Forms):F.eval T (t•x) d=t*F.eval T x d:=
 map_smul (d.val T) t x
lemma ext_forms {a b:F.Forms} (h : ∀ T x,F.eval T x a=F.eval T x b):a=b:=
 Subtype.ext (funext fun T => LinearMap.ext (h T))
structure LinearSystem:Prop where
 finite:Module.Finite R F.Forms
 bijective (T:Test R):Function.Bijective (F.eval T)
structure Hom where
 app (T:Test R):F T →ₗ[T] G T
 naturality {S T:Test R} (i:S ⟶ T) (x:F S):app T (F.map i x)=G.map i (app S x)
variable {F G}
def Hom.pull (u:F.Hom G):G.Forms →ₗ[R] F.Forms where
 toFun d:=⟨fun T => (d.val T).comp (u.app T),fun i x => by
  rw [LinearMap.comp_apply,u.naturality,d.property i]
  rfl⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma Hom.eval_pull (u:F.Hom G) (x:F T) (d:G.Forms):
  F.eval T x (u.pull d)=G.eval T (u.app T x) d:=rfl
lemma Hom.pull_eq_zero (u:F.Hom G) (d:G.Forms):
  u.pull d=0 ↔ ∀ T x,G.eval T (u.app T x) d=0:=
 ⟨fun e T x => by rw [← u.eval_pull,e,linearMapZero],
  fun h => F.ext_forms fun T x => by rw [u.eval_pull,h,linearMapZero]⟩
def Separated (F:LinearFunctor R):Prop:=
 ∀ T,Function.Injective (F.eval T)
lemma LinearSystem.separated (h:F.LinearSystem):F.Separated:=
 fun T => (h.bijective T).injective
lemma Separated.of_embedding (h:G.Separated) (u:F.Hom G)
  (hi : ∀ T,Function.Injective (u.app T)):F.Separated:=
 fun T _ _ e => hi T (h T <| LinearMap.ext fun d => DFunLike.congr_fun e (u.pull d))
def restriction (D:Submodule R F.Forms) (T:Test R) (x:F T):D →ₗ[R] T:=
 (F.eval T x).comp D.subtype
open TrivSqZeroExt in
private lemma all_aux (D:Submodule R F.Forms)
  (h : ∀ T,Function.Bijective (restriction D T))
  (N:Type) [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
  (e:N ≃ₗ[R] D):D=⊤:=by
 let U:=Test.of (inlHom R N)
 let:Module R U:=(Test.algebra U).toModule
 obtain ⟨u,hu⟩:=(h U).surjective {
  toFun d:=inr (e.symm d)
  map_add' _ _:=by simp
  map_smul' r d:=by rw [map_smul, ← inl_mul_inr]; rfl }
 refine top_unique fun a _ => ?_
 let b:=e (TrivSqZeroExt.snd (F.eval U u a))
 suffices a=b.val from this.symm ▸ b.property
 refine F.ext_forms fun T x => ?_
 let f:=(restriction D T x).comp e.toLinearMap
 let V:=Test.of ((inlHom T T).comp T.ι)
 let j:T ⟶ V:=⟨inlHom T T,rfl⟩
 let i':TrivSqZeroExt R N →+* TrivSqZeroExt T T:={
  toFun p:=⟨T.ι p.fst,f p.snd⟩
  map_zero':=by ext <;> simp
  map_one':=by ext <;> simp
  map_add' s t:=TrivSqZeroExt.ext (map_add T.ι s.fst t.fst) (map_add f s.snd t.snd)
  map_mul' s t:=by
   refine TrivSqZeroExt.ext (map_mul T.ι s.fst t.fst) ?_
   change f (s.fst•t.snd+MulOpposite.op t.fst•s.snd) =
    T.ι s.fst*f t.snd+f s.snd*T.ι t.fst
   rw [op_smul_eq_smul,map_add,map_smul,map_smul,mul_comm (f s.snd)]
   rfl }
 let i:U ⟶ V:=⟨i',RingHom.ext fun r => TrivSqZeroExt.ext rfl (linearMapZero f)⟩
 let ε:V:=inr (1:T)
 let:Module V (F V):=F.module' V
 let:Module R V:=(Test.algebra V).toModule
 have sm (d:F.Forms):
   F.eval V (ε•F.map j x) d=inr (F.eval T x d):=by
  rw [eval_smul,eval_map]
  change inr (1:T)*inl (F.eval T x d)=_
  rw [mul_comm,inl_mul_inr,smul_eq_mul,mul_one]
 have eq:ε•F.map j x=F.map i u:=by
  apply (h V).injective
  refine LinearMap.ext fun d => ?_
  change F.eval V _ d.val=F.eval V _ d.val
  rw [sm,eval_map,show F.eval U u d.val=inr (e.symm d) from DFunLike.congr_fun hu d]
  apply TrivSqZeroExt.ext
  · exact (linearMapZero T.ι).symm
  change restriction D T x d=restriction D T x (e (e.symm d))
  rw [e.apply_symm_apply]
 have w:=sm a
 rw [eq,eval_map] at w
 exact congrArg TrivSqZeroExt.snd w.symm
lemma of_restriction (D:Submodule R F.Forms) [Module.Finite R D]
  (h : ∀ T,Function.Bijective (restriction D T)):F.LinearSystem:=by
 have hall:D=⊤:=by
  have:=Module.Finite.small.{0} R D
  let N:=Shrink.{0} D
  let:AddCommGroup N:=Module.addCommMonoidToAddCommGroup R
  let:=Module.compHom N ((RingHom.id R).fromOpposite (fun _ _ => Commute.all ..))
  have:IsCentralScalar R N:=⟨fun _ _ => rfl⟩
  exact all_aux D h N (Shrink.linearEquiv R D)
 subst D
 refine ⟨Module.Finite.of_surjective (⊤:Submodule R F.Forms).subtype (fun d => ⟨⟨d,trivial⟩,rfl⟩), ?_⟩
 intro T
 constructor
 · exact fun _ _ e => (h T).injective (by unfold restriction; rw [e])
 · intro f
   obtain ⟨x,hx⟩:=(h T).surjective (f.comp (Submodule.subtype _))
   exact ⟨x,LinearMap.ext fun d => DFunLike.congr_fun hx ⟨d,Submodule.mem_top⟩⟩
lemma LinearSystem.cut (hg:G.LinearSystem)
  (u:F.Hom G)
  (hi : ∀ T,Function.Injective (u.app T))
  (h : ∀ T (y:G T),
   (∀ d,u.pull d=0 → G.eval T y d=0) → ∃ x,u.app T x=y):
  F.LinearSystem:=by
 have:=hg.finite
 apply of_restriction u.pull.range
 intro T
 constructor
 · intro x x' hx
   exact hi T ((hg.bijective T).injective (LinearMap.ext fun d =>
    DFunLike.congr_fun hx (u.pull.rangeRestrict d)))
 · intro f
   obtain ⟨y,e⟩:=(hg.bijective T).surjective (f.comp u.pull.rangeRestrict)
   obtain ⟨x,rfl⟩:=h T y (fun d hd => by
    rw [e,LinearMap.comp_apply,show u.pull.rangeRestrict d=0 from Subtype.ext hd,linearMapZero])
   refine ⟨x,LinearMap.ext ?_⟩
   rintro ⟨_,d,rfl⟩
   exact DFunLike.congr_fun e d
lemma LinearSystem.of_iso (hg:G.LinearSystem) (u:F.Hom G)
  (h : ∀ T,Function.Bijective (u.app T)):F.LinearSystem:=
 hg.cut u (fun T => (h T).injective) (fun T _ _ => (h T).surjective _)
section Generators
variable {ι:Type*}
lemma of_forms [Finite ι] {P:ι → Type*} [∀ i,AddCommGroup (P i)]
  [∀ i,Module R (P i)] [∀ i,Module.Finite R (P i)]
  (v : ∀ i,P i →ₗ[R] F.Forms)
  (h : ∀ T,Function.Bijective (fun x i => (F.eval T x).comp (v i))):
  F.LinearSystem:=by
 let D := ⨆ i,(v i).range
 have:Module.Finite R D:=by
  rw [Module.Finite.iff_fg]
  exact Submodule.fg_iSup _ (fun _ => Module.Finite.iff_fg.mp inferInstance)
 let u (i):=(v i).codRestrict D (fun x => (le_iSup (fun i => (v i).range) i) ⟨x,rfl⟩)
 apply of_restriction D
 intro T
 constructor
 · exact fun _ _ e => (h T).injective <| funext fun i =>
    LinearMap.ext fun x => DFunLike.congr_fun e (u i x)
 · intro f
   obtain ⟨x,hx⟩:=(h T).surjective (fun i => f.comp (u i))
   refine ⟨x,LinearMap.ext ?_⟩
   rintro ⟨d,hd⟩
   induction hd using Submodule.iSup_induction' with
   | mem i a ha =>
     obtain ⟨b,rfl⟩:=ha
     exact DFunLike.congr_fun (congrFun hx i) b
   | zero => exact (linearMapZero _).trans (linearMapZero f).symm
   | add a b ha hb ea eb =>
     change _=f (⟨a,ha⟩+⟨b,hb⟩)
     rw [map_add,← ea,← eb,← map_add]; rfl
lemma of_coordinates [Finite ι] (v:ι → F.Forms)
  (h : ∀ T,Function.Bijective (fun x i => F.eval T x (v i))):
  F.LinearSystem:=by
 let w i:=LinearMap.toSpanSingleton R F.Forms (v i)
 have hw i:w i 1=v i:=one_smul ..
 apply of_forms w
 intro T
 constructor
 · intro x y e
   refine (h T).injective (funext fun i => ?_)
   rw [← hw]
   exact DFunLike.congr_fun (congrFun e i) 1
 · intro f
   obtain ⟨x,e⟩:=(h T).surjective (fun i => f i 1)
   refine ⟨x,funext fun i => LinearMap.ext_ring ?_⟩
   rw [LinearMap.comp_apply,hw]
   exact congrFun e i
end Generators
section Pi
variable {ι:Type} (G:ι → LinearFunctor R)
abbrev pi:LinearFunctor R where
 point T := ∀ i,G i T
 map j x i:=(G i).map j (x i)
 map_zero j:=funext fun i => (G i).map_zero j
def proj (i:ι):(pi G).Hom (G i):=
 ⟨fun _ => LinearMap.proj i,fun _ _ => rfl⟩
lemma linearSystem_pi [Finite ι] (h : ∀ i,(G i).LinearSystem):
  (pi G).LinearSystem:=by
 have h' (i):=(h i).finite
 apply of_forms (P:=fun i => (G i).Forms) (fun i => (proj G i).pull)
 intro T
 change Function.Bijective (fun (x : ∀ i,G i T) i => (G i).eval T (x i))
 constructor
 · exact fun _ _ e => funext fun i => ((h i).bijective T).injective (congrFun e i)
 · intro f
   choose x hx using fun i => ((h i).bijective T).surjective (f i)
   exact ⟨x,funext hx⟩
variable {G}
def intoPi (u : ∀ i,F.Hom (G i)):F.Hom (pi G):=
 ⟨fun T => LinearMap.pi (fun i => (u i).app T),
  fun j x => funext fun i => (u i).naturality j x⟩
end Pi
variable {H:LinearFunctor R}
def Hom.then (u:F.Hom G) (v:G.Hom H):F.Hom H where
 app T:=(v.app T).comp (u.app T)
 naturality i x:=by simp [naturality]
lemma test_equalizer (u:F.Hom G) {y:G T}
  (hy : ∀ d,u.pull d=0 → G.eval T y d=0)
  (hH:H.Separated) (i j:G.Hom H)
  (e : ∀ S x,i.app S (u.app S x)=j.app S (u.app S x)):
  i.app T y=j.app T y:=by
 refine hH T (LinearMap.ext fun d => ?_)
 rw [← i.eval_pull,← j.eval_pull, ← sub_eq_zero, ← map_sub]
 exact hy _ ((u.pull_eq_zero _).mpr fun S x => by
  rw [map_sub,i.eval_pull,j.eval_pull,e,sub_self])
end LinearFunctor
end CurveBSD.BSD.Common
end
namespace CurveBSD.BSD.P7
open SharedCat Finset
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
lemma codim_top:codim (⊤:X)=0:=sub_self _
lemma codim_bot:codim (⊥:X)=size (⊤:X):=by simp [codim]
lemma dirDist_top_eq_codim (x:X):dirDist ⊤ x=codim x:=by simp [dirDist,codim]
lemma dirDist_eq_codim_sub {x y:X} (h:x≤y):
  dirDist y x=codim x-codim y:=by
 unfold codim
 rw [dirDist,inf_eq_right.mpr h]
 ring
lemma codim_nonneg (x:X):0≤codim x:=sub_nonneg.mpr (size_mono le_top)
lemma codim_anti:Antitone (codim:X → ℝ):=
 fun _ _ h => sub_le_sub_left (size_mono h) _
lemma codim_eq_zero {x:X}:codim x=0 ↔ x=⊤:=by
 rw [codim,sub_eq_zero,eq_comm,size_eq_size_top]
lemma codim_modular (x y:X):
  codim (x⊓y)+codim (x⊔y)=codim x+codim y:=by
 unfold codim
 linarith [size_inf_add_size_sup x y]
lemma codim_inf_le (x y:X):codim (x⊓y)≤codim x+codim y:=by
 rw [← codim_modular]
 exact le_add_of_nonneg_right (codim_nonneg _)
lemma codim_finset_inf_le {α:Type*} (s:Finset α) (f:α → X):
  codim (s.inf f) ≤ ∑ a∈s,codim (f a):=by
 classical
 induction s using Finset.induction with
 | empty => simp [codim_top]
 | insert a s ha ih =>
   rw [inf_insert,sum_insert ha]
   exact (codim_inf_le ..).trans (add_le_add le_rfl ih)
lemma codim_finset_inf_sub_le {α:Type*} (s:Finset α) (f g:α → X) (h:f≤g):
  codim (s.inf f)-codim (s.inf g) ≤ ∑ a∈s,(codim (f a)-codim (g a)):=by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert a s ha ih =>
   rw [inf_insert,inf_insert,sum_insert ha]
   have hsup:codim (g a⊔s.inf g)≤codim (f a⊔s.inf f):=
    codim_anti (sup_le_sup (h _) (inf_mono_fun (fun x _ => h x)))
   linarith only [ih,hsup,codim_modular (f a) (s.inf f),codim_modular (g a) (s.inf g)]
namespace Diagram
variable {I J Y Z:Type} [Fintype Y] [Fintype Z] {δ:ℝ}
  {g:Bip I J Y Z δ} (D:Diagram g X)
lemma sum_S_le (i:I) : ∑ y,codim (D.S (i,y))≤1+δ:=by
 apply (sum_le_sum (fun y _ => D.S_le (i,y))).trans
 rw [← sum_mul,g.μ_sum,one_mul]
lemma ge_one_sum_S (i:I):1 ≤ ∑ y,codim (D.S (i,y)):=by
 simpa only [D.inf_S,codim_bot,D.size_top] using codim_finset_inf_le univ (fun y => D.S (i,y))
lemma sum_S_diff {J' Z':Type} [Fintype Z'] {δ':ℝ}
  {g':Bip I J' Y Z' δ'} (D':Diagram g' X) (i:I):
  ∑ y,(codim (D.S (i,y))-codim (D'.S (i,y)))≤δ:=by
 rw [sum_sub_distrib]
 linarith only [D.sum_S_le i,D'.ge_one_sum_S i]
lemma E_eq_top (y:I×Y) (z:J×Z) (h : ¬ 0<g.f y z):D.E y z=⊤:=by
 rw [← codim_eq_zero,D.codim_E,le_antisymm (not_lt.mp h) (g.f_nonneg y z),mul_zero]
lemma sum_E_le (i:I) (j:J) : ∑ y, ∑ z,codim (D.E (i,y) (j,z))≤1+δ:=by
 calc
  _ ≤ ∑ y,(g.μ (i,y)+g.μ (i,y) * |(∑ z,g.f (i,y) (j,z))-1|):=by
   refine sum_le_sum (fun y _ => ?_)
   simp only [D.codim_E, ← mul_sum]
   have h:=mul_le_mul_of_nonneg_left
    (le_abs_self ((∑ z,g.f (i,y) (j,z))-1)) (g.μ_pos (i,y)).le
   rw [mul_sub,mul_one] at h
   linarith only [h]
  _≤_:=by
   rw [sum_add_distrib,g.μ_sum]
   exact add_le_add le_rfl (g.outgoing i j)
lemma sum_erasure (i:I) (j:J):
  ∑ y,(codim (D.S (i,y))-codim (univ.inf fun z => D.E (i,y) (j,z)))≤2*δ:=by
 let e:Z ↪ J×Z:=⟨fun z => (j,z),fun _ _ h => congrArg Prod.snd h⟩
 calc
  _ ≤ ∑ y,(g.μ (i,y) * |(∑ z,g.f (i,y) (j,z))-1| + g.μ (i,y)*δ):=by
   refine sum_le_sum (fun y _ => ?_)
   have h:=D.erasure (i,y) (univ.map e)
   rw [inf_map,sum_map] at h
   refine h.trans ?_
   rw [← mul_add,abs_sub_comm]
   exact mul_le_mul_of_nonneg_left
    (add_le_add (max_le (le_abs_self _) (abs_nonneg _)) le_rfl) (g.μ_pos _).le
  _≤_:=by
   rw [sum_add_distrib, ← sum_mul,g.μ_sum,one_mul,two_mul]
   exact add_le_add (g.outgoing i j) le_rfl
lemma inf_E_codim (i:I) (j:J):
  1-codim (univ.inf fun y => univ.inf fun z => D.E (i,y) (j,z))≤2*δ:=by
 have h:=codim_finset_inf_sub_le univ (fun y => D.S (i,y))
   (fun y => univ.inf fun z => D.E (i,y) (j,z))
   (fun y => Finset.le_inf (fun _ _ => D.S_le_E _ _))
 rw [D.inf_S,codim_bot,D.size_top] at h
 exact h.trans (D.sum_erasure i j)
end Diagram
end CurveBSD.BSD.P7
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2
open CurveBSD
open CategoryTheory CategoryTheory Limits SharedCat Count Count.Reduced Filter Topology
open scoped ENNReal
namespace CountCat
variable {σ:Scale} {X Y:CountCat σ} {I:Index} {x:X.Test I} {S:Subobject X}
lemma weight_eq (X:CountCat σ):X.weight=ENNReal.ofReal (len X):=by
 rw [len_eq,weight,ENNReal.ofReal_toReal X.bounded]
lemma In.charge_le (h:In x S):charge x≤ENNReal.ofReal (size S):=by
 obtain ⟨y,rfl⟩:=h
 exact (charge_app_le ..).trans ((charge_le_weight y).trans (weight_eq _).le)
lemma charge_app (u:X ⟶ Y) [Mono u] (x:X.Test I):
  charge (CountCat.app I u x)=charge x:=by
 obtain ⟨v,h⟩:=has_retraction u
 apply (charge_app_le ..).antisymm
 calc
  charge x=charge (CountCat.app I v (CountCat.app I u x)):=by rw [← app_comp,h,app_id]
  _≤_:=charge_app_le ..
lemma exists_charge (S:Subobject X):
  ∃ (I:Index) (x:X.Test I),In x S∧charge x=ENNReal.ofReal (size S):=
 ⟨_,_,in_arrow S (universal _),(charge_app ..).trans ((charge_universal _).trans (weight_eq _))⟩
lemma In.charge_proj_le (h:In x S) (T:Subobject X):
  charge (CountCat.app I T.proj x)≤ENNReal.ofReal (dirDist S T):=by
 rw [dirDist_eq_size_push]
 exact (h.app T.proj).charge_le
lemma in_of_tendsto {A:Type*} {l:Filter A} [l.NeBot] {f:A → Subobject X}
  (h:Tendsto f l (𝓝 S)) (hx : ∀ᶠ a in l,In x (f a)):In x S:=by
 rw [in_iff_proj, ← charge_eq_zero]
 have hh:Tendsto (fun a => ENNReal.ofReal (dist (f a) S)) l (𝓝 0):=by
  simpa only [Function.comp_def,dist_self,ENNReal.ofReal_zero] using
   (ENNReal.continuous_ofReal.tendsto _).comp (h.dist tendsto_const_nhds (b:=S))
 exact le_antisymm (ge_of_tendsto hh (hx.mono fun _ hx =>
  (hx.charge_proj_le S).trans (ENNReal.ofReal_le_ofReal (dirDist_le_dist ..)))) zero_le
@[simp] theorem in_finset_inf {A:Type*} (s:Finset A) (f:A → Subobject X):
  In x (s.inf f) ↔ ∀ a∈s,In x (f a):=by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert _ _ _ ih => simp [ih]
@[simp] theorem in_iInf {A:Sort*} {f:A → Subobject X}:
  In x (⨅ i,f i) ↔ ∀ i,In x (f i):=by
 classical
 refine ⟨fun h i => h.mono (iInf_le ..), ?_⟩
 intro h
 have e:(⨅ i:PLift A,f i.down) = ⨅ i,f i:=
  le_antisymm (le_iInf fun i => iInf_le (fun j:PLift A => f j.down) ⟨i⟩)
   (le_iInf fun i => iInf_le _ _)
 rw [← e]
 exact in_of_tendsto (tendsto_finset_inf _) (Eventually.of_forall fun _ =>
  (in_finset_inf ..).mpr fun _ _ => h _)
end CurveBSD.BSD.P2.CountCat
end
namespace CurveBSD.BSD.H.Restrict.Prob
open SharedCat P2 Score MeasureTheory ProbabilityTheory
open scoped BigOperators
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {I:Type*} [Fintype I]
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
variable {ι:Type*}
private inductive Combo (f:ι → I → Score L) (X:ι → Ω → ℝ):
  (I → Score L) → (Ω → ℝ) → Prop
 | zero:Combo f X 0 0
 | var (j:ι):Combo f X (f j) (X j)
 | add {u v U V}:Combo f X u U → Combo f X v V → Combo f X (u+v) (U+V)
 | scale {u U}:Combo f X u U → ∀ {a:ℝ},0≤a →
    Combo f X (fun i => (u i).scale a) (a•U)
namespace Combo
variable {f:ι → I → Score L} {X:ι → Ω → ℝ} {u v:I → Score L} {U V:Ω → ℝ}
section
omit [Fintype I]
section
omit [MeasurableSpace Ω]
private lemma l2 (hu:Combo f X u U) (h : ∀ j i,(f j i).L2):
  ∀ i,(u i).L2:=by
 induction hu with
 | zero => exact fun _ => .zero
 | var => exact h _
 | add _ _ p q => exact fun i => (p i).add (q i)
 | scale _ _ p => exact fun i => (p i).scale _
private lemma run (hu:Combo f X u U) {i:I}
  {s:Set L} (hs:IsFlatSet s) (hc:IsClosed s) (hr : ∀ j,RunsIn s (f j i)):
  RunsIn s (u i):=by
 induction hu with
 | zero => exact hs.zero
 | var => exact hr _
 | add _ _ p q => exact hs.add hc p q
 | scale _ _ p => exact hs.scale p _
private lemma linear (hu:Combo f X u U):
  ∃ p:(ι → ℝ) →L[ℝ] ℝ,Measurable p∧U=p∘(fun ω j => X j ω):=by
 induction hu with
 | zero => exact ⟨0,measurable_const,rfl⟩
 | var j => exact ⟨ContinuousLinearMap.proj j,measurable_pi_apply j,rfl⟩
 | add _ _ a b =>
   obtain ⟨p,h,rfl⟩:=a
   obtain ⟨q,k,rfl⟩:=b
   exact ⟨p+q,h.add k,rfl⟩
 | @scale u U _ c _ a =>
   obtain ⟨p,h,rfl⟩:=a
   exact ⟨c•p,h.const_smul c,rfl⟩
end
private lemma gaussian (hu:Combo f X u U)
  (hX:HasGaussianLaw (fun ω j => X j ω) μ):HasGaussianLaw U μ:=by
 obtain ⟨p,h,rfl⟩:=hu.linear
 exact hX.map_of_measurable p h
private lemma centered (hu:Combo f X u U)
  (hX:HasGaussianLaw (fun ω j => X j ω) μ) (hm : ∀ j,μ[X j]=0):
  μ[U]=0:=by
 induction hu with
 | zero => simp
 | var => exact hm _
 | add p q a b => rw [integral_add' (p.gaussian hX).integrable (q.gaussian hX).integrable,a,b,add_zero]
 | scale _ _ a => simp [integral_const_mul,a]
end
private lemma cov_left (hL : ∀ j i,(f j i).L2) (hf : ∀ i,Flat (fun j => f j i))
  (hX:HasGaussianLaw (fun ω j => X j ω) μ)
  (hu:Combo f X u U) (hv:Combo f X v V)
  (h : ∀ j,cov[X j,V; μ]=𝔼 i,(f j i).inner (v i)):
  cov[U,V; μ]=𝔼 i,(u i).inner (v i):=by
 have:=hX.isProbabilityMeasure
 induction hu with
 | zero => simp
 | var => exact h _
 | scale _ ht a =>
   rw [covariance_smul_left,a,Finset.mul_expect]
   simp [scale_inner _ _ ht]
 | add p q a b =>
   rw [covariance_add_left (p.gaussian hX).memLp_two (q.gaussian hX).memLp_two
    (hv.gaussian hX).memLp_two,a,b]
   rw [← Finset.expect_add_distrib]
   refine Finset.expect_congr rfl (fun i _ => ?_)
   obtain ⟨s,hs,hc,hr⟩:=(hf i).closed
   exact (hs.add_inner (p.run hs hc hr) (q.run hs hc hr) (hv.run hs hc hr)
    (p.l2 hL i) (q.l2 hL i) (hv.l2 hL i)).symm
private lemma variance (hu:Combo f X u U)
  (hL : ∀ j i,(f j i).L2) (hf : ∀ i,Flat (fun j => f j i))
  (hX:HasGaussianLaw (fun ω j => X j ω) μ)
  (h : ∀ j k,cov[X j,X k; μ]=𝔼 i,(f j i).inner (f k i)):
  Var[U; μ]=𝔼 i,(u i).inner (u i):=by
 rw [← covariance_self (hu.gaussian hX).aemeasurable]
 refine cov_left hL hf hX hu hu (fun j => ?_)
 rw [covariance_comm,cov_left hL hf hX hu (.var j) (fun k => h k j)]
 exact Finset.expect_congr rfl (fun _ _ => inner_comm ..)
end Combo
variable {K:Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
variable {F:(I → Score L) → Score K}
lemma Spreads.coherent (H:Spreads F)
  (f:ι → I → Score L) (hL : ∀ j i,(f j i).L2)
  (hf : ∀ i,Flat (fun j => f j i))
  (X:ι → Ω → ℝ) (hX:HasGaussianLaw (fun ω j => X j ω) μ)
  (hm : ∀ j,μ[X j]=0)
  (hc : ∀ j k,cov[X j,X k; μ]=𝔼 i,(f j i).inner (f k i)):
  Coherent (fun j => F (f j)) X μ:=by
 have:=hX.isProbabilityMeasure
 let R (g:Score K) (U:Ω → ℝ):=
  ∃ u,Combo f X u U∧F u=g
 refine Models.coherent (R:=R) ?_ (fun j => ⟨_,.var j,rfl⟩)
 constructor
 · refine ⟨_,.zero,?_⟩
   simpa only [scale_zero] using! H.map_scale 0 0 (fun _ => .zero) le_rfl
 · rintro _ _ _ _ ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
   exact ⟨_,p.add q,H.map_add _ _ (p.l2 hL) (q.l2 hL)⟩
 · rintro _ _ ⟨_,p,rfl⟩ t ht
   exact ⟨_,p.scale ht,H.map_scale _ t (p.l2 hL) ht⟩
 · rintro _ _ ⟨_,p,rfl⟩
   exact (p.gaussian hX).aemeasurable
 · rintro _ U ⟨_,p,rfl⟩ t
   change Integrable ((fun x => Real.exp (t*x))∘U) μ
   rw [← integrable_map_measure (by fun_prop) (p.gaussian hX).aemeasurable,
    (p.gaussian hX).map_eq_gaussianReal]
   exact integrable_exp_mul_gaussianReal _
 · rintro _ _ ⟨_,p,rfl⟩
   rw [H.law_gaussian _ (p.l2 hL),(p.gaussian hX).map_eq_gaussianReal,
    p.centered hX hm,p.variance hL hf hX hc]
end CurveBSD.BSD.H.Restrict.Prob
end
