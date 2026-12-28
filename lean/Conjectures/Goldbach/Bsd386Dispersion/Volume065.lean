import Conjectures.Goldbach.Bsd386Dispersion.Volume051
import Conjectures.Goldbach.Bsd386Dispersion.Volume052
import Conjectures.Goldbach.Bsd386Dispersion.Volume053
import Conjectures.Goldbach.Bsd386Dispersion.Volume058
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory TensorProduct
namespace BSD.Common
variable {R A B:Type} [CommRing R] [CommRing A] [CommRing B]
 {f:R →+* A} {g:R →+* B}
 {G H:GS R} {I:Ideal A} {J:Ideal B}
namespace GS
abbrev modKer (G:GS R) (f:R →+* A) (I:Ideal A):AddSubgroup (G.pt f):=
 (G.map (Ideal.Quotient.mk I) rfl).ker
open Sch (Split)
def realizeHom (G:GS R) (f:R →+* A) (hI:I^2=⊥):
  G.space.Split (0:G.pt f) I →+ G.modKer f I where
 toFun v:=⟨Split.realize hI v,
  (Split.reduce_realize hI (.quotient _ hI) Ideal.mk_ker rfl v).trans
   (map_zero (G.map _ _))⟩
 map_zero':=Subtype.ext (Split.realize_zero (X:=G.space) (x:=(0:G.pt f)) hI)
 map_add' v w:=Subtype.ext (show G.map _ _ (v+w).gval=_ from by
  rw [Split.add_gval',map_add]; rfl)
lemma bijective_realizeHom (G:GS R) (f:R →+* A) (hI:I^2=⊥):
  Function.Bijective (G.realizeHom f hI) where
 left v w e:=by
  have k:=congrArg Subtype.val e
  exact Split.realize_injective hI k
 right x:=by
  obtain ⟨v,h⟩:=(Split.range_realize (X:=G.space) (x:=(0:G.pt f)) hI (.quotient _ hI)
   Ideal.mk_ker rfl x.val).mpr (show G.map _ _ x.val=G.map _ _ 0 from by rw [map_zero]; exact x.property)
  exact ⟨v,Subtype.ext h⟩
variable (G) [Algebra R A] [G.IsSmooth]
open AlgebraicGeometry
lemma smooth_space_hom:Smooth G.space.scheme.hom:=
 inferInstanceAs (Smooth G.scheme.hom)
def lieSplitEquiv (A:Type) [CommRing A] [Algebra R A]
  (M:Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:
  (M ⊗[R] G.Lie) ≃ₗ[A] G.space.Split (0:G.pts A) M:=
 have:=G.smooth_space_hom
 (AlgebraTensorModule.cancelBaseChange R A A M G.Lie).symm ≪≫ₗ
  TensorProduct.congr (LinearEquiv.refl A M)
   ((G.isBaseChange_lieExtend A).equiv ≪≫ₗ (G.tangentLie (0:G.pts A)).symm) ≪≫ₗ
  LinearEquiv.ofBijective _ (G.space.bijective_tangentTensor _ M)
abbrev reductionKernel (G:GS R) (I:Ideal A):AddSubgroup (G.pts A):=
 G.modKer (algebraMap R A) I
def sqLog (I:Ideal A) (hI:I^2=⊥):
  G.reductionKernel I ≃+ (I ⊗[R] G.Lie):=
 ((G.lieSplitEquiv A I).toAddEquiv.trans
  (AddEquiv.ofBijective _ (G.bijective_realizeHom _ hI))).symm
end GS
variable [Algebra R A]
namespace DualNum
variable (R)
end DualNum
namespace GS
open Sch (Split)
variable (G) [G.IsSmooth] (hI:I^2=⊥)
section
variable [Algebra R B] (i:A →ₐ[R] B) (h:I≤J.comap i)
end
end GS
namespace Sch.AffChart
variable (c:G.space.AffChart)
variable [G.IsSmooth]
end Sch.AffChart
end BSD.Common
end CurveBSD
end
namespace CurveBSD.BSD.Common.Neron.Congruence
open Function TensorProduct
variable {R:Type} [CommRing R] (G:GS R) (t:R) {m n k:ℕ}
abbrev modulus (n:ℕ):Ideal R:=Ideal.span {t^n}
abbrev O (n:ℕ):=R ⧸ modulus t n
abbrev mk (n:ℕ):=algebraMap R (O t n)
lemma mk_surjective (n:ℕ):Surjective (mk t n):=Ideal.Quotient.mk_surjective
lemma mk_eq_zero (x:R) (n:ℕ):mk t n x=0 ↔ t^n∣x:=
 Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
lemma modulus_anti:Antitone (modulus t):=
 fun _ _ h => Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t h)
def pi (h : n ≤ m) : O t m →+* O t n :=
 Ideal.Quotient.factor (modulus_anti t h)
lemma pi_surjective (h : n ≤ m) : Surjective (pi t h) :=
 Surjective.of_comp (g:=mk t m) (mk_surjective t n)
def red (n:ℕ):G.pts R →+ G.pts (O t n):=G.map (mk t n) rfl
def proj (h : n ≤ m) : G.pts (O t m) →+ G.pts (O t n) := G.map (pi t h) rfl
lemma proj_red (h : n ≤ m) (x : G.pts R) :
  proj G t h (red G t m x)=red G t n x:=
 G.map_map _ _ _ _ _
abbrev I (h : n ≤ m) := RingHom.ker (pi t h)
lemma I_sq (h : n ≤ m) (hm : m ≤ 2*n) : (I t h)^2 = ⊥ := by
 rw [sq, ← le_bot_iff,Ideal.mul_le]
 intro x hx y hy
 obtain ⟨a,rfl⟩:=mk_surjective t m x
 obtain ⟨b,rfl⟩:=mk_surjective t m y
 rw [Ideal.mem_bot, ← map_mul,mk_eq_zero]
 have:t^m∣(t^n)*(t^n):=by rw [← pow_add]; exact pow_dvd_pow _ (by omega)
 exact this.trans (mul_dvd_mul ((mk_eq_zero t a n).mp hx) ((mk_eq_zero t b n).mp hy))
lemma ker_proj (h : n ≤ m) :
  (proj G t h).ker=G.reductionKernel (I t h):=by
 let e:=RingHom.quotientKerEquivOfSurjective (pi_surjective t h)
 let a:=Ideal.Quotient.mk (I t h)
 have hi:e.symm.toRingHom.comp (pi t h)=a:=by
  exact RingHom.ext (fun x => e.symm_apply_apply (a x))
 have hi':e.symm.toRingHom.comp (mk t n)=a.comp (mk t m):=by
  rw [← hi,RingHom.comp_assoc]; rfl
 ext x
 change G.map (pi t h) rfl x=0 ↔ G.map a rfl x=0
 constructor
 · intro hx
   exact (G.map_map_eq (i:=pi t h) (f:=mk t m) (hi:=rfl) (hj:=hi') hi x).symm.trans
    ((congrArg _ hx).trans (map_zero _))
 · intro hx
   exact (G.map_map a rfl e.toRingHom rfl x).symm.trans
    ((congrArg _ hx).trans (map_zero _))
section Smooth
variable [G.IsSmooth]
def layer (h : n ≤ m) (hm : m ≤ 2*n) :
  (proj G t h).ker ≃+ (I t h ⊗[R] G.Lie):=
 (AddEquiv.addSubgroupCongr (ker_proj G t h)).trans (G.sqLog _ (I_sq t h hm))
lemma proj_surjective (h : n ≤ m) (hm : m ≤ 2*n) : Surjective (proj G t h) :=
 G.surjective_map_nilpotent _ _ (pi_surjective t h) ⟨2,I_sq t h hm⟩
lemma nsmul_layer_bijective (h : n ≤ m) (hm : m ≤ 2*n) (hk : IsUnit (k : R)) :
  Bijective (fun x:(proj G t h).ker => k•x):=by
 let e := (layer G t h hm).symm
 have a : Bijective (fun x : I t h ⊗[R] G.Lie => k • x) := by
   simpa only [Nat.cast_smul_eq_nsmul] using (hk.smul_bijective (β := I t h ⊗[R] G.Lie))
 have aux {M N : Type} [AddCommGroup M] [AddCommGroup N] (u : M ≃+ N)
   (v : Bijective (fun x : M => k • x)) : Bijective (fun x : N => k • x) := by
  rw [← Bijective.of_comp_iff _ u.bijective]
  simpa only [Function.comp_def, map_nsmul] using u.bijective.comp v
 exact aux e a
end Smooth
variable [IsLocalRing R] [IsAdicComplete (Ideal.span {t}) R]
lemma nontrivial (hn:0<n):Nontrivial (O t n):=by
 rw [Ideal.Quotient.nontrivial_iff]
 have h:modulus t n≤Ideal.span {t}:=by simpa [modulus] using modulus_anti t (show 1≤n from hn)
 intro he
 apply bot_ne_top (α:=Ideal R)
 apply Ideal.jacobson_eq_top_iff.mp
 exact top_unique (he ▸ h.trans (IsAdicComplete.le_jacobson_bot _))
lemma isLocal (hn:0<n):IsLocalRing (O t n):=by
 have:=nontrivial t hn
 have:=IsLocalHom.of_surjective _ (mk_surjective t n)
 exact IsLocalRing.of_surjective _ (mk_surjective t n)
variable {A:Type} [CommRing A]
omit [IsLocalRing R] in
lemma hom_ext (n:ℕ) {i j:A →+* R}
  (h : ∀ k,(mk t (n+k)).comp i=(mk t (n+k)).comp j):i=j:=by
 refine DFunLike.coe_injective (IsHausdorff.StrictMono.funext' (Ideal.span {t})
  (strictMono_nat_of_lt_succ (f:=fun k => n+k) fun _ => by omega) ?_)
 intro k x
 rw [Ideal.span_singleton_pow]
 exact DFunLike.congr_fun (h k) x
omit [IsLocalRing R] in
lemma hom_lim (n:ℕ) (i : ∀ k,A →+* O t (n+k))
  (hi : ∀ k,(pi t (show n+k≤n+(k+1) by omega)).comp (i (k+1))=i k):
  ∃ j:A →+* R, ∀ k,(mk t (n+k)).comp j=i k:=by
 suffices ∀ P:ℕ → Ideal R,P=(fun k => Ideal.span {t}^(n+k)) →
   ∀ (hp : ∀ k,P (k+1)≤P k) (i : ∀ k,A →+* (R ⧸ P k)),
    (∀ k,(Ideal.Quotient.factor (hp k)).comp (i (k+1))=i k) →
     ∃ j:A →+* R, ∀ k,(Ideal.Quotient.mk (P k)).comp j=i k from by
  exact this (fun k => modulus t (n+k)) (by simp [modulus,Ideal.span_singleton_pow])
   (fun _ => modulus_anti t (by omega)) i hi
 rintro P rfl hp v hv
 have h:StrictMono (fun k:ℕ => n+k):=fun _ _ h => Nat.add_lt_add_left h n
 exact ⟨_,fun k => IsAdicComplete.StrictMono.mk_comp_liftRingHom _ h v (fun {k} => hv k)⟩
lemma red_ext (hn:0<n) {x y:G.pts R}
  (h : ∀ k,red G t (n+k) x=red G t (n+k) y):x=y:=by
 change ∀ k,G.space.map (mk t (n+k)) rfl x=G.space.map (mk t (n+k)) rfl y at h
 obtain ⟨c,hx⟩:=G.space.exists_affChart_contains x
 have:=isLocal t (show 0<n+0 by omega)
 have:=IsLocalHom.of_surjective _ (mk_surjective t (n+0))
 have hy:c.contains y:=by
  rw [← c.contains_map_local_iff y (mk t (n+0)) rfl, ← h 0]
  exact c.contains_map hx _ _
 obtain ⟨i,hi,rfl⟩:=c.exists_lift hx
 obtain ⟨j,hj,rfl⟩:=c.exists_lift hy
 exact G.space.map_congr (hom_ext t n (i:=i) (j:=j) fun k =>
  c.map_inj (((G.space.map_map i hi (mk t (n+k)) rfl c.pt).symm.trans (h k)).trans
   (G.space.map_map j hj (mk t (n+k)) rfl c.pt))) _
lemma red_lim (hn:0<n) (x : ∀ k,G.pts (O t (n+k)))
  (h : ∀ k,proj G t (show n+k≤n+(k+1) by omega) (x (k+1))=x k):
  ∃ y, ∀ k,red G t (n+k) y=x k:=by
 change ∀ k,G.space.map (pi t _) rfl (x (k+1))=x k at h
 have loc (k):=isLocal t (show 0<n+k by omega)
 obtain ⟨c,hc⟩:=G.space.exists_affChart_contains (x 0)
 have hx (k):c.contains (x k):=by
  induction k with
  | zero => exact hc
  | succ k ih =>
    have hk:n+k≤n+(k+1):=by omega
    have:=IsLocalHom.of_surjective _ (pi_surjective t hk)
    rw [← c.contains_map_local_iff _ (pi t hk) rfl,h]
    exact ih
 choose i hi he using fun k => c.exists_lift (hx k)
 obtain ⟨j,hj⟩:=hom_lim t n i fun k => by
  have z:=h k
  rw [← he (k+1), ← he k] at z
  exact c.map_inj ((G.space.map_map (i (k+1)) (hi (k+1))
   (pi t (show n+k≤n+(k+1) by omega)) rfl c.pt).symm.trans z)
 have a:j.comp c.a=algebraMap R R:=hom_ext t n (fun k => by
  rw [← RingHom.comp_assoc,hj,hi]; rfl)
 refine ⟨G.space.map _ a c.pt,fun k => ?_⟩
 change G.space.map _ _ _=_
 rw [Sch.map_map, ← he]
 exact G.space.map_congr (hj k) _
lemma red_exists (hn:0<n) (P : ∀ m,G.pts (O t m) → Prop)
  (step : ∀ m, n ≤ m → ∀ x, P m x →
   ∃ y,P (m+1) y∧proj G t m.le_succ y=x)
  (x) (hx:P n x):
  ∃ y,red G t n y=x ∧ ∀ k,P (n+k) (red G t (n+k) y):=by
 let A (k):={ x // P (n+k) x }
 have surj (k:ℕ) (x:A k) : ∃ y:A (k+1),
   proj G t (show n+k≤n+(k+1) by omega) y.val=x.val:=by
  obtain ⟨y,hy,e⟩:=step (n+k) (by omega) x.val x.prop
  exact ⟨⟨y,hy⟩,e⟩
 choose f hf using surj
 let z : ∀ k,A k:=Nat.rec ⟨x,hx⟩ f
 obtain ⟨y,hy⟩:=red_lim G t hn (fun k => (z k).val) (fun k => hf k (z k))
 exact ⟨y,hy 0,fun k => (hy k).symm ▸ (z k).prop⟩
variable [G.IsSmooth]
lemma nsmul_lift (hn:0<n) (hk:IsUnit (k:R)) (x:G.pts R) (y)
  (hy:red G t n x=k•y):
  ∃! z,k•z=x∧red G t n z=y:=by
 let P:=fun m y => red G t m x=k•y
 have step (m) (hm : n ≤ m) (y) (hy : P m y) :
   ∃ z,P (m+1) z∧proj G t m.le_succ z=y:=by
  obtain ⟨w,hw⟩:=proj_surjective G t m.le_succ (by omega) y
  have hr:proj G t m.le_succ (red G t (m+1) x-k•w)=0:=by
   rw [map_sub,proj_red,map_nsmul,hw,sub_eq_zero]; exact hy
  obtain ⟨v,hv⟩:=(nsmul_layer_bijective G t m.le_succ (by omega) hk).surjective ⟨_,hr⟩
  refine ⟨v.val+w, ?_, ?_⟩
  · dsimp [P]
    rw [smul_add, ← sub_eq_iff_eq_add]
    exact congrArg Subtype.val hv.symm
  · rw [map_add,show proj G t m.le_succ v.val=0 from v.prop,zero_add,hw]
 obtain ⟨z,hy,hx⟩:=red_exists G t hn P step y hy
 have hz:k•z=x:=red_ext G t hn fun i => by rw [map_nsmul]; exact (hx i).symm
 refine ⟨z,⟨hz,hy⟩,?_⟩
 rintro z' ⟨hz',hy'⟩
 rw [← sub_eq_zero]
 have d:k•(z'-z)=0:=by rw [smul_sub,hz',hz,sub_self]
 refine red_ext G t hn ?_
 intro i
 rw [map_zero]
 induction i with
 | zero => rw [Nat.add_zero,map_sub,hy',hy,sub_self]
 | succ i ih =>
   have h:n+i≤n+(i+1):=by omega
   have hv:proj G t h (red G t (n+(i+1)) (z'-z))=0:=by rw [proj_red,ih]
   have:(⟨_,hv⟩:(proj G t h).ker)=0:=by
    apply (nsmul_layer_bijective G t h (by omega) hk).injective
    apply Subtype.ext
    change k•red G t _ _=k•0
    rw [← map_nsmul,d,map_zero,smul_zero]
   exact congrArg Subtype.val this
variable (ht:Ideal.span {t}=IsLocalRing.maximalIdeal R)
include ht
open IsLocalRing
lemma residue_nsmul_lift (hk:IsUnit (k:R)) (x:G.pts R):
  ∀ y,G.map (residue R) rfl x=k•y →
   ∃! z,k•z=x∧G.map (residue R) rfl z=y:=by
 change ∀ y,G.map (Ideal.Quotient.mk (maximalIdeal R)) rfl x=k•y →
  ∃! z,k•z=x∧G.map (Ideal.Quotient.mk (maximalIdeal R)) rfl z=y
 rw [show maximalIdeal R=modulus t 1 by simp [← ht,modulus]]
 exact nsmul_lift G t Nat.zero_lt_one hk x
end Common.Neron.Congruence
namespace P2
variable {F:Level}
namespace Rx
structure Reg (F:Level) (P:Rx):Prop where
 nonneg:0≤P
 pin:P.x.IsPin
 y:P.y=0
 reg:P.seam.Regular F
 level:P.AtLevel F
namespace Reg
variable {P Q:Rx}
lemma x (h:P.Reg F):0≤P.x:=h.nonneg.2.1
lemma zero:Reg F 0:=⟨le_rfl,by simp,rfl, .zero, .zero⟩
lemma ofSeam {p:Profile} (h:p.Regular F):(ofSeam p).Reg F:=
 ⟨⟨h.nonneg,le_rfl,le_rfl⟩,by simp,rfl,h,by simpa using h.atLevel⟩
lemma ofX {V:Pole} (hV:0≤V) (pV:V.IsPin) (lV:V.AtLevel F):
  (ofX V).Reg F:=
 ⟨⟨le_rfl,hV,le_rfl⟩,pV,rfl, .zero,by simpa using lV⟩
lemma smul (h:P.Reg F) {r:ℝ} (hr:0≤r):(r•P).Reg F:=
 ⟨smul_nonneg hr h.nonneg,h.pin.smul _,by simp [h.y],h.reg.smul hr,h.level.smul _⟩
lemma add (h:P.Reg F) (k:Q.Reg F):(P+Q).Reg F:=
 ⟨add_nonneg h.nonneg k.nonneg,h.pin.add k.pin,by simp [h.y,k.y],
  h.reg.add k.reg,h.level.add k.level⟩
lemma inf (h:P.Reg F) (k:Q.Reg F):(P⊓Q).Reg F:=
 ⟨le_inf h.nonneg k.nonneg,h.pin.inf k.pin,by simp [h.y,k.y],
  h.reg.inf k.reg,h.level.inf k.level⟩
end Reg
end Rx
end CurveBSD.BSD.P2
end
namespace CurveBSD.BSD.P1
open Common
variable {K L:Type}
 [Field K] [NumberField K] [IsGalois ℚ K]
 [Field L] [NumberField L] [IsGalois ℚ L]
lemma signedOrder_character {r:Irr Gal(K/ℚ)} {r':Irr Gal(L/ℚ)}
  (h : ∀ g,r.artin.character g=r'.artin.character g):
  signedOrder r=signedOrder r':=by
 exact Impl.signedOrder_character h
lemma signedOrder_inflate (φ:Gal(L/ℚ) →* Gal(K/ℚ)) (hφ:Function.Surjective φ)
  (i:K →ₐ[ℚ] L) (h : ∀ σ x,i (φ σ x)=σ (i x)) (r:Irr Gal(K/ℚ)):
  signedOrder (r.inflate φ hφ)=signedOrder r:=by
 let j:L →ₐ[ℚ] AlgebraicClosure ℚ:=IsAlgClosed.lift
 apply signedOrder_character
 intro g
 rw [Irr.character_artin _ j,Irr.character_artin _ (j.comp i),Irr.char_inflate]
 congr 1
 ext x
 apply (j.comp i).injective
 exact ((congrArg j (h _ x)).trans (GalAbs.quotient_apply j g (i x))).trans
  (GalAbs.quotient_apply (j.comp i) g x).symm
lemma mult_inflate (φ:Gal(L/ℚ) →* Gal(K/ℚ)) (hφ:Function.Surjective φ)
  (i:K →ₐ[ℚ] L) (h : ∀ σ x,i (φ σ x)=σ (i x))
  (r:Irr Gal(K/ℚ)) (y:ℝ):
  mult (r.inflate φ hφ) y=mult r y:=by
 rw [mult,mult,signedOrder_inflate φ hφ i h]
end CurveBSD.BSD.P1
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P1.Bands
open MeasureTheory Filter
open Real (exp log)
structure Slot (K:Type) [Field K] [NumberField K] where
 band:H.Band
 m:ℕ
 color:Gal(K/ℚ)
 start:1≤band.a
 width:band.b≤2*band.a
 pos : 0 < m
variable {K:Type} [Field K] [NumberField K]
def dg (K:Type) [Field K] [NumberField K]:ℝ:=Module.finrank ℚ K
lemma one_le_dg:1≤dg K:=Nat.one_le_cast.mpr Module.finrank_pos
lemma dg_pos:0<dg K:=zero_lt_one.trans_le one_le_dg
namespace Slot
variable (u:Slot K)
def ell:ℝ:=u.m*u.band.len
def μ:ℝ:=u.m*u.band.mass
lemma mpos:0<(u.m:ℝ):=Nat.cast_pos.mpr u.pos
lemma ell_pos:0<u.ell:=mul_pos u.mpos u.band.len_pos
lemma μ_pos:0<u.μ:=mul_pos u.mpos u.band.mass_pos
open Classical in
def part (g:Gal(K/ℚ)) (r:ℝ):ℕ:=
 if g=u.color∧r∈u.band.range then u.m else 0
lemma measurable_part (g):Measurable (u.part g):=
 .ite ((MeasurableSet.const _).inter measurableSet_Ioo) measurable_const measurable_const
def test (g:Gal(K/ℚ)) (x:ℝ):ℝ:=
 u.part g (exp x)*exp (-x/2)
lemma nonneg:0≤u.test:=
 fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
lemma loc {g x} (nz:u.test g x≠0):
  g=u.color∧exp x∈u.band.range:=by
 by_contra h; exact nz (by rw [test,part,ite_eq_right h,Nat.cast_zero,zero_mul])
private lemma box:
  u.test=(u.m:ℝ)•Cheb.box u.color (-1/2) (log u.band.a) (log u.band.b):=by
 funext g x
 have mem:x∈Set.Ioo (log u.band.a) (log u.band.b) ↔ exp x∈u.band.range:=
  and_congr (Real.log_lt_iff_lt_exp u.band.pos) (Real.lt_log_iff_exp_lt u.band.pos_b)
 simp only [test,part,Pi.smul_apply,smul_eq_mul,Cheb.box]
 split_ifs with h he
 · rw [Set.indicator_of_mem (mem.mpr h.2),show -x/2=-1/2*x by ring]
 · exact (he h.1).elim
 · rw [Set.indicator_of_notMem (fun m => h ⟨by assumption,mem.mp m⟩)]; simp
 · simp
lemma bv:BVTest u.test:=by
 rw [box]; exact (Cheb.box_BV ..).smul _
variable [IsGalois ℚ K]
lemma mass_plus:mass u.test (1/2)=u.ell/dg K:=by
 rw [box,mass_smul,Cheb.mass_box (Real.log_lt_log u.band.pos u.band.lt).le,
  IsGalois.card_aut_eq_finrank,ell,dg,H.Band.len,
  Real.log_div u.band.pos_b.ne' u.band.pos.ne']
 norm_num; ring
lemma mass_minus:mass u.test (-1/2)=u.μ/dg K:=by
 rw [box,mass_smul,Cheb.mass_box (Real.log_lt_log u.band.pos u.band.lt).le,
  IsGalois.card_aut_eq_finrank,μ,dg,H.Band.mass]
 simp only [show (-1/2:ℝ)+(-1/2) = -1 by norm_num,neg_one_mul]
 rw [intervalIntegral.integral_comp_neg,integral_exp,Real.exp_neg,Real.exp_neg,
  Real.exp_log u.band.pos,Real.exp_log u.band.pos_b]
 ring
lemma l2:l2Sq u.test=u.m*(u.μ/dg K):=by
 rw [← u.mass_minus,l2Sq_def_real,mass_def,mul_left_comm (u.m:ℝ)]
 apply congrArg
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun g _ => ?_
 rw [← integral_const_mul]
 refine integral_congr_ae (.of_forall fun x => ?_)
 simp only [test,part,show (-1/2:ℝ)*x = -x/2 by ring]
 split <;> push_cast <;> ring
end Slot
section
variable {G:Type*} [Finite G] {f h:G → ℝ → ℝ}
lemma l2_add (f':BVTest f) (h':BVTest h) (d : ∀ g x,f g x≠0 → h g x=0):
  l2Sq (f+h)=l2Sq f+l2Sq h:=by
 let:Fintype G:=Fintype.ofFinite _
 rw [l2Sq_def,l2Sq_def,l2Sq_def, ← mul_add, ← Finset.sum_add_distrib]
 apply congrArg
 refine Finset.sum_congr rfl fun g _ => ?_
 rw [← integral_add (f'.integrable_norm_sq g) (h'.integrable_norm_sq g)]
 refine integral_congr_ae (.of_forall fun x => ?_)
 rcases eq_or_ne (f g x) 0 with e|e
 · simp [e]
 · simp [d g x e]
end
abbrev Plan (K:Type) [Field K] [NumberField K]:=ℝ → Slot K
namespace Plan
variable (L:Plan K) (s:Finset ℝ)
def part (g:Gal(K/ℚ)) (r:ℝ) := ∑ t∈s,(L t).part g r
def test := ∑ t∈s,(L t).test
lemma measurable_part (g):Measurable (L.part s g):=by
 exact Finset.measurable_sum _ (fun t _ => (L t).measurable_part g)
lemma apply (g x):L.test s g x=L.part s g (exp x)*exp (-x/2):=by
 simp [test,part,Slot.test,Finset.sum_mul]
lemma bv:BVTest (L.test s) := .sum (fun _ _ => Slot.bv _)
variable {L s}
lemma test_singleton (L:Plan K) (t):L.test {t}=(L t).test:=Finset.sum_singleton ..
lemma test_insert (L:Plan K) {t} (h:t∉s):
  L.test (insert t s)=(L t).test+L.test s:=Finset.sum_insert h
def Spaced (L:Plan K) (s:Finset ℝ):Prop:=
 (s:Set ℝ).PairwiseDisjoint (fun t => (L t).band.range)
lemma Spaced.subset (sp:L.Spaced s) {s'} (le:s'⊆s):L.Spaced s':=
 fun _ i _ j => sp (le i) (le j)
lemma part_eq (sp:L.Spaced s) {t r} (ht:t∈s) (hr:r∈(L t).band.range)
  (g):
  L.part s g r=(L t).part g r:=by
 refine Finset.sum_eq_single_of_mem t ht (fun j hj ne => ?_)
 rw [Slot.part,ite_eq_right (fun m => Set.disjoint_left.mp (sp hj ht ne) m.2 hr)]
lemma locate {g r} (hn:L.part s g r≠0):
  ∃ t∈s,g=(L t).color∧r∈(L t).band.range:=by
 by_contra! h
 exact hn (Finset.sum_eq_zero fun t ht => by rw [Slot.part,ite_eq_right (fun m => h t ht m.1 m.2)])
lemma unique (sp:L.Spaced s) {g r} (hn:L.part s g r≠0):
  ∃ t∈s,g=(L t).color∧r∈(L t).band.range∧L.part s g r=(L t).m:=by
 obtain ⟨t,ht,e,m⟩:=locate hn
 exact ⟨t,ht,e,m,by rw [part_eq sp ht m,Slot.part,ite_eq_left ⟨e,m⟩]⟩
lemma loc {g x} (hn:L.test s g x≠0):
  ∃ t∈s,g=(L t).color∧exp x∈(L t).band.range:=
 locate (fun e => hn (by rw [apply,e,Nat.cast_zero,zero_mul]))
variable (L s) [IsGalois ℚ K]
lemma mass_plus:mass (L.test s) (1/2)=(∑ t∈s,(L t).ell)/dg K:=by
 rw [test,BVTest.mass_sum (fun _ _ => Slot.bv _)]
 simp_rw [Slot.mass_plus, ← Finset.sum_div]
lemma mass_minus:mass (L.test s) (-1/2)=(∑ t∈s,(L t).μ)/dg K:=by
 rw [test,BVTest.mass_sum (fun _ _ => Slot.bv _)]
 simp_rw [Slot.mass_minus, ← Finset.sum_div]
variable {L s}
lemma l2 (sp:L.Spaced s):
  l2Sq (L.test s) = ∑ t∈s,(L t).m*((L t).μ/dg K):=by
 induction s using Finset.induction_on with
 | empty => simp [test,l2Sq_def]
 | @insert t s hs ih =>
   rw [test_insert L hs,l2_add (Slot.bv _) (bv ..),
    ih (sp.subset (Finset.subset_insert ..)),Slot.l2,Finset.sum_insert hs]
   intro g x nz
   by_contra nz'
   obtain ⟨j,hj,_,xj⟩:=loc nz'
   exact Set.disjoint_left.mp (sp (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem hj) (fun e => hs (e ▸ hj)))
    ((L t).loc nz).2 xj
end Plan
variable [Places K] [IsGalois ℚ K]
lemma Slot.prime_down (S:Set PrimeIndex) (u w:Slot K)
  (h:w.band.a≤u.band.a):pSum K S u.test w.test=0:=by
 apply pSum_zero
 intro j _ g g' x nz
 by_contra nz'
 have gap:2≤exp (primeTime j):=by
  simpa only [Real.exp_log (show (0:ℝ)<2 by norm_num)] using
   Real.exp_le_exp.mpr (log_two_le_primeTime j)
 have lt:=(w.loc nz').2.2
 rw [Real.exp_add,mul_comm] at lt
 exact lt.not_ge (w.width.trans (mul_le_mul gap (h.trans (u.loc nz).2.1.le)
  w.band.pos.le (Real.exp_pos _).le))
lemma Plan.prime_insert (S:Set PrimeIndex) (L:Plan K) {s:Finset ℝ} {t}
  (hs:t∉s) (h : ∀ j∈s,(L j).band.a≤(L t).band.a):
  pSum K S (L.test (insert t s)) (L.test (insert t s)) =
   pSum K S (L.test s) (L t).test+pSum K S (L.test s) (L.test s):=by
 rw [test_insert L hs]
 have a:=(L t).bv
 have b:=L.bv s
 rw [a.pSum_add_left b (a.add b),b.pSum_add_right a b,
  a.pSum_add_right a b,Slot.prime_down _ _ _ le_rfl,zero_add]
 have e:pSum K S (L t).test (L.test s)=0:=by
  rw [test,a.pSum_sum_right (fun _ _ => Slot.bv _)]
  exact Finset.sum_eq_zero fun j m => Slot.prime_down _ _ _ (h j m)
 rw [e,zero_add]
namespace Slot
variable {u w:Slot K} (sep:u.band.b≤w.band.a)
include sep
omit [Places K] [IsGalois ℚ K] in
lemma l2_two:l2Sq (u.test+w.test)=l2Sq u.test+l2Sq w.test:=by
 apply l2_add u.bv w.bv
 intro g x hz
 by_contra nz
 exact ((u.loc hz).2.2.trans_le sep).not_ge (w.loc nz).2.1.le
lemma prime_two (S:Set PrimeIndex):
  pSum K S (u.test+w.test) (u.test+w.test)=pSum K S u.test w.test:=by
 rw [u.bv.pSum_add_left w.bv (u.bv.add w.bv),
  u.bv.pSum_add_right u.bv w.bv,w.bv.pSum_add_right u.bv w.bv,
  prime_down _ u u le_rfl,prime_down _ w w le_rfl,
  prime_down _ _ _ (u.band.lt.le.trans sep)]
 simp
end Slot
end CurveBSD.BSD.P1.Bands
end
namespace CurveBSD.BSD.H.Gates
abbrev Auxiliary:=Slot×Bool
def patchAxis (i:Auxiliary):Fin 7:=
 ⟨i.1.val*2+i.2.toNat,by
  rcases i with ⟨⟨i,h⟩,_|_⟩ <;> simp at * <;> omega⟩
lemma patchAxis_injective:Function.Injective patchAxis:=by
 rintro ⟨⟨i,hi⟩,_|_⟩ ⟨⟨j,hj⟩,_|_⟩ <;> simp [patchAxis] <;> omega
lemma patchAxis_ne (i):patchAxis i≠6:=by
 rcases i with ⟨⟨i,hi⟩,_|_⟩ <;>
  simp [patchAxis,Fin.ext_iff] at * <;> omega
structure Patch (h T:ℝ) where
 line:Auxiliary → Line
 axis (j):(line j).axis=patchAxis j
 cell:Auxiliary → Triple Span
 bound (j i):(cell j i).bound T
 sep (z):Separates h T z (cell (z,false)) (cell (z,true))
namespace Patch
variable {h T:ℝ} (p:Patch h T)
def chart:Set Line:=Set.range p.line
lemma mem (j):p.line j∈p.chart:=⟨_,rfl⟩
lemma compat:Compat p.chart:=by
 rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
 rw [p.axis,p.axis] at e
 rw [patchAxis_injective e]
lemma free:Free p.chart {6}:=by
 rintro _ ⟨i,rfl⟩
 rw [p.axis]
 exact patchAxis_ne i
def Accept (c:Auxiliary → ℝ) (f:Frac):=
 ∀ j,Fuzzy T (p.cell j) (c j) f
lemma close {c f g} (hf:p.Accept c f) (hg:p.Accept c g) (i):
  |f i-g i| ≤ h:=
 frac_close (p.Accept c)
  (fun z _ _ a b => p.sep z _ _ _ _ (a _) (b _) (a _) (b _)) hf hg i
open Classical in
def nominal (c:Auxiliary → ℝ):Frac:=
 if e : ∃ f,p.Accept c f then e.choose else default
lemma nominal_close {c f} (hf:p.Accept c f) (i):
  |f i-p.nominal c i| ≤ h:=by
 have e : ∃ f,p.Accept c f:=⟨_,hf⟩
 rw [nominal,dite_eq_left e]
 exact p.close hf e.choose_spec i
variable {R:Type} [CommRing R] [Spectra R]
def Inside (i:Slot) (x:R):=
 ∀ j,Zone (p.line j) x (p.cell j i).a (p.cell j i).b
variable {p} {x:R} {i:Slot}
lemma Inside.of_live {y:R} (hx:p.Inside i x)
  (v : ∀ L z,Live L y z → Live L x z):p.Inside i y:=
 fun j => (hx j).of_live (v _)
variable [Spectral R]
end Patch
namespace Fan
variable {W:Type} [CommRing W] {α:Type}
variable {s:Scene W α} {h T:ℝ}
def FitsPatch (s:Scene W α) (p:Patch h T):=
 ∀ t∈s.tests, ∀ i a,p.Inside i (t (s.data i a))
private def Certs (s:Scene W α) (h T:ℝ) (i:Slot):=
 Certificate s h T i (patchAxis (i,false)) (patchAxis (i,true))
private lemma pack (c : ∀ i,Certs s h T i):
  ∃ p:Patch h T,FitsPatch s p:=by
 choose l n a b A B ba bb wa wb sep using c
 let L (j:Auxiliary):=if j.2 then n j.1 else l j.1
 let C (j:Auxiliary):=if j.2 then B j.1 else A j.1
 have ax (j):(L j).axis=patchAxis j:=by
  rcases j with ⟨i,_|_⟩
  · exact a i
  · exact b i
 have bd (j i):(C j i).bound T:=by
  rcases j with ⟨k,_|_⟩
  · exact ba k i
  · exact bb k i
 refine ⟨⟨L,ax,C,bd,sep⟩,fun t ht i q j => ?_⟩
 rcases j with ⟨k,_|_⟩
 · exact wa k i t ht q
 · exact wb k i t ht q
private lemma Certs.keep {i j} (c:Certs s h T i)
  (ne:i≠j) (hp:0<T) {U} (e:T≤U) {t}
  (k:Away s t (patchAxis (j,false)) (patchAxis (j,true))):
  Certs t h U i:=
 have p (x y):patchAxis (i,x)≠patchAxis (j,y):=
  patchAxis_injective.ne (by simp [ne])
 Certificate.keep c hp e (fun _ => k _ _ (p _ _) (p _ _))
  (fun _ => k _ _ (p _ _) (p _ _))
lemma Fit.patch [Shop W] [Fintype α] {M:Clock W} {D:α → ℝ} {d:ℕ}
  (f:Fit M D d s) (hh:1/M d≤h):
  Spread M D d (d+125) s (fun t => ∃ p:Patch h (M (d+125)),FitsPatch t p):=by
 have ne (i):patchAxis (i,false)≠patchAxis (i,true):=
  patchAxis_injective.ne (by simp)
 have small {e} (he:d≤e):=
  (one_div_le_one_div_of_le (M.pos d) (M.mono he)).trans hh
 refine (f.certificate 0 (ne 0) hh).bind (by omega) ?_
 rintro u fu ⟨-,c⟩
 refine (fu.certificate 1 (ne 1) (small (by omega))).bind (by omega) ?_
 rintro v fv ⟨o,c'⟩
 have c0:Certs v h (M (d+83)) 0:=
  Certs.keep c (by decide) (M.pos _) (M.mono (by omega)) o
 refine (fv.certificate 2 (ne 2) (small (by omega))).map ?_
 rintro t ⟨k,c''⟩
 apply pack
 intro i
 fin_cases i
 · exact c0.keep (by decide) (M.pos _) (M.mono (by omega)) k
 · exact Certs.keep c' (by decide) (M.pos _) (M.mono (by omega)) k
 · exact c''
end Fan
end CurveBSD.BSD.H.Gates
section
open Filter
namespace CurveBSD.BSD.H.Gates
namespace Mesh
variable {I:Span} (m:Mesh I)
def deck:List Auxiliary → Deck
 | [] => .of Unit
 | _ :: J => .of (m.Index×deck J)
lemma card_deck (J):(m.deck J).card=((2:ℝ)*m.n)^J.length:=by
 induction J with
 | nil => change (Fintype.card Unit:ℝ)=_; simp
 | cons j J ih =>
   change (Fintype.card (m.Index×m.deck J):ℝ)=_
   rw [Fintype.card_prod,Nat.cast_mul,m.card,List.length_cons,pow_succ',← ih]
   push_cast
   rfl
def mark : ∀ J,m.deck J → Auxiliary → ℝ
 | [],_,_ => 0
 | j :: J,p,i =>
   if i=j then (m.cell p.1).a else mark J p.2 i
variable {R:Type} [CommRing R] [Spectra R]
def op (l:Auxiliary → Line) (δ:ℝ) : ∀ J,m.deck J → R →+ R
 | [],_ => .id _
 | j :: J,p =>
   (op l δ J p.2).comp (piece (l j) m.g m.n δ p.1)
lemma stroke (l δ J p):Stroke Set.univ (R:=R) (m.op l δ J p):=by
 induction J with
 | nil => rw [op]; exact .id
 | cons j J ih => rw [op]; exact .comp (ih _) (.piece _ _ _ _ _ (Set.mem_univ _))
lemma sum (l δ J) (x:R) : ∑ p,m.op l δ J p x=x:=by
 induction J generalizing x with
 | nil =>
   simp only [op]
   change ∑ _:Unit,x=x
   simp
 | cons j J ih =>
   simp only [op,AddMonoidHom.comp_apply]
   change ∑ p:m.Index×m.deck J,m.op l δ J p.2
    (piece (l j) m.g m.n δ p.1 x)=x
   rw [Fintype.sum_prod_type]
   simp only [ih]
   exact (Finset.sum_attach _ (fun i => piece (l j) m.g m.n δ i x)).trans
    (sum_piece m.pos _ _ _ _)
open Spectral
variable [Spectral R] {l:Auxiliary → Line} {δ:ℝ}
variable {x:R} {L:Set Line} {z:Tone}
lemma live (inc : ∀ i,l i∈L)
  {J p} (v:Live L (m.op l δ J p x) z):
  Live L x z:=by
 induction J generalizing x with
 | nil => rw [op] at v; exact v
 | cons j J ih =>
   rw [op,AddMonoidHom.comp_apply] at v
   exact live_piece (by rw [Set.insert_eq_of_mem (inc j)]; exact live_compat v)
    (ih v)
lemma bounds (inc : ∀ i,l i∈L)
  {J p} (v:Live L (m.op l δ J p x) z)
  (hd:0<δ) {i} (hi:i∈J)
  {r} (hw : ∀ k,(m.cell k).width≤r)
  {s:ℝ} (es:z.s (l i)=s)
  (ha : I.a*z.r ≤ s) (hb : s ≤ I.b*z.r) :
  m.mark J p i*z.r ≤ s ∧ s ≤ (m.mark J p i+r)*z.r + δ := by
 induction J generalizing x with
 | nil => simp at hi
 | cons j J ih =>
   rw [op,AddMonoidHom.comp_apply] at v
   rw [mark]
   by_cases e:i=j
   swap
   · rw [ite_eq_right e]
     exact ih v (by simpa [e] using hi)
   subst j
   rw [ite_eq_left rfl]
   have v':=live_restrict (Set.singleton_subset_iff.mpr (inc i)) (m.live inc v)
   obtain ⟨a,b⟩:=piece_bounds m.mono hd p.1.property v'
    (by rwa [m.left,es,EReal.coe_le_coe_iff])
    (by rwa [m.right,es,EReal.coe_le_coe_iff])
   rw [es,EReal.coe_le_coe_iff] at a b
   refine ⟨a,b.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (live_nonneg v)) le_rfl)⟩
   change (m.cell p.1).b≤(m.cell p.1).a+r
   have:=hw p.1
   unfold Span.width at this
   linarith
open Filter Topology
lemma run {W:Type} [CommRing W] [Shop W] {M:Clock W}
  (l:Auxiliary → Line) (J:List Auxiliary) (p)
  {d} {x:W} {B} (hx:M.Fits d x B) (hc:m.n≤M d):
  M.Run d (d+J.length) (fun u => ∃ y,M.Fits (d+J.length) y B ∧
   ∀ t∈u, ∀ A, ∀ᶠ δ in 𝓝[>] 0,
    listen A (t y)=m.op l δ J p (listen A (t x))):=by
 induction J generalizing x d with
 | nil =>
   exact .pure (by simp) ⟨x,hx,fun _ _ _ =>
    Eventually.of_forall fun _ => by rw [op]; rfl⟩
 | cons j J ih =>
   rw [List.length_cons,show d+(J.length+1)=d+1+J.length by omega]
   refine (hx.slice (l j) m.g m.pos hc (show d<d+1 by omega)).bind ?_
   rintro u ⟨F,f,c⟩
   refine (ih p.2 (f p.1) (hc.trans (M.mono (by omega)))).map ?_
   rintro v ⟨y,h,g⟩
   refine ⟨y,h,fun t ht A => ?_⟩
   filter_upwards [g t ht.2 A,(c t ht.1).proj A p.1] with δ a b
   rw [a,b,op,AddMonoidHom.comp_apply]
end Mesh
end CurveBSD.BSD.H.Gates
end
namespace CurveBSD.BSD.P2
section
open MeasureTheory Set Displacement Guard
open scoped ENNReal
variable {F:Level}
open Level
def Level.line (F:Level) (s:Set ℝ):Set F.Time:=
 {x | x.t∈s∧x.g=1}
@[simp] lemma Level.mem_line {x:F.Time} {s:Set ℝ}:
  x∈F.line s ↔ x.t∈s∧x.g=1:=Iff.rfl
lemma Level.line_eq_image (F:Level) (s):
  F.line s=(fun t ↦ (⟨t,1⟩:F.Time)) '' s:=
 Set.ext fun _ => ⟨fun h => ⟨_,h.1,TimeType.ext rfl h.2.symm⟩,by
  rintro ⟨t,ht,rfl⟩; exact ⟨ht,rfl⟩⟩
@[simp] lemma Level.line_singleton (F:Level) (t):
  F.line {t}={⟨t,1⟩}:=by rw [F.line_eq_image,image_singleton]
lemma gamma_infinite_line (w:IPlace F) (s):
  gamma F (.infinite w) (F.line s) =
   ∫⁻ t in s,ENNReal.ofReal (idDensity t):=by
 rw [gamma_infinite_apply]
 simp [conj_ne_one]
variable (w:FPlace F)
namespace Displacement
def linePeriod:ℝ:=
 w.inertiaDeg ℚ * Real.log w.p
lemma linePeriod_pos:0<linePeriod w:=
 mul_pos (Nat.cast_pos.mpr (w.inertiaDeg_pos ℚ)) (log_pos w)
lemma weight_ne_zero_eq {j:ℤ} (hj:j≠0) {g} (hg:g∈w.frobCoset ℚ j):
  weight w j g=Real.log w.p/w.ramificationIdx ℚ *
   min 1 (Real.exp (j*Real.log w.p)):=by
 classical
 rw [weight,ite_eq_right hj,FPlace.frobDist_apply,ite_eq_left hg,w.card_inertiaOver ℚ]
 ring
lemma atomBand_line (j) (s:Set ℝ):
  atomBand w j (F.line s) =
   s.indicator (fun _ => ENNReal.ofReal (weight w j 1)) (j*Real.log w.p):=by
 classical
 by_cases h:(j:ℝ)*Real.log w.p∈s <;> simp [atomBand_apply,indicator_apply,h]
end Displacement
lemma gamma_finite_line (s):
  gamma F (.finite w) (F.line s) =
   ∑' k:ℤ,(s \ {0}).indicator
    (fun t => ENNReal.ofReal (Real.log w.p/w.ramificationIdx ℚ * min 1 (Real.exp t)))
    (k*linePeriod w):=by
 let m:=(w.inertiaDeg ℚ:ℤ)
 have hm : 0 < m := Int.natCast_pos.mpr (w.inertiaDeg_pos ℚ)
 have hi:Function.Injective fun k => m*k:=fun _ _ => mul_left_cancel₀ hm.ne'
 simp_rw [gamma_finite_apply,atomBand_line]
 rw [← hi.tsum_eq]
 · apply tsum_congr
   intro k
   have e:((m*k:ℤ):ℝ)*Real.log w.p=k*linePeriod w:=by
    simp [m,linePeriod]; ring
   by_cases hk:k=0
   · simp [hk]
   have hk':(k:ℝ)*linePeriod w≠0:=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) (linePeriod_pos w).ne'
   rw [weight_ne_zero_eq w (mul_ne_zero hm.ne' hk) ((w.one_mem_frobCoset ℚ _).mpr (dvd_mul_right m k)),e]
   classical
   simp [indicator_apply,hk']
 · intro j hj
   have h:m∣j:=by
    by_contra hh
    apply hj
    dsimp only
    rw [weight_eq_zero w ((w.one_mem_frobCoset ℚ j).not.mpr hh)]
    simp
   obtain ⟨k,rfl⟩:=h
   exact ⟨k,rfl⟩
variable {a b:ℝ}
private lemma density_bound (ρ : ℝ → ℝ) (hρ : ∀ t, a ≤ t → ρ t ≤ idDensity a) :
   (∫⁻ t in Icc a b,ENNReal.ofReal (ρ t))≤ENNReal.ofReal (idDensity a)*ENNReal.ofReal (b-a):=by
  refine (setLIntegral_mono' (g:=fun _ => ENNReal.ofReal (idDensity a))
   measurableSet_Icc (fun t ht => ENNReal.ofReal_le_ofReal (hρ t ht.1))).trans ?_
  simp
lemma gamma_infinite_Icc_le (v:IPlace F) (ha:0<a):
  gamma F (.infinite v) {x | x.t∈Icc a b} ≤
   ENNReal.ofReal (2*idDensity a)*ENNReal.ofReal (b-a):=by
 rw [gamma_infinite_apply,two_mul,
  ENNReal.ofReal_add (idDensity_nonneg _) (idDensity_nonneg _),add_mul]
 exact add_le_add (density_bound _ fun _ => idDensity_le ha)
  (density_bound _ fun t ht => (conjDensity_le_idDensity (ha.trans_le ht).ne').trans (idDensity_le ha ht))
end
section
open MeasureTheory Set Displacement Guard
open scoped ENNReal
variable {F:Level}
open Level
namespace Displacement
def steps (P a b:ℝ):Finset ℤ:=Finset.Icc ⌈a/P⌉ ⌊b/P⌋
variable {P a b:ℝ}
lemma mem_steps (hP:0<P) (k:ℤ):
  k∈steps P a b ↔ (k:ℝ)*P∈Icc a b:=by
 rw [steps,Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hP,le_div_iff₀ hP]
 rfl
lemma card_steps (hP:0<P) (hab:a≤b):
  ((steps P a b).card:ℝ) = ⌊b/P⌋ + 1 - ⌈a/P⌉ := by
 have he : ⌈a/P⌉ ≤ ⌊b/P⌋ + 1:=by
  rw [Int.ceil_le,Int.cast_add,Int.cast_one]
  exact (div_le_div_of_nonneg_right hab hP.le).trans (Int.lt_floor_add_one _).le
 rw [steps,Int.card_Icc]
 exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr he)
lemma card_steps_err (hP:0<P) (hab:a≤b):
  |(steps P a b).card*P-(b-a)| ≤ P:=by
 rw [← div_le_one hP, ← abs_of_pos hP, ← abs_div]
 rw [abs_of_pos hP,sub_div,mul_div_cancel_right₀ _ hP.ne',card_steps hP hab,sub_div,abs_le]
 constructor
 · linarith [Int.lt_floor_add_one (b/P),Int.ceil_lt_add_one (a/P)]
 · linarith [Int.floor_le (b/P),Int.le_ceil (a/P)]
lemma card_steps_le (hP:0<P) (ha:0<a) (hab:a≤b):
  (steps P a b).card*P≤b:=by
 have hx:1≤(⌈a/P⌉ : ℤ):=Int.add_one_le_iff.mpr (Int.ceil_pos.mpr (by positivity))
 rw [← le_div_iff₀ hP,card_steps hP hab]
 linarith [Int.floor_le (b/P),show (1:ℝ) ≤ ⌈a/P⌉ by exact_mod_cast hx]
end Displacement
variable {a b:ℝ}
section Finite
variable (w:FPlace F)
lemma gamma_finite_Icc_eq (ha:0<a):
  gamma F (.finite w) {x | x.t∈Icc a b} =
   ENNReal.ofReal ((steps (Real.log w.p) a b).card*Real.log w.p):=by
 rw [gamma_finite_time,tsum_eq_sum (s:=steps (Real.log w.p) a b)]
 · rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast, ← nsmul_eq_mul,
    ← Finset.sum_const]
   apply Finset.sum_congr rfl
   intro k hk
   rw [mem_steps (log_pos w)] at hk
   have hp:0<(k:ℝ):=pos_of_mul_pos_left (ha.trans_le hk.1) (log_pos w).le
   rw [indicator_of_mem hk,atomBand_univ w (Int.cast_pos.mp hp).ne',
    min_eq_left (Real.one_le_exp (ha.trans_le hk.1).le),mul_one]
 · exact fun k hk => indicator_of_notMem ((mem_steps (log_pos w) k).not.mp hk) _
lemma gamma_finite_line_Icc_eq (ha:0<a):
  gamma F (.finite w) (F.line (Icc a b)) =
   ENNReal.ofReal ((steps (linePeriod w) a b).card*linePeriod w/w.localDegree):=by
 rw [gamma_finite_line,tsum_eq_sum (s:=steps (linePeriod w) a b)]
 · rw [mul_div_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast, ← nsmul_eq_mul,
    ← Finset.sum_const]
   apply Finset.sum_congr rfl
   intro k hk
   rw [mem_steps (linePeriod_pos w)] at hk
   rw [indicator_of_mem,min_eq_left (Real.one_le_exp (ha.trans_le hk.1).le),mul_one]
   · rw [w.localDegree_eq,linePeriod,Nat.cast_mul,mul_comm _ (Real.log _),
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (w.inertiaDeg_pos ℚ).ne')]
   · exact ⟨hk,mt mem_singleton_iff.mp (ha.trans_le hk.1).ne'⟩
 · intro k hk
   refine indicator_of_notMem ?_ _
   intro h
   exact hk ((mem_steps (linePeriod_pos w) k).mpr h.1)
end Finite
section Infinite
variable (w:IPlace F)
private lemma id_int (ha:0<a):IntegrableOn idDensity (Icc a b):=
 ContinuousOn.integrableOn_compact isCompact_Icc
  (fun _ hx => (continuousAt_idDensity (ha.trans_le hx.1).ne').continuousWithinAt)
private lemma conj_int:IntegrableOn conjDensity (Icc a b):=
 continuous_conjDensity.continuousOn.integrableOn_compact isCompact_Icc
lemma gamma_real_infinite_Icc_eq (ha:0<a):
  (gamma F (.infinite w)).real {x | x.t∈Icc a b} =
   (∫ t in Icc a b,idDensity t) + ∫ t in Icc a b,conjDensity t:=by
 rw [Measure.real,gamma_infinite_apply]
 change ((∫⁻ t in Icc a b,ENNReal.ofReal (idDensity t)) +
  ∫⁻ t in Icc a b,ENNReal.ofReal (conjDensity t)).toReal=_
 rw [← ofReal_integral_eq_lintegral_ofReal (id_int ha) (ae_of_all _ idDensity_nonneg),
  ← ofReal_integral_eq_lintegral_ofReal conj_int (ae_of_all _ fun t => (conjDensity_pos t).le),
  ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
  ENNReal.toReal_ofReal (integral_nonneg idDensity_nonneg),
  ENNReal.toReal_ofReal (integral_nonneg fun _ => (conjDensity_pos _).le)]
lemma gamma_real_infinite_line_Icc_eq (ha:0<a):
  (gamma F (.infinite w)).real (F.line (Icc a b)) = ∫ t in Icc a b,idDensity t:=by
 rw [Measure.real,gamma_infinite_line,
  ← ofReal_integral_eq_lintegral_ofReal (id_int ha) (ae_of_all _ idDensity_nonneg),
  ENNReal.toReal_ofReal (integral_nonneg idDensity_nonneg)]
private lemma density_error {ρ:ℝ → ℝ} (ha:0<a) (hab:a≤b)
  (hi:IntegrableOn ρ (Icc a b)) (hρ : ∀ t,0<t → |ρ t-1/2| ≤ idDensity (-t)):
  |(∫ t in Icc a b,ρ t)-(b-a)/2| ≤ idDensity a:=by
 have he:(b-a)/2 = ∫ _t in Icc a b,(1/2:ℝ):=by simp [hab,div_eq_mul_inv]
 rw [he, ← integral_sub hi (integrableOn_const (by simp))]
 calc
  _ ≤ ∫ t in Icc a b, |ρ t-1/2| := abs_integral_le_integral_abs
  _ ≤ ∫ t in Icc a b,Real.exp (-t)*idDensity a:=by
   apply setIntegral_mono_on (hi.sub (integrableOn_const (by simp))).abs
    (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)) measurableSet_Icc
   intro t ht
   refine (hρ t (ha.trans_le ht.1)).trans ?_
   rw [idDensity_neg]
   exact mul_le_mul_of_nonneg_left (idDensity_le ha ht.1) (Real.exp_pos _).le
  _≤_:=by
   rw [integral_mul_const,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
   have he':=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => -Real.exp (-x)) (f':=fun x => Real.exp (-x))
    (fun x _ => by simpa using! (hasDerivAt_id' x).neg.exp.neg)
    ((by fun_prop:Continuous fun x => Real.exp (-x)).intervalIntegrable a b)
   rw [he']
   refine mul_le_of_le_one_left (idDensity_nonneg _) ?_
   linarith [Real.exp_pos (-b),Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)]
end Infinite
lemma gamma_real_rate (w:Place F) {τ:ℝ} (hτ:0<τ):
  ∃ C:ℝ,0≤C ∧ ∀ a b:ℝ,τ≤a → a≤b →
   |(gamma F w).real {x | x.t∈Icc a b}-(b-a)| ≤ C ∧
   |(gamma F w).real (F.line (Icc a b))-(b-a)/w.localDegree| ≤ C:=by
 cases w with
 | finite w =>
   have hp:=log_pos w
   have hp':=linePeriod_pos w
   have hd:0<(w.localDegree:ℝ):=Nat.cast_pos.mpr w.localDegree_pos
   refine ⟨max (Real.log w.p) (linePeriod w/w.localDegree),by positivity, ?_⟩
   intro a b ha hab
   simp only [Measure.real,gamma_finite_Icc_eq w (hτ.trans_le ha),
    gamma_finite_line_Icc_eq w (hτ.trans_le ha),Place.localDegree]
   rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
   refine ⟨(card_steps_err hp hab).trans (le_max_left ..),le_trans ?_ (le_max_right ..)⟩
   rw [← sub_div,abs_div,abs_of_pos hd]
   exact div_le_div_of_nonneg_right (card_steps_err hp' hab) hd.le
 | infinite w =>
   have hd:w.localDegree=2:=
    w.localDegree_eq_two_iff.mpr (by
     rw [IPlace.isReal_iff]
     exact NumberField.IsTotallyComplex.complexEmbedding_not_isReal _)
   have hp:=idDensity_nonneg τ
   refine ⟨2*idDensity τ,by positivity, ?_⟩
   intro a b h hab
   have ha:=hτ.trans_le h
   have hl:=idDensity_le hτ h
   have hi:=density_error ha hab (id_int ha) (fun t ht => by
    rw [← idDensity_pos_sub ht,sub_sub_cancel,abs_of_nonneg (idDensity_nonneg _)])
   have hc:=density_error ha hab conj_int (fun t ht => by
    rw [← conjDensity_add_neg t,sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,
     abs_of_pos (conjDensity_pos _)]
    exact conjDensity_le_idDensity (neg_ne_zero.mpr ht.ne'))
   rw [gamma_real_infinite_Icc_eq w ha,gamma_real_infinite_line_Icc_eq w ha]
   simp only [Place.localDegree,hd,Nat.cast_ofNat]
   rw [abs_le] at hi hc
   rw [abs_le,abs_le]
   constructor <;> constructor <;> linarith
lemma gamma_Icc_lt_top (w:Place F) (ha:0<a) (b:ℝ):
  gamma F w {x | x.t∈Icc a b}<⊤:=by
 cases w with
 | finite w => rw [gamma_finite_Icc_eq w ha]; exact ENNReal.ofReal_lt_top
 | infinite w =>
   refine (gamma_infinite_Icc_le w ha).trans_lt ?_
   exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
lemma gamma_neg_Icc_le (w:Place F) (a b:ℝ):
  gamma F w {x | x.t∈Icc (-b) (-a)} ≤
   ENNReal.ofReal (Real.exp (-a))*gamma F w {x | x.t∈Icc a b}:=by
 let s:={x:F.Time | x.t∈Icc (-b) (-a)}
 let r:={x:F.Time | x.t∈Icc a b}
 have hs:MeasurableSet s:=measurableSet_Icc.preimage TimeType.measurable_t
 have hr:MeasurableSet r:=measurableSet_Icc.preimage TimeType.measurable_t
 calc
  _ = ∫⁻ x,s.indicator (fun _ => 1) x ∂gamma F w:=by rw [lintegral_indicator hs,setLIntegral_const,one_mul]
  _ ≤ ∫⁻ x,r.indicator (fun _ => ENNReal.ofReal (Real.exp (-a))) x ∂gamma F w:=by
   rw [← lintegral_gamma_inv F w (measurable_const.indicator hs)]
   apply lintegral_mono
   intro x
   dsimp only
   by_cases h:x⁻¹∈s
   · have hx:x∈r:=⟨neg_le_neg_iff.mp h.2,neg_le_neg_iff.mp h.1⟩
     rw [indicator_of_mem h,indicator_of_mem hx,mul_one]
     exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.2)
   rw [indicator_of_notMem h,mul_zero]
   exact bot_le
  _=_:=by rw [lintegral_indicator hr,setLIntegral_const]
lemma gamma_negative_tail (w:Place F) {τ:ℝ} (hτ:0<τ):
  gamma F w {x | x.t ≤ -τ}<⊤:=by
 let s (n:ℕ):={x:F.Time | x.t∈Icc (-(τ+n+1)) (-(τ+n))}
 have hu:{x:F.Time | x.t ≤ -τ} ⊆ ⋃ n,s n:=by
  intro x hx
  change x.t ≤ -τ at hx
  refine mem_iUnion.mpr ⟨⌊-x.t-τ⌋₊, ?_, ?_⟩
  · linarith [Nat.lt_floor_add_one (-x.t-τ)]
  · linarith [Nat.floor_le (show 0 ≤ -x.t-τ by linarith)]
 refine lt_of_le_of_lt ((measure_mono hu).trans (measure_iUnion_le s)) ?_
 obtain ⟨C,_,hC⟩:=gamma_real_rate w hτ
 have hb (n:ℕ):gamma F w (s n) ≤
   ENNReal.ofReal (Real.exp (-1))^n*ENNReal.ofReal (1+C):=by
  refine (gamma_neg_Icc_le w _ _).trans ?_
  apply mul_le_mul'
  · rw [← ENNReal.ofReal_pow (by positivity), ← Real.exp_nat_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · rw [← ENNReal.ofReal_toReal (gamma_Icc_lt_top w (show 0<τ+n by positivity) _).ne]
    apply ENNReal.ofReal_le_ofReal
    have h:=le_of_abs_le (hC (τ+n) (τ+n+1) (by simp) (by linarith)).1
    rw [Measure.real] at h
    linarith
 refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
 rw [ENNReal.tsum_mul_right]
 rw [ENNReal.tsum_geometric]
 refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt ?_)) ENNReal.ofReal_lt_top
 rw [ENNReal.ofReal_lt_one,Real.exp_lt_one_iff]
 norm_num
lemma gamma_radius_le (w:Place F) (U:ℝ):
  gamma F w {x | 2≤x.R∧x.R≤U}≤ENNReal.ofReal (2*Real.log U):=by
 rcases lt_or_ge U 2 with h|h
 · have he:{x:F.Time | 2≤x.R∧x.R≤U} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => h.not_ge (hx.1.trans hx.2)
   rw [he]
   simp
 have e:{x:F.Time | 2≤x.R∧x.R≤U}={x | x.t∈Icc (Real.log 2) (Real.log U)}:=by
  ext x
  simp [TimeType.R,Real.log_le_iff_le_exp (by norm_num:(0:ℝ)<2),
   Real.le_log_iff_exp_le (by linarith:0<U)]
 rw [e]
 have ha:0<Real.log 2:=Real.log_pos (by norm_num)
 have hab:=Real.log_le_log (by norm_num) h
 cases w with
 | finite w =>
   rw [gamma_finite_Icc_eq w ha]
   exact ENNReal.ofReal_le_ofReal ((card_steps_le (log_pos w) ha hab).trans (by linarith))
 | infinite w =>
   refine (gamma_infinite_Icc_le w ha).trans ?_
   have he:idDensity (Real.log 2)=1:=by
    rw [idDensity_of_pos ha,Real.exp_neg,Real.exp_log (by norm_num)]
    norm_num
   rw [he,mul_one, ← ENNReal.ofReal_mul (by norm_num)]
   exact ENNReal.ofReal_le_ofReal (by linarith)
end
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
variable {x c:ℝ}
private lemma tangent_bound {μ:Measure ℝ} (hc:0≤c)
  (h:ENNReal.ofReal (c/2)•volume≤zoom μ 0)
  (hx:0<x) (p:Spot μ x):c/2/x≤g μ x:=by
 have t:Tendsto (fun r => c/2/(x+r)) (𝓝[>] 0) (𝓝 (c/2/x)):=by
  have tx:Tendsto (fun r:ℝ => x+r) (𝓝[>] 0) (𝓝 x):=
   tendsto_nhdsWithin_of_tendsto_nhds (by
    have cx:Continuous (fun r:ℝ => x+r):=continuous_const.add continuous_id
    simpa only [add_zero] using cx.tendsto 0)
  exact tendsto_const_nhds.div tx hx.ne'
 refine le_of_tendsto_of_tendsto t p.lim ?_
 filter_upwards [p.finite,Ioo_mem_nhdsGT hx] with r hr rpos
 have rp:=rpos.1
 have hm:0<x-r:=sub_pos.mpr rpos.2
 have hp:0<x+r:=by positivity
 have cmp:=h (Icc (Real.log (x-r)) (Real.log (x+r)))
 rw [Measure.smul_apply,smul_eq_mul,Real.volume_Icc,zoom_Icc,zero_add,zero_add,
  Real.exp_log hm,Real.exp_log hp] at cmp
 rw [← ENNReal.ofReal_mul (by positivity)] at cmp
 rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_div_assoc]
 refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  ((ENNReal.ofReal_le_iff_le_toReal hr.ne).mp cmp)
 have l:=Real.log_le_sub_one_of_pos (div_pos hm hp)
 rw [Real.log_div hm.ne' hp.ne'] at l
 rw [show 2*r=x+r-(x-r) by ring,sub_div,div_self hp.ne']
 linarith
private def w (x:ℝ):=1-Real.exp (-x)
private lemma w_pos (hx:0<x):0<w x:=by simpa [w] using hx
private lemma w_double:w x*(1+Real.exp (-x))=w (2*x):=by
 rw [w,w,two_mul,neg_add,Real.exp_add]; ring
private lemma w_origin:Tendsto (fun x => w x/x) (𝓝[≠] 0) (𝓝 1):=by
 have h:HasDerivAt w 1 0:=by
  simpa using! ((hasDerivAt_id' (0:ℝ)).neg.exp.const_sub 1)
 refine h.tendsto_slope.congr (fun x => ?_)
 simp [slope_def_field,w]
variable {M:Bool → Measure ℝ}
private lemma plus_lower (hc:0≤c)
  (h:ENNReal.ofReal (c/2)•volume≤zoom (M false) 0)
  (f:Local (M false)) (b:Compose M):
  ∀ᵐ x ∂volume,0<x → c*rate false x≤g (M false) x:=by
 have regular (n:ℕ) : ∀ᵐ x ∂volume,Spot (M false) ((2^n)⁻¹*x):=
  (volume.quasiMeasurePreserving_smul (show ((2:ℝ)^n)⁻¹≠0 by positivity)).ae f.spot
 filter_upwards [ae_all_iff.mpr regular] with x p hx
 let y (n:ℕ):=(2^n)⁻¹*x
 have pos n:0<y n:=by unfold y; positivity
 have chain:Antitone (fun n => w (y n)*g (M false) (y n)):=by
  refine antitone_nat_of_succ_le fun n => ?_
  have e:y n=2*y (n+1):=by unfold y; rw [pow_succ]; field_simp
  have z:Spot (M false) (y n):=p n
  rw [e] at z ⊢
  rw [← w_double,mul_assoc]
  exact mul_le_mul_of_nonneg_left (b.double (p (n+1)) z) (w_pos (pos _)).le
 have lim:Tendsto y atTop (𝓝[≠] 0):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (pos n).ne'⟩
  simpa using ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 from one_lt_two)).inv_tendsto_atTop.mul_const x)
 rw [rate,idDensity_of_pos hx, ← mul_div_assoc,mul_one, ← div_div]
 change c/2/w x≤_
 rw [div_le_iff₀' (w_pos hx), ← one_mul (c/2),show x=y 0 by simp [y]]
 refine le_of_tendsto ((w_origin.comp lim).mul_const _) (Eventually.of_forall fun n => ?_)
 refine le_trans ?_ (chain (Nat.zero_le n))
 rw [Function.comp_apply,div_mul_eq_mul_div,mul_div_assoc]
 exact mul_le_mul_of_nonneg_left (tangent_bound hc h (pos n) (p n)) (w_pos (pos n)).le
variable {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω}
lemma Tint.plus (T:Tint P):
  ∃ c,UnitPaid P c ∧ ∀ᵐ ω ∂P,Scaled T.clean false (T.μ ω false) (c ω):=by
 obtain ⟨c,hc,h⟩:=T.haar
 refine ⟨c,hc,T.fill hc ?_⟩
 filter_upwards [h,T.comp] with ω e b
 exact plus_lower (hc.nonneg ω) e (T.loc _ _) b
end CurveBSD.BSD.P2.Wild.Sun
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
namespace Tint
variable {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} (T:Tint P)
variable {c:Ω → ℝ}
private structure Evening (ω:Ω) (k:ℝ):Prop where
 nn:0≤k
 plus:Scaled T.clean false (T.μ ω false) k
 negative:Scaled (-T.clean) false (T.μ ω false) k
 comp:Compose (T.μ ω)
 ac:(T.μ ω true).restrict T.clean≪volume
private lemma twice_clean : ∀ᵐ ω ∂P,T.μ ω true (T.clean \ ((2*·) ⁻¹' T.clean))=0:=by
 let s:=T.clean \ ((2*·) ⁻¹' T.clean)
 have ms:MeasurableSet s:=T.clean_meas.diff (T.clean_meas.preimage (by fun_prop))
 have ae : ∀ᵐ x ∂volume,0<2*x → 2*x∈T.clean:=
  (volume.quasiMeasurePreserving_smul (show (2:ℝ)≠0 by norm_num)).ae T.clean_full
 have null:volume s=0:=by
  refine measure_mono_null ?_ (ae_iff.mp ae)
  exact (fun x hx h => hx.2 (h (mul_pos zero_lt_two (T.clean_pos hx.1))))
 have m:=T.mean true ms sdiff_subset
 have n:ideal true s=0:=withDensity_absolutelyContinuous _ _ null
 exact (lintegral_eq_zero_iff (T.meas true ms)).mp (m.trans n)
private lemma evening (hc:UnitPaid P c)
  (h : ∀ᵐ ω ∂P,Scaled T.clean false (T.μ ω false) (c ω)):
  ∀ᵐ ω ∂P,T.Evening ω (c ω):=by
 filter_upwards [h,T.twice_clean,T.reflect,T.comp] with ω hp hn nr cop
 refine ⟨hc.nonneg _,hp,nr _ hp,cop, ?_⟩
 intro s hs
 let J:=s∩T.clean∩((2*·) ⁻¹' T.clean)
 have e:=cop.double_minus (T.loc ω) (s:=J) fun _ hx => T.clean_pos hx.1.2
 have v:volume ((2*·) '' J)=0:=by
  refine measure_mono_null ?_ ((volume.quasiMeasurePreserving_smul (r:=2⁻¹) (by norm_num)).preimage_null hs)
  rintro _ ⟨x,hx,rfl⟩
  simpa using hx.1.1
 have z:=hp.ac v
 rw [Measure.restrict_eq_self _ (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)] at z
 rw [Measure.restrict_apply' T.clean_meas]
 refine measure_mono_null ?_ (measure_union_null (nonpos_iff_eq_zero.mp (e.trans_eq z)) hn)
 unfold J
 tauto_set
variable {T} {ω:Ω} {k:ℝ}
private lemma Evening.upper (h:T.Evening ω k):
  ∀ᵐ x ∂volume,0<x → g (T.μ ω true) x≤k*idDensity x:=by
 have plus : ∀ᵐ y ∂volume,
   Spot (T.μ ω false) y∧(0<y → g (T.μ ω false) y=k*idDensity y):=by
  filter_upwards [(T.loc ω false).spot,T.clean_full,
   h.plus.density h.nn (T.loc _ _) T.clean_meas] with y hy m d
  exact ⟨hy,fun p => d (m p)⟩
 filter_upwards [(T.loc ω true).spot,
  (volume.quasiMeasurePreserving_smul (show (2:ℝ)≠0 by norm_num)).ae plus] with x s e hx
 refine (h.comp.double s e.1).trans_eq ?_
 rw [smul_eq_mul] at e
 rw [e.2 (by positivity),idDensity_of_pos hx,idDensity_of_pos (by positivity)]
 have p {y} (hy:0<y):0<1-Real.exp (-y):=by simpa using hy
 have:=p hx
 have:=p (mul_pos hx zero_lt_two)
 field_simp
 rw [mul_two,neg_add,Real.exp_add]
 ring
private def gap (k:ℝ) (d:ℝ → ℝ):Measure ℝ:=
 volume.withDensity fun x => ENNReal.ofReal (k*idDensity x-d x)
private lemma gap_add {d:ℝ → ℝ} {s:Set ℝ} (hs:MeasurableSet s)
  (hk:0≤k) (dm:Measurable d) (dn : ∀ x,0≤d x)
  (le : ∀ᵐ x ∂volume,x∈s → d x≤k*idDensity x):
  gap k d s+(volume.withDensity (fun x => ENNReal.ofReal (d x))) s =
   ENNReal.ofReal k*ideal false s:=by
 rw [gap,withDensity_apply _ hs,withDensity_apply _ hs,
  ← lintegral_add_right _ dm.ennreal_ofReal]
 rw [ideal,withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 refine lintegral_congr_ae ((ae_restrict_iff' hs).mpr ?_)
 filter_upwards [le] with x hx xm
 rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hx xm)) (dn _),sub_add_cancel,ENNReal.ofReal_mul hk]
 rfl
private lemma gap_paid (hc:UnitPaid P c)
  (he : ∀ᵐ ω ∂P,T.Evening ω (c ω))
  {s} (hs:MeasurableSet s) (sub:s⊆T.clean) (fin:ideal true s ≠ ∞):
  Paid P (fun ω => gap (c ω) (g (T.μ ω true)) s) (gap 1 conjDensity s):=by
 have p:=hc.mul (ideal false s)
 have q:Paid P (fun ω => T.μ ω true s) _:=
  ⟨(T.meas true hs).aemeasurable,T.mean true hs sub⟩
 have eq : ∀ᵐ ω ∂P,gap (c ω) (g (T.μ ω true)) s+T.μ ω true s =
   ENNReal.ofReal (c ω)*ideal false s:=by
  filter_upwards [he] with ω h
  have e:=(T.loc _ _).smooth_restrict T.clean_meas h.ac
  rw [show T.μ ω true s=smooth (T.μ ω true) s by
   rw [← Measure.restrict_eq_self _ sub, ← e,Measure.restrict_eq_self _ sub]]
  exact gap_add hs h.nn (measurable_g _) (g_nonneg _)
   (h.upper.mono fun _ hx m => hx (T.clean_pos (sub m)))
 constructor
 · apply (p.meas.sub q.meas).congr
   filter_upwards [eq,q.finite fin] with ω h lt
   exact (ENNReal.eq_sub_of_add_eq lt.ne h).symm
 · have e:gap 1 conjDensity s+ideal true s=ideal false s:=by
    simpa using! gap_add hs zero_le_one continuous_conjDensity.measurable (fun x => (conjDensity_pos x).le)
     (Eventually.of_forall fun _ m => by
      rw [one_mul]
      exact conjDensity_le_idDensity (ne_of_gt (T.clean_pos (sub m))))
   apply (ENNReal.add_left_inj fin).mp
   rw [e, ← q.mean, ← lintegral_add_right _ (T.meas true hs)]
   exact (lintegral_congr_ae eq).trans p.mean
private lemma gap_decay:gap 1 conjDensity (Ioi 1) < ∞ := by
 rw [gap,withDensity_apply _ measurableSet_Ioi]
 have int:Integrable (fun x => Real.exp (-x)*(idDensity 1+1/2)) (volume.restrict (Ioi 1)):=
  (integrableOn_exp_neg_Ioi 1).mul_const _
 refine lt_of_le_of_lt ?_ int.lintegral_lt_top
 refine setLIntegral_mono' measurableSet_Ioi (fun x (hx:1<x) => ?_)
 have eq:=idDensity_pos_sub (show 0<x by linarith)
 rw [idDensity_neg] at eq
 have q:=conjDensity_add_neg x
 rw [conjDensity_neg] at q
 rw [show 1*idDensity x-conjDensity x =
  Real.exp (-x)*(idDensity x+conjDensity x) by linarith]
 exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
  (add_le_add (idDensity_le one_pos hx.le) (conjDensity_le x)) (Real.exp_pos _).le)
private lemma gap_finite (hc:UnitPaid P c)
  (he : ∀ᵐ ω ∂P,T.Evening ω (c ω)):
  ∀ᵐ ω ∂P,gap (c ω) (g (T.μ ω true)) (Ioi 1∩T.clean) < ∞ := by
 let s (n:ℕ):=Ioc 1 (n:ℝ)∩T.clean
 have hs n:MeasurableSet (s n):=measurableSet_Ioc.inter T.clean_meas
 have cover:Ioi 1∩T.clean = ⋃ n,s n:=by
  ext x
  rw [mem_iUnion]
  constructor
  · obtain ⟨n,hn⟩:=exists_nat_ge x
    exact fun hx => ⟨n,⟨hx.1,hn⟩,hx.2⟩
  · rintro ⟨n,h⟩; exact ⟨h.1.1,h.2⟩
 have m:Monotone s:=fun _ _ h _ hx => ⟨⟨hx.1.1,hx.1.2.trans (by exact_mod_cast h)⟩,hx.2⟩
 have paid n:=gap_paid hc he (hs n) inter_subset_right (by
  rw [← T.mean _ (hs n) inter_subset_right]
  exact ne_top_of_le_ne_top (T.finite _ (isCompact_Icc (a:=1) (b:=(n:ℝ))) (by simp))
   (lintegral_mono fun _ => measure_mono (fun _ hx => ⟨hx.1.1.le,hx.1.2⟩)))
 simp only [cover,m.measure_iUnion]
 refine ae_lt_top' (AEMeasurable.iSup fun n => (paid n).meas) ?_
 rw [lintegral_iSup' (fun n => (paid n).meas)
  (Eventually.of_forall fun _ _ _ e => measure_mono (m e))]
 simp_rw [(paid _).mean]
 rw [← m.measure_iUnion, ← cover]
 exact ((measure_mono inter_subset_left).trans_lt gap_decay).ne
private lemma Evening.neg_value (h:T.Evening ω k):
  ∀ᵐ x ∂volume,x<0 → g (T.μ ω false) x=k*idDensity x:=by
 filter_upwards [h.negative.density h.nn (T.loc _ _) (T.clean_meas.neg),
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae T.clean_full] with x eq m hx
 exact eq (m (neg_pos.mpr hx))
private lemma half_idDensity {x : ℝ} (hx : 0 < x) : 1/2 ≤ idDensity x := by
 linarith [idDensity_pos_sub hx,idDensity_nonneg (-x)]
private lemma Evening.deficit (h:T.Evening ω k) {t:ℝ} (ht:0<t) (p:Spot (T.μ ω true) t):
  ∀ᵐ x ∂volume,t<x →
   k/2-(1+Real.exp (-t))*g (T.μ ω true) t ≤
    k*idDensity x-g (T.μ ω true) x:=by
 have q:=(volume.measurePreserving_sub_left t).quasiMeasurePreserving
 filter_upwards [(T.loc ω true).spot,h.upper,q.ae (T.loc ω false).spot,
  q.ae h.neg_value] with x px up py ne xt
 have add:x+(t-x)=t:=by ring
 have pc:Spot (T.μ ω (true ^^ false)) (x+(t-x)):=by rw [add]; exact p
 have b:=h.comp.central one_pos (Real.exp_pos (-t)) px py pc
 rw [ne (by linarith),add,Bool.xor_false,one_mul, ← mul_assoc,
  ← Real.exp_add,mul_left_comm _ k,show x + -t = -(t-x) by ring,
  ← idDensity_neg,neg_sub] at b
 have guard {y} (hy:0<y):k/2≤k*idDensity y:=by
  rw [← mul_one_div k]
  exact mul_le_mul_of_nonneg_left (half_idDensity hy) h.nn
 rcases min_le_iff.mp b with b|b
 · linarith [guard (ht.trans xt)]
 · linarith [guard (sub_pos.mpr xt),up (ht.trans xt)]
private lemma Evening.close (h:T.Evening ω k)
  (fin:gap k (g (T.μ ω true)) (Ioi 1∩T.clean) < ∞):
  ∀ᵐ t ∂volume,0<t → k*rate true t≤g (T.μ ω true) t:=by
 filter_upwards [(T.loc ω true).spot] with t p ht
 rw [rate,conjDensity, ← mul_div_assoc,mul_one, ← div_div,div_le_iff₀' (by positivity)]
 by_contra! bad
 let δ:=k/2-(1+Real.exp (-t))*g (T.μ ω true) t
 have lt:(∫⁻ _:ℝ in Ioi (t+1)∩T.clean,ENNReal.ofReal δ) < ∞ := by
  refine lt_of_le_of_lt ?_ ((measure_mono (show Ioi (t+1)∩T.clean⊆_ from
   inter_subset_inter_left T.clean (Ioi_subset_Ioi (by linarith)))).trans_lt fin)
  rw [gap,withDensity_apply _ (measurableSet_Ioi.inter T.clean_meas)]
  refine lintegral_mono_ae ((ae_restrict_iff' (measurableSet_Ioi.inter T.clean_meas)).mpr ?_)
  filter_upwards [h.deficit ht p] with x hx m
  exact ENNReal.ofReal_le_ofReal (hx ((show t<t+1 by linarith).trans m.1))
 have v:volume (Ioi (t+1)∩T.clean)=volume (Ioi (t+1)):=by
  apply measure_congr
  filter_upwards [T.clean_full] with x hx
  exact ⟨fun m => m.1,fun m => ⟨m,hx ((show 0<t+1 by linarith).trans m)⟩⟩
 rw [setLIntegral_const,v,Real.volume_Ioi,
  ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr bad)).ne'] at lt
 exact lt_irrefl _ lt
lemma colors (T:Tint P):
  ∃ c,UnitPaid P c ∧ ∀ᵐ ω ∂P, ∀ i,Scaled T.clean i (T.μ ω i) (c ω):=by
 obtain ⟨c,hc,h⟩:=T.plus
 have e:=T.evening hc h
 have d:=T.fill hc ((e.and (gap_finite hc e)).mono fun _ b => b.1.close b.2)
 exact ⟨c,hc,ae_all_iff.mpr (by rintro (_|_) <;> assumption)⟩
end Tint
end CurveBSD.BSD.P2.Wild.Sun
end
namespace CurveBSD.BSD.P2.Primary.ChartProof
open SharedCat
open Set Function
open scoped Classical
section
variable (B:FreqBox)
def atBand (t:ℝ):=B.x+B.len*t
@[simp] lemma atBand_zero:atBand B 0=B.x:=by simp [atBand]
@[simp] lemma atBand_one:atBand B 1=B.y:=by simp [atBand,FreqBox.len]
lemma band_inc:StrictMono (atBand B):=
 fun _ _ h => by unfold atBand; gcongr; exact B.len_pos
variable {l r:J}
def spanBox (h:l<r):FreqBox where
 x:=atBand B l
 y:=atBand B r
 h:=B.h
 xy:=band_inc B h
 len_le:=by
  apply le_trans _ B.len_le
  exact sub_le_sub ((band_inc B |>.monotone r.property.2).trans (atBand_one B).le)
   ((atBand_zero B).ge.trans ((band_inc B).monotone l.property.1))
 pos:=B.pos
lemma spanBox_le (h:l<r):spanBox B h≤B:=by
 refine ⟨FreqBox.band_subset.mpr ?_,le_rfl⟩
 rw [← atBand_zero B,← atBand_one B]
 exact ⟨(band_inc B).monotone l.property.1,(band_inc B).monotone r.property.2⟩
lemma spanBox_mu (h:l<r):(spanBox B h).μ=B.μ*(r.val-l.val):=by
 unfold spanBox FreqBox.μ FreqBox.len atBand
 dsimp only [FreqBox.len]
 ring
lemma spanBox_full (h:(0:J)<1):spanBox B h=B:=
 FreqBox.ext (atBand_zero B) (atBand_one B) rfl
end
section
variable {ι:Type}
def depths (a:J) (y:ι → J):Axis ι → ℝ:=
 WithBot.recBotCoe a (fun i => y i)
@[simp] lemma depths_bot (a) (y:ι → J):depths a y ⊥=a.val:=rfl
@[simp] lemma depths_i (a) (y:ι → J) (i:ι):depths a y i=(y i).val:=rfl
lemma depths_cube (a) (y:ι → J):Cube (depths a y):=by
 constructor <;> intro i <;> induction i using WithBot.recBotCoe
 · exact a.property.1
 · exact (y _).property.1
 · exact a.property.2
 · exact (y _).property.2
lemma depths_mono {a a'} {y y':ι → J} (ha:a≤a') (hy:y≤y'):
  depths a y≤depths a' y':=by
 intro i
 induction i using WithBot.recBotCoe
 · exact ha
 · exact hy _
@[simp] lemma depths_one:depths 1 (1:ι → J)=1:=by
 ext i; induction i using WithBot.recBotCoe <;> rfl
end
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {ι:Type} [Fintype ι] {I:Ink ι} {g:Layout I X} {W:ℝ}
  {tint:Finset I.Color} {B:FreqBox} (C:Chart g W tint B)
def pane (l r a:J) (y:ι → J) (d:ι → Bool):=
 if h:l<r then g.jacket tint (spanBox B h) (C.paint d) (depths a y)
 else ⊥
variable {l r:J}
include C in
lemma usable (h:l<r):(spanBox B h).μ≤W:=
 (FreqBox.μ_mono (spanBox_le B h)).trans C.usable
lemma pane_size (h:l≤r) (a y d):
  size (pane C l r a y d) =
   size (g.pad tint B)*a.val*(r.val-l.val) * ∏ i,(y i).val:=by
 rcases h.eq_or_lt with rfl|h
 · simp [pane]
 rw [pane,dite_eq_left h,C.good.jacket_size _ (usable C h) _ (depths_cube ..),
  C.good.pad_size _ (usable C h),C.good.pad_size _ C.usable,spanBox_mu,prod_axis]
 simp only [depths_bot,depths_i]
 ring
lemma pane_mono {l' r' a a':J} {y y':ι → J} {d d'}
  (hl:l'≤l) (hr:r≤r') (ha:a≤a') (hy:y≤y')
  (hd : ∀ i,y' i≠1 → d i=d' i):
  pane C l r a y d≤pane C l' r' a' y' d':=by
 rw [pane]
 split
 case isFalse => exact bot_le
 rename_i h
 have h':=(hl.trans_lt h).trans_le hr
 rw [pane,dite_eq_left h']
 refine C.good.jacket_le le_rfl ?_ (usable C h') (depths_cube ..).1
  (depths_mono ha hy) (depths_cube ..).2 ?_
 · exact ⟨FreqBox.band_subset.mpr ⟨(band_inc B).monotone hl,(band_inc B).monotone hr⟩,le_rfl⟩
 · intro c _ i hi
   have:y' i<1:=hi
   rw [Chart.paint,Chart.paint,hd i this.ne]
lemma pane_full (a y d):
  pane C 0 1 a y d=g.jacket tint B (C.paint d) (depths a y):=by
 have h:(0:J)<1:=show (0:ℝ)<1 from zero_lt_one
 rw [pane,dite_eq_left h,spanBox_full]
lemma pane_dis (t d e):
  Disjoint (pane C 0 t 1 1 d) (pane C t 1 1 1 e):=by
 rw [pane,pane]
 split
 case isFalse => exact disjoint_bot_left
 rename_i h
 split
 case isFalse => exact disjoint_bot_right
 rename_i k
 rw [depths_one,C.good.jacket_one _ (usable C h),C.good.jacket_one _ (usable C k)]
 refine C.good.pad_disjoint (usable C h) (usable C k) (FreqBox.band_disjoint.mpr (.inl le_rfl)) ?_
 rw [← add_mul,spanBox_mu,spanBox_mu,← mul_add,add_comm (_-_),sub_add_sub_cancel]
 simpa using (mul_le_of_le_one_right B.μ_pos.le (I.frac_le_one tint)).trans C.usable
lemma pane_comp (a d):IsComplemented (pane C 0 1 a 1 d):=by
 rw [pane_full,Layout.jacket]
 split
 case isFalse => exact ⟨_,isCompl_bot_top⟩
 rename_i h
 let A:=B.resize (B.h*a.val) (mul_pos B.pos h)
 have hA:A.μ≤W:=(FreqBox.μ_mono ((B.resize_le_self _).mpr
  (mul_le_of_le_one_right B.pos.le a.property.2))).trans C.usable
 change IsComplemented (g.patch tint A (C.paint d) 1)
 rw [C.good.patch_one _ hA]
 exact C.good.pad_comp _ hA
lemma axis_dis (i:ι) (t):
  Disjoint (pane C 0 1 1 (strip i t) forward) (pane C 0 1 1 (strip i (rev t)) backward):=by
 rw [pane_full,pane_full]
 let p b:=C.paint (bif b then forward else backward)
 let y b:=depths 1 (strip i (bif b then t else rev t))
 apply Layout.Good.disjoint_of_bool (fun b => g.jacket tint B (p b) (y b))
 apply C.good.jacket_axis_indep _ C.usable i _ p y (fun _ _ => depths_cube ..)
 · intro c hc
   rintro (_|_) _ (_|_) _ h
   · rfl
   · exact (C.sep c hc i h.symm).elim
   · exact (C.sep c hc i h).elim
   · rfl
 · rw [Fintype.sum_bool]
   change (update (1:ι → J) i t i).val+(update (1:ι → J) i (rev t) i).val≤1
   rw [update_self,update_self]
   exact (add_sub_cancel ..).le
def lo (t:J) (d:Bool):J:=bif d then rev t else 0
def hi (t:J) (d:Bool):J:=bif d then 1 else t
@[simp] lemma lo_one (d):lo 1 d=0:=by cases d <;> simp [lo,rev]
@[simp] lemma hi_one (d):hi 1 d=1:=by cases d <;> rfl
lemma wider {t t':J} {d d'} (ht:t≤t') (hd:t'≠1 → d=d'):
  lo t' d'≤lo t d∧hi t d≤hi t' d':=by
 by_cases h:t'=1
 · rw [h,lo_one,hi_one]
   exact ⟨(lo t d).property.1,(hi t d).property.2⟩
 rw [hd h]
 cases d'
 · exact ⟨le_rfl,ht⟩
 · exact ⟨sub_le_sub_left (show t.val≤t'.val from ht) _,le_rfl⟩
def tile (a:J) (y:Option ι → J) (d:Option ι → Bool):=
 pane C (lo (y none) (d none)) (hi (y none) (d none)) a (y∘some) (d∘some)
lemma tile_band (a t d):
  tile C a (strip none t) d =
   pane C (lo t (d none)) (hi t (d none)) a 1 (d∘some):=by
 rw [tile]
 congr 1
 · simp [strip]
 · simp [strip]
 · funext; simp [strip]
lemma tile_axis (a i t d):
  tile C a (strip (some i) t) d=pane C 0 1 a (strip i t) (d∘some):=by
 rw [tile]
 congr 1
 · simp [strip]
 · simp [strip]
 · funext j; by_cases h:j=i <;> simp [strip,h]
def model:Mosaic (Option ι) X where
 root:=g.pad tint B
 block:=tile C
 mono ha hy hd:=by
  obtain ⟨hl,hr⟩:=wider (hy none) (hd none)
  exact pane_mono C hl hr ha (fun _ => hy _) (fun _ => hd _)
 full:=by
  change pane C 0 1 1 1 forward=_
  rw [pane_full,depths_one,C.good.jacket_one _ C.usable]
 rank a y d:=by
  have hl (t d):lo t d≤hi t d:=by
   cases d
   · exact t.property.1
   · exact (rev t).property.2
  have e (t d):(hi t d).val-(lo t d).val=t.val:=by cases d <;> simp [lo,hi,rev]
  rw [tile,pane_size C (hl ..),e,Fintype.prod_option,mul_assoc (_*_)]
  rfl
 comp a:=pane_comp C a forward
 dis i t:=by
  cases i with
  | none =>
    rw [tile_band,tile_band]
    change Disjoint _ (pane C (rev (rev t)) _ _ _ _)
    rw [show rev (rev t)=t from unitInterval.symm_symm _]
    exact pane_dis C ..
  | some i =>
    rw [tile_axis,tile_axis]
    exact axis_dis C ..
lemma band_left (t):
  ((model C).fork none t).l=pane C 0 t 1 1 forward:=
 tile_band C 1 t forward
lemma band_right (t):
  ((model C).fork none t).r=pane C t 1 1 1 backward:=by
 change tile C 1 (strip none (rev t)) backward=_
 rw [tile_band]
 change pane C (rev (rev t)) 1 1 1 backward=_
 rw [show rev (rev t)=t from unitInterval.symm_symm _]
lemma pane_band (h:l≤r) (a y d):
  pane C l r a y d =
   pane C 0 r a y d⊓((model C).fork none l).r:=by
 let s:=(model C).fork none l
 have hl : pane C 0 l a y d ≤ s.l := by
  rw [show s.l=_ from band_left C l]
  exact pane_mono C le_rfl le_rfl a.property.2 (Mosaic.vec_le _) (by simp)
 have hr : pane C l r a y d ≤ s.r := by
  rw [show s.r=_ from band_right C l]
  exact pane_mono C le_rfl r.property.2 a.property.2 (Mosaic.vec_le _) (by simp)
 have e:pane C 0 l a y d⊔pane C l r a y d=pane C 0 r a y d:=by
  apply eq_of_le_of_size_eq (sup_le
   (pane_mono C le_rfl h le_rfl le_rfl (by simp))
   (pane_mono C l.property.1 le_rfl le_rfl le_rfl (by simp)))
  rw [s.plus_size hl hr,pane_size C (show 0≤l from l.property.1),pane_size C h,
   pane_size C (show 0≤r from r.property.1)]
  ring
 rw [← e]
 exact (s.proj_right hl hr).symm
end CurveBSD.BSD.P2.Primary.ChartProof
section
open Filter
namespace CurveBSD.BSD.P2.Primary.ChartProof
open SharedCat
open Set Function MeasureTheory Filter
open scoped Classical
open Chart
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {ι:Type} [Fintype ι] {I:Ink ι} {g:Layout I X} {W:ℝ}
  {tint:Finset I.Color} {B:FreqBox} (C:Chart g W tint B)
def early (a:J):Set (Ω ι):={p | p.2 ⊥≤a.val}
def slab (i:Option ι) (t:J):Set (Ω ι):=
 i.elim {p | p.1<t.val} (fun i => {p | p.2 i≤t.val})
omit [Fintype ι] in
lemma event_eq (a) (y:Option ι → J):
  early a∩(⋂ i,slab i (y i)) =
   Iio (y none).val ×ˢ Iic (depths a (y∘some)):=by
 ext p
 simp only [mem_inter_iff,mem_iInter,mem_prod,mem_Iic]
 constructor
 · rintro ⟨h,k⟩
   refine ⟨k none,fun i => ?_⟩
   induction i using WithBot.recBotCoe
   · exact h
   · rename_i i; exact k (some i)
 · rintro ⟨h,k⟩
   refine ⟨k ⊥, ?_⟩
   rintro (_|i)
   · exact h
   · exact k i
lemma prob (a:J) (y:Option ι → J):
  μ.real (early a∩(⋂ i,slab i (y i)))=a.val * ∏ i,(y i).val:=by
 let t:=y none
 let z:=depths a (y∘some)
 have e:Iio t.val∩Ico 0 1=Ico 0 t.val:=
  ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,
   fun h => ⟨h.2,h.1,h.2.trans_le t.property.2⟩⟩
 have hz:Cube z:=depths_cube ..
 have f:Iic z∩Icc 0 1=Icc 0 z:=
  ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,
   fun h => ⟨h.2,h.1,h.2.trans hz.2⟩⟩
 rw [event_eq,Measure.real,μ,Measure.prod_prod,
  Measure.restrict_apply' measurableSet_Ico,Measure.restrict_apply' measurableSet_Icc,e,f,
  Real.volume_Ico,Real.volume_Icc_pi,ENNReal.toReal_mul,sub_zero,
  ENNReal.toReal_ofReal t.property.1,ENNReal.toReal_prod]
 have ef (i) (_:i∈(Finset.univ:Finset (Axis ι))):
   (ENNReal.ofReal (z i-(0:Axis ι → ℝ) i)).toReal=z i:=by
  rw [Pi.zero_apply,sub_zero,ENNReal.toReal_ofReal (hz.1 i)]
 rw [Finset.prod_congr rfl ef,prod_axis,Fintype.prod_option,mul_left_comm]
 rfl
lemma no_tie (i:Axis ι) (t:ℝ) : ∀ᵐ p:Ω ι ∂μ,p.2 i≠t:=
 (Measure.quasiMeasurePreserving_snd
  (μ:=volume.restrict (Ico (0:ℝ) 1))
  (ν:=volume.restrict (Icc (0:Axis ι → ℝ) 1))).ae
   (ae_restrict_of_ae (Measure.ae_eval_ne (α:=fun _ => ℝ) (fun _ => volume) i t))
def law:Laws (Option ι) (μ (ι:=ι)) where
 age:=early
 ageMeas _:=measurableSet_le ((measurable_pi_apply _).comp measurable_snd) measurable_const
 ageMono a b h p hp:=le_trans (show p.2 ⊥≤a.val from hp) h
 slab:=slab
 slabMeas i t:=by
  cases i
  · exact measurableSet_lt measurable_fst measurable_const
  · exact measurableSet_le ((measurable_pi_apply _).comp measurable_snd) measurable_const
 slabMono i:=by
  intro a b h p hp
  change a.val≤b.val at h
  cases i
  · exact lt_of_lt_of_le hp h
  · exact le_trans hp h
 ageTop:=by
  filter_upwards [ae_box] with p hp
  exact iff_true_intro (show p∈early 1 from hp.2.2 ⊥)
 ageZero:=by
  filter_upwards [ae_box,no_tie (ι:=ι) ⊥ 0] with p hp hn
  exact iff_false_intro (fun h => hn (le_antisymm h (hp.2.1 ⊥)))
 slabTop i:=by
  filter_upwards [ae_box] with p hp
  change _ ↔ True
  apply iff_true_intro
  cases i with
  | none => exact hp.1.2
  | some i => exact hp.2.2 i
 prob:=prob
lemma slab_bit (i:ι) (t:J) (d:Bool) : ∀ᵐ p:Ω ι ∂μ,
  p∈Finish.oriented law (some i) t d ↔
  (bif d then 1-p.2 i else p.2 i)≤t.val:=by
 filter_upwards [no_tie (ι:=ι) i (1-t.val)] with p hp
 cases d
 · exact Iff.rfl
 · change (¬ p.2 i≤1-t.val) ↔ 1-p.2 i≤t.val
   constructor
   · intro h; linarith [not_le.mp h]
   · intro h k; exact hp (by linarith)
lemma pane_finish {l r} (h:l≤r) (a y d):
  Finish (model C) law (pane C l r a y d)
   {p | p.1∈Ico l.val r.val∧p.2 ⊥≤a.val ∧
    ∀ i:ι,(bif d i then 1-p.2 i else p.2 i)≤(y i).val}:=by
 let v (i:Option ι):=i.elim r y
 let o (i:Option ι):=i.elim false d
 rw [pane_band C h]
 apply ((Finish.block (model C) law a v o).inf (Finish.right _ _ none l)).congr
 filter_upwards [ae_all_iff.mpr (fun i => slab_bit i (y i) (d i))] with p hp
 change ((p∈(⋂ i,Finish.oriented law i (v i) (o i))∧p.2 ⊥≤a.val) ∧ ¬ p.1<l.val) ↔ _
 rw [mem_iInter,not_lt]
 constructor
 · rintro ⟨⟨h,k⟩,j⟩
   exact ⟨⟨j,h none⟩,k,fun i => (hp i).mp (h (some i))⟩
 · rintro ⟨⟨j,m⟩,k,h⟩
   refine ⟨⟨?_,k⟩,j⟩
   rintro (_|i)
   · exact m
   · exact (hp i).mpr (h i)
lemma locate (B:FreqBox) (x:ℝ) (hl:B.x≤x) (hr:x≤B.y):
  ∃ t:J,atBand B t=x:=by
 have l:=div_nonneg (sub_nonneg.mpr hl) B.len_pos.le
 have r:(x-B.x)/B.len≤1:=(div_le_one B.len_pos).mpr (sub_le_sub_right hr _)
 refine ⟨⟨_,l,r⟩,?_⟩
 change B.x+B.len*((x-B.x)/B.len)=x
 rw [mul_div_cancel₀ _ B.len_pos.ne',add_sub_cancel]
lemma jacket_finish {A:FreqBox} (h:A≤B) (d:ι → Bool)
  {y} (hy:Cube y):
  Finish (model C) law (g.jacket tint A (C.paint d) y)
   {p | band B p∈A.band∧ages B A d p≤y}:=by
 obtain ⟨hx,hz⟩:=FreqBox.band_subset.mp h.1
 obtain ⟨l,hl⟩:=locate B A.x hx (A.xy.le.trans hz)
 obtain ⟨r,hr⟩:=locate B A.y (hx.trans A.xy.le) hz
 have hlr:l<r:=(band_inc B).lt_iff_lt.mp (by rw [hl,hr];exact A.xy)
 let v (i:ι):J:=⟨y i,hy.1 _,hy.2 _⟩
 let a:J:=⟨y ⊥*A.h/B.h,
  div_nonneg (mul_nonneg (hy.1 _) A.pos.le) B.pos.le,
  (div_le_one B.pos).mpr ((mul_le_of_le_one_left A.pos.le (hy.2 _)).trans h.2)⟩
 have ea:B.h*a.val=A.h*y ⊥:=
  (mul_div_cancel₀ _ B.pos.ne').trans (mul_comm _ _)
 have e:g.jacket tint A (C.paint d) y=pane C l r a v d:=by
  have he:0<depths a v ⊥ ↔ 0<y ⊥:=
   (div_pos_iff_of_pos_right B.pos).trans (mul_pos_iff_of_pos_right A.pos)
  rw [pane,dite_eq_left hlr]
  by_cases hp:0<y ⊥
  · rw [g.jacket_of_pos _ _ _ hp,g.jacket_of_pos _ _ _ (he.mpr hp)]
    exact congrArg (fun R => g.patch tint R (C.paint d) (fun i => y i))
     (FreqBox.ext hl.symm hr.symm ea.symm)
  · rw [Layout.jacket,dite_eq_right hp,Layout.jacket,dite_eq_right (mt he.mp hp)]
 rw [e]
 apply (pane_finish C hlr.le a v d).congr
 apply Eventually.of_forall
 intro p
 refine and_congr ?_ ?_
 · change (l.val≤p.1∧p.1<r.val) ↔ A.x≤atBand B p.1∧atBand B p.1<A.y
   rw [← hl,← hr,(band_inc B).le_iff_le,(band_inc B).lt_iff_lt]
 · have e:ages B A d p ⊥≤y ⊥ ↔ p.2 ⊥≤a.val:=by
    rw [ages_bot,div_le_iff₀ A.pos,mul_comm B.h, ← le_div_iff₀ B.pos]
   constructor
   · rintro ⟨k,m⟩ i
     induction i using WithBot.recBotCoe
     · exact e.mpr k
     · exact m _
   · exact fun k => ⟨e.mp (k ⊥),fun i => k i⟩
variable {C} [CompleteSpace X]
lemma fact {x u} (h:C.R x u):
  size x=size (g.pad tint B)*μ.real u∧IsComplemented x:=by
 have F:Finish (model C) law x u:=by
  induction h with
  | bot => exact .bot
  | jacket h d hy => exact jacket_finish C h d hy
  | iSup _ ih => exact .iSup ih
  | iInf _ ih => exact .iInf ih
  | congr _ e ih => exact ih.congr e
 exact ⟨F.size_eq,F.comp⟩
end CurveBSD.BSD.P2.Primary.ChartProof
end
section
open Filter
namespace CurveBSD
open MeasureTheory Set Filter
open scoped Classical
namespace BSD.P2.Primary
open SharedCat
variable {ι:Type}
variable [Fintype ι] {I:Ink ι}
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {g:Layout I X} {W:ℝ}
namespace Chart.R
variable {tint:Finset I.Color} {B:FreqBox} {C:Chart g W tint B}
variable {x y:X} {s t:Set (Ω ι)}
lemma size_eq (h:C.R x s):
  size x=size (g.pad tint B)*μ.real s:=by
 exact (ChartProof.fact h).1
lemma comp (h:C.R x s):IsComplemented x:=by
 exact (ChartProof.fact h).2
lemma le (h:C.R x s) (k:C.R y t) (e:s ≤ᵐ[μ] t):x≤y:=by
 rw [← inf_eq_left]
 apply eq_of_le_of_size_eq inf_le_left
 have hr:C.R (x⊓y) s:=by
  apply (h.inf k).ae
  filter_upwards [e] with p hp
  exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hp h⟩⟩
 rw [hr.size_eq,h.size_eq]
lemma eq (h:C.R x s) (k:C.R y t) (e:s =ᵐ[μ] t):x=y:=
 le_antisymm (h.le k (e.mono fun _ hx => hx.mp)) (k.le h (e.mono fun _ hx => hx.mpr))
end Chart.R
namespace Layout.Good
variable (hg:g.Good W) {a:Blob I}
include hg
open Chart
lemma simplex_strict_size (ha:a.OK W) {t:ℝ} (ht:0≤t):
  size ((g.simplex a).strict t)=size (g.pad a.tint a.B)*simplexVol a.k t:=by
 let C:=Chart.plain hg ha.usable a.tint a.paint
 rw [(C.R_here_strict ha.nn rfl rfl rfl ht).size_eq]
 congr 1
 let s:={y | t<simplexValue a.k y}
 have e:{p:Ω ι | t<simplexValue a.k p.2}=univ ×ˢ s:=by ext; simp [s]
 rw [e,Measure.real,μ,Measure.prod_prod,
   Measure.restrict_apply_univ,Measure.restrict_apply' measurableSet_Icc,
   inter_comm,Real.volume_Ico,sub_zero,ENNReal.ofReal_one,one_mul]
 rfl
lemma simplex_strict_comp (ha:a.OK W) (t:ℝ):
  IsComplemented ((g.simplex a).strict t):=by
 obtain ht|ht:=le_or_gt 0 t
 · exact ((Chart.plain hg ha.usable a.tint a.paint).R_here_strict ha.nn rfl rfl rfl ht).comp
 · have:(g.simplex a).strict t=⊤:=top_unique <| le_trans
    (le_trans (by simp) (g.simplex_nonneg a 0)) ((g.simplex a).level_le_strict ht)
   rw [this]; exact ⟨⊥,isCompl_top_bot⟩
end Layout.Good
end BSD.P2.Primary
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Finset
open scoped Classical
namespace BSD.P2.Primary
open SharedCat
variable {ι:Type}
open Real Filter
def dimAxes (ι:Type):ℕ:=Nat.card ι+1
namespace Showcase
def qty (ι:Type) (N:ℕ):=N^(200*dimAxes ι+1)
def rel (N:ℕ) (δ:ℝ):=(N:ℝ)^(-δ)
def tiny (ι:Type) (N:ℕ):=exp (-((N:ℝ)^(300*dimAxes ι)))
def range (ι:Type) (N:ℕ):ℝ:=(N:ℝ)^(500*dimAxes ι)
end Showcase
structure Effects (X:Type*) [CompleteLattice X] (V:Type) where
 weight:V → ℝ
 weight_nonneg (v):0≤weight v
 jump:V → ℝ
 cheap:Score X → ℝ → Prop
 cheap_mono {f:Score X} (hf:0≤f):Monotone (cheap f)
 similar:Score X → Score X → V → (α err:ℝ) → Prop
variable {I:Ink ι}
structure Showcase (I:Ink ι) where
 low : ∀ i,Finset (I.Paint i)
 high : ∀ i,I.Paint i
 tests : ∀ i,Set (I.Paint i)
 star:Finset I.Color
 tints:Set (Finset I.Color)
 zone:ℝ
 bandM:ℝ
 M:ι → ℝ
namespace Blob
structure Wide (W:ℝ) (N:ℕ) (a:Blob I):Prop extends OK W a where
 height:1/(N:ℝ)^4≤a.B.h
 length:1/(N:ℝ)^4≤a.B.len
structure TinyBox (W:ℝ) (N:ℕ) (a:Blob I):Prop extends a.Wide W N where
 short:a.B.len≤1/N
 thin:a.B.h≤a.B.len / √N
 steep : ∀ i, √N≤a.k i
end Blob
namespace Showcase
variable (s:Showcase I)
structure Test (a:Blob I):Prop where
 tint:a.tint∈s.tints
 labels : ∀ i,a.paint i∈s.tests i
structure Low (a:Blob I):Prop where
 tint:a.tint=s.star
 labels : ∀ i,a.paint i∈s.low i
structure Old [LT ι] (i:ι) (a:Blob I):Prop where
 tint:a.tint=s.star
 labels : ∀ j,a.paint j∈s.low j∨a.paint j∈s.tests j ∨
  (j < i ∧ a.paint j = s.high j)
structure New [LE ι] (i:ι) (a:Blob I):Prop where
 tint:a.tint=s.star
 labels : ∀ j, a.paint j ∈ s.low j ∨ (j ≤ i ∧ a.paint j = s.high j)
def swap [DecidableEq ι] (i:ι) (a:Blob I):Blob I:=
 { a with paint:=Function.update a.paint i (s.high i) }
def Launch (N:ℕ) (a:Blob I) := |a.B.x| ≤ range ι N
def AtZone (N:ℕ) (a:Blob I) := |a.B.x-s.zone| ≤ 1/N
variable [Fintype ι] {X:Type*} [CompleteLattice X] {V:Type}
def Echo (g:Layout I X) (e:Effects X V) (N:ℕ) (δ:ℝ) (a:Blob I)
  (target:ℝ) (P:V → Blob I → Prop):=
 ∃ (S:Finset V) (α:V → ℝ),
  (∀ v∈S,0<α v ∧ ∃ b,P v b ∧
   e.similar (g.simplex a) (g.simplex b) v (α v) (tiny ι N)) ∧
  |∑ v∈S,e.weight v*α v-target| ≤ rel N δ*target
def BandEcho (g:Layout I X) (e:Effects X V) (W:ℝ) (N:ℕ) (δ:ℝ) (a:Blob I)
  (P:Blob I → Prop):=
 ∀ l r:ℝ, -1≤l → r≤1 → 1/(N:ℝ)^4≤r-l →
  Echo g e N δ a
   (s.bandM*(a.B.h/W*I.frac a.tint*(exp r-exp l)))
   (fun v b ↦ b.B=a.B.trans (e.jump v)∧b.B.x-s.zone∈Set.Ioc l r ∧
    b.k=a.k∧P b)
structure Good [LinearOrder ι] (g:Layout I X) (e:Effects X V)
  (W:ℝ) (N:ℕ) (δ:ℝ):Prop where
 zone : 3 ≤ s.zone
 bandM_pos:0<s.bandM
 M_pos (i):0<s.M i
 tests (i):(s.tests i).Nonempty
 all:univ∈s.tints
 star:1/log N≤I.frac s.star
 qty_lo (i):qty ι N≤(s.low i).card
 qty_hi (i):(s.low i).card≤2*qty ι N
 inj_low {c} (hc:c∈s.star) (i):
  Set.InjOn (fun l ↦ l c) (s.low i:Set (I.Paint i))
 high_low {c} (hc:c∈s.star) (i) : ∀ l∈s.low i,s.high i c≠l c
 midnight {a:Blob I} (hw:a.TinyBox W N) (hb:a.B.x ≤ -(range ι N/2)) (hl:s.Low a):
  e.cheap (g.simplex a) (tiny ι N)
 launch {a:Blob I} (hw:a.Wide W N) (hx:Launch N a) (hl:s.Low a∨s.Test a):
  e.cheap (g.simplex a) (s.bandM*tiny ι N)
 fresh {a:Blob I} (hw:a.TinyBox W N) (hx:s.AtZone N a) (hl:s.Low a):
  e.cheap (g.simplex a) (s.bandM*(1+rel N δ))
 echo_low {a:Blob I} (hw:a.Wide W N) (hx:Launch N a) (hl:s.Low a):
  s.BandEcho g e W N δ a s.Low
 echo_test {a:Blob I} (hw:a.Wide W N) (hx:Launch N a) (hl:s.Test a):
  s.BandEcho g e W N δ a (fun b ↦ b.paint=a.paint∧s.star⊆b.tint)
 old (i) {a:Blob I} (hw:a.Wide W N) (hx:s.AtZone N a) (hl:s.Old i a):
  e.cheap (g.simplex a) (s.M i*tiny ι N)
 new (i) {a:Blob I} (hw:a.TinyBox W N) (hx:s.AtZone N a) (hl:s.New i a):
  e.cheap (g.simplex a) (s.M i*(1+rel N δ))
 echo_swap (i) {a:Blob I} (hw:a.Wide W N) (hx:s.AtZone N a) (hl:s.Old i a)
   (hk:0<a.k i) (hsmall:a.k i*a.B.h≤1 / √N):
  Echo g e N δ a (s.M i/a.k i) (fun _ b ↦ b=s.swap i a)
end Showcase
variable (X:ℕ → Type) [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
abbrev Rider:=
 ∀ (u:Ultrafilter ℕ) (Y:Type) [CompleteLattice Y] [MetricSpace Y]
  [LengthLattice Y] [CompleteSpace Y],Transport u X Y → Prop
variable {X}
def Reaches {u:Ultrafilter ℕ}
  {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
  (tr:Transport u X Y) [Fintype ι]
  {I:ℕ → Ink ι} (g : ∀ n,Layout (I n) (X n)ᵒᵈ) (s : ∀ n,Showcase (I n))
  (W:ℝ):=
 ∀ (a : ∀ n,Blob (I n)) (B:FreqBox) (k:ι → ℝ),(∀ i,0<k i) →
  ∀ (m : ℝ), 0 < m →
   (∀ᶠ n in atTop,(s n).Test (a n)∧(a n).OK W∧(a n).B=B ∧
    (a n).k=k∧(I n).frac (a n).tint=m) →
   tr.Rec (fun n ↦ ((g n).simplex (a n)).op)
def Criterion (W:ℝ) {V:ℕ → Type} (e : ∀ n,Effects (X n)ᵒᵈ (V n)) (r:Rider X):=
 ∀ {ι:Type} [Nonempty ι] [Fintype ι] [LinearOrder ι] {I:ℕ → Ink ι}
  (g : ∀ n,Layout (I n) (X n)ᵒᵈ) (s : ∀ n,Showcase (I n)) (δ:ℝ),
  0<δ → (∀ n,size (⊤:X n)=W) →
  (∀ᶠ n in atTop,(g n).Good W∧(s n).Good (g n) (e n) W n δ) →
  ∃ u:Ultrafilter ℕ,(u:Filter ℕ)≤atTop ∧
   ∃ (Y:Type) (_:CompleteLattice Y) (_:MetricSpace Y) (_:LengthLattice Y)
    (_:CompleteSpace Y) (tr:Transport u X Y),
    r u Y tr∧Reaches tr g s W
end BSD.P2.Primary
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Score
open MeasureTheory SharedCat Set Filter
open scoped Topology
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {f g:Score L}
def call (f:Score L) (t:ℝ):ℝ:=
 (f⊔const t).trace-t*size (⊤:L)
lemma call_low {t:ℝ} (h:const t≤f):
  f.call t=f.trace-t*size (⊤:L):=by
 rw [call,sup_eq_left.mpr h]
lemma call_high {t:ℝ} (h:f≤const t):
  f.call t=0:=by
 rw [call,sup_eq_right.mpr h,trace_const,sub_self]
lemma call_mono (hf:f.L1) (hg:g.L1) (h:f≤g) (t:ℝ):
  f.call t≤g.call t:=
 sub_le_sub_right (trace_mono (hf.sup (.const t)) (hg.sup (.const t)) (sup_le_sup_right h _)) _
lemma call_via_inf (hf:f.L1) (t:ℝ):
  f.call t=f.trace-(f⊓const t).trace:=by
 rw [call, ← trace_const]
 linarith [trace_sup_add_inf hf (.const t)]
lemma call_sub (hf:f.L1) (a b:ℝ):
  f.call a-f.call b = ∫ t in a..b,size (f.level t):=by
 wlog hab:a≤b generalizing a b
 · rw [intervalIntegral.integral_symm, ← this _ _ (not_le.mp hab).le,neg_sub]
 rw [call_via_inf hf,call_via_inf hf,sub_sub_sub_cancel_left,
  trace_sub (hf.inf (.const _)) (hf.inf (.const _)),
  intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
 apply integral_congr_ae
 apply Eventually.of_forall; intro t
 dsimp only
 rw [level_inf,level_inf,level_const,level_const]
 by_cases h:t≤a
 · simp [h,h.trans hab,not_lt.mpr h]
 by_cases k:t≤b
 · simp [h,k,not_le.mp h]
 · simp [h,k]
lemma call_interval {b:ℝ} (hf:f.L1) (h:f≤const b) (a:ℝ):
  f.call a = ∫ t in a..b,size (f.level t):=by
 rw [← call_sub hf,call_high h,sub_zero]
omit [CompleteSpace L] in
lemma integrable_tail (f:Score L) (a b:ℝ):
  IntervalIntegrable (fun t ↦ size (f.level t)) volume a b:=
 (size_mono.comp_antitone f.antitone).intervalIntegrable
lemma call_slope_bounds (hf:f.L1) {a b:ℝ} (h:a<b):
  (f.call a-f.call b)/(b-a)∈Icc (size (f.level b)) (size (f.strict a)):=by
 constructor
 · rw [le_div_iff₀' (sub_pos.mpr h),call_sub hf, ← smul_eq_mul,
     ← intervalIntegral.integral_const]
   exact intervalIntegral.integral_mono_on h.le intervalIntegrable_const (f.integrable_tail ..)
    (fun t ht ↦ size_mono (f.antitone ht.2))
 · rw [div_le_iff₀' (sub_pos.mpr h),call_sub hf, ← smul_eq_mul,
     ← intervalIntegral.integral_const]
   exact intervalIntegral.integral_mono_on_of_le_Ioo h.le (f.integrable_tail ..)
    intervalIntegrable_const (fun t ht ↦ size_mono (f.level_le_strict ht.1))
lemma tendsto_call_left (hf:f.L1) (b:ℝ):
  Tendsto (fun a ↦ (f.call a-f.call b)/(b-a)) (𝓝[<] b) (𝓝 (size (f.level b))):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
  ((continuous_size.tendsto _).comp (f.tendsto_strict_left b)) ?_ ?_
 · filter_upwards [self_mem_nhdsWithin] with a ha using (call_slope_bounds hf ha).1
 · filter_upwards [self_mem_nhdsWithin] with a ha using (call_slope_bounds hf ha).2
lemma tendsto_call_right (hf:f.L1) (a:ℝ):
  Tendsto (fun b ↦ (f.call a-f.call b)/(b-a)) (𝓝[>] a) (𝓝 (size (f.strict a))):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
  ((continuous_size.tendsto _).comp (f.tendsto_level_right a)) tendsto_const_nhds ?_ ?_
 · filter_upwards [self_mem_nhdsWithin] with b hb using (call_slope_bounds hf hb).1
 · filter_upwards [self_mem_nhdsWithin] with b hb using (call_slope_bounds hf hb).2
variable {L':Type*} [CompleteLattice L'] [MetricSpace L'] [LengthLattice L'] [CompleteSpace L']
  {f':Score L'}
lemma law_eq_iff_level:
  f.law=f'.law ↔ ∀ t,size (f.level t)=size (f'.level t):=by
 simp_rw [← law_Ici]
 exact ⟨fun h t ↦ by rw [h],
  fun h ↦ Measure.ext_of_Ici _ _ (fun a ↦
   (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h a))⟩
lemma call_congr (h:f.law=f'.law) (t:ℝ):f.call t=f'.call t:=by
 rw [call,call,trace,trace,law_sup_const,law_sup_const,
   ← f.law_univ, ← f'.law_univ,h]
lemma law_eq_iff_call (hf:f.L1) (hf':f'.L1):
  f.law=f'.law ↔ ∀ t,f.call t=f'.call t:=by
 refine ⟨call_congr,fun h ↦ law_eq_iff_level.mpr fun t ↦ ?_⟩
 have ht:=tendsto_call_left hf t
 simp only [h] at ht
 exact tendsto_nhds_unique ht (tendsto_call_left hf' t)
lemma law_eq_of_nonneg_call (hf:f.L1) (hf':f'.L1)
  (hm:size (⊤:L)=size (⊤:L'))
  (h:0≤f) (h':0≤f')
  (eq : ∀ t,0≤t → f.call t=f'.call t):
  f.law=f'.law:=by
 apply (law_eq_iff_call hf hf').mpr
 intro t
 obtain ht|ht:=le_total 0 t
 · exact eq t ht
 · have e:=eq 0 le_rfl
   rw [call_low h,call_low h',hm] at e
   rw [call_low ((const_mono ht).trans h),call_low ((const_mono ht).trans h'),hm]
   linarith
lemma call_op (f:Score L) (t:ℝ):
  f.op.call t = -(f⊓const (-t)).trace-t*size (⊤:L):=by
 rw [call, ← trace_op,op_inf,op_const,neg_neg,size_dual]
 simp
lemma upper_sum_le {t:ℝ} (ht:0≤t) (hf:0≤f) (hg:0≤g):
  (f⊔const t)+(g⊔const t)≤((f+g)⊔const t).shift t:=by
 apply add_le_iff'.mpr
 intro a b
 rw [level_shift,level_sup,level_sup,level_sup]
 have ha:(f⊔const t)≤(f+g)⊔const t:=
  sup_le_sup_right (by simpa using add_mono (le_refl f) hg) _
 have hb:(g⊔const t)≤(f+g)⊔const t:=
  sup_le_sup_right (by simpa using add_mono hf (le_refl g)) _
 obtain ia|ia:=le_or_gt a t
 · exact inf_le_right.trans ((hb b).trans (((f+g)⊔const t).antitone (by linarith)))
 obtain ib|ib:=le_or_gt b t
 · exact inf_le_left.trans ((ha a).trans (((f+g)⊔const t).antitone (by linarith)))
 rw [level_const,level_const,ite_eq_right ia.not_ge,ite_eq_right ib.not_ge,
   sup_bot_eq,sup_bot_eq]
 exact (inf_le_level_add (sub_le_self _ ht)).trans le_sup_left
lemma call_superadd (hf:f.L1) (hg:g.L1) (hf0:0≤f) (hg0:0≤g) {t:ℝ} (ht:0≤t):
  f.call t+g.call t≤(f+g).call t:=by
 have hf':=hf.sup (.const t)
 have hg':=hg.sup (.const t)
 have hk:=(hf.add hg).sup (.const t)
 have e:=trace_mono (hf'.add hg') (hk.shift t) (upper_sum_le ht hf0 hg0)
 rw [trace_add hf' hg',trace_shift hk] at e
 unfold call
 linarith
lemma call_compare_box (hf:f.L1) (hf':f'.L1)
  {b:ℝ} (hb:f≤const b) (hb':f'≤const b)
  {a c c':ℝ}
  (h : ∀ t:ℝ,a<t → t<b → c*size (f.level t)≤c'*size (f'.level t)):
  c*f.call a≤c'*f'.call a:=by
 obtain hab|hab:=le_total a b
 · rw [call_interval hf hb,call_interval hf' hb', ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
   exact intervalIntegral.integral_mono_on_of_le_Ioo hab ((f.integrable_tail ..).const_mul _)
    ((f'.integrable_tail ..).const_mul _) (fun t ht ↦ h t ht.1 ht.2)
 · rw [call_high (hb.trans (const_mono hab)),call_high (hb'.trans (const_mono hab))]
   simp
lemma call_compare_strict (hf:f.Bounded) (hf':f'.Bounded)
  (h : ∀ t, size (f.strict t) ≤ size (f'.strict t)) (a : ℝ) : f.call a ≤ f'.call a := by
 have h₁:=hf.l1; have h₂:=hf'.l1
 obtain ⟨_,b,_,hb⟩:=hf
 obtain ⟨_,b',_,hb'⟩:=hf'
 rw [← one_mul (f.call a), ← one_mul (f'.call a)]
 apply call_compare_box h₁ h₂ (hb.trans (const_mono (le_max_left b b')))
  (hb'.trans (const_mono (le_max_right ..)))
 intro t _ _
 rw [one_mul,one_mul]
 exact le_of_tendsto_of_tendsto
  ((continuous_size.tendsto _).comp (f.tendsto_strict_left t))
  ((continuous_size.tendsto _).comp (f'.tendsto_strict_left t))
  (.of_forall h)
lemma support_compare (hf:f.L1) (hf':f'.L1)
  (hne:0≤f) (hne':0≤f') (he:f.trace=f'.trace)
  (h : ∀ t,f'.call t≤f.call t):
  size (f.strict 0) ≤ size (f'.strict 0) := by
 apply le_of_tendsto_of_tendsto (tendsto_call_right hf 0) (tendsto_call_right hf' 0)
 filter_upwards [self_mem_nhdsWithin] with t ht
 rw [call_low hne,call_low hne',zero_mul,zero_mul,he]
 exact div_le_div_of_nonneg_right (sub_le_sub_left (h t) _) (sub_pos.mpr ht).le
lemma strict_zero_sum (hf:0≤f) (hg:0≤g):
  (f+g).strict 0=f.strict 0⊔g.strict 0:=by
 apply le_antisymm (strict_add_le_sup (by norm_num))
 have h:f≤f+g:=by simpa using add_mono (le_refl f) hg
 have k:g≤f+g:=by simpa using add_mono hf (le_refl g)
 exact sup_le (iSup₂_mono fun t _ ↦ h t) (iSup₂_mono fun t _ ↦ k t)
lemma strict_zero_sum_upper (f g:Score L) (t:ℝ):
  ((f.shift (-t)⊔0)+(g.shift (-t)⊔0)).strict 0=(f⊔g).strict t:=by
 rw [strict_zero_sum le_sup_right le_sup_right]; simp
variable {g':Score L'}
lemma join_compare (hf:f.Bounded) (hg:g.Bounded)
  (hf':f'.Bounded) (hg':g'.Bounded)
  (he:f.law=f'.law) (he':g.law=g'.law)
  (hs : ∀ a,(f'⊔g').call a≤(f⊔g).call a)
  (hp : ∀ t a,((f'.shift t⊔0)+(g'.shift t⊔0)).call a ≤
         ((f.shift t⊔0)+(g.shift t⊔0)).call a):
  (f⊔g).law=(f'⊔g').law:=by
 have bj:=hf.sup hg
 have bj':=hf'.sup hg'
 apply (law_eq_iff_call bj.l1 bj'.l1).mpr
 intro a
 refine le_antisymm (call_compare_strict bj bj' ?_ a) (hs a)
 intro t
 rw [← strict_zero_sum_upper, ← strict_zero_sum_upper]
 have h₁:=(hf.l1.shift (-t)).sup .zero; have h₂:=(hg.l1.shift (-t)).sup .zero
 have h₃:=(hf'.l1.shift (-t)).sup .zero; have h₄:=(hg'.l1.shift (-t)).sup .zero
 refine support_compare (h₁.add h₂) (h₃.add h₄) ?_ ?_ ?_ (hp (-t))
 · simpa only [zero_add] using
    (add_mono (show 0≤f.shift _⊔0 from le_sup_right) (show 0≤g.shift _⊔0 from le_sup_right))
 · simpa only [zero_add] using
    (add_mono (show 0≤f'.shift _⊔0 from le_sup_right) (show 0≤g'.shift _⊔0 from le_sup_right))
 · rw [trace_add h₁ h₂,trace_add h₃ h₄]
   simp only [trace,zero_eq,law_sup_const,law_shift,he,he']
lemma law_op_eq_iff:f.op.law=f'.op.law ↔ f.law=f'.law:=by
 rw [law_op,law_op]
 refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]⟩
 have h':=congrArg (Measure.map (fun x:ℝ ↦ -x)) h
 simpa [Measure.map_map (by fun_prop:Measurable (fun x:ℝ ↦ -x))
  (by fun_prop:Measurable (fun x:ℝ ↦ -x)),Function.comp_def] using h'
end CurveBSD.BSD.P2.Score
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Transport.Proof
open SharedCat Score Filter Topology Set
section comparison
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {K:Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
  {f g:Score L} {f' g':Score K}
omit [CompleteSpace L] [CompleteSpace K] in
lemma trace_eq (h:f.law=f'.law):f.trace=f'.trace:=by
 unfold trace
 rw [h]
def Clips (f:Score L) (f':Score K):Prop:=
 ∀ t,(f⊓const t).trace≤(f'⊓const t).trace
lemma Clips.call (h:Clips f f') (hm:size (⊤:L)=size (⊤:K)) (t):
  f'.op.call t≤f.op.call t:=by
 rw [call_op,call_op,hm]
 exact sub_le_sub_right (neg_le_neg (h (-t))) _
lemma cmpInf
  (hm:size (⊤:L)=size (⊤:K))
  (hf:f.Bounded) (hg:g.Bounded) (hf':f'.Bounded) (hg':g'.Bounded)
  (he:f.law=f'.law) (he':g.law=g'.law)
  (hs:Clips (f⊓g) (f'⊓g'))
  (hp : ∀ t,Clips ((f.shift t⊓0)+(g.shift t⊓0))
           ((f'.shift t⊓0)+(g'.shift t⊓0))):
  (f⊓g).law=(f'⊓g').law:=by
 rw [← law_op_eq_iff,op_inf,op_inf]
 refine join_compare hf.op hg.op hf'.op hg'.op
  (law_op_eq_iff.mpr he) (law_op_eq_iff.mpr he') ?_ ?_
 · simpa only [op_inf] using hs.call hm
 · intro t
   simpa only [op_add,op_inf,op_shift,neg_neg,op_zero] using (hp (-t)).call hm
lemma pair_of_inf (h : ∀ a b,((f.shift a)⊓(g.shift b)).law =
  ((f'.shift a)⊓(g'.shift b)).law):
  f.pair g=f'.pair g':=by
 apply ext_real_rect
 intro a b
 simpa only [pair_rect,level_inf,level_shift,zero_sub,neg_neg]
  using (law_eq_iff_level.mp (h (-a) (-b))) 0
lemma Clips.trace (h:Clips f f') (hf:f.Bounded) (hf':f'.Bounded):
  f.trace≤f'.trace:=by
 obtain ⟨-,b,-,hf⟩:=hf
 obtain ⟨-,c,-,hf'⟩:=hf'
 simpa only [inf_eq_left.mpr (hf.trans (const_mono (le_max_left b c))),
  inf_eq_left.mpr (hf'.trans (const_mono (le_max_right b c)))] using h (max b c)
lemma restrict_law (h:f.pair g=f'.pair g') (a):
  (f.restrict (g.level a)).law=(f'.restrict (g'.level a)).law:=by
 rw [law_eq_iff_level]
 intro t
 change size (f.level t⊓g.level a)=size (f'.level t⊓g'.level a)
 rw [← pair_rect, ← pair_rect,h]
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma shiftBack (f:Score L) (c:ℝ):(f.shift c).shift (-c)=f:=
 Score.ext fun _ => by rw [level_shift,level_shift,sub_neg_eq_add,add_sub_cancel_right]
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma scaleBack (f:Score L) {c:ℝ} (hc:0<c):(f.scale c).scale c⁻¹=f:=
 Score.ext fun t => by
  rw [level_scale _ (inv_pos.mpr hc),level_scale _ hc,
   div_inv_eq_mul,mul_div_cancel_right₀ _ hc.ne']
end comparison
variable {u:Ultrafilter ℕ} {X:ℕ → Type*} [∀ n,CompleteLattice (X n)]
  [∀ n,MetricSpace (X n)] [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
  {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable (tr:Transport u X Y) {f g : ∀ n,Score (X n)}
lemma clips (hf:Uniform u f):Clips (tr.bar f) (tr.send f):=
 tr.le_trace_send_inf hf
lemma clips_le (hf:Uniform u f) {y:Score Y} (hy:y.Bounded) (h:tr.send f≤y):
  Clips (tr.bar f) y:=fun t =>
 (clips tr hf t).trans (trace_mono ((tr.send_bounded hf).l1.inf (.const _))
  (hy.l1.inf (.const _)) (inf_le_inf h le_rfl))
lemma trace_le_send (hf:Uniform u f):(tr.bar f).trace≤(tr.send f).trace:=
 (clips tr hf).trace (tr.bar_bounded hf) (tr.send_bounded hf)
lemma send_exact (hf:Uniform u f) {y:Score Y} (hy:y.Bounded)
  (h:tr.send f≤y) (he:y.law=(tr.bar f).law):tr.send f=y:=
 eq_of_le_of_trace (tr.send_bounded hf).l1 hy.l1 h
  ((trace_eq he).le.trans (trace_le_send tr hf))
lemma rec_const (c):tr.Rec (fun _ => const c) where
 uniform := .const c
 law:=by rw [send_const,bar_const,law_const,law_const,tr.mass]
 mono {g} hg h:=by
  rw [send_const]
  obtain ⟨a,b,hg⟩:=hg
  exact (tr.send_bounds ((hg.mono fun _ => And.left).and h)).2
variable {tr}
lemma size_level (hf:tr.Rec f) (a):
  size ((tr.send f).level a)=size ((tr.bar f).level a):=
 law_eq_iff_level.mp hf.law a
lemma rec_shift (hf:tr.Rec f) (c):tr.Rec (fun n => (f n).shift c) where
 uniform:=hf.uniform.shift c
 law:=by rw [send_shift _ hf.uniform,bar_shift _ hf.uniform,law_shift,law_shift,hf.law]
 mono hg h:=by
  rw [send_shift _ hf.uniform, ← shift_le_shift _ _ (-c),shiftBack, ← send_shift _ hg]
  apply hf.mono (hg.shift _)
  filter_upwards [h] with n hn
  exact ((shift_le_shift _ _ (-c)).mpr hn).trans (shiftBack _ _).le
lemma rec_scale (hf:tr.Rec f) (c):tr.Rec (fun n => (f n).scale c):=by
 rcases lt_or_ge 0 c with hc|hc
 · exact {
    uniform:=hf.uniform.scale c
    law:=by
     rw [send_scale _ hf.uniform,bar_scale _ hf.uniform,
      law_scale _ hc.le,law_scale _ hc.le,hf.law]
    mono hg h:=by
     rw [send_scale _ hf.uniform, ← scale_le_scale _ _ (inv_pos.mpr hc),
      scaleBack _ hc, ← send_scale _ hg]
     apply hf.mono (hg.scale _)
     filter_upwards [h] with n hn
     exact (scale_mono _ hn).trans (scaleBack _ hc).le
   }
 · simp_rw [scale_of_nonpos _ hc]
   exact rec_const tr 0
lemma lower_inf (hf:tr.Rec f) (hg:tr.Rec g) {x} (hx:Uniform u x)
  (h : ∀ᶠ n in u,x n≤f n⊓g n):
  tr.send x≤tr.send f⊓tr.send g:=
 le_inf (hf.mono hx (h.mono fun _ hn => hn.trans inf_le_left))
  (hg.mono hx (h.mono fun _ hn => hn.trans inf_le_right))
lemma send_inf_le (hf:tr.Rec f) (hg:tr.Rec g):
  tr.send (fun n => f n⊓g n)≤tr.send f⊓tr.send g:=
 lower_inf hf hg (hf.uniform.inf hg.uniform) (.of_forall fun _ => le_rfl)
lemma infLaw (hf:tr.Rec f) (hg:tr.Rec g):
  (tr.bar f⊓tr.bar g).law=(tr.send f⊓tr.send g).law:=by
 have hfb:=tr.send_bounded hf.uniform
 have hgb:=tr.send_bounded hg.uniform
 refine cmpInf tr.mass.symm (tr.bar_bounded hf.uniform) (tr.bar_bounded hg.uniform)
  hfb hgb hf.law.symm hg.law.symm ?_ ?_
 · rw [← bar_inf tr hf.uniform hg.uniform]
   exact clips_le tr (hf.uniform.inf hg.uniform) (hfb.inf hgb) (send_inf_le hf hg)
 · intro t
   let x n:=(f n).shift t⊓0
   let y n:=(g n).shift t⊓0
   have hx:Uniform u x:=(hf.uniform.shift t).inf .zero
   have hy:Uniform u y:=(hg.uniform.shift t).inf .zero
   have e:tr.bar (fun n => x n+y n) =
     ((tr.bar f).shift t⊓0)+((tr.bar g).shift t⊓0):=by
    rw [tr.bar_add hx hy]
    unfold x y
    rw [tr.bar_inf (hf.uniform.shift t) .zero,tr.bar_inf (hg.uniform.shift t) .zero,
     tr.bar_shift hf.uniform,tr.bar_shift hg.uniform,bar_zero]
   rw [← e]
   apply clips_le tr (hx.add hy) (((hfb.shift _).inf .zero).add ((hgb.shift _).inf .zero))
   refine (tr.send_add_le hx hy).trans ?_
   have hz:tr.Rec (fun _ => 0):=rec_const tr 0
   simpa only [send_shift _ hf.uniform,send_shift _ hg.uniform,send_zero] using add_mono (send_inf_le (rec_shift hf t) hz) (send_inf_le (rec_shift hg t) hz)

lemma pair (hf:tr.Rec f) (hg:tr.Rec g):
  (tr.send f).pair (tr.send g)=(tr.bar f).pair (tr.bar g):=by
 apply pair_of_inf
 intro a b
 simpa only [bar_shift _ hf.uniform,bar_shift _ hg.uniform,send_shift _ hf.uniform,
  send_shift _ hg.uniform] using (infLaw (rec_shift hf a) (rec_shift hg b)).symm
variable (tr)
lemma send_inf (hf:tr.Rec f) (hg:tr.Rec g):
  tr.send (fun n => f n⊓g n)=tr.send f⊓tr.send g:=by
 apply send_exact tr (hf.uniform.inf hg.uniform)
  ((tr.send_bounded hf.uniform).inf (tr.send_bounded hg.uniform)) (send_inf_le hf hg)
 rw [bar_inf _ hf.uniform hg.uniform,infLaw hf hg]
lemma send_add (hf:tr.Rec f) (hg:tr.Rec g):
  tr.send (fun n => f n+g n)=tr.send f+tr.send g:=by
 apply send_exact tr (hf.uniform.add hg.uniform)
  ((tr.send_bounded hf.uniform).add (tr.send_bounded hg.uniform))
  (tr.send_add_le hf.uniform hg.uniform)
 rw [bar_add _ hf.uniform hg.uniform,law_add,law_add,pair hf hg]
variable {tr}
lemma rec_inf (hf:tr.Rec f) (hg:tr.Rec g):
  tr.Rec (fun n => f n⊓g n) where
 uniform:=hf.uniform.inf hg.uniform
 law:=by rw [send_inf _ hf hg,bar_inf _ hf.uniform hg.uniform,infLaw hf hg]
 mono hx h:=by rw [send_inf _ hf hg]; exact lower_inf hf hg hx h
lemma rec_add (hf:tr.Rec f) (hg:tr.Rec g)
  (hs : ∀ᶠ n in u,(f n+g n).Split):tr.Rec (fun n => f n+g n) where
 uniform:=hf.uniform.add hg.uniform
 law:=by rw [send_add _ hf hg,bar_add _ hf.uniform hg.uniform,law_add,law_add,pair hf hg]
 mono hx h:=tr.send_mono hx (hf.uniform.add hg.uniform) hs h
lemma of_approx (hf:Uniform u f) (hs : ∀ᶠ n in u,(f n).Split)
  (ha : ∀ ε:ℝ,0<ε → ∃ g,tr.Rec g ∧ ∀ᶠ n in u,
   f n≤(g n).shift ε∧g n≤(f n).shift ε):tr.Rec f where
 uniform:=hf
 mono hx h:=tr.send_mono hx hf hs h
 law:=by
  rw [law_eq_iff_level]
  intro a
  have key (b) (hb:b<a):
    size ((tr.send f).level a) ≤ size ((tr.bar f).level b) ∧
    size ((tr.bar f).level a) ≤ size ((tr.send f).level b) := by
   let ε:=(a-b)/2
   have e:a-ε-ε=b:=by dsimp [ε]; ring
   obtain ⟨g,hg,h⟩:=ha ε (half_pos (sub_pos.mpr hb))
   have h1:=h.mono fun _ => And.left
   have h2:=h.mono fun _ => And.right
   have hs' : ∀ᶠ n in u,((f n).shift ε).Split:=
    hs.mono fun _ hn t => hn (t-ε)
   have s:=(rec_shift hg ε).mono hf h1 a
   have t:=tr.bar_mono hg.uniform (hf.shift ε) h2 (a-ε)
   have u':=tr.bar_mono hf (hg.uniform.shift ε) h1 a
   have v:=tr.send_mono hg.uniform (hf.shift ε) hs' h2 (a-ε)
   rw [send_shift _ hg.uniform,level_shift] at s
   rw [bar_shift _ hf,level_shift,e] at t
   rw [bar_shift _ hg.uniform,level_shift] at u'
   rw [send_shift _ hf,level_shift,e] at v
   exact ⟨(size_mono s).trans ((size_level hg _).le.trans (size_mono t)),
    (size_mono u').trans ((size_level hg _).ge.trans (size_mono v))⟩
  refine le_antisymm
   (ge_of_tendsto ((continuous_size.tendsto _).comp ((tr.bar f).tendsto_level_left a))
    (Eventually.mono self_mem_nhdsWithin fun b hb => (key b hb).1))
   (ge_of_tendsto ((continuous_size.tendsto _).comp ((tr.send f).tendsto_level_left a))
    (Eventually.mono self_mem_nhdsWithin fun b hb => (key b hb).2))
end CurveBSD.BSD.P2.Primary.Transport.Proof
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Transport.Proof
open SharedCat Score Filter Topology Set
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
structure Shape (R:Score L) (a b m:ℝ) (f:Score (Iic (R.level 0))) (x:Score L):
  Prop where
 sep:a≤b
 pos : 0 < m
 low : ∀ {t},t≤a → x.level t=R.level ((t-b)/m)
 high : ∀ {t},a<t → x.level t≤R.level 0
 top:x.restrict (R.level 0)=f
variable {R x y:Score L} {a b m:ℝ} {f g:Score (Iic (R.level 0))}
namespace Shape
variable (hx:Shape R a b m f x)
include hx
lemma low_le {t} (ht:t≤a):R.level 0≤x.level t:=by
 rw [hx.low ht]
 exact R.antitone (div_nonpos_of_nonpos_of_nonneg
  (sub_nonpos.mpr (ht.trans hx.sep)) hx.pos.le)
lemma lower:const a≤f:=by
 rw [const_le_iff, ← hx.top]
 exact Subtype.ext (inf_eq_right.mpr (hx.low_le le_rfl))
lemma aligned:x.AlignedAt (R.level 0):=
 fun t => (le_or_gt t a).imp hx.low_le hx.high
lemma high_eq {t} (ht:a<t):(f.level t:L)=x.level t:=by
 rw [← hx.top]
 exact inf_eq_left.mpr (hx.high ht)
lemma split (hR:R.Split) (hf:f.Split):x.Split:=by
 intro t
 rcases le_or_gt t a with ht|ht
 · rw [hx.low ht]; exact hR _
 rw [← hx.high_eq ht]
 obtain ⟨C,hC⟩:=hf t
 obtain ⟨D,hD⟩:=hR 0
 have hdis:Disjoint (f.level t:L) (C:L):=
  disjoint_iff.mpr (congrArg Subtype.val hC.inf_eq_bot)
 have e:(f.level t:L)⊔(C:L)=R.level 0:=
  congrArg Subtype.val hC.sup_eq_top
 exact ⟨(C:L)⊔D,hdis.isCompl_sup_right_of_isCompl_sup_left (by rw [e]; exact hD)⟩
lemma inf (hy:Shape R a b m g y):Shape R a b m (f⊓g) (x⊓y) where
 sep:=hx.sep
 pos:=hx.pos
 low h:=by rw [level_inf,hx.low h,hy.low h,inf_idem]
 high h:=by rw [level_inf]; exact inf_le_of_left_le (hx.high h)
 top:=by rw [restrict_inf,hx.top,hy.top]
omit hx
lemma shift {c:ℝ} (h:Shape R (a-c) (b-c) m f x):
  Shape R a b m (f.shift c) (x.shift c) where
 sep:=by linarith [h.sep]
 pos:=h.pos
 low ht:=by rw [level_shift,h.low (sub_le_sub_right ht c),sub_sub_sub_cancel_right]
 high ht:=h.high (sub_lt_sub_right ht c)
 top:=by rw [← h.top]; rfl
lemma scale {c:ℝ} (h:Shape R (a/c) (b/c) (m/c) f x) (hc:0<c):
  Shape R a b m (f.scale c) (x.scale c) where
 sep:=(div_le_div_iff_of_pos_right hc).mp h.sep
 pos:=(div_pos_iff_of_pos_right hc).mp h.pos
 low ht:=by
  rw [level_scale _ hc,h.low ((div_le_div_iff_of_pos_right hc).mpr ht), ← sub_div,
   div_div_div_cancel_right₀ hc.ne']
 high ht:=by
  rw [level_scale _ hc]
  exact h.high ((div_lt_div_iff_of_pos_right hc).mpr ht)
 top:=by rw [← h.top]; exact map_scale ..
lemma add (h:Shape R (a/2) (b/2) (m/2) f x) (i:Shape R (a/2) (b/2) (m/2) g y):
  Shape R a b m (f+g) (x+y) where
 sep:=by linarith [h.sep]
 pos:=by linarith [h.pos]
 low {t} ht:=by
  have ht':t/2≤a/2:=by linarith
  refine le_antisymm ((level_add_le_sup (add_halves t).le).trans ?_)
   (le_trans ?_ (inf_le_level_add (add_halves t).ge))
  all_goals
   rw [h.low ht',i.low ht', ← sub_div,div_div_div_cancel_right₀ (by norm_num)]
   simp
 high {t} ht:=
  (level_add_le_sup (add_halves t).le).trans (sup_le (h.high (by linarith)) (i.high (by linarith)))
 top:=by rw [h.aligned.restrict_add,h.top,i.top]
include hx
lemma trace (hb:x.Bounded):
  x.trace=((R.scale m).shift b⊓const a).trace+f.trace-a*size (R.level 0):=by
 have e:x⊓const a=(R.scale m).shift b⊓const a:=by
  apply Score.ext; intro t
  rw [level_inf,level_inf,level_shift,level_scale _ hx.pos,level_const]
  split
  · rw [hx.low (by assumption)]
  · simp
 have hf:f.Bounded:=hx.top ▸ hb.map (isMap_restrict _)
 have x1:=hb.l1
 have f1:=hf.l1
 have h:x.call a=f.call a:=by
  obtain ⟨-,c,-,hc⟩:=hb
  obtain ⟨-,d,-,hd⟩:=hf
  have xc:=hc.trans (const_mono (le_max_left c d))
  have fd:=hd.trans (const_mono (le_max_right c d))
  have e' (t) (ht:a<t):size (f.level t)=size (x.level t):=by
   rw [← hx.high_eq ht]; rfl
  rw [← one_mul (x.call a), ← one_mul (f.call a)]
  exact le_antisymm (call_compare_box x1 f1 xc fd (fun t ht _ => by rw [e' t ht]))
   (call_compare_box f1 x1 fd xc (fun t ht _ => by rw [e' t ht]))
 rw [call_via_inf x1,e,call_low hx.lower] at h
 change _=f.trace-a*size (R.level 0) at h
 linarith
end Shape
section
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L]
def jump (P:L) (a b:ℝ):Score L where
 level t:=if t≤a then ⊤ else if t≤b then P else ⊥
 left t:=by
  apply le_antisymm
  · refine le_iInf₂ fun s hs => ?_
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | linarith
  split
  · exact le_top
  rename_i h
  split
  · obtain ⟨s,hs,hst⟩:=exists_between (lt_of_not_ge h)
    apply iInf₂_le_of_le s hst
    rw [ite_eq_right hs.not_ge,ite_eq_left (by linarith)]
  · rename_i h'
    obtain ⟨s,hs,hst⟩:=exists_between (max_lt (lt_of_not_ge h) (lt_of_not_ge h'))
    apply iInf₂_le_of_le s hst
    rw [ite_eq_right (max_lt_iff.mp hs).1.not_ge,ite_eq_right (max_lt_iff.mp hs).2.not_ge]
 exhaustive:=top_unique (le_iSup_of_le a (by simp))
 separates:=by
  obtain ⟨s,hs⟩:=exists_gt (max a b)
  apply bot_unique (iInf_le_of_le s _)
  rw [ite_eq_right (max_lt_iff.mp hs).1.not_ge,ite_eq_right (max_lt_iff.mp hs).2.not_ge]
lemma level_jump (P:L) (a b t):
  (jump P a b).level t=if t≤a then ⊤ else if t≤b then P else ⊥:=rfl
lemma jump_bounds (P:L) (hab:a≤b):const a≤jump P a b∧jump P a b≤const b:=by
 refine ⟨(const_le_iff _).mpr (ite_eq_left le_rfl),fun t => ?_⟩
 rw [level_jump,level_const]
 split_ifs <;> first | exact le_top | exact le_rfl | linarith
end
def cap (R:Score L) (a b m:ℝ):=
 (R.scale m).shift b⊓jump (R.level 0) a b
lemma cap_bounded (hR:R.Bounded) (hab:a≤b) (m):(cap R a b m).Bounded:=
 ((hR.scale m).shift b).inf ⟨a,b,jump_bounds _ hab⟩
lemma cap_shape (R : Score L) (hab : a ≤ b) (hm : 0 < m) :
  Shape R a b m (const b) (cap R a b m) where
 sep:=hab
 pos:=hm
 low ht:=by rw [cap,level_inf,level_jump,ite_eq_left ht,inf_top_eq,level_shift,level_scale _ hm]
 high ht:=by
  rw [cap,level_inf,level_jump,ite_eq_right ht.not_ge]
  apply inf_le_of_right_le
  split
  · exact le_rfl
  · exact bot_le
 top:=by
  apply le_antisymm
  · unfold Score.restrict
    rw [← map_const _ (isMap_restrict (R.level 0))]
    exact map_mono _ _ (inf_le_of_right_le (jump_bounds _ hab).2)
  · rw [const_le_iff,cap,level_restrict,level_inf,level_shift,level_scale _ hm,level_jump,
     sub_self,zero_div,ite_eq_left (le_refl b)]
    refine Subtype.ext (inf_eq_right.mpr ?_)
    split <;> simp
lemma leaf_shape (R : Score L) (hab : a ≤ b) (hm : 0 < m)
  (hx:const a≤x∧x≤const b):
  Shape R a b m (x.restrict (R.level 0)) (cap R a b m⊓x) where
 sep:=hab
 pos:=hm
 low ht:=by rw [level_inf,level_top_of_le hx.1 ht,inf_top_eq,(cap_shape R hab hm).low ht]
 high ht:=by rw [level_inf]; exact inf_le_of_left_le ((cap_shape R hab hm).high ht)
 top:=by
  rw [restrict_inf,(cap_shape R hab hm).top]
  apply inf_eq_right.mpr
  unfold Score.restrict
  rw [← map_const _ (isMap_restrict (R.level 0))]
  exact map_mono _ _ hx.2
lemma cheapCap (hR:R.Bounded) (hR0:R≤0) (hab:a<b) {ε:ℝ} (hε:0<ε):
  ∀ᶠ m in atTop,((R.scale m).shift b).trace-(cap R a b m).trace≤ε:=by
 have ht:Tendsto (fun m => (a-b)/m) atTop (𝓝[<] 0):=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop _,(eventually_gt_atTop 0).mono fun _ hm =>
   div_neg_of_neg_of_pos (sub_neg.mpr hab) hm⟩
 have hl:Tendsto (fun m => size (R.level ((a-b)/m))*(b-a))
   atTop (𝓝 (size (R.level 0)*(b-a))):=
  ((continuous_size.tendsto _).comp ((R.tendsto_level_left 0).comp ht)).mul_const _
 filter_upwards [hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),eventually_gt_atTop 0]
  with m he hm
 change size (R.level ((a-b)/m))*(b-a)<_ at he
 let y:=(R.scale m).shift b
 have hy:y.L1:=((hR.scale m).shift b).l1
 have hyb:y≤const b:=by
  rw [← zero_shift]
  exact (shift_le_shift _ _ b).mpr ((scale_mono m hR0).trans (zero_scale _).le)
 have h:=(call_slope_bounds hy hab).2.trans (size_mono (y.strict_le_level _))
 rw [div_le_iff₀ (sub_pos.mpr hab),call_high hyb,sub_zero,call_via_inf hy] at h
 unfold y at h
 rw [level_shift,level_scale _ hm] at h
 rw [(cap_shape R hab.le hm).trace (cap_bounded hR hab.le _),trace_const]
 change _-(_+b*size (R.level 0)-a*size (R.level 0))≤_
 linarith
lemma traceGapInf {z w:Score L} (hx:x.Bounded) (hy:y.Bounded) (hz:z.Bounded)
  (hw:w.Bounded) (hx':x≤z) (hy':y≤w):
  (z⊓w).trace-(x⊓y).trace≤z.trace-x.trace+(w.trace-y.trace):=by
 have h:=trace_mono (hx.l1.sup hy.l1) (hz.l1.sup hw.l1) (sup_le_sup hx' hy')
 linarith [trace_sup_add_inf hx.l1 hy.l1,trace_sup_add_inf hz.l1 hw.l1]
end CurveBSD.BSD.P2.Primary.Transport.Proof
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Transport.Proof
open SharedCat Score Filter Topology Set
variable {u:Ultrafilter ℕ} {X:ℕ → Type*} [∀ n,CompleteLattice (X n)]
  [∀ n,MetricSpace (X n)] [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
  {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
variable (tr:Transport u X Y) (R : ∀ n,Score (X n))
structure GoodRamp:Prop where
 recovers:tr.Rec R
 nonpos : ∀ᶠ n in u,R n≤0
 splits : ∀ᶠ n in u,(R n).Split
 cut:tr.cut (fun n => (R n).level 0)=(tr.bar R).level 0
structure PackWitness (x : ∀ n,Score (Iic ((R n).level 0)))
  (y:Score (Iic ((tr.send R).level 0))) (z:Score (Iic ((tr.bar R).level 0)))
  (a b ε m:ℝ) where
 f : ∀ n,Score (X n)
 uf:Uniform u f
 sx : ∀ᶠ n in u,Shape (R n) a b m (x n) (f n)
 sz:Shape (tr.bar R) a b m z (tr.bar f)
 g:Score Y
 ug:g.Bounded
 sy:Shape (tr.send R) a b m y g
 h:Score Y
 uh:h.Bounded
 gh:g≤h
 compare:tr.send f≤h
 gap:h.trace-g.trace≤ε
def Packs (x : ∀ n,Score (Iic ((R n).level 0)))
  (y:Score (Iic ((tr.send R).level 0))) (z:Score (Iic ((tr.bar R).level 0))):Prop:=
 ∃ A B:ℝ, ∀ a b ε,a≤A → B≤b → a<b → 0<ε →
  ∀ᶠ m in atTop,Nonempty (PackWitness tr R x y z a b ε m)
variable {tr R}
variable (x x' : ∀ n,Score (Iic ((R n).level 0)))
  (y y':Score (Iic ((tr.send R).level 0))) (z z':Score (Iic ((tr.bar R).level 0)))
variable {x y z x' y' z'}
lemma Packs.trace (p:Packs tr R x y z) (hR:GoodRamp tr R):z.trace≤y.trace:=by
 obtain ⟨A,B,p⟩:=p
 refine le_of_forall_pos_le_add fun ε hε => ?_
 obtain ⟨a,ha⟩:=exists_lt (min A B)
 obtain ⟨m,⟨w⟩⟩:=
  (p a B ε (le_trans ha.le (min_le_left ..)) le_rfl (lt_of_lt_of_le ha (min_le_right ..)) hε).exists
 have e:(((tr.send R).scale m).shift B⊓const a).trace =
   (((tr.bar R).scale m).shift B⊓const a).trace:=by
  apply trace_eq
  rw [law_inf_const,law_inf_const,law_shift,law_shift,
   law_scale _ w.sy.pos.le,law_scale _ w.sy.pos.le,hR.recovers.law]
 have h:(tr.bar w.f).trace≤w.g.trace+ε:=
  (trace_le_send tr w.uf).trans ((trace_mono (tr.send_bounded w.uf).l1 w.uh.l1 w.compare).trans
   (by linarith [w.gap]))
 rw [w.sz.trace (tr.bar_bounded w.uf),w.sy.trace w.ug,e,size_level hR.recovers] at h
 linarith
lemma GoodRamp.send_nonpos (hR:GoodRamp tr R):tr.send R≤0:=by
 rw [← tr.send_zero]
 exact (rec_const tr 0).mono hR.recovers.uniform hR.nonpos
variable {a b:ℝ}
omit [∀ n,MetricSpace (X n)] [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)] in
lemma ujump (R : ∀ n,Score (X n)) (hab:a≤b):
  Uniform u (fun n => jump ((R n).level 0) a b):=
 ⟨a,b, .of_forall fun _ => jump_bounds _ hab⟩
lemma GoodRamp.bar_jump (hR:GoodRamp tr R) (hab:a≤b):
  tr.bar (fun n => jump ((R n).level 0) a b)=jump ((tr.bar R).level 0) a b:=by
 apply Score.ext; intro t
 rw [tr.level_bar (ujump R hab),(jump _ _ _).left]
 refine iInf_congr fun s => iInf_congr fun _ => ?_
 simp only [level_jump]
 split_ifs <;> first | exact tr.cut_top | exact hR.cut | exact tr.cut_bot
lemma GoodRamp.ucap (hR:GoodRamp tr R) (hab:a≤b) (m):
  Uniform u (fun n => cap (R n) a b m):=
 ((hR.recovers.uniform.scale m).shift b).inf (ujump R hab)
lemma GoodRamp.bar_cap (hR:GoodRamp tr R) (hab:a≤b) (m):
  tr.bar (fun n => cap (R n) a b m)=cap (tr.bar R) a b m:=by
 unfold cap
 rw [bar_inf _ ((hR.recovers.uniform.scale m).shift b) (ujump R hab),
  bar_shift _ (hR.recovers.uniform.scale m),bar_scale _ hR.recovers.uniform,hR.bar_jump hab]
lemma Packs.leaf {f} (hR:GoodRamp tr R) (hf:tr.Rec f):
  Packs tr R (fun n => (f n).restrict ((R n).level 0))
   ((tr.send f).restrict ((tr.send R).level 0))
   ((tr.bar f).restrict ((tr.bar R).level 0)):=by
 obtain ⟨A,B,h⟩:=hf.uniform
 refine ⟨A,B,?_⟩
 intro a b ε ha hb hab hε
 have h' : ∀ᶠ n in u,const a≤f n∧f n≤const b:=
  h.mono fun _ hn => ⟨(const_mono ha).trans hn.1,hn.2.trans (const_mono hb)⟩
 have hbR:=tr.send_bounded hR.recovers.uniform
 filter_upwards [eventually_gt_atTop 0,cheapCap hbR hR.send_nonpos hab hε] with m hm hm'
 have hu:=(hR.ucap hab.le m).inf hf.uniform
 have hc:=cap_bounded hbR hab.le m
 have hs:=tr.send_bounded hf.uniform
 have ht:=(hbR.scale m).shift b
 refine ⟨{
  f:=fun n => cap (R n) a b m⊓f n
  uf:=hu
  sx:=h'.mono fun _ => leaf_shape _ hab.le hm
  sz := ?_
  g:=cap (tr.send R) a b m⊓tr.send f
  ug:=hc.inf hs
  sy:=leaf_shape _ hab.le hm (tr.send_bounds h')
  h:=((tr.send R).scale m).shift b⊓tr.send f
  uh:=ht.inf hs
  gh:=inf_le_inf inf_le_left le_rfl
  compare := ?_
  gap:=(traceGapInf hc hs ht hs inf_le_left le_rfl).trans (by simpa using hm')
 }⟩
 · rw [bar_inf _ (hR.ucap hab.le _) hf.uniform,hR.bar_cap hab.le]
   apply leaf_shape _ hab.le hm
   rw [← tr.bar_const, ← tr.bar_const]
   exact ⟨tr.bar_mono (.const _) hf.uniform (h'.mono fun _ => And.left),
    tr.bar_mono hf.uniform (.const _) (h'.mono fun _ => And.right)⟩
 · refine le_inf ?_ (hf.mono hu (.of_forall fun _ => inf_le_right))
   rw [← send_scale _ hR.recovers.uniform, ← send_shift _ (hR.recovers.uniform.scale m)]
   exact (rec_shift (rec_scale hR.recovers m) b).mono hu
    (.of_forall fun _ => inf_le_of_left_le inf_le_left)
lemma Packs.const (hR:GoodRamp tr R) (c:ℝ):
  Packs tr R (fun _ => Score.const c) (Score.const c) (Score.const c):=by
 simpa only [send_const,bar_const,Score.restrict,Score.map_const] using Packs.leaf hR (rec_const tr c)
lemma Packs.shift (p:Packs tr R x y z) (c):
  Packs tr R (fun n => (x n).shift c) (y.shift c) (z.shift c):=by
 obtain ⟨A,B,p⟩:=p
 refine ⟨A+c,B+c,?_⟩
 intro a b ε ha hb hab hε
 filter_upwards [p (a-c) (b-c) ε (by linarith) (by linarith) (by linarith) hε] with m ⟨w⟩
 exact ⟨{
  f:=fun n => (w.f n).shift c
  uf:=w.uf.shift c
  sx:=w.sx.mono fun _ h => h.shift
  sz:=by rw [bar_shift _ w.uf]; exact w.sz.shift
  g:=w.g.shift c
  ug:=w.ug.shift c
  sy:=w.sy.shift
  h:=w.h.shift c
  uh:=w.uh.shift c
  gh:=shift_mono w.gh le_rfl
  compare:=by rw [send_shift _ w.uf]; exact shift_mono w.compare le_rfl
  gap:=by rw [trace_shift w.uh.l1,trace_shift w.ug.l1]; linarith [w.gap]
 }⟩
lemma Packs.scale (p:Packs tr R x y z) (hR:GoodRamp tr R) (c):
  Packs tr R (fun n => (x n).scale c) (y.scale c) (z.scale c):=by
 rcases le_or_gt c 0 with hc|hc
 · simp_rw [scale_of_nonpos _ hc]
   exact .const hR 0
 obtain ⟨A,B,p⟩:=p
 refine ⟨A*c,B*c,?_⟩
 intro a b ε ha hb hab hε
 have ht:Tendsto (fun m => m/c) atTop atTop:=tendsto_id.atTop_div_const hc
 filter_upwards [ht.eventually (p (a/c) (b/c) (ε/c) ((div_le_iff₀ hc).mpr ha)
  ((le_div_iff₀ hc).mpr hb) ((div_lt_div_iff_of_pos_right hc).mpr hab) (div_pos hε hc))]
  with m ⟨w⟩
 exact ⟨{
  f:=fun n => (w.f n).scale c
  uf:=w.uf.scale c
  sx:=w.sx.mono fun _ h => h.scale hc
  sz:=by rw [bar_scale _ w.uf]; exact w.sz.scale hc
  g:=w.g.scale c
  ug:=w.ug.scale c
  sy:=w.sy.scale hc
  h:=w.h.scale c
  uh:=w.uh.scale c
  gh:=scale_mono _ w.gh
  compare:=by rw [send_scale _ w.uf]; exact scale_mono _ w.compare
  gap:=by
   rw [trace_scale _ hc.le,trace_scale _ hc.le]
   linarith [(le_div_iff₀ hc).mp w.gap]
 }⟩
lemma PackWitness.split {ε m} (w:PackWitness tr R x y z a b ε m)
  (hR:GoodRamp tr R) (hx : ∀ᶠ n in u,(x n).Split):
  ∀ᶠ n in u,(w.f n).Split:=by
 filter_upwards [w.sx,hR.splits,hx] with n h
 exact h.split
lemma Packs.inf (p:Packs tr R x y z) (q:Packs tr R x' y' z')
  (hR:GoodRamp tr R) (hx : ∀ᶠ n in u,(x n).Split) (hx' : ∀ᶠ n in u,(x' n).Split):
  Packs tr R (fun n => x n⊓x' n) (y⊓y') (z⊓z'):=by
 obtain ⟨A,B,p⟩:=p
 obtain ⟨A',B',q⟩:=q
 refine ⟨min A A',max B B', ?_⟩
 intro a b ε ha hb hab hε
 rw [le_min_iff] at ha
 rw [max_le_iff] at hb
 filter_upwards [p a b _ ha.1 hb.1 hab (half_pos hε),q a b _ ha.2 hb.2 hab (half_pos hε)]
  with m ⟨w⟩ ⟨v⟩
 have hu:=w.uf.inf v.uf
 exact ⟨{
  f:=fun n => w.f n⊓v.f n
  uf:=hu
  sx:=(w.sx.and v.sx).mono fun _ h => h.1.inf h.2
  sz:=by rw [bar_inf _ w.uf v.uf]; exact w.sz.inf v.sz
  g:=w.g⊓v.g
  ug:=w.ug.inf v.ug
  sy:=w.sy.inf v.sy
  h:=w.h⊓v.h
  uh:=w.uh.inf v.uh
  gh:=inf_le_inf w.gh v.gh
  compare:=le_inf
   ((tr.send_mono hu w.uf (w.split hR hx) (.of_forall fun _ => inf_le_left)).trans w.compare)
   ((tr.send_mono hu v.uf (v.split hR hx') (.of_forall fun _ => inf_le_right)).trans v.compare)
  gap:=(traceGapInf w.ug v.ug w.uh v.uh w.gh v.gh).trans (by linarith [w.gap,v.gap])
 }⟩
lemma Packs.add (p:Packs tr R x y z) (q:Packs tr R x' y' z'):
  Packs tr R (fun n => x n+x' n) (y+y') (z+z'):=by
 obtain ⟨A,B,p⟩:=p
 obtain ⟨A',B',q⟩:=q
 refine ⟨min A A'*2,max B B'*2, ?_⟩
 intro a b ε ha hb hab hε
 rw [← div_le_iff₀ zero_lt_two,le_min_iff] at ha
 rw [← le_div_iff₀ zero_lt_two,max_le_iff] at hb
 have hab':a/2<b/2:=by linarith
 have ht:Tendsto (fun m:ℝ => m/2) atTop atTop:=tendsto_id.atTop_div_const zero_lt_two
 filter_upwards [ht.eventually (p _ _ _ ha.1 hb.1 hab' (half_pos hε)),
  ht.eventually (q _ _ _ ha.2 hb.2 hab' (half_pos hε))] with m ⟨w⟩ ⟨v⟩
 exact ⟨{
  f:=fun n => w.f n+v.f n
  uf:=w.uf.add v.uf
  sx:=(w.sx.and v.sx).mono fun _ h => h.1.add h.2
  sz:=by rw [bar_add _ w.uf v.uf]; exact w.sz.add v.sz
  g:=w.g+v.g
  ug:=w.ug.add v.ug
  sy:=w.sy.add v.sy
  h:=w.h+v.h
  uh:=w.uh.add v.uh
  gh:=add_mono w.gh v.gh
  compare:=(tr.send_add_le w.uf v.uf).trans (add_mono w.compare v.compare)
  gap:=by
   rw [trace_add w.uh.l1 v.uh.l1,trace_add w.ug.l1 v.ug.l1]
   linarith [w.gap,v.gap]
 }⟩
section
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {K:Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
lemma transfer {ι:Type*} (v:ι → Score L) (w:ι → Score K)
  (hv : ∀ i,(v i).Bounded) (hw : ∀ i,(w i).Bounded)
  (hm:size (⊤:L)=size (⊤:K))
  (hl : ∀ i,(v i).law=(w i).law)
  (h : ∀ e:Term ι,(e.eval v).trace≤(e.eval w).trace)
  (e₁ e₂:Term ι):
  (e₁.eval v).law=(e₁.eval w).law ∧
   (e₁.eval v).pair (e₂.eval v)=(e₁.eval w).pair (e₂.eval w):=by
 have c (e:Term ι):Clips (e.eval v) (e.eval w):=fun t => h (e.inf (.const t))
 let Law (e:Term ι):=(e.eval v).law=(e.eval w).law
 have linf {d e} (hd:Law d) (he:Law e):Law (d.inf e):=
  cmpInf hm (d.bounded_eval hv) (e.bounded_eval hv) (d.bounded_eval hw) (e.bounded_eval hw)
   hd he (c (.inf d e)) (fun t => c (.add ((d.shift t).inf (.const 0))
    ((e.shift t).inf (.const 0))))
 have lshift {d} (hd:Law d) (t):Law (d.shift t):=by
  unfold Law at *
  rw [Term.eval,Term.eval,law_shift,law_shift,hd]
 have lp {d e} (hd:Law d) (he:Law e):
   (d.eval v).pair (e.eval v)=(d.eval w).pair (e.eval w):=
  pair_of_inf fun a b => linf (lshift hd a) (lshift he b)
 have lc (t):Law (.const t):=by simp only [Law,Term.eval,law_const,hm]
 have all (e):Law e:=by
  induction e with
  | atom i => exact hl i
  | const t => exact lc t
  | shift _ t hd => exact lshift hd t
  | scale _ t hd =>
    unfold Law at hd ⊢
    rw [Term.eval,Term.eval]
    rcases le_total 0 t with ht|ht
    · rw [law_scale _ ht,law_scale _ ht,hd]
    · rw [scale_of_nonpos _ ht,scale_of_nonpos _ ht]
      exact lc 0
  | inf _ _ hd he => exact linf hd he
  | add _ _ hd he =>
    unfold Law
    rw [Term.eval,Term.eval,law_add,law_add,lp hd he]
 exact ⟨all _,lp (all _) (all _)⟩
end
variable (tr R) {ι:Type*}
lemma boost
  (hR:tr.Rec R) (hR0 : ∀ᶠ n in u,R n≤0)
  (hRs : ∀ᶠ n in u,(R n).Split)
  (hP:tr.cut (fun n => (R n).level 0)=(tr.bar R).level 0)
  (xs:ι → ∀ n,Score (X n))
  (hx : ∀ i,tr.Rec (xs i))
  (hsplit : ∀ e:Term ι, ∀ᶠ n in u,
   (e.eval (fun i => (xs i n).restrict ((R n).level 0))).Split)
  (e₁ e₂:Term ι):
  let ys i:=(tr.send (xs i)).restrict ((tr.send R).level 0)
  let zs i:=(tr.bar (xs i)).restrict ((tr.bar R).level 0)
  (∀ a,size ((e₁.eval ys).level a)=size ((e₁.eval zs).level a)) ∧
   (e₁.eval ys).pair (e₂.eval ys)=(e₁.eval zs).pair (e₂.eval zs):=by
 intro ys zs
 have gr:GoodRamp tr R:=⟨hR,hR0,hRs,hP⟩
 have hp (e:Term ι):Packs tr R
   (fun n => e.eval (fun i => (xs i n).restrict ((R n).level 0))) (e.eval ys) (e.eval zs):=by
  induction e with
  | atom i => exact .leaf gr (hx i)
  | const c => exact .const gr c
  | shift _ c p => exact p.shift c
  | scale _ c p => exact p.scale gr c
  | inf d e p q => exact p.inf q gr (hsplit d) (hsplit e)
  | add _ _ p q => exact p.add q
 obtain ⟨m,p⟩:=transfer zs ys
  (fun i => (tr.bar_bounded (hx i).uniform).map (isMap_restrict _))
  (fun i => (tr.send_bounded (hx i).uniform).map (isMap_restrict _))
  (size_level hR 0).symm (fun i => restrict_law (pair (hx i) hR).symm 0)
  (fun e => (hp e).trace gr) e₁ e₂
 exact ⟨law_eq_iff_level.mp m.symm,p.symm⟩
end CurveBSD.BSD.P2.Primary.Transport.Proof
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Gauss.Amplify
open CategoryTheory CategoryTheory Limits MonoidalCategory SharedCat
variable {C:Type*} [Category* C] [Abelian C] [Length C]
structure Seed (X:C) where
 wt:ℕ
 P:C
 part:C
 arrow:P ⟶ X
 toPart:P ⟶ part
 [epi:Epi toPart]
noncomputable instance projection2550L28p1:BsdAux.TypeOf (@Seed.epi) := @Seed.epi
structure Book (X:C) where
 I:Type
 [fin:Fintype I]
 gen:I → Seed X
 total : ∑ i,len (gen i).part=len X
 final_mk : ∃ i,Epi (gen i).arrow
 desc (i:I) (F:C ⥤ C) [PreservesFiniteColimits F]
  {Z:C} (k:F.obj (gen i).P ⟶ Z)
  (hk : ∀ j,(gen j).wt<(gen i).wt →
   ∀ u,u ≫ (gen i).arrow=(gen j).arrow → F.map u ≫ k=0):
  ∃ l,F.map (gen i).toPart ≫ l=k
noncomputable instance projection2550L42p1:BsdAux.TypeOf (@Book.fin) := @Book.fin
variable {X Y:C}
def unit (X:C):Book X where
 I:=Unit
 gen _:=⟨0,X,X,𝟙 _,𝟙 _⟩
 total:=by simp
 final_mk:=⟨(),by dsimp; infer_instance⟩
 desc i F _ Z k _:=⟨k,by simp⟩
section Tensor
variable [MonoidalCategory C] [Length.Multiplicative C] [TensorExact C]
def Seed.prod (a:Seed X) (b:Seed Y):Seed (X ⊗ Y):=
 ⟨a.wt+b.wt,_,_,a.arrow ⊗ₘ b.arrow,a.toPart ⊗ₘ b.toPart⟩
section
noncomputable local instance projection2550L60p1:BsdAux.TypeOf (@comp_preservesFiniteColimits) := @comp_preservesFiniteColimits
def Book.prod (a:Book X) (b:Book Y):Book (X ⊗ Y) where
 I:=a.I×b.I
 gen i:=(a.gen i.1).prod (b.gen i.2)
 total:=by
  simp [Fintype.sum_prod_type,Seed.prod,len_tensor_obj,
   ← Finset.mul_sum,b.total, ← Finset.sum_mul,a.total]
 final_mk:=by
  obtain ⟨i,_⟩:=a.final_mk
  obtain ⟨j,_⟩:=b.final_mk
  exact ⟨(i,j),by dsimp [Seed.prod]; infer_instance⟩
 desc:=by
  rintro ⟨i,j⟩ F _ Z k hk
  dsimp only [Seed.prod] at *
  change F.obj ((a.gen i).P ⊗ (b.gen j).P) ⟶ Z at k
  obtain ⟨l,hl⟩:=a.desc i (tensorRight (b.gen j).P ⋙ F) k
   (fun i' h u e => hk (i',j) (by simpa) (u ▷ _) (by
    rw [tensorHom_def,tensorHom_def, ← comp_whiskerRight_assoc,e]))
  change F.obj ((a.gen i).part ⊗ (b.gen j).P) ⟶ Z at l
  change F.map ((a.gen i).toPart ▷ _) ≫ l=k at hl
  obtain ⟨m,hm⟩:=b.desc j (tensorLeft (a.gen i).part ⋙ F) l (by
   intro j' h u e
   change F.map (_ ◁ u) ≫ l=0
   rw [← cancel_epi (F.map ((a.gen i).toPart ▷ (b.gen j').P)),comp_zero,
    ← Functor.map_comp_assoc, ← whisker_exchange,Functor.map_comp,
    Category.assoc,hl]
   exact hk (i,j') (by simpa) _ (by
    rw [tensorHom_def',tensorHom_def', ← whiskerLeft_comp_assoc,e]))
  change F.obj ((a.gen i).part ⊗ (b.gen j).part) ⟶ Z at m
  change F.map (_ ◁ (b.gen j).toPart) ≫ m=l at hm
  refine ⟨m, ?_⟩
  rw [tensorHom_def,F.map_comp,Category.assoc,hm,hl]
end
end Tensor
namespace Book
variable (a:Book X)
abbrev Low (n:ℕ):={i:a.I // (a.gen i).wt<n}
def span (n:ℕ):=
 biproduct.desc (fun i:a.Low n => (a.gen i).arrow)
abbrev stage (n:ℕ):=image (a.span n)
def entry {n:ℕ} (i:a.Low n):(a.gen i).P ⟶ a.stage n:=
 biproduct.ι (fun j:a.Low n => (a.gen j).P) i ≫ factorThruImage _
lemma entry_ι {n:ℕ} (i:a.Low n):
  a.entry i ≫ image.ι _=(a.gen i).arrow:=by
 rw [entry,Category.assoc,image.fac,span,biproduct.ι_desc]
lemma entry_ext {n:ℕ} {f g:a.stage n ⟶ Y}
  (e : ∀ i,a.entry i ≫ f=a.entry i ≫ g):f=g:=by
 rw [← cancel_epi (factorThruImage _)]
 exact biproduct.hom_ext' _ _ fun i => by simpa [entry] using e i
lemma step (n:ℕ) : ∃ f:a.stage n ⟶ a.stage (n+1),f ≫ image.ι _=image.ι _:=by
 let f:=biproduct.desc (fun i:a.Low n =>
  a.entry (n:=n+1) ⟨i,i.property.trans (Nat.lt_succ_self n)⟩)
 have sq:CommSq f (factorThruImage (a.span n)) (image.ι (a.span (n+1))) (image.ι _):=by
  constructor
  rw [image.fac]
  apply biproduct.hom_ext'
  intro i
  dsimp only [f]
  rw [biproduct.ι_desc_assoc,entry_ι]
  simp [span]
 exact ⟨_,sq.fac_right⟩
abbrev Stamp (n:ℕ):={i:a.I // (a.gen i).wt=n}
abbrev page (n:ℕ) := ⨁ (fun i:a.Stamp n => (a.gen i).part)
private lemma comparison (n:ℕ) (f:a.stage n ⟶ a.stage (n+1))
  (hf:f ≫ image.ι _=image.ι _):
  ∃ g:a.page n ⟶ cokernel f,Epi g:=by
 let k (i:a.Low (n+1)):=a.entry i ≫ cokernel.π f
 have kz (i:a.Low (n+1)) (h:(a.gen i).wt<n):k i=0:=by
  have e:a.entry i=a.entry ⟨i,h⟩ ≫ f:=by
   rw [← cancel_mono (image.ι _),Category.assoc,hf,entry_ι,entry_ι]
  simp [k,e]
 have fact (i:a.Low (n+1)) : ∃ l,(a.gen i).toPart ≫ l=k i:=by
  apply a.desc i (𝟭 C) (k i)
  intro j hj u hu
  have e:u ≫ a.entry i=a.entry ⟨j,hj.trans i.property⟩:=by
   rw [← cancel_mono (image.ι _),Category.assoc,entry_ι,entry_ι,hu]
  change u ≫ a.entry i ≫ _=_
  rw [← Category.assoc,e]
  exact kz _ (hj.trans_le (Nat.lt_succ_iff.mp i.property))
 choose out ho using fact
 let rest (i:a.Stamp n):a.Low (n+1):=⟨i,by rw [i.property]; omega⟩
 refine ⟨biproduct.desc (fun i => out (rest i)),⟨?_⟩⟩
 intro Z g h e
 rw [← cancel_epi (cokernel.π f)]
 apply a.entry_ext
 intro i
 rw [← Category.assoc, ← Category.assoc]
 change k i ≫ g=k i ≫ h
 rcases (Nat.lt_succ_iff.mp i.property).lt_or_eq with lt|eq
 · simp [kz i lt]
 · have e':out i ≫ g=out i ≫ h:=by
    simpa using congrArg (biproduct.ι _ (⟨i,eq⟩:a.Stamp n) ≫ ·) e
   rw [← ho,Category.assoc,Category.assoc,e']
variable {N:ℕ}
lemma total_pages (hN : ∀ i,(a.gen i).wt<N) (s:a.I → ℝ):
  ∑ n∈Finset.range N, ∑ i:a.Stamp n,s i = ∑ i,s i:=by
 rw [← Finset.sum_fiberwise_of_maps_to
  (fun i _ => Finset.mem_range.mpr (hN i)) s]
 exact Finset.sum_congr rfl (fun n _ => (Finset.sum_subtype _ (by simp) s).symm)
private lemma start:len (a.stage 0)=0:=by
 have e:𝟙 (a.stage 0)=0:=a.entry_ext (fun i => by have:=i.property; omega)
 rw [← rk_id,e,rk_zero]
private lemma finish (hN : ∀ i,(a.gen i).wt<N):len (a.stage N)=len X:=by
 obtain ⟨i,_⟩:=a.final_mk
 have:=epi_of_epi_fac (a.entry_ι (n:=N) ⟨i,hN i⟩)
 exact le_antisymm (len_le_of_mono (image.ι _)) (len_le_of_epi (image.ι _))
lemma onto_page (hN : ∀ i,(a.gen i).wt<N) {n:ℕ} (hn:n<N):
  ∃ g:a.stage (n+1) ⟶ a.page n,Epi g:=by
 choose f hf using a.step
 have _ (n):Mono (f n):=mono_of_mono_fac (hf n)
 choose g hg using fun n => a.comparison n (f n) (hf n)
 have bounds : ∀ m∈Finset.range N,len (cokernel (f m))≤len (a.page m):=
  fun m _ => len_le_of_epi (g m)
 have eq : ∑ m∈Finset.range N,len (cokernel (f m)) =
   ∑ m∈Finset.range N,len (a.page m):=by
  simp only [len_cokernel,rk_of_mono,page,len_biproduct]
  rw [Finset.sum_range_sub (fun m => len (a.stage m)),
   a.start,sub_zero,a.finish hN,
   a.total_pages hN (fun i => len (a.gen i).part),a.total]
 have:=isIso_of_epi_of_len_le (g n)
  ((Finset.sum_eq_sum_iff_of_le bounds).mp eq n (Finset.mem_range.mpr hn)).ge
 exact ⟨cokernel.π _ ≫ inv (g n),inferInstance⟩
end Book
variable {A B:C} (u:B ⟶ X) [Mono u] (v:B ⟶ A) [Epi v]
def basicSeeds (n:ℕ):Option Bool → Seed X
 | none => ⟨0,_,_,kernel.ι v ≫ u,𝟙 _⟩
 | some true => ⟨1,_,_,u,v⟩
 | some false => ⟨n,_,_,𝟙 _,cokernel.π u⟩
def basicBook {n:ℕ} (hn:1<n):Book X where
 I:=Option Bool
 gen:=basicSeeds u v n
 total:=by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [basicSeeds,len_kernel,len_cokernel,rk_of_epi,rk_of_mono]
  abel
 final_mk:=⟨some false,by dsimp [basicSeeds]; infer_instance⟩
 desc:=by
  intro i F _ Z k hk
  have:F.PreservesZeroMorphisms:=by infer_instance
  rcases i with _|(_|_)
  · exact ⟨k,by simp [basicSeeds]; exact Category.id_comp k⟩
  · obtain ⟨l,hl⟩:=CokernelCofork.IsColimit.desc'
     (isColimitCoforkMapOfIsColimit' F (cokernel.condition u) (cokernelIsCokernel u))
     k (hk (some true) hn u (Category.comp_id _))
    exact ⟨l,hl⟩
  · obtain ⟨l,hl⟩:=CokernelCofork.IsColimit.desc'
     (isColimitCoforkMapOfIsColimit' F (kernel.condition v)
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _)))
     k (hk none (by simp [basicSeeds]) _ rfl)
    exact ⟨l,hl⟩
end CurveBSD.BSD.P2.Gauss.Amplify
end
end
