import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup057CoverRebase
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup055IdentifyLevel

section zCoverEquivariance

/-! Compatibility of coefficient transport with Frobenius products and twisted projective directions. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}
open Plane
variable {z w v : R×R} {u : R}

variable {π : R →+* S} {ρ : R →+* R} {τ : S →+* S}

def Honors (π : R →+* S) (ρ : R →+* R) (τ : S →+* S) :=
  ∀ a, π (ρ a)=τ (π a)

lemma Honors.arr (h : Honors π ρ τ) (A : Arr R) :
    (A.map ρ).map π=(A.map π).map τ := by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> exact h _

lemma Honors.vectors (h : Honors π ρ τ) (z : R×R) :
    pair π (pair ρ z)=pair τ (pair π z) := Prod.ext (h _) (h _)

lemma Honors.power (h : Honors π ρ τ) (d : ℕ) : Honors π (ρ^d) (τ^d) := by
  induction d with
  | zero => intro a; rw [pow_zero,pow_zero]; rfl
  | succ d ih =>
    intro a
    rw [pow_succ',pow_succ' τ]
    exact (h _).trans (congrArg τ (ih a))

lemma Honors.orbit_map (h : Honors π ρ τ) (A : Arr R) (d : ℕ) :
    (orbit ρ A d).map π=orbit τ (A.map π) d := by
  induction d with
  | zero => rw [orbit,orbit,Arr.map_one]
  | succ d ih => rw [orbit,orbit,Arr.map_mul,h.arr,ih]

lemma Honors.route (h : Honors π ρ τ) (hr : Route ρ A z) :
    Route τ (A.map π) (pair π z) := by
  have he := Ray.map hr π
  rwa [h.vectors,pair_act] at he

lemma Honors.reflect (h : Honors π ρ τ) (hi : Function.Injective π)
    (hz : prim z) (hr : Route τ (A.map π) (pair π z)) : Route ρ A z := by
  apply Ray.reflect (z:=pair ρ z) hi ((show IsCoprime _ _ from hz).map ρ)
  rw [h.vectors,pair_act]
  exact hr

end DSWBlock.Cover

end

end zCoverEquivariance

section zCoverDirection

/-! Transferring an eigenline to a twisted eigenline with periodic normalized coordinates. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {K F : Type} [Field K] [Field F] [Algebra K F] {σ : F →+* F}
  {n u l s t r k i m : ℕ} {D U β H L Q f g h x : F[X]}
  {W V Z M A B E T P : Arr F[X]}
  (p : Lang.Pair K σ n u l D U β)

open AdjoinRoot Plane
variable {p} {d : ℕ} {G : Arr F} {z w : AdjoinRoot Q × AdjoinRoot Q}
  {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

lemma weight_free (p : Lang.Pair K σ n u l D U β)
    (hq : Q ∈ lifts (algebraMap K F)) (hn : Q≠0) :
    IsUnit (AdjoinRoot.mk Q (weight p)) ∧ IsUnit (AdjoinRoot.mk Q (frob σ (weight p)*p.L)) := by
  have hh := (p.away_h Q hq hn).symm
  have hj := (p.away_j Q hq hn).symm
  rw [weight,dswRoot_map_mul (frob σ)]
  exact ⟨unit_mk (hj.of_mul_right_left.mul_right hh.of_mul_right_left),
    unit_mk ((hj.of_mul_right_right.mul_right hh.of_mul_right_right).mul_right
      (p.away_L Q hq hn).symm)⟩

lemma Travel.direction (a : Travel p s t r W Z T P)
    (hq : Q ∈ lifts (algebraMap K F)) (hn : Q≠0) (hρ : Honors (AdjoinRoot.mk Q) (frob σ) ρ)
    (hf : pair ρ z=z) (he : Ray z ((W.map (AdjoinRoot.mk Q)).act z)) :
    Route ρ (P.map (AdjoinRoot.mk Q)) ((T.map (AdjoinRoot.mk Q)).act z) := by
  have ht := congrArg (fun A => Arr.map A (AdjoinRoot.mk Q)) a.step.identity
  rw [Arr.map_mul,map_scalar,Arr.map_mul,Arr.map_mul,hρ.arr] at ht
  apply Route.of_intertwine ht (weight_free p hq hn).2 hf
  rw [combo,Arr.map_mul,pencil_map,pencil_map]
  exact (he.pencil_keep _ _).product (he.pencil_keep _ _)

lemma Travel.eigen (a : Travel p s t r W Z T P)
    (he : Ray z ((W.map (AdjoinRoot.mk Q)).act z)) (hr : Ray ((T.map (AdjoinRoot.mk Q)).act z) w)
    (hw : Pivot w) : Ray w ((Z.map (AdjoinRoot.mk Q)).act w) := by
  apply (hr.symm hw.prim).trans
  apply Ray.trans _ (hr.act _)
  rw [← act_mul,← Arr.map_mul,← a.step.inter,Arr.map_mul,act_mul]
  exact he.act _

lemma Closed.move_line [IsArtinianRing (AdjoinRoot Q)] (a : Closed p d s t r G W Z T P)
    (hq : Q ∈ lifts (algebraMap K F)) (hn : Q≠0) (hc : IsCoprime Q U)
    (hρ : Honors (AdjoinRoot.mk Q) (frob σ) ρ)
    (hf : pair ρ z=z) (hz : Pivot z) (he : Ray z ((W.map (AdjoinRoot.mk Q)).act z)) :
    ∃ w, Pivot w ∧ Ray ((T.map (AdjoinRoot.mk Q)).act z) w ∧
      Route ρ (P.map (AdjoinRoot.mk Q)) w ∧ pair (ρ^d) w=w := by
  have hT : IsUnit (T.map (AdjoinRoot.mk Q)).det := by rw [det_map,a.step.det]; exact (weight_free p hq hn).1
  obtain ⟨w,hw,hr⟩ := represent (act_regular hT hz.prim)
  have hu := (a.toTravel.direction hq hn hρ hf he).transfer hw.prim hr
  refine ⟨w,hw,hr,hu,hu.periodic hw ?_ ?_⟩
  · rw [← hρ.orbit_map,a.exactNorm,pencil_map]
    exact (a.toTravel.eigen he hr hw).pencil_keep _ _
  have hp : IsUnit (P.map (AdjoinRoot.mk Q)).det := by rw [det_map,a.step.step];exact unit_mk hc
  suffices hh : ∀ i, IsUnit (orbit ρ (P.map (AdjoinRoot.mk Q)) i).det from hh d
  intro i
  induction i with
  | zero => rw [orbit,det_one];exact isUnit_one
  | succ i ih => rw [orbit,det_mul,det_map];exact (ih.map ρ).mul hp

end DSWBlock.Cover

end

end zCoverDirection

section zCoverResidue

/-! Coefficientwise action on polynomial quotients, including nonreduced moduli. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

abbrev res (Q : K[X]) := AdjoinRoot.mk Q
abbrev extend (ι : K →+* F) (Q : K[X]) :=
  AdjoinRoot.map ι Q (Q.map ι) (dvd_refl _)
abbrev relative (σ : F →+* F) (hQ : U.map σ=U) :=
  AdjoinRoot.map σ U U (dvd_of_eq hQ.symm)

lemma quotient_artinian (hm : Q.Monic) : IsArtinianRing (AdjoinRoot Q) := by
  have := hm.finite_adjoinRoot
  exact IsArtinianRing.of_finite K (AdjoinRoot Q)

lemma quotient_map (ι : K →+* F) (Q : K[X]) (U : F[X]) (hU : U ∣ Q.map ι) (f : K[X]) :
    AdjoinRoot.map ι Q U hU (res Q f)=res U (f.map ι) := by
  rw [AdjoinRoot.map,res,AdjoinRoot.lift_mk,res,← AdjoinRoot.aeval_eq,aeval_def,
    Polynomial.eval₂_map]
  rfl

lemma extend_apply (ι : K →+* F) (Q f : K[X]) :
    extend ι Q (res Q f)=res (Q.map ι) (f.map ι) := quotient_map _ _ _ _ _

lemma extend_inj (ι : K →+* F) (Q : K[X]) : Function.Injective (extend ι Q) := by
  intro x y
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective y
  rw [extend_apply,extend_apply,AdjoinRoot.mk_eq_mk,AdjoinRoot.mk_eq_mk,
    ← Polynomial.map_sub,map_dvd_map']
  exact id

lemma relative_honors (hQ : U.map σ=U) : Honors (res U) (frob σ) (relative σ hQ) :=
  fun f => (quotient_map σ U U _ f).symm

lemma relative_lift (hQ : U.map σ=U) (f : F[X]) :
    relative σ hQ (res U f)=res U (f.map σ) := (relative_honors hQ f).symm

end DSWBlock.Cover

end

end zCoverResidue

section zJetCenter

/-! Scalar congruences in arbitrary finite or infinite residue rings. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

section
variable {R : Type} [CommRing R] {C D G : Arr R}

def IsCentral (C : Arr R) := ∃ a, C=scalar a

lemma central_entries (C : Arr R) :
    IsCentral C ↔ C.b=0 ∧ C.c=0 ∧ C.a=C.d := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨hb,hc,ha⟩
  exact ⟨C.d,Arr.ext ha hb hc rfl⟩

lemma central_units (h : IsUnit C.det) :
    IsCentral C ↔ ∃ u : Rˣ, C=scalar (u:R) := by
  refine ⟨?_,fun ⟨u,e⟩ => ⟨u,e⟩⟩
  rintro ⟨a,rfl⟩
  have ha : IsUnit (a*a) := by simpa [scalar,det] using h
  exact ⟨(isUnit_of_mul_isUnit_left ha).unit,by rw [IsUnit.unit_spec]⟩

lemma central_forward (hg : IsUnit G.det) (he : G*C=D*G) (hc : IsCentral C) : IsCentral D := by
  obtain ⟨x,rfl⟩ := hc
  refine ⟨x,?_⟩
  rw [← scalar_comm] at he
  have h := congrArg (fun A => A * (G.adj * scalar (↑hg.unit⁻¹:R))) he
  simp only [mul_assoc,← mul_assoc G G.adj,mul_adj,scalar_mul,hg.mul_val_inv,scalar_one,mul_one] at h
  exact h.symm

lemma central_inter (hg : IsUnit G.det) (he : G*C=D*G) : IsCentral C ↔ IsCentral D := by
  refine ⟨central_forward hg he,central_forward (G:=G.adj) (by rwa [det_adj]) ?_⟩
  have e := congrArg (fun A => G.adj*A*G.adj) he
  simp only [← mul_assoc,adj_mul] at e
  rw [mul_assoc (G.adj*D),mul_adj,← scalar_comm] at e
  have f := congrArg (scalar (↑hg.unit⁻¹:R) * ·) e
  simp only [← mul_assoc,scalar_mul,hg.val_inv_mul,scalar_one,one_mul] at f
  exact f.symm

end

def ScalarAt (U : K[X]) (A : Arr K[X]) := IsCentral (A.map (res U))

lemma scalar_at_dvd (U : K[X]) (A : Arr K[X]) :
    ScalarAt U A ↔ U ∣ A.b ∧ U ∣ A.c ∧ U ∣ A.a-A.d := by
  simp only [ScalarAt,central_entries,Arr.map,res,AdjoinRoot.mk_eq_zero,
    ← AdjoinRoot.mk_eq_zero (f:=U) (g:=A.a-A.d),map_sub,sub_eq_zero]

end DSWBlock.Cover

end

end zJetCenter

section zJetMatch

/-! Invariance of the reversed congruence under coefficient embeddings and invertible intertwiners. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

def Seal (Q : K[X]) (s n : ℕ) (A : Arr K[X]) := ScalarAt Q (jet s s n A)

lemma scalar_at_map {E : Type} [Field E] (κ : K →+* E) (Q : K[X]) (A : Arr K[X]) :
    ScalarAt (Q.map κ) (A.map (Polynomial.mapRingHom κ)) ↔ ScalarAt Q A := by
  simp only [scalar_at_dvd,Arr.map,Polynomial.coe_mapRingHom,← Polynomial.map_sub,map_dvd_map']

lemma seal_map {E : Type} [Field E] (κ : K →+* E) (Q : K[X]) (s n : ℕ) (A : Arr K[X]) :
    Seal (Q.map κ) s n (A.map (Polynomial.mapRingHom κ)) ↔ Seal Q s n A := by
  rw [Seal,Seal,jet_frob,scalar_at_map]

lemma seal_rotate (h : Bound s t k B) (ha : Bound s s n A) (hm : Bound t t n M)
    (hu : IsUnit (res Q (jet s t k B).det)) (he : B*A=M*B) :
    Seal Q s n A ↔ Seal Q t n M := by
  apply central_inter (G:=(jet s t k B).map (res Q)) (by rwa [det_map])
  rw [← Arr.map_mul,← Arr.map_mul,← jet_comp h ha,← jet_comp hm h,he,add_comm k n]

lemma seal_dvd {U : K[X]} (h : U ∣ Q) (hc : Seal Q s n A) : Seal U s n A := by
  rw [Seal,scalar_at_dvd] at hc ⊢
  exact ⟨h.trans hc.1,h.trans hc.2.1,h.trans hc.2.2⟩

lemma seal_tip (h : X ∣ Q) (ha : Bound s s n A) (hc : Seal Q s n A) :
    IsCentral (tip s s n A) := by
  have hv := seal_dvd h hc
  rw [Seal,scalar_at_dvd] at hv
  rw [← jet_tip ha,central_entries]
  simp only [Arr.map,coe_evalRingHom,← coeff_zero_eq_eval_zero]
  simpa only [X_dvd_iff,coeff_sub,sub_eq_zero] using hv

end DSWBlock.Cover

end

end zJetMatch

section zCoverFixed

/-! Descending vectors and matrices whose coordinates are fixed by an endomorphism. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr
variable {R S : Type} [CommRing R] [CommRing S]
  {A B C E M N W Z : Arr R} {x y f g a b D h j : R}
open Plane
variable {z w v : R×R} {u : R}

def FixedBy (ι : R →+* S) (π : S →+* S) := ∀ a, π a=a ↔ a ∈ Set.range ι

variable {ι : R →+* S} {π : S →+* S}

lemma FixedBy.value (hf : FixedBy ι π) (x : R) : π (ι x) = ι x :=
  (hf _).mpr ⟨x,rfl⟩

lemma FixedBy.arr (hf : FixedBy ι π) (A : Arr R) : (A.map ι).map π=A.map ι :=
  Arr.ext (hf.value _) (hf.value _) (hf.value _) (hf.value _)

lemma FixedBy.pair (hf : FixedBy ι π) (z : R×R) :
    Cover.pair π (Cover.pair ι z)=Cover.pair ι z := Prod.ext (hf.value _) (hf.value _)

lemma FixedBy.matrix (hf : FixedBy ι π) {B : Arr S} (he : B.map π=B) :
    ∃ A : Arr R, A.map ι=B := by
  obtain ⟨a,ha⟩ := (hf B.a).mp (congrArg Arr.a he)
  obtain ⟨b,hb⟩ := (hf B.b).mp (congrArg Arr.b he)
  obtain ⟨c,hc⟩ := (hf B.c).mp (congrArg Arr.c he)
  obtain ⟨d,hd⟩ := (hf B.d).mp (congrArg Arr.d he)
  exact ⟨⟨a,b,c,d⟩,Arr.ext ha hb hc hd⟩

lemma FixedBy.vector (hf : FixedBy ι π) {z : S×S} (he : Cover.pair π z=z) :
    ∃ w : R×R, Cover.pair ι w=z := by
  obtain ⟨a,ha⟩ := (hf z.1).mp (congrArg Prod.fst he)
  obtain ⟨b,hb⟩ := (hf z.2).mp (congrArg Prod.snd he)
  exact ⟨(a,b),Prod.ext ha hb⟩

lemma matrix_inj (hi : Function.Injective ι) : Function.Injective (fun A => Arr.map A ι) :=
  fun _ _ he => Arr.ext (hi (congrArg Arr.a he)) (hi (congrArg Arr.b he))
    (hi (congrArg Arr.c he)) (hi (congrArg Arr.d he))

lemma pair_inj (hi : Function.Injective ι) : Function.Injective (pair ι) :=
  fun _ _ he => Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))

end DSWBlock.Cover

end

end zCoverFixed

section zCoverFixedPoly

/-! Fixed coefficients in the polynomial ring and the quotient by a monic level. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

abbrev extPoly (ι : K →+* F) := Polynomial.mapRingHom ι

lemma FixedBy.poly (hf : FixedBy ι σ) : FixedBy (extPoly ι) (frob σ) := by
  intro p
  change p.map σ=p ↔ ∃ f : K[X], f.map ι=p
  rw [← mem_lifts,Polynomial.lifts_iff_coeff_lifts]
  constructor
  · intro h i
    apply (hf _).mp
    rw [← coeff_map,h]
  intro h
  ext i
  rw [coeff_map,(hf _).mpr (h i)]

lemma FixedBy.quotient {ρ : AdjoinRoot (Q.map ι) →+* AdjoinRoot (Q.map ι)}
    (hf : FixedBy ι σ) (hm : Q.Monic) (hr : Honors (res (Q.map ι)) (frob σ) ρ) :
    FixedBy (extend ι Q) ρ := by
  let U := Q.map ι
  have hU : U.Monic := hm.map ι
  have hu : U.map σ=U := hf.poly.value Q
  intro x
  constructor
  · intro hx
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
    have he : (a %ₘ U).map σ=a %ₘ U := by
      rw [Polynomial.map_modByMonic σ hU,hu,← AdjoinRoot.modByMonicHom_mk hU,
        ← AdjoinRoot.modByMonicHom_mk hU]
      exact congrArg (AdjoinRoot.modByMonicHom hU) ((hr a).trans hx)
    obtain ⟨b,hb⟩ := (hf.poly _).mp he
    refine ⟨res Q b,?_⟩
    change b.map ι=a %ₘ U at hb
    rw [extend_apply,hb]
    have h := AdjoinRoot.mk_leftInverse hU (res U a)
    rw [res,AdjoinRoot.modByMonicHom_mk] at h
    exact h
  rintro ⟨y,rfl⟩
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
  rw [extend_apply,← hr _]
  exact congrArg (res _) (hf.poly.value p)

lemma FixedBy.quotient_power {ρ : AdjoinRoot (Q.map ι) →+* AdjoinRoot (Q.map ι)}
    (hf : FixedBy ι (σ^d)) (hm : Q.Monic) (hr : Honors (res (Q.map ι)) (frob σ) ρ) :
    FixedBy (extend ι Q) (ρ^d) := by
  have hp := hr.power d
  rw [frob_pow] at hp
  exact hf.quotient hm hp

end DSWBlock.Cover

end

end zCoverFixedPoly

section zCoverSide

/-! Two compatible coefficient fields and their residue rings at a common level. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

structure Side (Q : K[X]) (U : F[X]) (θ : K →+* K) (σ : F →+* F)
    (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (τ : AdjoinRoot U →+* AdjoinRoot U)
    (d : ℕ) where
  inc : K →+* F
  rem : AdjoinRoot Q →+* AdjoinRoot U
  inj : Function.Injective rem
  coeffs : Honors inc θ σ
  quot : Honors rem ρ τ
  commute : ∀ f : K[X], rem (res Q f)=res U (f.map inc)
  fixed : FixedBy inc (σ^d)
  periodic : FixedBy rem (τ^d)

variable {ρ : AdjoinRoot Q →+* AdjoinRoot Q} {τ : AdjoinRoot U →+* AdjoinRoot U}

lemma honors_poly (he : Honors ι θ σ) : Honors (extPoly ι) (frob θ) (frob σ) := by
  intro f
  change (f.map θ).map ι=(f.map ι).map σ
  ext i
  simp only [coeff_map,he _]

def sideOf (ι : K →+* F) (he : Q.map ι=U) (hm : Q.Monic)
    (hc : Honors ι θ σ) (hf : FixedBy ι (σ^d))
    (hρ : Honors (res Q) (frob θ) ρ) (ht : Honors (res U) (frob σ) τ) :
    Side Q U θ σ ρ τ d := by
  subst U
  refine ⟨ι,extend ι Q,extend_inj ι Q,hc,?_,extend_apply ι Q,hf,hf.quotient_power hm ht⟩
  intro x
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  change extend ι Q (ρ (res Q f))=τ (extend ι Q (res Q f))
  rw [← hρ _,extend_apply,extend_apply,← ht _]
  exact congrArg (res _) (honors_poly hc f)

variable (e : Side Q U θ σ ρ τ d)

lemma Side.poly : Honors (extPoly e.inc) (frob θ) (frob σ) := honors_poly e.coeffs

lemma Side.polynomials : FixedBy (extPoly e.inc) (frob σ^d) := by
  rw [frob_pow]
  exact e.fixed.poly

lemma Side.entries (M : Arr K[X]) :
    (M.map (res Q)).map e.rem=(M.map (extPoly e.inc)).map (res U) := by
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> exact e.commute _

end DSWBlock.Cover

end

end zCoverSide

section zCoverRecord

/-! Framed twisted returns with a uniquely normalized line at the level. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
variable {ρ : AdjoinRoot Q →+* AdjoinRoot Q} {τ : AdjoinRoot U →+* AdjoinRoot U}
  {e : Side Q U θ σ ρ τ d}

structure Entry (Q : K[X]) where
  mat : Arr K[X]
  frame : Arr K
  vec : AdjoinRoot Q × AdjoinRoot Q


def embed (e : Side Q U θ σ ρ τ d) (z : Entry Q) : Entry U :=
  ⟨z.mat.map (extPoly e.inc),z.frame.map e.inc,pair e.rem z.vec⟩

structure Valid (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (H : K[X]) (s n : ℕ) (z : Entry Q) : Prop where
  det : z.mat.det=H
  bound : Bound s s n z.mat
  frame : z.frame.det=1
  leading : tip s s n z.mat*z.frame=z.frame.map θ
  normal : Pivot z.vec
  line : Route ρ (z.mat.map (res Q)) z.vec

variable {z : Entry Q}

lemma Valid.embed (e : Side Q U θ σ ρ τ d) (v : Valid θ ρ H s n z) :
    Valid σ τ (H.map e.inc) s n (Cover.embed e z) := by
  unfold Cover.embed
  constructor
  · dsimp; rw [det_map,v.det]; rfl
  · exact (bound_map e.inc).mpr v.bound
  · dsimp;rw [det_map,v.frame,dswRoot_map_one]
  · dsimp
    rw [tip_map,← Arr.map_mul,v.leading,e.coeffs.arr]
  · exact v.normal.map _
  dsimp
  rw [← e.entries]
  exact e.quot.route v.line

lemma Valid.reflect [IsArtinianRing (AdjoinRoot Q)] (e : Side Q U θ σ ρ τ d)
    (v : Valid σ τ (H.map e.inc) s n (Cover.embed e z)) : Valid θ ρ H s n z := by
  obtain ⟨hd,hb,hf,hl,hp,hr⟩ := v
  simp only [Cover.embed,det_map,tip_map,← Arr.map_mul,← e.coeffs.arr,← e.entries] at hd hf hl hr
  have hP := Pivot.reflect e.inj hp
  refine ⟨Polynomial.map_injective e.inc e.inc.injective hd,(bound_map e.inc).mp hb,
    e.inc.injective (hf.trans (dswRoot_map_one e.inc).symm),matrix_inj e.inc.injective hl,
    hP,e.quot.reflect e.inj hP.prim hr⟩

end DSWBlock.Cover

end

end zCoverRecord

section zCoverRename

/-! An isomorphism of framed twisted returns in polynomial coordinates. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
variable {ρ : AdjoinRoot Q →+* AdjoinRoot Q} {τ : AdjoinRoot U →+* AdjoinRoot U}
  {e : Side Q U θ σ ρ τ d}

structure Rename (θ : K →+* K) (s : ℕ) (A : Arr K[X]) (z w : Entry Q) : Prop where
  det : A.det=1
  arc : Arc s s 0 A
  inter : A.map (frob θ)*z.mat=w.mat*A
  frame : tip s s 0 A*z.frame=w.frame
  line : Ray ((A.map (res Q)).act z.vec) w.vec

variable {z w : Entry Q} {A : Arr K[X]}

lemma Rename.up (r : Rename θ s A z w) (e : Side Q U θ σ ρ τ d) :
    Rename σ s (A.map (extPoly e.inc)) (embed e z) (embed e w) := by
  refine ⟨by rw [det_map,r.det,dswRoot_map_one],r.arc.map e.inc,?_,?_,?_⟩
  · simp only [embed,← e.poly.arr,← Arr.map_mul,r.inter]
  · simp only [embed,tip_map,← Arr.map_mul,r.frame]
  have h := r.line.map e.rem
  rw [pair_act,e.entries] at h
  exact h

lemma Rename.down (v : Valid θ ρ H s n z) (e : Side Q U θ σ ρ τ d)
    (r : Rename σ s (A.map (extPoly e.inc)) (embed e z) (embed e w)) : Rename θ s A z w := by
  obtain ⟨hd,ha,he,hf,hl⟩ := r
  simp only [embed,det_map,tip_map,← e.poly.arr,← Arr.map_mul,← e.entries] at hd he hf hl
  have hi := Polynomial.map_injective e.inc e.inc.injective
  refine ⟨hi (hd.trans (Polynomial.map_one _).symm),(arc_map e.inc).mp ha,
    matrix_inj hi he,matrix_inj e.inc.injective hf,?_⟩
  rw [← pair_act] at hl
  have hu : IsUnit (A.map (res Q)).det := by
    rw [det_map,show A.det=1 from hi (hd.trans (Polynomial.map_one _).symm),dswRoot_map_one]
    exact isUnit_one
  exact hl.reflect e.inj (act_regular hu v.normal.prim)

lemma Rename.adjusted (r : Rename θ s A z w) : adjust (frob θ) A z.mat=w.mat := by
  rw [adjust,r.inter,mul_assoc,mul_adj,r.det,scalar_one,mul_one]

lemma Rename.unit (r : Rename θ s A z w) : IsUnit (A.map (res Q)).det := by
  rw [det_map,r.det,dswRoot_map_one];exact isUnit_one

end DSWBlock.Cover

end

end zCoverRename

section zCoverFree

/-! Freeness of changes of basis with fixed leading frame at a nontriangular return. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
variable {ρ : AdjoinRoot Q →+* AdjoinRoot Q} {τ : AdjoinRoot U →+* AdjoinRoot U}
  {e : Side Q U θ σ ρ τ d}

variable {z v w : Entry Q} {A B : Arr K[X]}

lemma Rename.unique (a : Rename θ s A z w) (b : Rename θ s B z w)
    (hg : z.frame.det=1) (hc : z.mat.c≠0) : A=B := by
  have he : tip s s 0 A = tip s s 0 B :=
    Arr.mul_cancel _ _ (by rw [hg]; exact one_ne_zero) (a.frame.trans b.frame.symm)
  rcases Nat.eq_zero_or_pos s with rfl|hs
  · exact (small_constant a.arc.toShape).trans
      ((congrArg (fun L => Arr.map L Polynomial.C) he).trans (small_constant b.arc.toShape).symm)
  have ha : A.a=B.a := by
    have hh := congrArg Arr.a he
    simp [tip,edge,rim] at hh
    exact (constant_slot a.arc.a).trans ((congrArg Polynomial.C hh).trans
      (constant_slot b.arc.a).symm)
  have hd : A.d=B.d := by
    have hh := congrArg Arr.d he
    simp [tip,edge,rim] at hh
    exact (constant_slot a.arc.d).trans ((congrArg Polynomial.C hh).trans
      (constant_slot b.arc.d).symm)
  have hh : A.c=B.c := (a.arc.c.resolve_right (by omega)).trans
    (b.arc.c.resolve_right (by omega)).symm
  have hu := congrArg Arr.a a.inter
  have hv := congrArg Arr.a b.inter
  simp only [mul_a,Arr.map,ha,hh] at hu hv
  have hf := add_left_cancel (hu.trans hv.symm)
  exact Arr.ext ha (frob_inj θ (mul_right_cancel₀ hc hf)) hh hd

lemma Rename.functional (a : Rename θ s A z w) (b : Rename θ s A z v)
    (hw : Pivot w.vec) (hv : Pivot v.vec) : w=v := by
  have he := a.adjusted.symm.trans b.adjusted
  have hf := a.frame.symm.trans b.frame
  have hg := ((a.line.symm hw.prim).trans b.line).unique hw hv
  cases w; cases v; congr

end DSWBlock.Cover

end

end zCoverFree

section zCoverOrbitPoint

/-! Every determinant-one automorphism gives another eligible framed tuple. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}
variable {ρ : AdjoinRoot Q →+* AdjoinRoot Q} {τ : AdjoinRoot U →+* AdjoinRoot U}
  {e : Side Q U θ σ ρ τ d}

variable {z w : Entry Q} {A : Arr K[X]}

lemma arc_auto_adj (ha : Arc s s 0 A) (hd : A.det=1) : Arc s s 0 A.adj := by
  have h := ha.adjoint
  rwa [hd,natDegree_one,Nat.zero_sub] at h

lemma Rename.valid (v : Valid θ ρ H s n z) (r : Rename θ s A z w) (hw : Pivot w.vec)
    (hr : Honors (res Q) (frob θ) ρ) : Valid θ ρ H s n w := by
  have ht := (r.arc.map θ).toShape
  have hb : Bound s s n w.mat := by
    rw [← r.adjusted,adjust]
    have h := bound_mul (bound_mul ht v.bound) (arc_auto_adj r.arc r.det).toShape
    rwa [zero_add,add_zero] at h
  have hm := r.inter
  have hf : tip s s 0 (A.map (frob θ))*tip s s n z.mat=tip s s n w.mat*tip s s 0 A := by
    rw [← tip_mul ht v.bound,← tip_mul hb r.arc.toShape,hm,zero_add,add_zero]
  refine ⟨by rw [← r.adjusted,adjust_det _ r.det,v.det],hb,?_,?_,hw,?_⟩
  · rw [← r.frame,det_mul,r.arc.head,r.det,leadingCoeff_one,v.frame,one_mul]
  · rw [← r.frame,← mul_assoc,← hf,mul_assoc,v.leading,tip_map,Arr.map_mul]
  apply Route.transfer _ hw.prim r.line
  have he := congrArg (fun M => Arr.map M (res Q)) hm.symm
  rw [Arr.map_mul,Arr.map_mul,hr.arr] at he
  rw [Route,pair_act,← act_mul,he,act_mul]
  exact Ray.act v.line _

lemma Valid.renamed [IsArtinianRing (AdjoinRoot Q)] (v : Valid θ ρ H s n z)
    (ha : Arc s s 0 A) (hd : A.det=1) (hr : Honors (res Q) (frob θ) ρ) :
    ∃ w : Entry Q, Valid θ ρ H s n w ∧ Rename θ s A z w := by
  have hu : IsUnit (A.map (res Q)).det := by rw [det_map,hd,dswRoot_map_one];exact isUnit_one
  obtain ⟨x,hx,h⟩ := represent (act_regular hu v.normal.prim)
  let w : Entry Q := ⟨adjust (frob θ) A z.mat,tip s s 0 A*z.frame,x⟩
  have r : Rename θ s A z w := ⟨hd,ha,(adjust_mul _ hd _).symm,rfl,h⟩
  exact ⟨w,r.valid v hx hr,r⟩

end DSWBlock.Cover

end

end zCoverOrbitPoint
