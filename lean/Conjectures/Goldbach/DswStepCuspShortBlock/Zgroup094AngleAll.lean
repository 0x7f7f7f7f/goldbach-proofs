import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup073MeanSpace
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup078OrbitField

section zAngleAll

/-! A single square-root angle bound at split levels, with arbitrary constants depending on the original modulus, suffices. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {E F : Type} [Field E] [Fintype E] [Field F] [Fintype F] {κ : K →+* E}

def ExtensionAngle (V : K[X]) : Prop :=
  ∃ c : ℝ, 1≤c ∧ ∀ n : ℕ, ∃ d ≥ n, ∃ (E : Type) (_ : Field E) (_ : Fintype E) (κ : K →+* E),
    Fintype.card E=Fintype.card K^d ∧
      ∀ [Fintype (AdjoinRoot (V.map κ))], Angle (triple (res (V.map κ))) (meanOrbit _) c

def AllAngles : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ V : K[X], V.Monic → X ∣ V → ExtensionAngle V

def SplitAngles : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 1≤c ∧ ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ V : K[X], V.Monic → X ∣ V → V.natDegree=r → V.Splits →
      ∀ [Fintype (AdjoinRoot V)], Angle (triple (res V)) (meanOrbit _) c

lemma ExtensionAngle.weak (h : ExtensionAngle V) : WeakExtensions V := by
  intro B hb
  obtain ⟨c,hc,hh⟩ := h
  have hp : 0<Real.sqrt (Fintype.card K:ℝ) := by positivity
  have hq := (one_lt_div hp).mpr hb
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*c+1) hq
  obtain ⟨d,hd,E,_,_,κ,he,ha⟩ := hh (n+2)
  refine ⟨d,by omega,E,_,_,κ,he,angleBase E c,angle_one E hc,?_,?_⟩
  have ht := hn.trans_le (pow_le_pow_right₀ hq.le (by omega : n≤d))
  rw [div_pow] at ht
  rw [angleBase,sqrt_card_pow he]
  exact (lt_div_iff₀ (pow_pos hp _)).mp ht
  intro _
  exact Angle.weak ha hc

theorem AllAngles.infinite (h : AllAngles) : AllInfinite := by
  apply AllWeak.infinite
  intro K _ _ ho V hm hx
  exact (h K ho V hm hx).weak

lemma SplitAngles.all (h : SplitAngles) : AllAngles := by
  intro K _ _ ho V hm hx
  obtain ⟨c,hc,ha⟩ := h V.natDegree
  refine ⟨c,hc,fun n => ?_⟩
  obtain ⟨d,hd,E,_,_,κ,he,hp,hs⟩ := split_large V ho n
  exact ⟨d,hd,E,_,_,κ,he,ha E hp _ (hm.map κ) (zero_map κ hx) (natDegree_map _) hs⟩

theorem SplitAngles.infinite (h : SplitAngles) : AllInfinite := h.all.infinite

end DSWBlock.Cover

end

end zAngleAll

section zOrbitTest

/-! Test an ordinary function on the determinant-one group instead of a function on triples. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec (Tri R)} {D : Arr K}
variable {f g : SL R → ℂ} {a b : K} {z₀ : Tri R × Tri R}

def RootFn (π : K[X] →+* R) (f : SL R → ℂ) : Prop :=
  (∑ g, f g)=0 ∧ (∀ h : SL K, ∀ g, f (send (π.comp C) h * g)=f g) ∧
    ∀ h, Central h → ∀ g, f (h*g)=f g

def rootSample (U : Vec (Tri R)) (z : Tri R × Tri R) (g : SL R) := U (twistAct g z)

omit [Fintype R] in
lemma base_zero_auto (h : SL K) : baseMatrix h ∈ autos K 0 0 :=
  mem_autos.mpr ⟨base_det h,base_bound h⟩

lemma rootSample_good (hu : Fixed (triple π) 0 U) (hm : U ∈ meanOrbit R)
    (z : Tri R × Tri R) : RootFn π (rootSample U z) := by
  refine ⟨meanOrbit_iff.mp hm z,fun h g => ?_,fun h hh g => ?_⟩
  · rw [rootSample,twist_mul]
    exact congrArg (fun F : Vec (Tri R) => F (twistAct g z)) (hu.hold _ (base_zero_auto h))
  obtain ⟨u,h⟩ := hh
  rw [rootSample,twist_mul,twistAct,h]
  have hs : (scalar (u:R)).map (diag R) = scalar (↑(unit3 u):Tri R) := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [scalar,unit3,Arr.map]
  rw [hs]
  unfold rootSample
  simpa only [Arr.act,scalar,zero_mul,add_zero,zero_add] using
    hu.regular.scale (unit3 u) (twistAct g z).1 (twistAct g z).2

end DSWBlock.Cover

end

end zOrbitTest

section zOrbitSlope

/-! A single orbit sum along the degree-one direction. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec (Tri R)} {D : Arr K}
variable {f g : SL R → ℂ} {a b : K} {z₀ : Tri R × Tri R}

def tilt (π : K[X] →+* R) (a : K) : SL R :=
  ⟨upper (π (C a*X)),det_upper _⟩

def scan (π : K[X] →+* R) (f : SL R → ℂ) (g : SL R) :=
  ∑ a : K, f (tilt π a * g)

def sweep (π : K[X] →+* R) (U : Vec (Tri R)) :=
  ∑ a : K, op (triple π) (upper (C a*X)) U

def ScanEstimate (π : K[X] →+* R) (c : ℝ) :=
  ∀ f, RootFn π f →
    (∑ g, ‖scan π f g‖^2) ≤ c^2*Fintype.card K*(∑ g, ‖f g‖^2)

omit [Fintype R] in
lemma scan_sample (π : K[X] →+* R) (U : Vec (Tri R)) (z : Tri R × Tri R) :
    scan π (rootSample U z)=rootSample (sweep π U) z := by
  funext g
  simp only [scan,rootSample,sweep,eval_sum,op,pull_eval,twist_mul]
  refine sum_congr rfl (fun a _ => ?_)
  have hh : (mat (tilt π a)).map (diag R)=(upper (C a*X)).map (triple π) := by
    (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [tilt,mat,upper,Arr.map,triple]
  rw [twistAct,hh]

omit [Fintype R] in
lemma slope_auto (a : K) : upper (C a*X) ∈ autos K 1 0 := by
  refine mem_autos.mpr ⟨det_upper _,?_⟩
  constructor <;> simp [Slot,upper]
  exact Or.inr (natDegree_mul_le.trans (by simp))

end DSWBlock.Cover

end

end zOrbitSlope

section zOrbitNorm

/-! Summing a group estimate over initial points gives the same norm estimate on the triple. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec (Tri R)} {D : Arr K}
variable {f g : SL R → ℂ} {a b : K} {z₀ : Tri R × Tri R}

omit [Fintype R] in
def twistEquiv (g : SL R) : Tri R × Tri R ≃ Tri R × Tri R where
  toFun := twistAct g
  invFun := twistAct g⁻¹
  left_inv z := by rw [← twist_mul,inv_mul_cancel,twist_one]
  right_inv z := by rw [← twist_mul,mul_inv_cancel,twist_one]

lemma sample_norm (U : Vec (Tri R)) :
    (∑ z, ∑ g, ‖rootSample U z g‖^2)=Fintype.card (SL R)*‖U‖^2 := by
  have he (g : SL R) : (∑ z, ‖rootSample U z g‖^2)=‖U‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (twistEquiv g) (fun z => ‖U z‖^2)
  rw [sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

lemma ScanEstimate.norm (h : ScanEstimate π c) (hc : 0≤c)
    (hu : Fixed (triple π) 0 U) (hm : U ∈ meanOrbit R) :
    ‖sweep π U‖ ≤ c*Real.sqrt (Fintype.card K:ℝ)*‖U‖ := by
  have hh := sum_le_sum (s:=univ) (fun z _ => h _ (rootSample_good hu hm z))
  simp_rw [scan_sample] at hh
  rw [sample_norm,← mul_sum,sample_norm,mul_left_comm] at hh
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact le_of_mul_le_mul_left hh (by positivity : (0:ℝ)<Fintype.card (SL R))

end DSWBlock.Cover

end

end zOrbitNorm

section zOrbitAngle

/-! The group estimate implies the corrected angle estimate by testing the degree-one direction. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec (Tri R)} {D : Arr K}
variable {f g : SL R → ℂ} {a b : K} {z₀ : Tri R × Tri R}

lemma sweep_inner (U : Vec (Tri R)) (hy : Fixed (triple π) 1 Y) :
    ⟪sweep π U,Y⟫_ℝ = Fintype.card K*⟪U,Y⟫_ℝ := by
  rw [sweep,sum_inner]
  have he (a : K) :
      ⟪op (triple π) (upper (C a*X)) U,Y⟫_ℝ = ⟪U,Y⟫_ℝ := by
    have hb : IsUnit (triple π (upper (C a*X)).det) := by simp
    rw [op_real (triple π) hb _ hy.regular.scale,hy.hold _ (adj_auto (slope_auto a))]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

theorem ScanEstimate.angle (h : ScanEstimate π c) (hc : 0≤c) :
    Angle (triple π) (meanOrbit _) c := by
  intro U Y hu hy hm _
  have ht := (real_inner_le_norm (sweep π U) Y).trans
    (mul_le_mul_of_nonneg_right (h.norm hc hu hm) (norm_nonneg _))
  rw [sweep_inner U hy] at ht
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<Real.sqrt (Fintype.card K:ℝ))
  rw [← mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  exact ht.trans_eq (by ring)

def SplitScans : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 1≤c ∧ ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ V : K[X], V.Monic → X ∣ V → V.natDegree=r → V.Splits →
      ∀ [Fintype (AdjoinRoot V)], ScanEstimate (res V) c

theorem SplitScans.angles (h : SplitScans) : SplitAngles := by
  intro r
  obtain ⟨c,hc,h⟩ := h r
  refine ⟨c,hc,?_⟩
  intro K _ _ ho V hm hx hr hs _
  exact (h K ho V hm hx hr hs).angle (zero_le_one.trans hc)

theorem SplitScans.infinite (h : SplitScans) : AllInfinite := h.angles.infinite

end DSWBlock.Cover

end

end zOrbitAngle

section zSlopePair

/-! Correlation on the determinant-one group and expansion of the square in the shear parameter. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec (Tri R)} {D : Arr K}
variable {f g : SL R → ℂ} {a b : K} {z₀ : Tri R × Tri R}

omit [Fintype K] [Fintype R] in
lemma tilt_add (π : K[X] →+* R) (a b : K) : tilt π (a+b)=tilt π a*tilt π b := by
  apply mat_ext
  rw [mat_mul];simp [tilt,mat,add_mul]

omit [Fintype K] [Fintype R] in
lemma tilt_zero (π : K[X] →+* R) : tilt π 0=1 := mat_ext (by rw [mat_one];simp [tilt,mat])

def corr (f : SL R → ℂ) (h : SL R) := ∑ g, ⟪f (h*g),f g⟫_ℝ

lemma corr_one (f : SL R → ℂ) : corr f 1=∑ g, ‖f g‖^2 := by
  simp [corr]

omit [Fintype K] in
lemma scan_corr (π : K[X] →+* R) (f : SL R → ℂ) (a b : K) :
    ∑ g, ⟪f (tilt π a*g),f (tilt π b*g)⟫_ℝ=corr f (tilt π (a-b)) := by
  apply Fintype.sum_equiv (Equiv.mulLeft (tilt π b))
  intro g
  simp only [Equiv.coe_mulLeft,← mul_assoc,← tilt_add,sub_add_cancel]

lemma scan_square (π : K[X] →+* R) (f : SL R → ℂ) :
    (∑ g, ‖scan π f g‖^2)=Fintype.card K*∑ a : K, corr f (tilt π a) := by
  have he (b : K) :
      ∑ a, corr f (tilt π (a-b))=∑ a, corr f (tilt π a) :=
    Equiv.sum_comp (Equiv.subRight b) (fun x => corr f (tilt π x))
  simp_rw [← real_inner_self_eq_norm_sq,scan,inner_sum,sum_inner]
  rw [sum_comm]
  simp_rw [show ∀ b : K, (∑ g, ∑ a, ⟪f (tilt π a*g),f (tilt π b*g)⟫_ℝ)=
      ∑ a, corr f (tilt π a) from fun b => by
        rw [sum_comm];simp_rw [scan_corr,he]]
  rw [sum_const,card_univ,nsmul_eq_mul]

end DSWBlock.Cover

end

end zSlopePair

section zSlopeLines

/-! The nilpotent cone is a disjoint union of punctured lines and the origin. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence Infinity
open scoped InnerProductSpace
variable {R : Type} [CommRing R] [Fintype R] {π : K[X] →+* R} {V : K[X]} {d : ℕ}
variable {c q x y z : ℝ} {F G : HeckeFamily K R} {U Y Z : Vec (Tri R)} {D : Arr K}
variable {f g : SL R → ℂ} {a b : K} {z₀ : Tri R × Tri R}

def infRay (a : K) : Arr K := ⟨0,a,0,0⟩
def affRay (x a : K) : Arr K := ⟨-x*a,x^2*a,-a,x*a⟩

lemma infRay_mem (a : K) : infRay a ∈ cone K := by
  unfold cone
  rw [mem_filter]
  simp [tr,det,infRay]

lemma affRay_mem (x a : K) : affRay x a ∈ cone K := by
  unfold cone
  rw [mem_filter]
  simp [tr,det,affRay]
  ring

lemma affRay_bij {N : Arr K} (h : N ∈ cone K) (hn : N.c≠0) :
    N=affRay (N.a/N.c) (-N.c) := by
  obtain ⟨ht,hd⟩ := (mem_filter.mp h).2
  rw [tr] at ht
  rw [det] at hd
  apply Arr.ext <;> simp only [affRay,neg_neg] <;> field_simp
  all_goals first | linear_combination -hd + N.a*ht | linear_combination ht

lemma infRay_bij {N : Arr K} (h : N ∈ cone K) (hn : N.c=0) : N=infRay N.b := by
  obtain ⟨ht,hd⟩ := (mem_filter.mp h).2
  rw [tr] at ht
  simp only [det,hn,mul_zero,sub_zero,mul_eq_zero] at hd
  apply Arr.ext <;> simp only [infRay,hn] <;> rcases hd with h|h <;> first | exact h | linear_combination ht-h

end DSWBlock.Cover

end

end zSlopeLines

section zAdjBasic

/-! Conjugation on all four entries over the coefficient ring. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {π : S →+* T} {ι : R →+* T} {τ : S →+* S} {ρ : T →+* T}
  {g : SL S} {u : SL T} {d : ℕ}

def conjugateBy (g : SL R) (A : Arr R) := mat g * A * mat g⁻¹

lemma conj_one (A : Arr R) : conjugateBy 1 A=A := by simp [conjugateBy]

lemma conj_mul (g h : SL R) (A : Arr R) :
    conjugateBy (g*h) A = conjugateBy g (conjugateBy h A) := by
  simp only [conjugateBy,mul_inv_rev,mat_mul,mul_assoc]

lemma conj_cancel (g : SL R) (A : Arr R) : conjugateBy g⁻¹ (conjugateBy g A) = A := by
  rw [←conj_mul,inv_mul_cancel,conj_one]

lemma conj_inj (g : SL R) : Function.Injective (conjugateBy g) :=
  Function.LeftInverse.injective (g:=conjugateBy g⁻¹) (conj_cancel g)

lemma conj_central {g : SL R} (hg : Central g) (A : Arr R) : conjugateBy g A=A := by
  obtain ⟨a,ha⟩ := hg
  rw [conjugateBy,ha,scalar_comm,←ha,mul_assoc,←mat_mul,mul_inv_cancel,mat_one,mul_one]

lemma conj_map (π : R →+* T) (g : SL R) (A : Arr R) :
    (conjugateBy g A).map π = conjugateBy (send π g) (A.map π) := by
  rw [conjugateBy,Arr.map_mul,Arr.map_mul,conjugateBy,←send_inv,mat_send,mat_send]

def commutants [Fintype S] (τ : S →+* S) (g : SL S) :=
  univ.filter fun A : Arr S => A.map τ = conjugateBy g A

lemma fixed_by_frame {A : Arr S} (hh : Honors π τ ρ)
    (hu : send ρ u=send π g*u) (ha : A.map τ=conjugateBy g A) :
    (conjugateBy u⁻¹ (A.map π)).map ρ=conjugateBy u⁻¹ (A.map π) := by
  rw [conj_map,←hh.arr,ha,conj_map,send_inv,hu,mul_inv_rev,conj_mul,conj_cancel]

end DSWBlock.Cover

end

end zAdjBasic

section zAdjBounds

/-! A frame bounds the number of semilinear fixed matrices and realizes the maximum for scalar norms. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {π : S →+* T} {ι : R →+* T} {τ : S →+* S} {ρ : T →+* T}
  {g : SL S} {u : SL T} {d : ℕ}

variable [Fintype R] [Fintype S]

lemma commutants_le (hf : FixedBy ι ρ) (hh : Honors π τ ρ) (hi : Function.Injective π)
    (hu : send ρ u=send π g*u) :
    #(commutants τ g) ≤ Fintype.card (Arr R) := by
  let F (A : Arr S) := conjugateBy u⁻¹ (A.map π)
  have hm (A : ↥(commutants τ g)) : ∃ B : Arr R, B.map ι = F A.val :=
    hf.matrix (fixed_by_frame hh hu (mem_filter.mp A.property).2)
  choose f h using hm
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective f (fun A B he => Subtype.ext (matrix_inj hi
    (conj_inj u⁻¹ ?_)))
  change F A.val = F B.val
  rw [←h A,he,h B]

omit [Fintype R] [Fintype S] in
lemma fixed_iterate {A : Arr T} (h : A.map ρ=A) (d : ℕ) : A.map (ρ^d) = A := by
  induction d with
  | zero => rw [pow_zero];rfl
  | succ d ih =>
    rw [pow_succ]
    have he : A.map (ρ^d * ρ) = (A.map ρ).map (ρ^d) := rfl
    rw [he,h,ih]

omit [Fintype R] [Fintype S] in
lemma commutant_lift (hf : FixedBy ι ρ) (hh : Honors π τ ρ) (hi : Function.Injective π)
    (ht : FixedBy π (ρ^d)) (hu : send ρ u=send π g*u)
    (hc : Central (frobProduct ρ d (send π g))) (B : Arr R) :
    ∃ A : Arr S, A.map π = conjugateBy u (B.map ι) ∧ A.map τ = conjugateBy g A := by
  have hp : (conjugateBy u (B.map ι)).map (ρ^d) = conjugateBy u (B.map ι) := by
    rw [conj_map,solution_product hu,fixed_iterate (hf.arr B),conj_mul,conj_central hc]
  obtain ⟨A,hA⟩ := ht.matrix hp
  refine ⟨A,hA,matrix_inj hi ?_⟩
  change (A.map τ).map π = (conjugateBy g A).map π
  rw [hh.arr,conj_map,hA,conj_map,hu,hf.arr,conj_mul]

lemma commutants_eq (hf : FixedBy ι ρ) (hh : Honors π τ ρ) (hi : Function.Injective π)
    (hj : Function.Injective ι) (ht : FixedBy π (ρ^d)) (hu : send ρ u=send π g*u)
    (hc : Central (frobProduct ρ d (send π g))) :
    #(commutants τ g) = Fintype.card (Arr R) := by
  apply le_antisymm (commutants_le hf hh hi hu)
  choose f he hs using commutant_lift hf hh hi ht hu hc
  let F : Arr R → ↥(commutants τ g) := fun B => ⟨f B,mem_filter.mpr ⟨mem_univ _,hs B⟩⟩
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective F fun A B h => matrix_inj hj (conj_inj u ?_)
  have h' : f A=f B := congrArg Subtype.val h
  rw [← he A,h',he]

end DSWBlock.Cover

end

end zAdjBounds

section zAdjOrder

/-! Conjugation counts on the nilpotent cone attain their maximum at scalar products. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {π : S →+* T} {ι : R →+* T} {τ : S →+* S} {ρ : T →+* T}
  {g : SL S} {u : SL T} {d : ℕ}
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
    {κ : K →+* E} {V : K[X]} {N : Arr E}

variable [Fintype (AdjoinRoot V)] [Fintype (AdjoinRoot (V.map κ))]

def influence (κ : K →+* E) (V : K[X]) [Fintype (AdjoinRoot (V.map κ))] (N : Arr E) :=
  #(commutants (residuePower κ V) (motion (V.map κ) N))

lemma influence_max (hm : V.Monic) (hx : X ∣ V) (hN : N ∈ cone E)
    (he : Fintype.card E=Fintype.card K^d) :
    influence κ V N ≤ Fintype.card (Arr (AdjoinRoot V)) ∧
      (ScalarAt (V.map κ) (orbit (frob (powerHom κ)) (straight N) d) →
        influence κ V N = Fintype.card (Arr (AdjoinRoot V))) := by
  obtain ⟨F,_,_,j,u,hu⟩ := Geometry.finite_solution κ hm hx hN
  obtain ⟨e,hi⟩ := upper_side κ j hm he
  have hh := e.commute
  rw [hi] at hh
  have hf := (finite_fixed (j.comp κ) (powerHom_apply (j.comp κ))).quotient hm
    (residuePower_honors (j.comp κ) V)
  have ha : send (residuePower (j.comp κ) V) u = send e.rem (motion (V.map κ) N)*u := by
    rw [motion_lift hh hN]
    apply mat_ext
    rw [mat_send,mat_mul,motion,mat_value _ (straight_det (cone_lift j hN))]
    exact hu.2.equation
  refine ⟨commutants_le hf e.quot e.inj ha,fun hc => ?_⟩
  apply commutants_eq hf e.quot e.inj (extend_inj _ _) e.periodic ha
  rw [motion_lift hh hN]
  exact (motion_period (κ:=κ) hm he j hN).2.mpr hc

def chart (p : E × E) := affRay p.1 (-p.2)

def vote (κ : K →+* E) (V : K[X]) [Fintype (AdjoinRoot (V.map κ))] (p : E × E) :=
  influence κ V (chart p)

lemma vote_bound (hm : V.Monic) (hx : X ∣ V) (p : E × E) :
    vote κ V p ≤ Fintype.card (Arr (AdjoinRoot V)) := by
  obtain ⟨d,_,he⟩ := Geometry.some_degree κ
  exact (influence_max (κ:=κ) hm hx (affRay_mem _ _) he).1

end DSWBlock.Cover

end

end zAdjOrder

section zMomIsolate

/-! Extracting one exponential coefficient by polynomial interpolation. -/
noncomputable section
open Finset Polynomial Filter
open scoped Classical
namespace DSWBlock.Moment
abbrev Series := ℕ → ℂ
variable {S T : Finset ℂ} {z : ℂ} {f : Series} {w : ℂ → ℝ} {q Q D : ℝ} {d : ℕ}

def Represents (S : Finset ℂ) (w : ℂ → ℝ) (f : Series) :=
  ∀ n : ℕ, 0<n → f n = ∑ z ∈ S, (w z : ℂ)*z^n

def readout (p : ℂ[X]) (d : ℕ) : Series →ₗ[ℂ] ℂ :=
  ∑ n ∈ p.support, p.coeff n • (LinearMap.proj (d+n))

lemma readout_apply (p : ℂ[X]) (d : ℕ) (f : Series) :
    readout p d f = ∑ n ∈ p.support, p.coeff n * f (d+n) := by
  rw [readout,LinearMap.sum_apply]
  rfl

lemma Represents.read (h : Represents S w f) (p : ℂ[X]) (hd : 0<d) :
    readout p d f = ∑ z ∈ S, (w z : ℂ)*z^d*p.eval z := by
  rw [readout_apply]
  trans ∑ n ∈ p.support, ∑ z ∈ S, p.coeff n * ((w z : ℂ) * z^(d+n))
  · exact sum_congr rfl (fun n _ => by rw [h _ (by omega),mul_sum])
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  rw [eval_eq_sum,Polynomial.sum_def,mul_sum]
  exact sum_congr rfl (fun n _ => by rw [pow_add];ring)

def probe (T : Finset ℂ) (z : ℂ) (d : ℕ) := readout (Lagrange.basis T id z) d

lemma Represents.probe_at (h : Represents S w f) (hs : S ⊆ T) (hz : z ∈ S)
    (hd : 0<d) : probe T z d f = w z*z^d := by
  rw [probe,h.read _ hd,sum_eq_single_of_mem z hz]
  · have he := Lagrange.eval_basis_self (v:=id) (Set.injOn_id _) (hs hz)
    exact (congrArg ((w z : ℂ)*z^d * ·) he).trans (mul_one _)
  intro y hy hn
  have he : (Lagrange.basis T id z).eval y=0 := Lagrange.eval_basis_of_ne hn.symm (hs hy)
  rw [he,mul_zero]

lemma Represents.probe_off (h : Represents S w f) (hs : S ⊆ T) (hz : z ∉ S)
    (hd : 0<d) : probe T z d f = 0 := by
  rw [probe,h.read _ hd]
  refine sum_eq_zero fun y hy => ?_
  have he : (Lagrange.basis T id z).eval y=0 :=
    Lagrange.eval_basis_of_ne (ne_of_mem_of_not_mem hy hz).symm (hs hy)
  rw [he,mul_zero]

end DSWBlock.Moment

end

end zMomIsolate

section zMomRange

/-! A finite-dimensional family has a single finite set of frequencies. -/
noncomputable section
open Finset Polynomial Filter
open scoped Classical
namespace DSWBlock.Moment
variable {S T : Finset ℂ} {z : ℂ} {f : Series} {w : ℂ → ℝ} {q Q D : ℝ} {d : ℕ}
variable {F : ℕ → Series} {A : ℕ → Finset ℂ} {M : ℕ → ℂ → ℝ}

def FiniteSpan (F : ℕ → Series) : Prop :=
  ∃ N : ℕ, ∀ L : Series →ₗ[ℂ] ℂ, (∀ l ∈ range N, L (F l)=0) → ∀ l, L (F l)=0

lemma finite_span {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : V →ₗ[ℂ] Series) (u : ℕ → V)
    (h : ∀ n, F n = P (u n)) : FiniteSpan F := by
  let B : ℕ →o Submodule ℂ V :=
    ⟨fun n => Submodule.span ℂ (u '' (range n : Set ℕ)),fun _ _ h =>
      Submodule.span_mono (Set.image_mono (Finset.range_mono h))⟩
  have hf : (⨆ n, B n).FG := IsNoetherian.noetherian _
  obtain ⟨N,hN⟩ := hf.stabilizes_of_iSup_eq B rfl
  refine ⟨N,fun L hL l => ?_⟩
  have he : B N ≤ LinearMap.ker (L.comp P) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m,hm,rfl⟩
    change L (P (u m))=0
    rw [←h m]
    exact hL m hm
  rw [h l]
  apply he
  rw [←hN]
  exact (le_iSup (fun i => B i) (l+1))
    (Submodule.subset_span (Set.mem_image_of_mem u (mem_range.mpr (Nat.lt_succ_self l))))

def Support (S : Finset ℂ) (w : ℂ → ℝ) := ∀ z ∈ S, z ≠ 0 ∧ w z ≠ 0

lemma common (hf : FiniteSpan F) (hm : ∀ l, Represents (A l) (M l) (F l))
    (ha : ∀ l, Support (A l) (M l)) : ∃ T : Finset ℂ, ∀ l, A l ⊆ T := by
  obtain ⟨N,hN⟩ := hf
  let T := (range N).biUnion A
  refine ⟨T,fun l z hz => ?_⟩
  by_contra he
  have hh := hN (probe (T ∪ A l) z 1) (fun j hj => (hm j).probe_off
    (fun y hy => mem_union_left _ (mem_biUnion.mpr ⟨j,hj,hy⟩))
    (fun hz => he (mem_biUnion.mpr ⟨j,hj,hz⟩)) one_pos) l
  rw [(hm l).probe_at subset_union_right hz one_pos,pow_one] at hh
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ha l z hz).2) (ha l z hz).1 hh

end DSWBlock.Moment

end

end zMomRange
