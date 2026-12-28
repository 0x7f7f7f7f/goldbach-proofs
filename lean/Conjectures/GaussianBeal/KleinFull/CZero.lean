import Conjectures.GaussianBeal.KleinFull.Field
import Conjectures.GaussianBeal.KleinFull.CZeroScan
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace GKlein.CZero
open OAI.NumberTheory.Beal.Edwards
open GKlein.Ed

private lemma asFrac (x y : G) (hy : y ≠ 0) :
    ∃ B D : G, IsCoprime D B ∧ D ≠ 0 ∧ x*D=y*B := by
  let r := EuclideanDomain.gcd y x
  obtain ⟨D,hD⟩ := EuclideanDomain.gcd_dvd_left y x
  obtain ⟨B,hB⟩ := EuclideanDomain.gcd_dvd_right y x
  change y = r*D at hD
  change x = r*B at hB
  have h : r*D ≠ 0 := by rw [← hD]; exact hy
  refine ⟨B,D,?_,right_ne_zero_of_mul h,?_⟩
  · refine ⟨EuclideanDomain.gcdA y x,EuclideanDomain.gcdB y x,?_⟩
    apply mul_left_cancel₀ (left_ne_zero_of_mul h)
    have he : r = y * EuclideanDomain.gcdA y x + x * EuclideanDomain.gcdB y x :=
      EuclideanDomain.gcd_eq_gcd_ab y x
    change y = r*D at hD
    change x = r*B at hB
    linear_combination -he - EuclideanDomain.gcdA y x * hD - EuclideanDomain.gcdB y x * hB
  · linear_combination D * hB - B * hD

/- The sixth slot gives 42w integral. Completing the square in the
   eleventh gives 11w integral. Their Bezout combination gives w integral. -/
private lemma integralW (t c₆ c₁₁ : G) (w : ℂ)
    (h₆ : (c₆:ℂ)=42*w-144)
    (h₁₁ : (t:ℂ)*(c₁₁:ℂ)=11*w^2-9504*w-20736) :
    ∃ u : G, (u:ℂ)=w := by
  let v := c₆ + 144
  have hv : (v:ℂ) = 42*w := by
    simp only [v,map_add,map_ofNat,h₆]
    ring
  have hd : (42:G)^2 ∣ (11*v-42*4752)^2 := by
    refine ⟨11*(t*c₁₁+20736)+4752^2,?_⟩
    apply GaussianInt.toComplex_injective
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,hv,h₁₁]
    ring
  have he := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp hd
  obtain ⟨a,ha⟩ := he
  have e : (42:G) ∣ v := by
    refine ⟨23*(a+4752)-6*v,?_⟩
    linear_combination 23*ha
  obtain ⟨u,hu⟩ := e
  refine ⟨u,?_⟩
  apply mul_left_cancel₀ (by norm_num : (42:ℂ)≠0)
  rw [← hv,hu,map_mul,map_ofNat]

private theorem denominator {t c₆ c₁₁ B D : G} {s : ℂ} (hd : IsCoprime D B)
    (hs : s*(D:ℂ)=(B:ℂ))
    (h₆ : (c₆:ℂ)=42*(t*s^5)-144)
    (h₁₁ : (t:ℂ)*(c₁₁:ℂ)=11*(t*s^5)^2-9504*(t*s^5)-20736)
    (hn : D≠0) :
    ∃ T : G, t=T*D^5 ∧ T ∣ 20736 := by
  obtain ⟨u,hu⟩ := integralW t c₆ c₁₁ _ h₆ h₁₁
  have he : t*B^5 = D^5*u := by
    apply GaussianInt.toComplex_injective
    simp only [map_mul,map_pow,hu,← hs]
    ring
  have hh : D^5 ∣ t := hd.pow.dvd_of_dvd_mul_right (show D^5 ∣ t*B^5 from ⟨u,he⟩)
  obtain ⟨T,ht⟩ := hh
  have e : u=T*B^5 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hn)
    rw [← he,ht,mul_assoc]
  have hf : t*c₁₁=11*u^2-9504*u-20736 := by
    apply GaussianInt.toComplex_injective
    simp only [map_mul,map_pow,map_sub,map_ofNat,hu,h₁₁]
  rw [ht,e] at hf
  refine ⟨T,ht.trans (mul_comm _ _),11*T*B^10-9504*B^5-D^5*c₁₁,?_⟩
  linear_combination hf

private lemma noCommon {P Q : Point} (hd : det P Q=1) (hz : Z P=0) (hy : Y P=0) : False := by
  let A := P.u^10 + 11*P.u^5*P.v^5-P.v^10
  have he : (-1728:ℂ)*(P.u*P.v*A)=0 := by
    rw [← hz]
    dsimp only [A,Z]
    ring
  have hf : (-20736:ℂ)*(A^2-250*P.u^5*P.v^5*A+3125*P.u^10*P.v^10)=0 := by
    rw [← hy]
    dsimp only [A,Y]
    ring
  have h : P.u=0 ∨ P.v=0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num)) with h|h
    · exact mul_eq_zero.mp h
    · simpa [h] using hf
  rcases h with h|h
  · have h' : P.v=0 := by simpa [Y,h] using hy
    simp [det,h,h'] at hd
  · have h' : P.u=0 := by simpa [Y,h] using hy
    simp [det,h,h'] at hd

/- After a shear cancelling slot two, exactly three slots survive. -/
private noncomputable def simple (t : ℂ) : Form ℂ :=
  ⟨0,t,0,0,0,0,-144,0,0,0,0,-20736/t,0⟩

set_option maxHeartbeats 4000000 in
private lemma simpleScale (t : ℂ) (ht : t≠0) :
    (simple t).scale (2 * -(t^2)) = (chartY (t^3) (-(t^2)) 0).scale 2 := by
  refine Form.ext fun i => ?_
  cases i <;> simp only [Form.get, simple, Form.scale, chartY, nsmul_eq_mul, Nat.cast_ofNat]
    <;> field_simp <;> ring

private lemma scaleEq {a : ℂ} {f g : Form ℂ} (ha : a≠0) (h : f.scale a=g.scale a) :
    f=g := by
  refine Form.ext fun i => ?_
  have e := congrArg (fun v : Form ℂ => v.get i) h
  simp only [Form.get_scale] at e
  exact mul_left_cancel₀ (pow_ne_zero _ ha) e

private lemma chart {P Q : Point} {t : ℂ} (hd : det P Q=1) (hz : Z P=0)
    (h1 : polarCoeff1 P Q=t) :
    Y P= -(t^2) ∧ t≠0 ∧ X P=t^3 := by
  have e : Y P= -(t^2) := by simpa [hd,hz,h1] using hessian P Q
  refine ⟨e,fun ht => noCommon hd hz (by simp [e,ht]),?_⟩
  have he := jacobian P Q
  rw [hz,h1,hd,e] at he
  linear_combination he / 2

private lemma basis {P Q : Point} {t s : ℂ} (hd : det P Q=1) (hz : Z P=0)
    (h1 : polarCoeff1 P Q=t) (h2 : polarCoeff2 P Q=2*t*s) :
    ∃ B : Point, det P B=1 ∧ polar P B = simple t ∧ Q=add B (dil s P) := by
  obtain ⟨ey,ht,ex⟩ := chart hd hz h1
  let B := add Q (dil (-s) P)
  have hd' : det P B=1 := by
    rw [← hd]; simp only [B,det,add,dil];ring
  have hc : polarCoeff2 P B=0 := by
    have e := congrArg Form.a2 (shear_polar P Q (-s))
    change polarCoeff2 P B = polarCoeff2 P Q + -s*((2:ℕ) • polarCoeff1 P Q + -s*Z P) at e
    rw [h1,h2,hz,nsmul_eq_mul] at e
    push_cast at e
    linear_combination e
  have hb := recoverY P B (by rw [hd',one_pow])
  rw [hd',one_mul,hz,hc,zero_mul,mul_zero,sub_zero,ex,ey] at hb
  have hs : (polar P B).scale (2 * -(t^2)) = (simple t).scale (2 * -(t^2)) := by
    rw [hb,simpleScale _ ht]
    refine Form.ext fun i => ?_
    cases i <;> simp [Form.get,Form.shear]
  refine ⟨B,hd',scaleEq (by simp [ht]) hs,?_⟩
  apply Point.ext <;> simp only [B,add,dil] <;> ring

private lemma slots {P Q : Point} (hd : det P Q=1) (hz : Z P=0) (hi : Integral P Q) :
    ∃ (t T A D : G) (s : ℂ) (B : Point),
      t ≠ 0 ∧ D ≠ 0 ∧ t=T*D^5 ∧ T ∣ 20736 ∧ s*D=A ∧
      Y P= -((t:ℂ)^2) ∧ det P B=1 ∧ polar P B=simple t ∧ Q=add B (dil s P) := by
  obtain ⟨f,hf⟩ := hi
  have h1 : polarCoeff1 P Q=(f.a1:ℂ) := (congrArg Form.a1 hf).symm
  have h2 : polarCoeff2 P Q=(f.a2:ℂ) := (congrArg Form.a2 hf).symm
  obtain ⟨ey,ht,_⟩ := chart hd hz h1
  have ht' : f.a1 ≠ 0 := fun e => ht (by rw [e,map_zero])
  obtain ⟨A,D,hco,hn,hAD⟩ := asFrac f.a2 (2*f.a1) (mul_ne_zero (by decide) ht')
  have hdn : (D:ℂ)≠0 := fun e => hn (GaussianInt.toComplex_injective (by rw [map_zero];exact e))
  let s := (A:ℂ)/D
  have hs : s*D=A := div_mul_cancel₀ _ hdn
  have hp : polarCoeff2 P Q = 2*(f.a1:ℂ)*s := by
    apply mul_right_cancel₀ hdn
    rw [h2,mul_assoc,hs]
    simpa only [map_mul,map_ofNat] using congrArg GaussianInt.toComplex hAD
  obtain ⟨B,hb,hv,hq⟩ := basis hd hz h1 hp
  have he : f.map GaussianInt.toComplex = (simple f.a1).shear s := by
    rw [hf,hq,shear_polar,hv]
  have e6 : (f.a6:ℂ)=42*(f.a1*s^5)-144 := by
    have e := congrArg Form.a6 he
    simp only [Form.map,Form.shear,simple,nsmul_eq_mul,Nat.cast_ofNat] at e
    linear_combination e
  have e11 : (f.a1:ℂ)*(f.a11:ℂ)=11*(f.a1*s^5)^2-9504*(f.a1*s^5)-20736 := by
    have e := congrArg Form.a11 he
    simp only [Form.map,Form.shear,simple,nsmul_eq_mul,Nat.cast_ofNat] at e
    rw [e]
    field_simp
    ring
  obtain ⟨T,hT,hdiv⟩ := denominator hco hs e6 e11 hn
  exact ⟨f.a1,T,A,D,s,B,ht',hn,hT,hdiv,hs,ey,hb,hv,hq⟩
private noncomputable def H (k l : ℂ) : ℂ :=
  k^4 + 228*k^3*l + 494*k^2*l^2 - 228*k*l^3 + l^4

private noncomputable def F (k l : ℂ) : ℂ := k^2-11*k*l-l^2

set_option maxHeartbeats 4000000 in
private lemma identityJ (k l : ℂ) :
    (jac k l)^2 = (H k l)^3-1728*k*l*(F k l)^5 := by
  unfold jac H F
  ring

set_option maxHeartbeats 8000000 in
private lemma eval_simple {P B : Point} (t m n : ℂ)
    (ht : t≠0) (hd : det P B=1) (h : polar P B=simple t) :
    t*Z (add (dil m P) (dil n B))=12*m*n*F (t*m^5) (144*n^5) ∧
    t^2*Y (add (dil m P) (dil n B))= -H (t*m^5) (144*n^5) := by
  have hv := eval_polar P B m n
  rw [h,hd,one_pow,mul_one] at hv
  have hz : Z (add (dil m P) (dil n B))=(GKlein.Ed.eval (simple t) m n).1 :=
    (congrArg Prod.fst hv).symm
  have hy : Y (add (dil m P) (dil n B))=(GKlein.Ed.eval (simple t) m n).2 :=
    (congrArg Prod.snd hv).symm
  rw [hz,hy]
  simp only [GKlein.Ed.eval, GKlein.Ed.hor10, simple, F, H, nsmul_eq_mul,
    Nat.cast_ofNat, mul_zero, zero_mul, add_zero, zero_add]
  constructor <;> field_simp <;> ring

/- Write the shear parameter as A/D in lowest terms, t = T D^5 and
   M = D m + n A. Clearing the denominators leaves K = T M^5 and L = 144 n^5. -/
private lemma reduce_forms {P B R : Point} (T D m n η : ℂ)
    (ht : T*D^5≠0) (hn : D≠0) (hd : det P B=1) (h : polar P B=simple (T*D^5))
    (he : dil D (dil η R)=add (dil m P) (dil (D*n) B)) :
    T*D^6*η^12*Z R=12*m*n*F (T*m^5) (144*n^5) ∧
    T^2*D^10*η^20*Y R= -H (T*m^5) (144*n^5) := by
  obtain ⟨hz,hy⟩ := eval_simple _ m (D*n) ht hd h
  rw [← he,Z_dil,Z_dil] at hz
  rw [← he,Y_dil,Y_dil] at hy
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 11 hn)
    unfold F at hz ⊢
    linear_combination hz
  · apply mul_left_cancel₀ (pow_ne_zero 20 hn)
    unfold H at hy ⊢
    linear_combination hy

private lemma jac_value {T D m n η : ℂ} {R : Point}
    (hz : T*D^6*η^12*Z R=12*m*n*F (T*m^5) (144*n^5))
    (hy : T^2*D^10*η^20*Y R= -H (T*m^5) (144*n^5)) :
    ∃ e : G, e^4=1 ∧ jac (T*m^5) (144*n^5) = (e:ℂ)*T^3*D^15*η^30*X R := by
  have hsq : jac (T*m^5) (144*n^5) ^ 2 = (T^3*D^15*η^30*X R)^2 := by
    rw [identityJ, ← neg_eq_iff_eq_neg.mpr hy]
    have hw : 1728*(T*m^5)*(144*n^5)*F (T*m^5) (144*n^5)^5 =
        T*(12*m*n*F (T*m^5) (144*n^5))^5 := by ring
    rw [hw, ← hz]
    linear_combination -T^6*D^30*η^60*syzygy R
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h|h
  · exact ⟨1,by decide,by simpa using h⟩
  · refine ⟨-1,by decide,?_⟩
    rw [h,map_neg,map_one]
    ring

private lemma cast_size (z : G) : (size z : ℝ) = ‖(z:ℂ)‖^2 := by
  have h : (z.norm : ℝ) = ‖(z:ℂ)‖^2 := by
    rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
  rw [size,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,h,abs_of_nonneg (sq_nonneg _)]

private lemma atLeast {z : G} (hn : z ≠ 0) : 1 ≤ ‖(z:ℂ)‖ := by
  have e : (1:ℝ) ≤ size z := by exact_mod_cast size_pos hn
  rw [cast_size] at e
  nlinarith only [e,norm_nonneg (z:ℂ)]

/- If K were large then the leading term would dominate both other terms
   of F. The upper bound for Z at the original point rules this out. -/
private lemma lowF {k l : ℂ} (hk : 120000 ≤ ‖k‖) (hl : ‖l‖ ≤ 8100) :
    3600000000 ≤ ‖F k l‖ := by
  have h : ‖k‖^2 ≤ ‖F k l‖ + 11*‖k‖*‖l‖ + ‖l‖^2 := by
    have he : k^2=F k l+11*k*l+l^2 := by unfold F;ring
    calc
      ‖k‖^2 = ‖k^2‖ := (Complex.norm_pow _ _).symm
      _ = ‖F k l+11*k*l+l^2‖ := congrArg _ he
      _ ≤ ‖F k l+11*k*l‖ + ‖l^2‖ := norm_add_le _ _
      _ ≤ ‖F k l‖ + ‖11*k*l‖ + ‖l^2‖ := add_le_add_left (norm_add_le _ _) _
      _ = _ := by rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_pow,Complex.norm_ofNat]
  have h1 := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk)
  have h2 := mul_nonneg (norm_nonneg k) (sub_nonneg.mpr hl)
  have h3 := sq_le_sq.mpr (by simpa using hl : |‖l‖| ≤ |(8100:ℝ)|)
  linarith only [h,h1,h2,h3,hk]

private lemma smallL {n : G} (hn : size n ≤ 7) (hn' : n≠0) :
    ‖144*(n:ℂ)^5‖ ≤ 8100 := by
  have ha : (size n:ℝ) ≤ 5 := by exact_mod_cast size_n hn hn'
  rw [cast_size] at ha
  have hb : ‖(n:ℂ)‖ ≤ 9/4 := by nlinarith only [ha]
  rw [Complex.norm_mul,Complex.norm_pow,show ‖(144:ℂ)‖=(144:ℝ) from Complex.norm_ofNat 144,
    show ‖(n:ℂ)‖^5 = (‖(n:ℂ)‖^2)^2*‖(n:ℂ)‖ by ring]
  calc
    (144:ℝ)*((‖(n:ℂ)‖^2)^2*‖(n:ℂ)‖) ≤ (144:ℝ)*(5^2*(9/4)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) ha 2) hb (norm_nonneg _) (by norm_num))
        (by norm_num)
    _ = (8100:ℝ) := by norm_num

private lemma bound {T D m n : G} {η : ℂ} {R : Point}
    (ht : T≠0) (hm : m≠0) (hn : n≠0) (h₁ : size n ≤ 7)
    (h₂ : ‖((T*D^5:G):ℂ)‖^2 ≤ 63000)
    (he : η^2=1 ∨ η^2=(dy:ℂ))
    (hr : ‖Z R‖ ≤ 5015625)
    (hz : (T:ℂ)*D^6*η^12*Z R=12*(m:ℂ)*n*F ((T:ℂ)*m^5) (144*(n:ℂ)^5)) :
    size (T*m^5) ≤ 14400000000 := by
  have ha : ‖(T:ℂ)‖*‖(D:ℂ)‖^5 ≤ 251 := by
    rw [map_mul,map_pow,Complex.norm_mul,Complex.norm_pow] at h₂
    nlinarith only [h₂]
  have hb : ‖(D:ℂ)‖ ≤ 4 := by
    by_contra! e
    have h := mul_le_mul (atLeast ht) (pow_le_pow_left₀ (by norm_num) e.le 5)
      (by norm_num) (norm_nonneg _)
    linarith only [h,ha]
  have hη : ‖η^12‖ ≤ 8 := by
    rw [show 12=2*6 by decide,pow_mul]
    rcases he with h|h
    · rw [h,one_pow,show ‖(1:ℂ)‖=1 by simpa using Complex.norm_natCast 1];norm_num
    · rw [h,Complex.norm_pow,show ‖(dy:ℂ)‖^6=(‖(dy:ℂ)‖^2)^3 by ring,← cast_size,
        show size dy=2 by decide]
      norm_num
  let k := (T:ℂ)*(m:ℂ)^5
  let l := 144*(n:ℂ)^5
  have hu : ‖(T:ℂ)*(D:ℂ)^6*η^12*Z R‖ ≤ 251*4*8*5015625 := by
    rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_mul,Complex.norm_pow,pow_succ _ 5,← mul_assoc]
    gcongr
  have hk : ‖k‖ ≤ 120000 := by
    by_contra! he'
    have hF := lowF he'.le (smallL h₁ hn)
    have h : 12*1*1*3600000000 ≤ ‖12*(m:ℂ)*n*F k l‖ := by
      rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_mul,show ‖(12:ℂ)‖=(12:ℝ) from Complex.norm_ofNat 12]
      have h₃ := atLeast hm
      have h₄ := atLeast hn
      gcongr
    rw [hz] at hu
    change ‖12*(m:ℂ)*n*F k l‖ ≤ _ at hu
    linarith only [h,hu]
  have h : (size (T*m^5):ℝ) ≤ 14400000000 := by
    rw [cast_size,map_mul,map_pow]
    change ‖k‖^2 ≤ _
    nlinarith only [hk,norm_nonneg k]
  exact_mod_cast h

private lemma cast_nonzero {x : G} (hx : x≠0) : (x:ℂ)≠0 :=
  fun e => hx (GaussianInt.toComplex_injective (by rw [map_zero];exact e))

private lemma signed {η : ℂ} (he : η^2=1 ∨ η^2=(dy:ℂ)) :
    ∃ d : G, (d=1 ∨ d=dy) ∧ η^2=(d:ℂ) ∧ d≠0 ∧ η≠0 := by
  obtain ⟨d,h₁,h₂⟩ : ∃ d : G, (d=1 ∨ d=dy) ∧ η^2=(d:ℂ) := by
    rcases he with h|h
    · exact ⟨1,.inl rfl,by rw [h,map_one]⟩
    · exact ⟨dy,.inr rfl,h⟩
  have h₃ : d≠0 := by rcases h₁ with rfl|rfl <;> decide
  exact ⟨d,h₁,h₂,h₃,fun e => cast_nonzero h₃ (by rw [← h₂,e,zero_pow (by decide : 2≠0)])⟩

set_option maxHeartbeats 4000000 in
theorem close {P Q R : Point} (hd : det P Q = 1) (hi : Integral P Q)
    (_hp : len P ≤ 11/10) (_hr : len R ≤ 5) (hz : Z P = 0)
    {m n : G} {η : ℂ} (he : η^2=1 ∨ η^2=(dy:ℂ))
    (hm : dil η R = add (dil (m:ℂ) P) (dil (n:ℂ) Q))
    (hn : size n ≤ 7) (hy : ‖Y P‖ ≤ 63000) (_hx : ‖X P‖ ≤ 63000^2)
    (hZ : ‖Z R‖ ≤ 5015625)
    {a b c : G} (_ha : 2 ≤ size a) (hb : 2 ≤ size b) (hc : 2 ≤ size c)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (_hbc : IsCoprime b c)
    (_ea : Y R = (a:ℂ)) (eb : X R = (b:ℂ)^2) (ec : Z R = -(c:ℂ)) : False := by
  obtain ⟨t,T,A,D,s,B,ht,hD,htd,hdiv,hs,ey,hb₀,hv,hq⟩ := slots hd hz hi
  have hT : T≠0 := left_ne_zero_of_mul (show T*D^5≠0 by rw [← htd];exact ht)
  have ht₁ : (T:ℂ)*D^5≠0 := mul_ne_zero (cast_nonzero hT) (pow_ne_zero 5 (cast_nonzero hD))
  rw [htd,map_mul,map_pow] at hv
  rw [ey,htd,norm_neg,Complex.norm_pow] at hy
  have nt : size (T*D^5) ≤ 63000 := by
    have h : (size (T*D^5):ℝ) ≤ 63000 := by rw [cast_size];exact hy
    exact_mod_cast h
  let M := D*m+n*A
  have e : dil (D:ℂ) (dil η R)=add (dil (M:ℂ) P) (dil ((D:ℂ)*n) B) := by
    rw [hm,hq]
    apply Point.ext <;> simp only [dil,add,M,map_add,map_mul,← hs] <;> ring
  obtain ⟨ez,ev⟩ := reduce_forms (T:ℂ) D M n η ht₁ (cast_nonzero hD) hb₀ hv e
  obtain ⟨d,hd₀,hη,h₀,hη₀⟩ := signed he
  have hc₀ : c≠0 := by intro hc';rw [hc'] at hc;exact (by decide : ¬ 2 ≤ size 0) hc
  have hb₁ : b≠0 := by intro hb';rw [hb'] at hb;exact (by decide : ¬ 2 ≤ size 0) hb
  have he₀ : (T:ℂ)*D^6*η^12*Z R≠0 := by
    rw [ec]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (cast_nonzero hT)
      (pow_ne_zero _ (cast_nonzero hD))) (pow_ne_zero _ hη₀)) (neg_ne_zero.mpr (cast_nonzero hc₀))
  have hm₀ : M≠0 := by
    intro hm₀
    apply he₀
    rw [ez,hm₀,map_zero,mul_zero,zero_mul,zero_mul]
  have hn₀ : n≠0 := by
    intro hn₀
    apply he₀
    rw [ez,hn₀,map_zero,mul_zero,zero_mul]
  have hbound := bound hT hm₀ hn₀ hn hy he hZ ez
  obtain ⟨u,hu,hw⟩ := jac_value ez ev
  have hw' : jac (T*M^5) (144*n^5)=u*T^3*D^15*d^15*b^2 := by
    apply GaussianInt.toComplex_injective
    rw [eb,show 30=2*15 by decide,pow_mul η,hη] at hw
    simpa only [jac,map_mul,map_pow,map_ofNat,map_add,map_sub] using hw
  have hu₀ : u≠0 := by intro ee;rw [ee] at hu;exact (by decide : (0:G)^4≠1) hu
  have hw₀ : jac (T*M^5) (144*n^5)≠0 := by
    rw [hw']
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu₀ (pow_ne_zero 3 hT))
      (pow_ne_zero _ hD)) (pow_ne_zero _ h₀)) (pow_ne_zero _ hb₁)
  refine reject (z:=T^2*D^7*d^7*b) hd₀ hu hdiv nt hT hD hn hn₀ hm₀ hbound hw₀ ?_
  rw [hw']
  ring

end GKlein.CZero
