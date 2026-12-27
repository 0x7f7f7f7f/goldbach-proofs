import Mathlib
import Conjectures.GaussianBeal.QuarticThirteen.CQExtra
import Conjectures.GaussianBeal.QuarticThirteen.CQEstimates
namespace QuarticOdd

variable {k0 : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem slimQ {d u v z : ℝ} (hd : 0<d) (hz : 0≤z)
    (hl : (u^2+v^2)^2 ≤ 8*d^2)
    (ht : 2*d*z ≤ 131072*(u+v)) :
    d^4*z^8≤4*131072^8 := by
  have h1 : (u+v)^2≤2*(u^2+v^2) := by nlinarith only [sq_nonneg (u-v)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (u+v)^4 ≤ 32*d^2 := by nlinarith only [h2,hl]
  have h4 : d^2*z^4≤2*131072^4 := by
    apply le_of_mul_le_mul_left _ (show 0 < 16*d^2 by positivity)
    calc
      _ = (2*d*z)^4 := by ring
      _ ≤ (131072*(u+v))^4 := pow_le_pow_left₀ (by positivity) ht 4
      _ = 131072^4 * (u+v)^4 := by ring
      _ ≤ 131072^4 * (32*d^2) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = _ := by ring
  convert pow_le_pow_left₀ (by positivity) h4 2 using 1 <;> ring

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem colCost {d u v A U D W : ℝ} (hD : 0≤D) (hW : 0≤W) (ha : 0≤A)
    (hd : d^4≤D^2) (hw : 8*D≤W^2)
    (he : U+4*d^2*A=2*(u^6+v^6)) (hl : (u^2+v^2)^2≤8*d^2) :
    D*U+4*d^4*A+6*D*W*(u*v)^2≤16*D^2*W := by
  have d0 : d^2≤D := by nlinarith only [hD,hd,sq_nonneg d]
  have w0 : u^2+v^2≤W := by nlinarith only [hW,hw,hl,d0]
  have e0 : 0≤8*D-3*(u*v)^2 := by
    nlinarith only [hl,d0,sq_nonneg (u^2-v^2),sq_nonneg (u*v)]
  have b : (u^2+v^2)*((u^2+v^2)^2-3*(u*v)^2)≤W*(8*D-3*(u*v)^2) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hl,d0]) (by positivity : 0≤u^2+v^2)).trans
      (mul_le_mul_of_nonneg_right w0 e0)
  have ha' := mul_le_mul_of_nonneg_right d0 (show 0≤4*d^2*A by positivity)
  linarith only [ha',mul_le_mul_of_nonneg_left b hD,congrArg (fun x : ℝ => D*x) he]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem qBound (c s : G) (δ A B j k : ℂ)
    (hd : δ^2 = (c:ℂ)) (hd0 : δ≠0)
    (hj : A*j-B*k=2*δ*(s:ℂ))
    (hl : (‖j‖^2+‖k‖^2)^2 ≤ 2*‖-2*δ‖^2)
    (hA : ‖A‖≤131072) (hB : ‖B‖≤131072) :
    N c*N (-s)^4≤4*131072^8 := by
  have htwo : ‖(2:ℂ)‖=2 := by norm_num
  have hz (z : G) : (N z:ℝ)=‖(z:ℂ)‖^2 := by
    rw [←Complex.normSq_eq_norm_sq,←GaussianInt.intCast_real_norm]
    rw [N,←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (GaussianInt.norm_nonneg _)]
  have ht : 2*‖δ‖*‖(s:ℂ)‖ ≤ 131072*(‖j‖+‖k‖) := by
    calc
      _ = ‖2*δ*(s:ℂ)‖ := by rw [norm_mul,norm_mul,htwo]
      _ = ‖A*j-B*k‖ := by rw [hj]
      _ ≤ ‖A*j‖+‖B*k‖ := norm_sub_le _ _
      _ = ‖A‖*‖j‖+‖B‖*‖k‖ := by rw [norm_mul,norm_mul]
      _ ≤ 131072*‖j‖+131072*‖k‖ := add_le_add
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      _ = _ := by ring
  have l : (‖j‖^2+‖k‖^2)^2≤8*‖δ‖^2 := by
    rw [norm_mul,norm_neg,htwo] at hl
    linarith
  have t : (N c:ℝ)*(N (-s):ℝ)^4 ≤ 4*131072^8 := by
    rw [hz,hz,←hd,norm_pow,GaussianInt.toComplex_neg,norm_neg]
    convert slimQ (norm_pos_iff.mpr hd0) (norm_nonneg _) l ht using 1
    ring
  exact_mod_cast t

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem toRealN (z : G) : (N z:ℝ)=‖(z:ℂ)‖^2 := by
  rw [←Complex.normSq_eq_norm_sq,←GaussianInt.intCast_real_norm]
  rw [N,←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (GaussianInt.norm_nonneg _)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cost_estimate {c u : G} {f : Form} {δ j k : ℂ}
    (hd : δ^2=(c:ℂ)) (h0 : j^3=(u:ℂ)+δ*(f.a:ℂ)) (g0 : k^3=(u:ℂ)-δ*(f.a:ℂ))
    (hl : (‖j‖^2+‖k‖^2)^2 ≤ 2*‖-2*δ‖^2) (eu : U2 f=2*u) (hm : (M f:ℂ)=j*k) :
    Cost (N f.a) (N (M f)) (N (U2 f)) (N c) := by
  have hc : (N c:ℝ)=‖δ‖^4 := by rw [toRealN,←hd,norm_pow];ring
  have e : (N (U2 f):ℝ)+4*‖δ‖^2*(N f.a:ℝ)=2*(‖j‖^6+‖k‖^6) := by
    have g := parallelogram_law_with_norm ℝ (j^3) (k^3)
    rw [show j^3+k^3=2*(u:ℂ) by rw [h0,g0];ring,
        show j^3-k^3=2*δ*(f.a:ℂ) by rw [h0,g0];ring] at g
    rw [eu,toRealN,toRealN,map_mul,map_ofNat]
    simp only [norm_mul,norm_pow,show ‖(2:ℂ)‖=2 by norm_num] at g ⊢
    linarith only [g]
  have z : (N (M f):ℝ)=(‖j‖*‖k‖)^2 := by rw [toRealN,hm,norm_mul]
  rw [norm_mul,norm_neg,show ‖(2:ℂ)‖=2 by norm_num] at hl
  have l : (‖j‖^2+‖k‖^2)^2≤8*‖δ‖^2 := by linarith
  intro D W d w
  have r : ‖δ‖^4≤(D:ℝ)^2 := by rw [←hc];exact_mod_cast d
  have t := colCost (D:=D) (W:=W) (by positivity) (by positivity) (by positivity) r
    (by exact_mod_cast w) e l
  rw [←hc,←z] at t
  exact_mod_cast t

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem refined_q {x y c s : G} (h : Input k0 x y c) {δ A B j k : ℂ}
    (hd : δ^2=(c:ℂ)) (hd0 : δ≠0)
    (ha : A^3=(y:ℂ)+(c:ℂ)^k0*δ) (hb : B^3=(y:ℂ)-(c:ℂ)^k0*δ)
    (hj : A*j-B*k=2*δ*(s:ℂ))
    (hl : (‖j‖^2+‖k‖^2)^2≤2*‖-2*δ‖^2) :
    N c*N (-s)^4≤4*131072^8 := by
  have hc : (N c:ℝ)=‖δ‖^4 := by rw [toRealN,←hd,norm_pow];ring
  have h6 : ‖δ‖^(k0*2+1) ≤ 2^49 := by
    have hpow : (‖δ‖^(k0*2+1))^4 < (2:ℝ)^194 := by
      rw [←pow_mul,Nat.mul_comm _ 4,pow_mul,←hc]
      exact_mod_cast h.bound
    by_contra! hlt
    have hhi := pow_le_pow_left₀ (show (0:ℝ) ≤ 2^49 by norm_num) hlt.le 4
    norm_num at hhi
    linarith only [hhi,hpow]
  obtain ⟨u,v⟩ := Est.rootPair (k0:=k0) y c δ A B h6 h.hy hd ha hb
  exact qBound c s δ A B j k hd hd0 hj hl u v
end QuarticOdd
