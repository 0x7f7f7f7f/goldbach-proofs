import Conjectures.GaussianBeal.KleinFull.Angles
import Conjectures.GaussianBeal.KleinFull.Field

namespace GKlein.Ed
namespace Recovery

open scoped ComplexConjugate
noncomputable section

private def fz (a b : ℝ) : ℝ :=
  144*(a^11+66*a^6*b^5+11*a*b^10)

private def fy (a b : ℝ) : ℝ :=
  20736*(a^19+171*a^14*b^5+247*a^9*b^10+57*a^4*b^15)

set_option maxHeartbeats 2000000 in
private lemma zord (a b : ℝ) (hb : 0 ≤ b) (h : b ≤ a) :
    fz a b ^ 2 + fz b a ^ 2 ≤ 123201*(a^2+b^2)^11 := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le h
  apply sub_nonneg.mp
  unfold fz
  ring_nf
  positivity

set_option maxHeartbeats 2000000 in
private lemma yord (a b : ℝ) (hb : 0 ≤ b) (h : b ≤ a) :
    fy a b ^ 2 + fy b a ^ 2 ≤ 464849094*(a^2+b^2)^19 := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le h
  apply sub_nonneg.mp
  unfold fy
  ring_nf
  positivity

private lemma zlen (P : Point) : len (WZ P) ≤ 123201*(len P)^11 := by
  have hu : ‖(WZ P).u‖ ≤ fz ‖P.u‖ ‖P.v‖ := by
    simp only [WZ,norm_mul,Complex.norm_ofNat,fz]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    simp only [norm_mul,Complex.norm_ofNat,norm_pow,le_refl]
  have hv : ‖(WZ P).v‖ ≤ fz ‖P.v‖ ‖P.u‖ := by
    simp only [WZ,norm_mul,norm_neg,Complex.norm_ofNat,fz]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    simp only [norm_mul,Complex.norm_ofNat,norm_pow]
    exact le_of_eq (by ring)
  apply le_trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (pow_le_pow_left₀ (norm_nonneg _) hv 2))
  unfold len
  rcases le_total ‖P.v‖ ‖P.u‖ with h | h
  · exact zord _ _ (norm_nonneg _) h
  · rw [add_comm,add_comm (‖P.u‖^2)]
    exact zord _ _ (norm_nonneg _) h

set_option maxHeartbeats 650000 in
private lemma ylen (P : Point) : len (WY P) ≤ 464849094*(len P)^19 := by
  have hu : ‖(WY P).u‖ ≤ fy ‖P.v‖ ‖P.u‖ := by
    simp only [WY,norm_mul,norm_pow,Complex.norm_ofNat,fy]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (norm_add_le _ _) _) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) (by positivity))
    simp only [norm_mul,norm_neg,Complex.norm_ofNat,norm_pow]
    exact le_of_eq (by ring)
  have hv : ‖(WY P).v‖ ≤ fy ‖P.u‖ ‖P.v‖ := by
    simp only [WY,norm_mul,norm_pow,Complex.norm_ofNat,fy]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (norm_sub_le _ _) _) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) (by positivity))
    simp only [norm_mul,norm_neg,Complex.norm_ofNat,norm_pow]
    exact le_of_eq (by ring)
  apply le_trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (pow_le_pow_left₀ (norm_nonneg _) hv 2))
  unfold len
  rcases le_total ‖P.v‖ ‖P.u‖ with h | h
  · rw [add_comm]
    exact yord _ _ (norm_nonneg _) h
  · rw [add_comm (‖P.u‖^2)]
    exact yord _ _ (norm_nonneg _) h

private lemma pos (P : Point) : 0 ≤ len P := by unfold len; positivity

private lemma gram (P Q : Point) : ‖det P Q‖^2 ≤ len P * len Q := by
  have h : len P * len Q =
      ‖det P Q‖^2 + ‖conj P.u*Q.u + conj P.v*Q.v‖^2 := by
    apply Complex.ofReal_injective
    simp only [len,det,Complex.ofReal_mul,Complex.ofReal_add,Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self,map_add,map_sub,map_mul,starRingEnd_self_apply]
    ring
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma scaled {R : Point} {η : ℂ} (hr : len R ≤ 5)
    (he : η^2=1 ∨ η^2=((⟨1,1⟩ : GaussianInt):ℂ)) : len (dil η R) ≤ 70711/10000 := by
  have ht : ‖η‖^2 ≤ (70711:ℝ)/50000 := by
    rw [← norm_pow]
    rcases he with he|he
    · rw [he,norm_one]
      norm_num
    · rw [he]
      apply le_of_sq_le_sq _ (by norm_num)
      rw [Complex.sq_norm,Complex.normSq_apply,GaussianInt.re_toComplex,GaussianInt.im_toComplex]
      norm_num
  have hs : len (dil η R) = ‖η‖^2 * len R := by
    simp only [len,dil,norm_mul,mul_pow,mul_add]
  rw [hs]
  exact (mul_le_mul ht hr (pos R) (by norm_num)).trans (by norm_num)

end
end Recovery

theorem recoveryBounds {P R : Point} {η : ℂ} (hp : len P ≤ 11/10) (hr : len R ≤ 5)
    (he : η^2=1 ∨ η^2=((⟨1,1⟩ : GaussianInt):ℂ)) :
    ‖det P (dil η R)‖^2 ≤ 79/10 ∧
    ‖det (dil η R) (WZ P)‖^2 ≤ 934^2*(len P)^11 ∧
    ‖det (dil η R) (WY P)‖^2 ≤ 57333^2*(len P)^19 := by
  have hs := Recovery.scaled hr he
  have hn := Recovery.pos P
  refine ⟨(Recovery.gram _ _).trans ?_,(Recovery.gram _ _).trans ?_,(Recovery.gram _ _).trans ?_⟩
  · exact (mul_le_mul hp hs (Recovery.pos _) (by norm_num)).trans (by norm_num)
  · refine (mul_le_mul hs (Recovery.zlen P) (Recovery.pos _) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · refine (mul_le_mul hs (Recovery.ylen P) (Recovery.pos _) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private lemma magnitude (x : GaussianInt) (d : ℕ)
    (h : x.norm.natAbs ^ d < 2 ^ 192) : ‖(x:ℂ)‖^d < 2^96 := by
  have e : (x.norm.natAbs : ℝ) = ‖(x:ℂ)‖^2 := by
    rw [← Int.cast_natCast,GaussianInt.abs_natCast_norm,GaussianInt.intCast_real_norm,
      Complex.normSq_eq_norm_sq]
  have ht := (Nat.cast_lt (α:=ℝ)).mpr h
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at ht
  rw [e,← pow_mul,mul_comm 2 d,pow_mul] at ht
  by_contra! hh
  have hn := pow_le_pow_left₀ (show (0:ℝ) ≤ 2^96 by norm_num) hh 2
  rw [← pow_mul (2:ℝ),show 96*2 = (192:ℕ) by decide] at hn
  exact ht.not_ge hn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem origBound {R : Point} {b c : GaussianInt} (eb : X R = (b:ℂ)^2)
    (ec : Z R = -(c:ℂ)) (hb : b.norm.natAbs ^ 4 < 2 ^ 192)
    (hc : c.norm.natAbs ^ 5 < 2 ^ 192) : len R ≤ 5 := by
  have hx : ‖X R ^ 2‖ < 2 ^ 96 := by
    rw [eb,← pow_mul,norm_pow]
    exact magnitude b 4 hb
  have hz : ‖Z R‖ ^ 5 < 2 ^ 96 := by
    rw [ec,norm_neg]
    exact magnitude c 5 hc
  have hy : ‖Y R‖ ^ 3 < 2 ^ 97 := by
    have e : Y R^3 = -(Z R^5+X R^2) := by linear_combination syzygy R
    rw [← norm_pow,e,norm_neg]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_pow]
    linarith only [hx,hz]
  have ht := (angleLow R).trans_lt
    (max_lt (show ‖Z R‖^5 < 2^97 by linarith only [hz]) hy)
  by_contra! hh
  have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ 5 by norm_num) hh.le 30
  linarith only [hpow,ht]

end GKlein.Ed
