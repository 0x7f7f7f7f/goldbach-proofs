import Mathlib

namespace WeightNear108

open MeasureTheory

theorem sumPow (r : ℝ) (hr : -1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J →
      (∑ j ∈ Finset.Icc 1 ⌊J⌋₊, (j:ℝ)^r) ≤ C*J^(r+1) := by
  have hr1 : 0 < r+1 := by linarith
  rcases le_total 0 r with h | h
  · refine ⟨1, one_pos, ?_⟩
    intro J hJ
    have hp : 0 < J := by linarith
    calc
      _ ≤ ∑ _j ∈ Finset.Icc 1 ⌊J⌋₊, J^r := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le.mpr
          (Finset.mem_Icc.mp hj).2).trans (Nat.floor_le hp.le)) h
      _ = (⌊J⌋₊:ℝ)*J^r := by simp
      _ ≤ J*J^r := mul_le_mul_of_nonneg_right (Nat.floor_le hp.le) (by positivity)
      _ = _ := by rw [Real.rpow_add_one hp.ne', one_mul, mul_comm]
  · refine ⟨(r+1)⁻¹, by positivity, ?_⟩
    intro J hJ
    let n := ⌊J⌋₊
    have hp : 0 < J := by linarith
    have ha : AntitoneOn (fun x : ℝ => x^r) (Set.Ioc (0:ℝ) (0+(n:ℝ))) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos hx.1 hxy h
    have hi : IntegrableOn (fun x : ℝ => x^r) (Set.Icc (0:ℝ) (0+(n:ℝ))) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp
        (intervalIntegral.intervalIntegrable_rpow' hr)
    have hb := ha.sum_le_integral_of_integrableOn hi
    simp only [zero_add, integral_rpow (Or.inl hr), Real.zero_rpow hr1.ne', sub_zero] at hb
    calc
      _ = ∑ j ∈ Finset.range n, ((j+1:ℕ):ℝ)^r := by
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ => (i:ℝ)^r) 0 n (c := 1)]
        simp only [Finset.Ico_add_one_right_eq_Icc, Nat.zero_add, n]
      _ ≤ (n:ℝ)^(r+1)/(r+1) := hb
      _ ≤ J^(r+1)/(r+1) := by
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hp.le) hr1.le) hr1.le
      _ = _ := by rw [div_eq_inv_mul]

theorem near (s P : ℝ) (_hs : 1 < s) (hp : 0 < P) (hps : 2*s-4 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J →
      (∑ j ∈ Finset.Icc 1 ⌊J⌋₊, (j:ℝ)^(1-s)*(1+Real.sqrt ((J-1)/j))^(-P)) ≤
        C*J^(2-s) := by
  obtain ⟨C, hC, hsum⟩ := sumPow (1-s+P/2) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro J hJ
  have hJp : 0 < J := by linarith
  calc
    _ ≤ J^(-(P/2)) * (∑ j ∈ Finset.Icc 1 ⌊J⌋₊, (j:ℝ)^(1-s+P/2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ (j:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      have hjp : 0 < (j:ℝ) := by linarith
      have hsqrt : Real.sqrt (J/j) ≤ 1+Real.sqrt ((J-1)/j) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hle : J/j ≤ 1+(J-1)/j := by field_simp; linarith
        have hsq := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hJ) hjp.le)
        nlinarith [Real.sqrt_nonneg ((J-1)/j)]
      calc
        _ ≤ (j:ℝ)^(1-s)*(Real.sqrt (J/j))^(-P) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hsqrt (by linarith)) (by positivity)
        _ = _ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ J/j),
            show 1/(2:ℝ)*(-P) = -(P/2) by ring, Real.div_rpow hJp.le hjp.le,
            Real.rpow_neg hjp.le, div_inv_eq_mul, Real.rpow_add hjp]
          ring
    _ ≤ J^(-(P/2)) * (C*J^(1-s+P/2+1)) :=
      mul_le_mul_of_nonneg_left (hsum J hJ) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hJp, show -(P/2)+(1-s+P/2+1)=2-s by ring]

end WeightNear108

namespace WeightFar108

open MeasureTheory Set Filter

theorem far (s P D J : ℝ) (hs : 1 < s) (hp : 0 < P) (hj : 1 ≤ J) (hd : J ≤ D) :
    (∑ j ∈ Finset.Icc 1 ⌊2*D⌋₊, (j:ℝ)^(1-s)*(1+Real.sqrt ((J-1)/j))^(-P)) ≤
    (∑ j ∈ Finset.Icc 1 ⌊J⌋₊, (j:ℝ)^(1-s)*(1+Real.sqrt ((J-1)/j))^(-P)) +
      J^(1-s) + ∫ x in J..(2*D), x^(1-s) := by
  let a := ⌊J⌋₊ + 1
  let b := ⌊2*D⌋₊
  let f := fun x : ℝ => x^(1-s)
  let w := fun j : ℕ => (j:ℝ)^(1-s)*(1+Real.sqrt ((J-1)/j))^(-P)
  have hJ : 0 < J := by linarith
  have hJD : J ≤ 2*D := by linarith
  have hja : J ≤ (a:ℝ) := by
    dsimp only [a]
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one J).le
  have hab : a ≤ b := by
    apply Nat.le_floor
    dsimp only [a]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hJ.le]
  have hbd : (b:ℝ) ≤ 2*D := Nat.floor_le (by linarith)
  have hanti : AntitoneOn f (Icc J (2*D)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hJ.trans_le hx.1) hxy (by linarith)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc J (2*D))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg (hJ.le.trans hx.1.le) _
  have hint : IntervalIntegrable f volume J (2*D) := by
    apply AntitoneOn.intervalIntegrable
    rwa [uIcc_of_le hJD]
  have hweight (j : ℕ) : w j ≤ f j := by
    apply mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg j) _)
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (neg_nonpos.mpr hp.le)
  have hfirst : w a ≤ J^(1-s) := (hweight a).trans
    (Real.rpow_le_rpow_of_nonpos hJ hja (by linarith))
  have htail : (∑ j ∈ Finset.Ico a b, w (j+1)) ≤ ∫ x in J..(2*D), f x := by
    calc
      _ ≤ ∑ j ∈ Finset.Ico a b, f ↑(j+1) := Finset.sum_le_sum (fun j _ => hweight (j+1))
      _ ≤ ∫ x in (a:ℝ)..(b:ℝ), f x :=
        AntitoneOn.sum_le_integral_Ico hab (hanti.mono (Icc_subset_Icc hja hbd))
      _ ≤ _ := intervalIntegral.integral_mono_interval hja (Nat.cast_le.mpr hab) hbd hnonneg hint
  change (∑ j ∈ Finset.Icc 1 b, w j) ≤
    (∑ j ∈ Finset.Icc 1 ⌊J⌋₊, w j) + J^(1-s) + ∫ x in J..(2*D), f x
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_consecutive w (show 1 ≤ a by unfold a; omega) (show a ≤ b+1 by omega),
    Finset.sum_eq_sum_Ico_succ_bot (show a < b+1 by omega),
    ← Finset.sum_Ico_add' w a b 1, ← add_assoc]
  exact add_le_add (add_le_add le_rfl hfirst) htail

end WeightFar108

namespace WeightLower108

theorem lower (s D J : ℝ) (hs : 1 < s) (hj : 1 ≤ J) (hd : J ≤ D) :
    (∫ x in (5*J)..(8*D), x^(1-s)) ≤ 8*D * ∑ j ∈ Finset.Icc ⌈4*J⌉₊ ⌊8*D⌋₊,
      (j:ℝ)^(-s)*min 1 ((j:ℝ)/D) := by
  let a := ⌈4*J⌉₊
  let b := ⌊8*D⌋₊ + 1
  have hD : 0 < D := by linarith
  have ha : 0 < (a:ℝ) := by
    unfold a
    linarith [Nat.le_ceil (4*J)]
  have hleft : (a:ℝ) ≤ 5*J := by
    unfold a
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 4*J by linarith)]
  have hmid : 5*J ≤ 8*D := by linarith
  have hright : 8*D ≤ (b:ℝ) := by
    unfold b
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hle : (a:ℝ) ≤ (b:ℝ) := hleft.trans (hmid.trans hright)
  have hab : a ≤ b := by exact_mod_cast hle
  have hanti : AntitoneOn (fun x : ℝ => x^(1-s)) (Set.Icc (a:ℝ) (b:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (ha.trans_le hx.1) hxy (by linarith)
  have hint : (∫ x in (5*J)..(8*D), x^(1-s)) ≤ (∫ x in (a:ℝ)..(b:ℝ), x^(1-s)) := by
    apply intervalIntegral.integral_mono_interval hleft hmid hright
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      exact Real.rpow_nonneg (ha.le.trans hx.1.le) _
    · apply AntitoneOn.intervalIntegrable
      rwa [Set.uIcc_of_le hle]
  refine hint.trans ((hanti.integral_le_sum_Ico hab).trans ?_)
  unfold b
  rw [Finset.Ico_add_one_right_eq_Icc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj'
  obtain ⟨hja, hjb⟩ := Finset.mem_Icc.mp hj'
  have hj0 : 0 < (j:ℝ) := ha.trans_le (by exact_mod_cast hja)
  have hj8 : (j:ℝ) ≤ 8*D :=
    (Nat.cast_le.mpr hjb).trans (Nat.floor_le (by positivity))
  have hm : (j:ℝ) ≤ 8*D*min 1 ((j:ℝ)/D) := by
    rw [← div_le_iff₀' (by positivity)]
    exact le_min ((div_le_one (by positivity)).mpr hj8)
      (div_le_div_of_nonneg_left hj0.le hD (by linarith))
  calc
    (j:ℝ)^(1-s) = (j:ℝ)^(-s)*j := by
      rw [show 1-s = -s+1 by ring, Real.rpow_add hj0, Real.rpow_one]
    _ ≤ (j:ℝ)^(-s) * (8*D*min 1 ((j:ℝ)/D)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

end WeightLower108

namespace Spatial108

theorem intervalPow {s a b : ℝ} (hs : s ≠ 2) (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, x^(1-s)) = (b^(2-s)-a^(2-s))/(2-s) := by
  have h : (0:ℝ) ∉ Set.uIcc a b :=
    fun h => (lt_min ha hb).not_ge h.1
  rw [integral_rpow (Or.inr ⟨by intro h'; apply hs; linarith,h⟩), show 1-s+1=2-s by ring]

theorem intervalLog {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, x^((1:ℝ)-2)) = Real.log b - Real.log a := by
  have h : (0:ℝ) ∉ Set.uIcc a b :=
    fun h => (lt_min ha hb).not_ge h.1
  simp only [show (1:ℝ)-2 = -1 by norm_num, Real.rpow_neg_one,integral_inv h,
    Real.log_div hb.ne' ha.ne']

theorem scale (s : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D J : ℝ, 1 ≤ J → J ≤ D →
    let G := if s < 2 then D^(2-s) else if s = 2 then 1+Real.log D-Real.log J else J^(2-s)
    D^(2-s) ≤ G ∧ J^(2-s) ≤ G ∧
      (∫ x in J..(2*D), x^(1-s)) ≤ C*G ∧
      c*G ≤ ∫ x in (5*J)..(8*D), x^(1-s) := by
  rcases lt_trichotomy s 2 with hs|hs|hs
  · have hq : 0 < 2-s := by linarith
    have h8 : (5:ℝ)^(2-s)<8^(2-s) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) hq
    refine ⟨(8^(2-s)-5^(2-s))/(2-s),2^(2-s)/(2-s),
      div_pos (sub_pos.mpr h8) hq,by positivity,?_⟩
    intro D J hj hd G
    have hj0 : 0 < J := by linarith
    have hd0 := hj0.trans_le hd
    have hle := Real.rpow_le_rpow hj0.le hd hq.le
    simp only [G,ite_eq_left hs,intervalPow hs.ne hj0 (show 0<2*D by positivity),
      intervalPow hs.ne (show 0<5*J by positivity) (show 0<8*D by positivity)]
    refine ⟨le_rfl,hle,?_,?_⟩
    · rw [Real.mul_rpow (by norm_num) hd0.le, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hq.le
    · rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hd0.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hj0.le,div_mul_eq_mul_div,sub_mul]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hle (by positivity)) _) hq.le
  · subst s
    have hl : Real.log 5 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    let c := min 1 (Real.log 8-Real.log 5)
    have hc : 0 < c := lt_min zero_lt_one (sub_pos.mpr hl)
    refine ⟨c,1+Real.log 2,hc,by linarith,?_⟩
    intro D J hj hd G
    have hj0 : 0 < J := by linarith
    have hd0 := hj0.trans_le hd
    have hle := Real.log_le_log hj0 hd
    have hg : G=1+Real.log D-Real.log J := by simp [G]
    rw [hg,intervalLog hj0 (by positivity),intervalLog (by positivity) (by positivity),
      Real.log_mul (by norm_num) hd0.ne',Real.log_mul (by norm_num) hd0.ne',
      Real.log_mul (by norm_num) hj0.ne', sub_self, Real.rpow_zero, Real.rpow_zero]
    refine ⟨by linarith,by linarith,?_,?_⟩
    · nlinarith [mul_nonneg h2 (sub_nonneg.mpr hle)]
    · have hl' : c ≤ Real.log 8-Real.log 5 := min_le_right _ _
      have hc' : c ≤ 1 := min_le_left _ _
      nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hle)]
  · have hq : 0 < s-2 := by linarith
    have hq' : 2-s < 0 := by linarith
    have h8 : (8:ℝ)^(2-s)<5^(2-s) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) hq'
    refine ⟨(5^(2-s)-8^(2-s))/(s-2),1/(s-2),
      div_pos (sub_pos.mpr h8) hq,by positivity,?_⟩
    intro D J hj hd G
    have hj0 : 0 < J := by linarith
    have hd0 := hj0.trans_le hd
    have hle := Real.rpow_le_rpow_of_nonpos hj0 hd hq'.le
    simp only [G,ite_eq_right hs.not_gt, ite_eq_right hs.ne',
      intervalPow hs.ne' hj0 (show 0<2*D by positivity),
      intervalPow hs.ne' (show 0<5*J by positivity) (show 0<8*D by positivity)]
    refine ⟨hle,le_rfl,?_,?_⟩
    · rw [show ((2*D)^(2-s)-J^(2-s))/(2-s)=(J^(2-s)-(2*D)^(2-s))/(s-2) by
        rw [← neg_sub s 2,div_neg,← neg_div,neg_sub],
        div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hq.le
    · rw [show ((8*D)^(2-s)-(5*J)^(2-s))/(2-s)=((5*J)^(2-s)-(8*D)^(2-s))/(s-2) by
        rw [← neg_sub s 2,div_neg,← neg_div,neg_sub],
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) hd0.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hj0.le,div_mul_eq_mul_div,sub_mul]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hle (by positivity)) _) hq.le

theorem normalize (s D J : ℝ) (hj : 0<J) (hd : 0<D) :
    let G := if s < 2 then D^(2-s) else if s = 2 then 1+Real.log D-Real.log J else J^(2-s)
    let u := J/D
    let e := if s < 2 then u^(s-1) else if s = 2 then u*(1-Real.log u) else u
    J^(1-s)*e*D = G := by
  intro G u e
  by_cases hs : s < 2
  · simp only [G,e,u,ite_eq_left hs, Real.div_rpow hj.le hd.le]
    rw [show 1-s = -(s-1) by ring, Real.rpow_neg hj.le,
        show 2-s = 1-(s-1) by ring, Real.rpow_sub hd 1 (s-1), Real.rpow_one]
    field_simp
  · by_cases he : s=2
    · subst s
      simp only [G,e,u,ite_eq_right hs,ite_true,show (1:ℝ)-2 = -1 by norm_num,
        Real.rpow_neg_one,Real.log_div hj.ne' hd.ne']
      field_simp
      ring
    · simp only [G,e,u,ite_eq_right hs,ite_eq_right he]
      rw [show 2-s=1-s+1 by ring,Real.rpow_add hj,Real.rpow_one]
      field_simp

end Spatial108

theorem Conjectures.EdgePublic.TothSpatialWeightAndCollisions : (by
  classical
  exact (∀ (s P : ℝ), 1 < s → 0 < P → 2*s-4 < P →
∃ c C : ℝ, 0 < c ∧ 0 < C ∧
∀ D J : ℝ, 1 ≤ J → J ≤ D →
let u := J/D
let e := if s < 2 then u^(s-1) else if s = 2 then u*(1-Real.log u) else u
D^(1-s) + (∑ j ∈ Finset.Icc 1 ⌊2*D⌋₊,
 ((j:ℝ)^(1-s)/D)*(1+Real.sqrt ((J-1)/j))^(-P)) ≤ C*J^(1-s)*e ∧
c*J^(1-s)*e ≤ ∑ j ∈ Finset.Icc ⌈4*J⌉₊ ⌊8*D⌋₊,
 (j:ℝ)^(-s)*min 1 ((j:ℝ)/D))) := by
  intro s P hs hp hps
  obtain ⟨A,hA,hnear⟩ := WeightNear108.near s P hs hp hps
  obtain ⟨c,B,hc,hB,hscale⟩ := Spatial108.scale s
  refine ⟨c/8,A+2+B,by positivity,by positivity,?_⟩
  intro D J hj hd u e
  have hj0 : 0<J := by linarith
  have hd0 := hj0.trans_le hd
  let G := if s < 2 then D^(2-s) else if s = 2 then 1+Real.log D-Real.log J else J^(2-s)
  have hG : J^(1-s)*e*D=G := Spatial108.normalize s D J hj0 hd0
  obtain ⟨hD,hJ,hup,hlo⟩ := hscale D J hj hd
  have hsmall : J^(1-s) ≤ J^(2-s) := Real.rpow_le_rpow_of_exponent_le hj (by linarith)
  constructor
  · apply (mul_le_mul_iff_left₀ hd0).mp
    rw [add_mul,Finset.sum_mul]
    simp_rw [show ∀ x y : ℝ, x / D * y * D = x*y from fun x y => by field_simp]
    rw [show D^(1-s)*D=D^(2-s) by
      rw [show 2-s=1-s+1 by ring,Real.rpow_add hd0,Real.rpow_one],
      show (A+2+B)*J^(1-s)*e*D=(A+2+B)*G by rw [←hG];ring]
    have hb := WeightFar108.far s P D J hs hp hj hd
    have hn := (hnear J hj).trans (mul_le_mul_of_nonneg_left hJ hA.le)
    linarith only [hD,hJ,hsmall,hup,hb,hn]
  · apply (mul_le_mul_iff_right₀ (by positivity : 0<8*D)).mp
    rw [show 8*D*(c/8*J^(1-s)*e)=c*G by rw [← hG];ring]
    exact hlo.trans (WeightLower108.lower s D J hs hj hd)
