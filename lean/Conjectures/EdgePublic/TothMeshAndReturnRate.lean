import Mathlib

section
section
open scoped Classical
namespace TM
theorem geo (d R h : ℕ) (hh : 0 < h) :
    let X := (Fin d → ℤ)
    let T : Finset X := Finset.univ.image (fun v : Fin d → Fin (2 * (R / h) + 1) =>
      fun i => ((h : ℤ) * (((v i).val : ℤ) - ((R / h : ℕ) : ℤ))))
    let u := fun x y : X => ((Finset.univ.sup (fun i => (x i - y i).natAbs) : ℕ) : ℝ)
    T.card = (2*(R/h)+1)^d ∧
    ∀ x ∈ T, (∀ i, |x i| ≤ (R : ℤ)) ∧
      (∀ y ∈ T.erase x, 1 ≤ u x y / h ∧ u x y / h ≤ ((2*(R/h):ℕ):ℝ)) ∧
      (∀ j : ℕ, 0 < j → (((T.erase x).filter (fun y => u x y / h ≤ (j : ℝ))).card : ℝ) ≤ (3*(j:ℝ))^d) := by
  classical
  intro X T u
  let k := R/h
  have hh' : (h:ℤ) ≠ 0 := by omega
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  let v := fun (x : X) i => x i / (h:ℤ)
  have hv (x : X) (hx : x ∈ T) (i : Fin d) :
      x i = (h:ℤ)*v x i ∧ |v x i| ≤ (k:ℤ) := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    simp only [v,Int.mul_ediv_cancel_left _ hh']
    have hi : (p i).val < 2*k+1 := (p i).isLt
    unfold k at *
    refine ⟨trivial,abs_le.mpr ?_⟩
    omega
  have hd (x y : X) (hx : x ∈ T) (hy : y ∈ T) (i : Fin d) :
      (x i - y i).natAbs = h * (v x i - v y i).natAbs := by
    rw [(hv x hx i).1,(hv y hy i).1,← mul_sub,Int.natAbs_mul,Int.natAbs_natCast]
  constructor
  · let e := fun (p : Fin d → Fin (2*k+1)) (i : Fin d) => (h:ℤ)*((p i).val-(k:ℤ))
    have he : Function.Injective e := by
      intro p q hp
      funext i
      have hi := mul_left_cancel₀ hh' (show (h:ℤ)*((p i).val-(k:ℤ)) =
        (h:ℤ)*((q i).val-(k:ℤ)) from congrFun hp i)
      apply Fin.ext
      omega
    unfold T
    rw [Finset.card_image_of_injective _ he]
    simp [k]
  intro x hx
  have hdist (y : X) (hy : y ∈ T) (j : ℕ) :
      u x y / h ≤ (j:ℝ) ↔ ∀ i, (v x i - v y i).natAbs ≤ j := by
    unfold u
    rw [div_le_iff₀ hhR,mul_comm,← Nat.cast_mul,Nat.cast_le,Finset.sup_le_iff]
    simp only [Finset.mem_univ,true_implies,hd x y hx hy,Nat.mul_le_mul_left_iff hh]
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [(hv x hx i).1,abs_mul,abs_of_nonneg (Int.natCast_nonneg h)]
    apply (mul_le_mul_of_nonneg_left (hv x hx i).2 (Int.natCast_nonneg h)).trans
    exact_mod_cast Nat.mul_div_le R h
  · intro y hy
    obtain ⟨hne,hy'⟩ := Finset.mem_erase.mp hy
    constructor
    · have hn : ∃ i, v x i ≠ v y i := by
        by_contra! h
        apply hne
        funext i
        rw [(hv y hy' i).1,(hv x hx i).1,h i]
      obtain ⟨i,hi⟩ := hn
      unfold u
      rw [le_div_iff₀ hhR,one_mul,Nat.cast_le]
      apply le_trans _ (Finset.le_sup (f := fun i => (x i-y i).natAbs) (Finset.mem_univ i))
      rw [hd x y hx hy' i]
      exact Nat.le_mul_of_pos_right _ (by omega)
    apply (hdist y hy' _).mpr
    intro i
    have hx' := abs_le.mp (hv x hx i).2
    have hy'' := abs_le.mp (hv y hy' i).2
    unfold k at *
    omega
  · intro j hj
    let S := (T.erase x).filter (fun y => u x y / h ≤ (j:ℝ))
    let I := Finset.Icc (-(j:ℤ)) (j:ℤ)
    have hmem (y : S) : (y:X) ∈ T :=
      (Finset.mem_erase.mp (Finset.mem_filter.mp y.property).1).2
    let f := fun (y : S) (i : Fin d) =>
      (⟨v x i - v y i,by
        have h := (hdist y (hmem y) j).mp (Finset.mem_filter.mp y.property).2 i
        apply Finset.mem_Icc.mpr
        omega⟩ : I)
    have hin : Function.Injective f := by
      intro y z e
      apply Subtype.ext
      funext i
      have hi : v x i - v y i = v x i - v z i := congrArg Subtype.val (congrFun e i)
      rw [(hv y (hmem y) i).1,(hv z (hmem z) i).1,show v y i = v z i by omega]
    have hh' := Fintype.card_le_of_injective f hin
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at hh'
    have hI : I.card ≤ 3*j := by unfold I; rw [Int.card_Icc]; omega
    exact_mod_cast hh'.trans (Nat.pow_le_pow_left hI d)
end TM
end

section
open scoped Classical
namespace TM
theorem dyad (d : ℕ) (hd : 3 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : Type) (T : Finset X) (v : X → ℝ) (J k : ℕ),
      1 ≤ k → k ≤ 2 →
      (∀ y ∈ T, 1 ≤ v y ∧ v y ≤ (J : ℝ)) →
      (∀ j : ℕ, 0 < j → ((T.filter (fun y => v y ≤ (j : ℝ))).card : ℝ) ≤ (3*(j:ℝ))^d) →
      ∑ y ∈ T, (v y) ^ ((k : ℝ) - (d : ℝ)) ≤ K * (J : ℝ)^k := by
  classical
  let B := (3:ℝ)^d * 3^d
  have hB : 0 < B := by unfold B; positivity
  refine ⟨2*B,by positivity,?_⟩
  intro X T v J k hk _ hv hc
  induction J using Nat.strong_induction_on generalizing T with
  | ind J ih =>
    by_cases hJ : J = 0
    · have he : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have := (hv y hy).1.trans (hv y hy).2
        norm_num [hJ] at this
      rw [he,Finset.sum_empty]
      positivity
    have hj : 0 < J := Nat.pos_of_ne_zero hJ
    have hj' : 0 < (J:ℝ) := by exact_mod_cast hj
    let m := J/2
    have hm : m < J := by unfold m; omega
    have hm₁ : 2*(m:ℝ) ≤ J := by exact_mod_cast (show 2*m ≤ J by unfold m;omega)
    have hm₂ : (J:ℝ) ≤ 2*m+1 := by exact_mod_cast (show J ≤ 2*m+1 by unfold m;omega)
    let P := fun y => v y ≤ (m:ℝ)
    let S := T.filter P
    let U := T.filter (fun y => ¬ P y)
    let F := fun y => (v y)^((k:ℝ)-(d:ℝ))
    have hS : ∑ y ∈ S, F y ≤ 2*B*(m:ℝ)^k := by
      apply ih m hm
      · intro y hy
        obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
        exact ⟨(hv y hy).1,hy'⟩
      intro j hj
      refine le_trans ?_ (hc j hj)
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter (fun y => v y ≤ (j:ℝ)) (Finset.filter_subset P T))
    have hU : (U.card:ℝ) ≤ (3*(J:ℝ))^d := by
      refine le_trans ?_ (hc J hj)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).1
      exact Finset.mem_filter.mpr ⟨hy',(hv y hy').2⟩
    have hterm (y : X) (hy : y ∈ U) : F y * (J:ℝ)^d ≤ 3^d*(J:ℝ)^k := by
      obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
      obtain ⟨h₁,h₂⟩ := hv y hy
      have h₃ : (m:ℝ) < v y := not_le.mp hy'
      have hpos : 0 < v y := by linarith
      have he : (J:ℝ)^d ≤ 3^d * v y ^ d := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hj'.le (by linarith) _
      have hf : F y * v y ^ d = (v y)^k := by
        unfold F
        rw [Real.rpow_sub hpos,Real.rpow_natCast,Real.rpow_natCast,div_mul_cancel₀ _ (by positivity)]
      calc
        _ ≤ F y * (3^d * v y ^ d) := mul_le_mul_of_nonneg_left he (by unfold F; positivity)
        _ = 3^d * (v y)^k := by rw [mul_left_comm,hf]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le h₂ _) (by positivity)
    have hout : ∑ y ∈ U, F y ≤ B*(J:ℝ)^k := by
      apply le_of_mul_le_mul_right _ (show 0 < (J:ℝ)^d by positivity)
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hU (by positivity : 0 ≤ (3:ℝ)^d*(J:ℝ)^k)).trans ?_
      rw [mul_pow]
      unfold B
      right
      ring
    have hin : 2*(m:ℝ)^k ≤ (J:ℝ)^k := by
      have htwo : (2:ℝ) ≤ 2^k := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
      refine (mul_le_mul_of_nonneg_right htwo (pow_nonneg (Nat.cast_nonneg m) k)).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hm₁ _
    rw [← Finset.sum_filter_add_sum_filter_not T P]
    exact (add_le_add hS hout).trans (by linarith only [mul_le_mul_of_nonneg_left hin hB.le])

end TM
end

section
namespace TM
theorem mesh (d : ℕ) (hd : 3 ≤ d) (B β : ℝ) (hB : 1 ≤ B) (hβ : 1 ≤ β) (A : ℕ) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    let h := Nat.ceil (B * (((R : ℝ) ^ 2 / β) ^ (1 / (d : ℝ))))
    12 * A < h ∧ 2 * h ≤ R ∧ (A : ℝ) ^ ((d : ℝ) / 2) ≤ (R : ℝ) ∧
    (B ^ d * (R : ℝ)^2 / β ≤ (h : ℝ)^d) ∧
    (1/(2*B)^d) * β * (R : ℝ) ^ (d - 2) ≤ (((2*(R/h)+1)^d : ℕ) : ℝ) := by
  have hB0 := zero_lt_one.trans_le hB
  have hβ0 := zero_lt_one.trans_le hβ
  have hd0 : d ≠ 0 := by omega
  obtain ⟨R₀,h₀⟩ := exists_nat_ge (max (1:ℝ)
    (max (((12:ℝ)*A+1)^d * β) (max ((4*B)^d) ((A:ℝ)^((d:ℝ)/2)))))
  refine ⟨R₀,?_⟩
  intro R hR h
  have hR' : (R₀:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨h1,h2⟩ := max_le_iff.mp (h₀.trans hR')
  obtain ⟨hA,h3⟩ := max_le_iff.mp h2
  obtain ⟨h4,h5⟩ := max_le_iff.mp h3
  let t := B * (((R : ℝ) ^ 2 / β) ^ (1 / (d : ℝ)))
  have hR0 := zero_lt_one.trans_le h1
  have ht0 : 0 < t := by unfold t; positivity
  have htd : t^d = B^d * (R:ℝ)^2 / β := by
    unfold t
    rw [mul_pow,one_div,Real.rpow_inv_natCast_pow (by positivity) hd0,mul_div_assoc]
  have hlow : 12*(A:ℝ)+1 ≤ t := by
    apply le_of_pow_le_pow_left₀ hd0 ht0.le
    rw [htd,le_div_iff₀ hβ0]
    exact (hA.trans (le_self_pow₀ h1 (by decide : 2 ≠ 0))).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hB))
  have hrpow : (R:ℝ)^(d-2) * (R:ℝ)^2 = (R:ℝ)^d := by
    rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ d)]
  have hhigh : 4*t ≤ (R:ℝ) := by
    apply le_of_pow_le_pow_left₀ hd0 hR0.le
    rw [mul_pow,htd]
    calc
      _ ≤ 4^d * (B^d * (R:ℝ)^2) :=
        mul_le_mul_of_nonneg_left (div_le_self (by positivity) hβ) (by positivity)
      _ = (4*B)^d * (R:ℝ)^2 := by rw [mul_pow,mul_assoc]
      _ ≤ (R:ℝ)^(d-2) * (R:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (h4.trans (le_self_pow₀ h1 (by omega))) (sq_nonneg _)
      _ = _ := hrpow
  have hth : t ≤ (h:ℝ) := Nat.le_ceil t
  have hht : (h:ℝ) ≤ 2*t := (Nat.ceil_lt_add_one ht0.le).le.trans (by linarith)
  have hbig : 12*A < h := by
    have hle := hlow.trans hth
    exact_mod_cast (show 12*(A:ℝ)+1 ≤ (h:ℝ) from hle)
  have hsmall : 2*h ≤ R := by exact_mod_cast (show 2*(h:ℝ) ≤ R by linarith)
  refine ⟨hbig,hsmall,h5,htd ▸ pow_le_pow_left₀ ht0.le hth d,?_⟩
  have hmul : R ≤ (2*(R/h)+1)*h := by
    have hmod := Nat.mod_lt R (by omega : 0 < h)
    nlinarith [Nat.mod_add_div R h]
  have hx : (R:ℝ) ≤ ((2*(R/h)+1:ℕ):ℝ) * (2*t) :=
    (show (R:ℝ) ≤ ((2*(R/h)+1:ℕ):ℝ) * (h:ℝ) by exact_mod_cast hmul).trans
      (mul_le_mul_of_nonneg_left hht (by positivity))
  rw [Nat.cast_pow]
  apply le_of_mul_le_mul_right _ (pow_pos (mul_pos zero_lt_two ht0) d)
  calc
    _ = (R:ℝ)^(d-2)*(R:ℝ)^2 := by
      rw [mul_pow (2:ℝ) t,htd,mul_pow]
      field_simp
    _ = _ := hrpow
    _ ≤ (((2*(R/h)+1:ℕ):ℝ) * (2*t))^d := pow_le_pow_left₀ hR0.le hx _
    _ = _ := mul_pow _ _ _

end TM
end

section
namespace TM

set_option maxHeartbeats 900000 in
theorem after (d R : ℕ) (hd : 3 ≤ d)
    (C K B β m E : ℝ) (hC : 1 ≤ C) (hK : 0 < K) (hB : 1 ≤ B)
    (hB' : 128 * C^2 * K ≤ B) (hβ : 128 * C^2 ≤ β) (hm : 0 ≤ m)
    (hE : E ≤ 2*K*β/B^d) :
    ∃ L₀ : ℕ, 10 * R < L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ J r : ℝ,
      J ≤ C * (1 + E) →
      r ≤ C * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2) + J / β +
        m * (L : ℝ) ^ (1 - (d : ℝ))) → r ≤ 1 / 8 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 < C := by linarith
  have hb : 0 < B := by linarith
  have hc' : C ≤ C^2 := by nlinarith
  have ha : 1 ≤ β := by linarith
  have hp : 0 < β := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (m*β)
  refine ⟨max (10*R+1) N,by omega,?_⟩
  intro L hL J r hJ hr
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hl' : (0:ℝ) < L := by linarith
  have hn : m*β ≤ L := hN.le.trans (by exact_mod_cast (show N ≤ L by omega))
  have ha₁ : β ^ (-4 * (d : ℝ) / 5) ≤ β⁻¹ := by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le ha
      (show -4 * (d : ℝ) / 5 ≤ -1 by linarith)
  have ha₂ : β ^ (-(d : ℝ) / 2) ≤ β⁻¹ := by
    simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le ha
      (show -(d : ℝ) / 2 ≤ -1 by linarith)
  have ha₃ : m * (L : ℝ) ^ (1 - (d : ℝ)) ≤ β⁻¹ := by
    calc
      _ ≤ m * (L : ℝ) ^ (-1:ℝ) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hm
      _ ≤ β⁻¹ := by rw [Real.rpow_neg_one]; field_simp; exact hn
  have he : C^2*E/β ≤ 2/128 := by
    calc
      _ ≤ C^2*(2*K*β/B^d)/β := by gcongr
      _ = 2*C^2*K/B^d := by field_simp
      _ ≤ 2/128 := by
        have hh : B ≤ B^d := le_self_pow₀ hB (by omega)
        apply (div_le_iff₀ (by positivity)).2
        linarith
  have hj : C*(J/β) ≤ 3/128 := by
    have hai : C^2/β ≤ 1/128 := by apply (div_le_iff₀ hp).2;linarith
    calc
      _ ≤ C*(C*(1+E)/β) := by gcongr
      _ = C^2/β + C^2*E/β := by ring
      _ ≤ 3/128 := by linarith
  have hai : C*β⁻¹ ≤ 1/128 := by rw [← div_eq_mul_inv];apply (div_le_iff₀ hp).2;linarith
  calc
    r ≤ C * (β⁻¹ + β⁻¹ + J / β + β⁻¹) := by refine hr.trans ?_;gcongr
    _ ≤ 1/8 := by linarith
end TM
end

section
namespace TM

theorem scale (d R h : ℕ) (hh : 0 < h) (K : ℝ) (hK : 0 < K)
    {X : Type} (T : Finset X) (u : X → ℝ) (hu : ∀ y ∈ T, 1 ≤ u y / h)
    (p : ℝ) (hp : 0 ≤ p)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ∑ y ∈ T, (u y / h) ^ ((k : ℝ) - (d : ℝ)) ≤ K * ((2*(R/h):ℕ) : ℝ)^k) :
    (∑ y ∈ T, ((u y) ^ (2 - (d : ℝ)) + p * (u y) ^ (1 - (d : ℝ)))) ≤
      4*K*((R:ℝ)^2 + p*R)/(h:ℝ)^d := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hj : (h:ℝ) * ((2*(R/h):ℕ) : ℝ) ≤ 2*R := by
    exact_mod_cast (show h*(2*(R/h)) ≤ 2*R from by
      rw [← mul_assoc,mul_comm h,mul_assoc,mul_comm h]
      exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _))
  have hx (k:ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
      (∑ y ∈ T, (u y) ^ ((k:ℝ)-(d:ℝ))) * (h:ℝ)^d ≤ K * (2*(R:ℝ))^k := by
    calc
      _ = (h:ℝ)^k * ∑ y ∈ T, (u y / h) ^ ((k:ℝ) - (d:ℝ)) := by
        rw [Finset.sum_mul,Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro y hy
        have hy' : 0 < u y := by
          have hhy := (le_div_iff₀ hh').mp (hu y hy)
          linarith
        rw [Real.div_rpow hy'.le hh'.le,Real.rpow_sub_natCast hh'.ne',
          Real.rpow_natCast]
        field_simp
      _ ≤ (h:ℝ)^k * (K * ((2*(R/h):ℕ) : ℝ)^k) := by gcongr;exact hs k hk hk'
      _ = K * ((h:ℝ) * ((2*(R/h):ℕ) : ℝ))^k := by rw [mul_pow];ring
      _ ≤ _ := by gcongr
  have h1 := hx 1 (by decide) (by decide)
  have h2 := hx 2 (by decide) (by decide)
  norm_num only [Nat.cast_one, Nat.cast_ofNat, pow_one] at h1 h2
  apply (le_div_iff₀ (by positivity)).2
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hpos : 0 ≤ K*p*R := by positivity
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hp,hpos]

theorem avg (d R h : ℕ) (hh : 0 < h) (hR : 0 < R)
    (K B β p : ℝ) (hK : 0 < K) (hB : 1 ≤ B) (hb : 1 ≤ β)
    (hH : B^d*(R:ℝ)^2/β ≤ (h:ℝ)^d) (hp : p ≤ R)
    {X : Type} (T : Finset X) (ht : 0 < T.card) (S : X → ℝ)
    (hs : ∀ x ∈ T, S x ≤ K*((R:ℝ)^2+p*R)/(h:ℝ)^d) :
    (∑ x ∈ T, S x) / T.card ≤ 2*K*β/B^d := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have ht' : (0:ℝ) < T.card := by exact_mod_cast ht
  have hB' : 0 < B := by linarith
  have hb' : 0 < β := by linarith
  apply (div_le_iff₀ ht').2
  rw [mul_comm]
  have hhx := Finset.sum_le_card_nsmul T S _ hs
  rw [nsmul_eq_mul] at hhx
  refine hhx.trans (mul_le_mul_of_nonneg_left ?_ ht'.le)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ K * ((R:ℝ)^2 + (R:ℝ)*R) * B^d := by gcongr
    _ = 2*K*β*(B^d*(R:ℝ)^2/β) := by field_simp;ring
    _ ≤ _ := by gcongr
end TM
end

section
set_option maxHeartbeats 1000000 in

open scoped Classical in
private theorem hct6p0 : (∀ (d : ℕ), 3 ≤ d → ∀ C : ℝ, 1 ≤ C →
∃ B b c K : ℝ, 1 ≤ B ∧ 1 ≤ b ∧ 0 < c ∧ 0 < K ∧
∀ β : ℝ, b ≤ β →
let A := Nat.ceil (C * β)
∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
let h := Nat.ceil (B * (((R : ℝ) ^ 2 / β) ^ (1 / (d : ℝ))))
let X := (Fin d → ℤ)
let T : Finset X := Finset.univ.image (fun v : Fin d → Fin (2 * (R / h) + 1) =>
  fun i => ((h : ℤ) * (((v i).val : ℤ) - ((R / h : ℕ) : ℤ))))
let u := fun x y : X => ((Finset.univ.sup (fun i => (x i - y i).natAbs) : ℕ) : ℝ)
let pair := fun x y : X =>
  (u x y) ^ (2 - (d : ℝ)) + (A : ℝ) ^ ((d : ℝ) / 2) * (u x y) ^ (1 - (d : ℝ))
let S := fun x : X => ∑ y ∈ T.erase x, pair x y
let m := (T.card : ℝ)
12 * A < h ∧ 2 * h ≤ R ∧ (A : ℝ) ^ ((d : ℝ) / 2) ≤ (R : ℝ) ∧
c * β * (R : ℝ) ^ (d - 2) ≤ m ∧
(∀ x ∈ T, (∀ i, |x i| ≤ (R : ℤ)) ∧
  (∀ y ∈ T, x ≠ y → (h : ℝ) ≤ u x y) ∧
  S x ≤ K * ((R : ℝ) ^ 2 + (A : ℝ) ^ ((d : ℝ) / 2) * R) / (h : ℝ) ^ d) ∧
(∃ L₀ : ℕ, 10 * R < L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ J r : ℝ,
  J ≤ C * (1 + (∑ x ∈ T, S x) / m) →
  r ≤ C * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2) + J / β +
    m * (L : ℝ) ^ (1 - (d : ℝ))) → r ≤ 1 / 8)) := by
  classical
  intro d hd C hC
  obtain ⟨D,hD,hdy⟩ := TM.dyad d hd
  let K := 4*D
  let B := 1 + 128*C^2*K
  let b := 128*C^2
  have hK : 0 < K := by unfold K;positivity
  have hB : 1 ≤ B := by unfold B; exact le_add_of_nonneg_right (by positivity)
  have hB' : 128*C^2*K ≤ B := by unfold B;linarith
  have hb : 1 ≤ b := by unfold b;nlinarith
  have hBp : 0 < B := by linarith
  refine ⟨B,b,1/(2*B)^d,K,hB,hb,by positivity,hK,?_⟩
  intro β hβ A
  have hβ' := hb.trans hβ
  obtain ⟨R₀,h₀⟩ := TM.mesh d hd B β hB hβ' A
  refine ⟨R₀,?_⟩
  intro R hR h X T u pair S m
  obtain ⟨hh,hhr,ha,hH,hc⟩ := h₀ R hR
  have hhp : 0 < h := lt_of_le_of_lt (Nat.zero_le _) hh
  have hr : 0 < R := lt_of_lt_of_le (show 0 < 2*h by omega) hhr
  have hh' : (0:ℝ) < h := by exact_mod_cast hhp
  obtain ⟨ht,hg⟩ := TM.geo d R h hhp
  have ht' : T.card = (2*(R/h)+1)^d := ht
  have ht0 : 0 < T.card := by rw [ht'];positivity
  let p := (A:ℝ)^((d:ℝ)/2)
  have hs (x : X) (hx : x ∈ T) : S x ≤ K*((R:ℝ)^2+p*R)/(h:ℝ)^d := by
    obtain ⟨_,hy,hj⟩ := hg x hx
    apply TM.scale d R h hhp D hD (T.erase x) (u x) (fun y h => (hy y h).1)
      p (by unfold p;positivity)
    exact fun k h1 h2 => hdy X (T.erase x) (fun y => u x y / h) _ k h1 h2 hy hj
  refine ⟨hh,hhr,ha,?_,?_,?_⟩
  · unfold m;rw [ht']; exact hc
  · intro x hx
    refine ⟨(hg x hx).1,?_,hs x hx⟩
    intro y hy hxy
    have hsep := ((hg x hx).2.1 y (Finset.mem_erase.mpr ⟨Ne.symm hxy,hy⟩)).1
    simpa only [one_mul] using (le_div_iff₀ hh').mp hsep
  · exact TM.after d R hd C K B β m _ hC hK hB hB' hβ (Nat.cast_nonneg _)
      (TM.avg d R h hhp hr K B β p hK hB hβ' hH ha T ht0 S hs)
end
end

theorem Conjectures.EdgePublic.TothMeshAndReturnRate : (by
  classical
  exact (∀ (d : ℕ), 3 ≤ d → ∀ C : ℝ, 1 ≤ C →
∃ B b c K : ℝ, 1 ≤ B ∧ 1 ≤ b ∧ 0 < c ∧ 0 < K ∧
∀ β : ℝ, b ≤ β →
let A := Nat.ceil (C * β)
∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
let h := Nat.ceil (B * (((R : ℝ) ^ 2 / β) ^ (1 / (d : ℝ))))
let X := (Fin d → ℤ)
let T : Finset X := Finset.univ.image (fun v : Fin d → Fin (2 * (R / h) + 1) =>
  fun i => ((h : ℤ) * (((v i).val : ℤ) - ((R / h : ℕ) : ℤ))))
let u := fun x y : X => ((Finset.univ.sup (fun i => (x i - y i).natAbs) : ℕ) : ℝ)
let pair := fun x y : X =>
  (u x y) ^ (2 - (d : ℝ)) + (A : ℝ) ^ ((d : ℝ) / 2) * (u x y) ^ (1 - (d : ℝ))
let S := fun x : X => ∑ y ∈ T.erase x, pair x y
let m := (T.card : ℝ)
12 * A < h ∧ 2 * h ≤ R ∧ (A : ℝ) ^ ((d : ℝ) / 2) ≤ (R : ℝ) ∧
c * β * (R : ℝ) ^ (d - 2) ≤ m ∧
(∀ x ∈ T, (∀ i, |x i| ≤ (R : ℤ)) ∧
  (∀ y ∈ T, x ≠ y → (h : ℝ) ≤ u x y) ∧
  S x ≤ K * ((R : ℝ) ^ 2 + (A : ℝ) ^ ((d : ℝ) / 2) * R) / (h : ℝ) ^ d) ∧
(∃ L₀ : ℕ, 10 * R < L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ J r : ℝ,
  J ≤ C * (1 + (∑ x ∈ T, S x) / m) →
  r ≤ C * (β ^ (-4 * (d : ℝ) / 5) + β ^ (-(d : ℝ) / 2) + J / β +
    m * (L : ℝ) ^ (1 - (d : ℝ))) → r ≤ 1 / 8))) := by
  exact hct6p0
