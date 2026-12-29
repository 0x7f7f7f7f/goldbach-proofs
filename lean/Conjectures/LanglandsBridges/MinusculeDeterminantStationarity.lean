import Mathlib

namespace StatSeat

theorem row : (by
  classical
  exact
    ∀ (k I F : Type) [Field k] [CharP k 2] [Fintype I] [DecidableEq I]
      (o j : I) (S : Finset I) (n m d : ℕ) (w : I → ℕ)
      (base test : F),
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let M := Matrix I I R
      let _L := n - m
      let D : M := Matrix.diagonal (fun i => t^(w i))
      2 ≤ n → o ∉ S → j ∈ S →
      w o = m → w j = m+d → (∀ i, (i ≠ o → m+d ≤ w i)) →
      ∀ (A V W : M) (H B : F → M) (P u : R),
        let G := fun h => V * D * H h
        let station := ∀ (h : F) (a : I → R),
          let row := fun i => ∑ l, a l * G h l i
          PowerSeries.coeff (n-1)
            (row o * (P + B h o o) + ∑ i ∈ S, row i * B h i o) = 0
        (∀ i, A o i = if i = j then 1 else 0) →
        V * W = 1 → W * V = 1 →
        (∀ i l, PowerSeries.coeff 0 (V i l) = if i = l then 1 else 0) →
        V j o = u * V o o →
        H base = 1 → (∀ i, H test i o = (if i = o then 1 else 0) +
          (if i = j then 1 else 0)) →
        (∀ h, A * G h = G h * B h) →
        (∀ h i, (i ≠ o → i ∉ S → B h i o = 0)) →
        let _M0 := W * A * V
        (station ↔ ∀ (h : F) (i : I), t^n ∣ ((A + P • (1 : M)) * G h) i o)) := by
  classical
  intro k I F _ _ _ _ o j S n m d w base test R t M L D hn ho _ _ _ _ A V W H B P u
    G station _ _ _ _ _ _ _ hAG hB M0
  let Z (h : F) (i : I) := ((A + P • (1 : M)) * G h) i o
  have col (h : F) (i : I) :
      Z h i = G h i o * (P + B h o o) + ∑ l ∈ S, G h i l * B h l o := by
    have hsum : (∑ l, G h i l * B h l o) = ∑ l ∈ insert o S, G h i l * B h l o := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro l _ hl
      rw [Finset.mem_insert, not_or] at hl
      rw [hB h l hl.1 hl.2, mul_zero]
    unfold Z
    rw [add_mul, Matrix.smul_mul, one_mul, hAG, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, hsum, Finset.sum_insert ho]
    ring
  have expand (h : F) (a : I → R) :
      ((∑ l, a l * G h l o) * (P + B h o o) +
        ∑ i ∈ S, (∑ l, a l * G h l i) * B h i o) = ∑ l, a l * Z h l := by
    simp_rw [col, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := S)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, ← mul_add]
  constructor
  · intro hs h i
    change t^n ∣ Z h i
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro l hl
    have hh := hs h (fun j => if j = i then t^(n-1-l) else 0)
    dsimp only at hh
    rw [expand] at hh
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hh
    have hidx : l + (n-1-l) = n-1 := by omega
    exact (PowerSeries.coeff_X_pow_mul (Z h i) (n-1-l) l).symm.trans
      (by rw [hidx]; exact hh)
  · intro hdiv h a
    dsimp only
    rw [expand]
    apply (PowerSeries.X_pow_dvd_iff.mp _ (n-1) (by omega : n-1 < n))
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hdiv h i) _

end StatSeat

namespace StatSeat

theorem readout : (by
  classical
  exact
    ∀ (k I F : Type) [Field k] [CharP k 2] [Fintype I] [DecidableEq I]
      (o j : I) (S : Finset I) (n m d : ℕ) (w : I → ℕ)
      (base test : F),
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let M := Matrix I I R
      let L := n - m
      let D : M := Matrix.diagonal (fun i => t^(w i))
      2 ≤ n → o ∉ S → j ∈ S →
      w o = m → w j = m+d → (∀ i, (i ≠ o → m+d ≤ w i)) →
      ∀ (A V W : M) (H B : F → M) (P u : R),
        let G := fun h => V * D * H h
        let _station := ∀ (h : F) (a : I → R),
          let row := fun i => ∑ l, a l * G h l i
          PowerSeries.coeff (n-1)
            (row o * (P + B h o o) + ∑ i ∈ S, row i * B h i o) = 0
        (∀ i, A o i = if i = j then 1 else 0) →
        V * W = 1 → W * V = 1 →
        (∀ i l, PowerSeries.coeff 0 (V i l) = if i = l then 1 else 0) →
        V j o = u * V o o →
        H base = 1 → (∀ i, H test i o = (if i = o then 1 else 0) +
          (if i = j then 1 else 0)) →
        (∀ h, A * G h = G h * B h) →
        (∀ h i, (i ≠ o → i ∉ S → B h i o = 0)) →
        let M0 := W * A * V
        (L ≤ d → t^L ∣ M0 o o - u)) := by
  classical
  intro k I F _ _ _ _ o j S n m d w base test R t M L D _ _ _ hwo _ hw A V W H B P u
    G station hA hVW hWV hV0 hu hbase _ hAG _ M0 hld
  have hmain := hAG base
  unfold G at hmain
  rw [hbase, mul_one] at hmain
  have hD : M0 * D = D * B base := by
    calc
      M0 * D = W * (A * (V * D)) := by simp only [M0, mul_assoc]
      _ = W * (V * D * B base) := by rw [hmain]
      _ = D * B base := by rw [← mul_assoc, ← mul_assoc, hWV, one_mul]
  have hdvd (i : I) (hi : i ≠ o) : t^L ∣ M0 i o := by
    have he := congrArg (fun T : M => T i o) hD
    change (M0 * D) i o = (D * B base) i o at he
    unfold D at he
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hwo, mul_comm (M0 i o)] at he
    have ht : t ≠ 0 := PowerSeries.X_ne_zero
    apply (mul_dvd_mul_iff_left (pow_ne_zero m ht)).mp
    rw [← pow_add, he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow t ((Nat.add_le_add_left hld m).trans (hw i hi))) _
  have hv : IsUnit (V o o) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hV0, ite_eq_left rfl]
    exact isUnit_one
  have hAV : A * V = V * M0 := by
    unfold M0
    rw [← mul_assoc V, ← mul_assoc V W A, hVW, one_mul]
  have hsum : u * V o o = ∑ i, V o i * M0 i o := by
    calc
      u * V o o = V j o := hu.symm
      _ = (A * V) o o := by rw [Matrix.mul_apply]; simp [hA]
      _ = _ := by rw [hAV, Matrix.mul_apply]
  rw [← hv.dvd_mul_left, mul_sub, mul_comm (V o o) u, hsum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ o), sub_add_cancel_left]
  exact dvd_neg.mpr (Finset.dvd_sum fun i hi =>
    dvd_mul_of_dvd_right (hdvd i (Finset.mem_erase.mp hi).1) _)

end StatSeat

theorem Conjectures.LanglandsBridges.MinusculeDeterminantStationarity : (by
  classical
  exact
    ∀ (k I F : Type) [Field k] [CharP k 2] [Fintype I] [DecidableEq I]
      (o j : I) (S : Finset I) (n m d : ℕ) (w : I → ℕ)
      (base test : F),
      let R := PowerSeries k
      let t : R := PowerSeries.X
      let M := Matrix I I R
      let L := n - m
      let D : M := Matrix.diagonal (fun i => t^(w i))
      2 ≤ n → o ∉ S → j ∈ S →
      w o = m → w j = m+d → (∀ i, (i ≠ o → m+d ≤ w i)) →
      ∀ (A V W : M) (H B : F → M) (P u : R),
        let G := fun h => V * D * H h
        let station := ∀ (h : F) (a : I → R),
          let row := fun i => ∑ l, a l * G h l i
          PowerSeries.coeff (n-1)
            (row o * (P + B h o o) + ∑ i ∈ S, row i * B h i o) = 0
        (∀ i, A o i = if i = j then 1 else 0) →
        V * W = 1 → W * V = 1 →
        (∀ i l, PowerSeries.coeff 0 (V i l) = if i = l then 1 else 0) →
        V j o = u * V o o →
        H base = 1 → (∀ i, H test i o = (if i = o then 1 else 0) +
          (if i = j then 1 else 0)) →
        (∀ h, A * G h = G h * B h) →
        (∀ h i, (i ≠ o → i ∉ S → B h i o = 0)) →
        let M0 := W * A * V
        (station ↔ ∀ (h : F) (i : I), t^n ∣ ((A + P • (1 : M)) * G h) i o) ∧
        (station ↔ L ≤ d ∧ (0 < L → t^L ∣ M0 o o - P)) ∧
        (L ≤ d → t^L ∣ M0 o o - u) ∧
        (station ↔ L ≤ d ∧ (0 < L → t^L ∣ u - P))) := by
  classical
  intro k I F _ _ _ _ o j S n m d w base test R t M L D hn ho hj hwo hwj hw A V W H B P u
    G station hA hVW hWV hV0 hVjo hbase htest hAG hB M0
  have hs := StatSeat.row k I F o j S n m d w base test hn ho hj hwo hwj hw A V W H B P u
    hA hVW hWV hV0 hVjo hbase htest hAG hB
  have hne : o ≠ j := fun eq => ho (eq.symm ▸ hj)
  have htn : t ≠ 0 := PowerSeries.X_ne_zero
  have htu : ¬ IsUnit t := by
    change ¬IsUnit (PowerSeries.X : PowerSeries k)
    simp [PowerSeries.isUnit_iff_constantCoeff]
  have shift (x : R) : t^n ∣ x * t^m ↔ t^L ∣ x := by
    by_cases h : m ≤ n
    · rw [show t^n = t^m * t^L by rw [← pow_add, show m+L = n by omega], mul_comm x,
        mul_dvd_mul_iff_left (pow_ne_zero _ htn)]
    · rw [show L = 0 by omega, pow_zero]
      exact iff_of_true (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) x) (one_dvd _)
  have huj : IsUnit (M0 o j) := by
    let c : R →+* k := PowerSeries.constantCoeff
    have hv : c.mapMatrix V = (1 : Matrix I I k) := by
      ext i l
      change PowerSeries.constantCoeff (V i l) = _
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hV0, Matrix.one_apply]
    have hz : c.mapMatrix W = (1 : Matrix I I k) := by
      have hx := congrArg (fun Z : M => c.mapMatrix Z) hWV
      simpa only [map_mul,hv,mul_one,map_one] using hx
    have he : c.mapMatrix M0 = c.mapMatrix A := by
      simp only [M0,map_mul,hz,hv,one_mul,mul_one]
    have hj' : c (M0 o j) = 1 := by
      change c.mapMatrix M0 o j = _
      rw [he]
      change c (A o j) = _
      simp [hA]
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    exact hj'.symm ▸ isUnit_one
  let K : M := (M0 + P • (1 : M)) * D
  let Z : F → M := fun h => (A + P • (1 : M)) * G h
  have mul (h : F) : W * Z h = K * H h := by
    have u' : W * (A + P • (1 : M)) * V = M0 + P • (1 : M) := by
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,hWV]
    dsimp only [Z,G,K]
    simp only [← mul_assoc,u']
  have expand (h : F) : Z h = V * (K * H h) := by
    rw [← mul, ← mul_assoc, hVW, one_mul]
  have left (U X : M) (j : I) (hx : ∀ i, t^n ∣ X i j) (i : I) : t^n ∣ (U * X) i j := by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hx l) _
  have koo : K o o = (M0 o o - P) * t^m := by
    have hz : (1 : R) + 1 = 0 := by
      simpa only [map_add, map_one, map_zero] using
        congrArg (fun a : k => PowerSeries.C a) (CharTwo.add_self_eq_zero (1 : k))
    have hnP : -P = P := by
      apply neg_eq_of_add_eq_zero_left
      simpa only [add_mul,one_mul,zero_mul] using congrArg (fun z : R => z * P) hz
    unfold K D
    rw [Matrix.mul_diagonal,hwo,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one,sub_eq_add_neg,hnP]
  have equiv : station ↔ L ≤ d ∧ (0 < L → t^L ∣ M0 o o - P) := by
    rw [show station ↔ ∀ h i, t^n ∣ Z h i o from hs]
    constructor
    · intro hz
      have hd (h : F) : t^n ∣ (K * H h) o o := by
        rw [← mul]
        exact left _ _ o (hz h) o
      have hb := hd base
      rw [hbase,mul_one] at hb
      have htt := hd test
      have hex : (K * H test) o o = K o o + K o j := by
        rw [Matrix.mul_apply]
        simp_rw [htest, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
        simp
      rw [hex, dvd_add_right hb] at htt
      have koj : K o j = M0 o j * t^(m+d) := by
        unfold K D
        rw [Matrix.mul_diagonal,hwj,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hne,
          smul_zero,add_zero]
      rw [koj,huj.dvd_mul_left,pow_dvd_pow_iff htn htu] at htt
      rw [koo,shift] at hb
      exact ⟨by omega, fun _ => hb⟩
    · rintro ⟨hld,hk⟩ h i
      have hD : M0 * D = D * B base := by
        have hmain := hAG base
        unfold G at hmain
        rw [hbase,mul_one] at hmain
        calc
          M0 * D = W * (A * (V * D)) := by simp only [M0, mul_assoc]
          _ = W * (V * D * B base) := by rw [hmain]
          _ = D * B base := by rw [← mul_assoc, ← mul_assoc, hWV, one_mul]
      have hd (r s : I) : t^n ∣ K r s := by
        by_cases he : s = o
        · subst s
          by_cases hr : r = o
          · subst r
            rw [koo,shift]
            by_cases hp : 0 < L
            · exact hk hp
            · rw [show L = 0 by omega,pow_zero]
              exact one_dvd _
          · have hb := congrArg (fun X : M => X r o) hD
            change (M0 * D) r o = (D * B base) r o at hb
            unfold D at hb
            rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hb
            unfold K D
            rw [Matrix.mul_diagonal,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hr,
              smul_zero,add_zero,hb]
            exact dvd_mul_of_dvd_left (pow_dvd_pow t (by have := hw r hr; omega)) _
        · unfold K D
          rw [Matrix.mul_diagonal]
          exact dvd_mul_of_dvd_right (pow_dvd_pow t (by have := hw s he; omega)) _
      rw [expand]
      apply left
      intro r
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun s _ => dvd_mul_of_dvd_left (hd r s) _
  have hu := StatSeat.readout k I F o j S n m d w base test hn ho hj hwo hwj hw A V W H B P u
    hA hVW hWV hV0 hVjo hbase htest hAG hB
  refine ⟨hs,equiv,hu,?_⟩
  rw [equiv]
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨h, fun l => ?_⟩
    convert dvd_sub (hp l) (hu h) using 1
    ring
  · rintro ⟨h,hp⟩
    refine ⟨h, fun l => ?_⟩
    convert dvd_add (hu h) (hp l) using 1
    ring
