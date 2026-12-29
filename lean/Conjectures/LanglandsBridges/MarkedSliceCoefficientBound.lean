import Mathlib

open PowerSeries

theorem Conjectures.LanglandsBridges.MarkedSliceCoefficientBound : (
by
  classical
  exact
    ∀ (a b : ℕ) (T : PowerSeries (PowerSeries ℕ)),
      let x : PowerSeries (PowerSeries ℕ) := PowerSeries.X
      let y : PowerSeries (PowerSeries ℕ) := PowerSeries.C (PowerSeries.X : PowerSeries ℕ)
      a < b →
      T = (((a + 1 : ℕ) : PowerSeries (PowerSeries ℕ)) * x + (b : PowerSeries (PowerSeries ℕ)) * y + ((b - a - 1 : ℕ) : PowerSeries (PowerSeries ℕ)) * x * y) +
        ((a : PowerSeries (PowerSeries ℕ)) * x + ((b + 1 : ℕ) : PowerSeries (PowerSeries ℕ)) * y + ((b - a : ℕ) : PowerSeries (PowerSeries ℕ)) * x * y) * T →
      ∀ (c i j : ℕ), c < i + j →
        Nat.choose (i + j - 1) c * Nat.choose (i + j) j * a ^ i * b ^ j ≤
          PowerSeries.coeff j (PowerSeries.coeff i (T ^ (c + 1)))
) := by
  classical
  intro a b T x y _ ht
  let f := fun (U : PowerSeries (PowerSeries ℕ)) (i j : ℕ) => coeff j (coeff i U)
  let L := fun (n c : ℕ) => if n = 0 then (if c = 0 then 1 else 0)
    else if c = 0 then 0 else (n-1).choose (c-1)
  have recL (n c : ℕ) : L n c + L n (c+1) = n.choose c := by
    cases n with
    | zero =>
      cases c with
      | zero => simp [L]
      | succ c => simp [L,Nat.choose_eq_zero_of_lt]
    | succ n =>
      cases c with
      | zero => simp [L]
      | succ c => simp [L,Nat.choose_succ_succ]
  let F := fun c i j => L (i+j) c * (i+j).choose j * a^i * b^j
  let A := fun (U : PowerSeries (PowerSeries ℕ)) i j =>
    (if i = 0 then 0 else a * f U (i-1) j) + (if j = 0 then 0 else b * f U i (j-1))
  have low (i j a' b' e : ℕ) (ha : a ≤ a') (hb : b ≤ b') (U : PowerSeries (PowerSeries ℕ)) :
      A U i j ≤ f ((a' * x + b' * y + e * x * y) * U) i j := by
    have hx : (if i = 0 then 0 else a * f U (i-1) j) ≤ f (a' * x * U) i j := by
      cases i with
      | zero => simp
      | succ i =>
        simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,f,x,mul_assoc,coeff_natCast_mul,
          coeff_succ_X_mul,Nat.cast_id]
        exact Nat.mul_le_mul_right _ ha
    have hy : (if j = 0 then 0 else b * f U i (j-1)) ≤ f (b' * y * U) i j := by
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,f,y,mul_assoc,coeff_natCast_mul,
          coeff_C_mul,coeff_succ_X_mul,Nat.cast_id]
        exact Nat.mul_le_mul_right _ hb
    unfold A
    refine (Nat.add_le_add hx hy).trans ?_
    simp only [f,add_mul,map_add]
    exact Nat.le_add_right _ _
  have bound (n i j : ℕ) (hij : i+j = n) : ∀ c : ℕ, F c i j ≤ f (T^c) i j := by
    induction n generalizing i j with
    | zero =>
      have hi : i=0 := by omega
      have hj : j=0 := by omega
      subst i j
      rintro (_|c) <;> simp [F,L,f]
    | succ n ih =>
      intro k
      cases k with
      | zero => simp [F,L,show ¬(i=0 ∧ j=0) by omega]
      | succ c =>
        have hp : A (T^c) i j + A (T^(c+1)) i j ≤ f (T^(c+1)) i j := by
          have eq : T^(c+1) =
              ((a+1 : ℕ) * x + b * y + (b-a-1 : ℕ) * x * y) * T^c +
              (a * x + (b+1 : ℕ) * y + (b-a : ℕ) * x * y) * T^(c+1) := by
            nth_rw 1 [pow_succ']
            nth_rw 1 [ht]
            rw [add_mul,mul_assoc _ T _,← pow_succ']
          conv_rhs => rw [eq]
          exact Nat.add_le_add (low _ _ _ _ _ (by omega) le_rfl _)
            (low _ _ _ _ _ le_rfl (by omega) _)
        apply le_trans _ hp
        have prev (u v : ℕ) (h : u+v = n) :
            n.choose c * n.choose v * a^u * b^v ≤ f (T^c) u v + f (T^(c+1)) u v := by
          refine le_trans ?_ (Nat.add_le_add (ih u v h c) (ih u v h (c+1)))
          unfold F
          rw [h,← recL n c]
          exact le_of_eq (by ring)
        have hx : (if i=0 then 0 else a * (n.choose c * n.choose j * a^(i-1) * b^j)) ≤
            (if i=0 then 0 else a * f (T^c) (i-1) j) +
            (if i=0 then 0 else a * f (T^(c+1)) (i-1) j) := by
          split
          · simp
          · rw [← mul_add]; exact Nat.mul_le_mul_left _ (prev _ _ (by omega))
        have hy : (if j=0 then 0 else b * (n.choose c * n.choose (j-1) * a^i * b^(j-1))) ≤
            (if j=0 then 0 else b * f (T^c) i (j-1)) +
            (if j=0 then 0 else b * f (T^(c+1)) i (j-1)) := by
          split
          · simp
          · rw [← mul_add]; exact Nat.mul_le_mul_left _ (prev _ _ (by omega))
        unfold A
        rw [add_add_add_comm]
        refine le_trans ?_ (Nat.add_le_add hx hy)
        unfold F
        rw [hij]
        simp only [L,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
        apply le_of_eq
        cases i with
        | zero =>
          have hj : j=n+1 := by omega
          subst j
          simp [pow_succ]
          ring
        | succ i =>
          cases j with
          | zero => simp [pow_succ]; ring
          | succ j =>
            simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Nat.choose_succ_succ,pow_succ]
            ring
  intro c i j hc
  simpa only [F,L,ite_eq_right (show i+j ≠ 0 by omega),Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,f] using
    bound (i+j) i j rfl (c+1)

