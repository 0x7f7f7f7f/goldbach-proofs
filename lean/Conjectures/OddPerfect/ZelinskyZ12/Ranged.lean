import Conjectures.OddPerfect.ZelinskyZ12.Maps

-- SPDX-License-Identifier: Apache-2.0

/-!
# Moving the origin of a discrete polynomial

Pascal translation by one adds neighboring coefficients. Its inverse
is computed by downward substitution. A coefficient ratio bound keeps
this operation exact in the natural numbers for m steps.
-/

namespace Zed12.Ranged
open Newton
noncomputable section

def undo (c : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => c i
  | k+1 => c i - undo c (i+1) k

def earlier (k : ℕ) (c : ℕ → ℕ) (i : ℕ) :=
  if i ≤ k then undo c i (k-i) else 0

def back (k : ℕ) (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun i => if i ≤ k then c i else 0
  | t+1 => earlier k (back k c t)

variable {c : ℕ → ℕ} {a D U Y k m n t i j d E : ℕ}

theorem undo_le (c : ℕ → ℕ) (i k : ℕ) : undo c i k ≤ c i := by
  cases k <;> simp [undo]

theorem back_cut (c : ℕ → ℕ) {i k : ℕ} (hi : k < i) (t : ℕ) :
    back k c t i = 0 := by
  cases t <;> simp [back,earlier,hi.not_ge]

theorem back_le (k : ℕ) (c : ℕ → ℕ) (t i : ℕ) : back k c t i ≤ c i := by
  induction t with
  | zero => simp only [back]; split <;> omega
  | succ t ih =>
    rw [back,earlier]
    split
    · exact (undo_le _ _ _).trans ih
    · exact Nat.zero_le _

theorem back_floor (k : ℕ) (c : ℕ → ℕ) (t : ℕ) {i : ℕ} (hi : i ≤ k) :
    c i ≤ back k c t i + t*c (i+1) := by
  induction t with
  | zero => simp [back,hi]
  | succ t ih =>
    have hu := back_le k c t (i+1)
    rw [back,earlier,ite_eq_left hi,Nat.succ_mul]
    cases h : k-i with
    | zero => rw [undo]; omega
    | succ u =>
      have := undo_le (back k c t) (i+1) u
      rw [undo.eq_2]
      omega

def Slopes (k m : ℕ) (c : ℕ → ℕ) : Prop := ∀ i < k, m*c (i+1) ≤ c i

theorem slopes (hk : (m+1)*(D*k) ≤ a) (ha : D*k < a) (hy : Y ≤ D*(U/a)) :
    Slopes k m (coeff a D U Y) := by
  intro i hi
  have hi' : i+1 ≤ k := hi
  let f := coeff a D U Y
  have hd := Nat.mul_le_mul_left D hi'
  have hh := (Nat.mul_le_mul_left (m+1) hd).trans hk
  by_cases hD : D = 0
  · simp [coeff.eq_2,hD]
  have hp : 0 < D*(i+1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  obtain ⟨r,hr⟩ := coefficient_slack hy i (by omega : D*(i+1) ≤ a)
  apply Nat.le_of_mul_le_mul_left _ hp
  have h₁ := Nat.mul_le_mul_right (f (i+1)) hh
  unfold f at h₁
  linear_combination h₁ + hr + (Nat.zero_le (if i = 0 then Y else 0)) + (Nat.zero_le r)

theorem back_add (hs : Slopes k m c) (ht : t < m) (i : ℕ) :
    back k c (t+1) i + back k c (t+1) (i+1) = back k c t i := by
  rcases lt_trichotomy i k with hi|rfl|hi
  · have h₀ := back_floor k c t hi.le
    have h₁ := back_le k c (t+1) (i+1)
    have h₂ := (Nat.mul_le_mul_right (c (i+1)) (show t+1 ≤ m from ht)).trans (hs i hi)
    rw [Nat.succ_mul] at h₂
    have h₃ : back k c (t+1) (i+1) ≤ back k c t i := by omega
    have h₄ : back k c (t+1) i = back k c t i - back k c (t+1) (i+1) := by
      rw [back]
      simp only [earlier,ite_eq_left hi.le,ite_eq_left (show i+1 ≤ k from hi),
        show k-i=k-(i+1)+1 by omega,undo.eq_2]
    rw [h₄,Nat.sub_add_cancel h₃]
  · rw [back_cut c (Nat.lt_succ_self _),Nat.add_zero,back]
    simp [earlier,undo]
  · rw [back_cut c hi,back_cut c (show k < i+1 by omega),back_cut c hi,zero_add]

theorem poly_advance (f g : ℕ → ℕ) (h : ∀ i, f i + f (i+1) = g i) (j k : ℕ) :
    poly f (j+1) k + f (k+1)*j.choose k = poly g j k := by
  induction k with
  | zero => simpa only [poly,Nat.choose_zero_right,mul_one] using h 0
  | succ k ih =>
    rw [poly.eq_2,poly.eq_2 g, Nat.choose_succ_succ,← h]
    linear_combination ih

theorem poly_equal (f g : ℕ → ℕ) (j : ℕ) {k : ℕ} (h : ∀ i ≤ k, f i = g i) :
    poly f j k = poly g j k := by
  induction k with
  | zero => exact h 0 (by omega)
  | succ k ih => rw [poly,poly,ih (fun _ hi => h _ (by omega)),h _ (by omega)]

theorem back_advance (hs : Slopes k m c) (ht : t < m) (j : ℕ) :
    poly (back k c (t+1)) (j+1) k = poly (back k c t) j k := by
  simpa only [back_cut c (Nat.lt_succ_self k),zero_mul,add_zero] using
    poly_advance _ _ (back_add hs ht) j k

theorem at_shift (hs : Slopes k m c) {u v : ℕ} (hu : u ≤ v) (hv : v ≤ m) (j : ℕ) :
    poly (back k c v) (v-u+j) k = poly (back k c u) j k := by
  induction v, hu using Nat.le_induction generalizing j with
  | base => simp
  | succ v huv ih =>
    rw [show v+1-u+j=v-u+j+1 by omega,back_advance hs (by omega)]
    exact ih (by omega) _

theorem zero_poly (f : ℕ → ℕ) (k : ℕ) : poly f 0 k = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [poly,ih]

theorem after_center (hs : Slopes k m c) (hj : m ≤ j) :
    poly (back k c m) j k = poly c (j-m) k := by
  have hu := at_shift hs (Nat.zero_le m) (le_refl _) (j-m)
  rw [show m-0+(j-m)=j by omega,poly_equal (back k c 0) c (j-m) (k:=k)
    (by intro i hi; simp [back,hi])] at hu
  exact hu

theorem before_center (hs : Slopes k m c) (hj : j ≤ m) :
    poly (back k c m) j k = back k c (m-j) 0 := by
  have hu := at_shift hs (Nat.sub_le m j) (le_refl _) 0
  rwa [show m-(m-j)+0=j by omega,zero_poly] at hu

theorem horner_advance (f g : ℕ → ℕ) (h : ∀ i, f i + f (i+1) = g i) (d k : ℕ) :
    (d+1)*numer f d 0 k + f (k+1) = numer g d 0 k + d^(k+1)*f 0 := by
  induction k with
  | zero =>
    simp only [numer,← h]
    ring
  | succ k ih =>
    rw [numer.eq_2,numer.eq_2 g,weight_zero,← h, pow_succ d (k+1)]
    linear_combination d * ih

theorem horner_equal (f g : ℕ → ℕ) (d : ℕ) {k : ℕ} (h : ∀ i ≤ k, f i = g i) :
    numer f d 0 k = numer g d 0 k := by
  induction k with
  | zero => exact h 0 (by omega)
  | succ k ih => rw [numer,numer,ih (fun _ hi => h _ (by omega)),h _ (by omega)]


section

variable {c : ℕ → ℕ} {k m n t i j d E z : ℕ}

theorem back_congr (hs : Slopes k m c) (ht : t ≤ m) (d E : ℕ) :
    (d+1)^t * numer (shift (back k c t) E) d 0 k ≡
      numer (shift c E) d 0 k [MOD d^(k+1)] := by
  induction t with
  | zero =>
    rw [pow_zero,one_mul]
    apply congrArg (fun x : ℕ => x % d^(k+1))
    apply horner_equal
    intro i hi
    simp only [shift,back,ite_eq_left hi,ite_eq_left (Nat.zero_le k)]
  | succ t ih =>
    have ha (i : ℕ) :
        shift (back k c (t+1)) E i + shift (back k c (t+1)) E (i+1) =
          shift (back k c t) E i := by
      cases i with
      | zero =>
        simp only [shift,ite_true,Nat.succ_ne_zero,ite_false]
        have := back_add hs (show t < m from ht) 0
        omega
      | succ i => simpa [shift] using back_add hs (show t < m from ht) (i+1)
    have hd := horner_advance _ _ ha d k
    rw [show shift (back k c (t+1)) E (k+1) = 0 by
      simp [shift,back_cut c (Nat.lt_succ_self k)], add_zero] at hd
    rw [pow_succ (d+1) t, mul_assoc,hd]
    have h₁ : numer (shift (back k c t) E) d 0 k + d^(k+1)*shift (back k c (t+1)) E 0 ≡
        numer (shift (back k c t) E) d 0 k [MOD d^(k+1)] := by
      rw [add_comm (numer _ _ _ _)]
      exact Nat.ModEq.modulus_mul_add
    exact (h₁.mul_left _).trans (ih (by omega))

theorem back_num (hs : Slopes k m c) (hc : z*(d+1)^m ≡ 1 [MOD d^(k+1)]) (E : ℕ) :
    z * numer (shift c E) d 0 k ≡
      numer (shift (back k c m) E) d 0 k [MOD d^(k+1)] := by
  have hb := ((back_congr hs (le_refl m) d E).symm.mul_left z)
  rw [← mul_assoc] at hb
  apply hb.trans
  simpa only [one_mul] using hc.mul_right (numer (shift (back k c m) E) d 0 k)

theorem div_then_lane {v w r B : ℕ} (h : v ≡ w [MOD r]) (hi : i < n) :
    (v*B^n / r) / B^i % B = (w*B^n / r) / B^i % B := by
  have h₁ := h.mul_right' (B^n)
  have h₂ := congrArg (fun a : ℕ => a / r)
    (show v*B^n % (r*B^n) = w*B^n % (r*B^n) from h₁)
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at h₂
  have h₃ : (v*B^n/r) ≡ (w*B^n/r) [MOD B^(i+1)] :=
    Nat.ModEq.of_dvd (pow_dvd_pow B hi) (show _ ≡ _ [MOD B^n] from h₂)
  unfold Nat.ModEq at h₃
  rw [pow_succ] at h₃
  have h₄ := congrArg (fun x : ℕ => x / B^i) h₃
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at h₄
  exact h₄

theorem beta_digit (hs : Slopes k m c) (hc : z*(d+1)^m ≡ 1 [MOD d^(k+1)])
    (hi : i < n) (E : ℕ) :
    (numer (shift c E) d 0 k * (z*(d+1)^n) / d^(k+1)) / (d+1)^i % (d+1) =
      packed (shift (back k c m) E) d n k / (d+1)^i % (d+1) := by
  unfold packed
  rw [mul_left_comm _ z,←mul_assoc z,mul_comm ((d+1)^n)]
  exact div_then_lane (back_num hs hc E) hi

end


section

def defect (a D U Y : ℕ) (c : ℕ → ℕ) : ℕ → ℤ
  | 0 => (U:ℤ) - (a:ℤ)*c 0
  | i+1 => (D:ℤ)*↑(i+1 : ℕ)*↑(c i + c (i+1)) - (a:ℤ)*c (i+1) -
      ↑(if i = 0 then Y else 0)

theorem defect_step (a D U Y : ℕ) (f g : ℕ → ℕ) (h : ∀ i, f i + f (i+1) = g i)
    (i : ℕ) :
    defect a D U Y g i = defect (a+D) D (U+Y) Y f i +
      defect (a+D) D (U+Y) Y f (i+1) := by
  cases i with
  | zero =>
    simp only [defect,←h,ite_true]
    push_cast
    ring
  | succ i =>
    simp only [defect,←h,Nat.succ_ne_zero,ite_false]
    push_cast
    ring

variable {c : ℕ → ℕ} {a D U Y k m n t i j d E : ℕ}

theorem at_origin (ht : D*k < a) (hy : Y ≤ D*(U/a)) (hi : i ≤ k) :
    (defect a D U Y (back k (coeff a D U Y) 0) i).natAbs ≤ a := by
  cases i with
  | zero =>
    simp only [defect,back,ite_eq_left hi,coeff]
    have hx := Nat.div_add_mod U a
    have hp := Nat.mod_lt U (show 0 < a by omega)
    rw [← Int.natCast_mul]
    omega
  | succ i =>
    let c := coeff a D U Y
    let b := if i = 0 then Y else 0
    let t := D*(i+1)
    let s := (t*c i-b) % (a-t)
    have ht' : t < a := lt_of_le_of_lt (Nat.mul_le_mul_left D hi) ht
    have h₁ : b ≤ t*c i := by
      unfold b
      split
      · subst i
        simpa only [t,c,coeff,Nat.zero_add,Nat.mul_one] using hy
      · exact Nat.zero_le _
    have h₂ : s ≤ a :=
      (Nat.mod_lt _ (Nat.sub_pos_of_lt ht')).le.trans (Nat.sub_le _ _)
    have h₃ : a*c (i+1) + b + s = t*(c i+c (i+1)) := by
      have hx : (a-t)*c (i+1) + s = t*c i - b := by
        change (a-t)*((t*c i-b)/(a-t))+(t*c i-b) % (a-t)=t*c i-b
        exact Nat.div_add_mod _ _
      rw [Nat.sub_mul] at hx
      rw [Nat.mul_add]
      have := Nat.mul_le_mul_right (c (i+1)) ht'.le
      omega
    simp only [defect,back,ite_eq_left hi,ite_eq_left (show i ≤ k by omega)]
    rw [← Int.natCast_mul,← Int.natCast_mul,← Int.natCast_mul]
    change ((↑(t*(c i+c (i+1))) : ℤ) - ↑(a*c (i+1)) - ↑b).natAbs ≤ a
    omega

theorem back_last (c : ℕ → ℕ) (k t : ℕ) : back k c t k = c k := by
  induction t with
  | zero => simp [back]
  | succ t ih => simp [back,earlier,undo,ih]

theorem last_loss (a D U Y t : ℕ) (hk : 0 < k) (c : ℕ → ℕ) :
    (defect a D U Y (back k c t) (k+1)).natAbs = D*(k+1)*c k := by
  simp [defect,back_last,back_cut c (Nat.lt_succ_self k),hk.ne']
  have h : (↑D * (↑k + 1) * ↑(c k) : ℤ) = ↑(D*(k+1)*c k) := by push_cast; rfl
  rw [h,Int.natAbs_natCast]

def margin (a M k t i : ℕ) : ℕ :=
  (if i ≤ k then a*(t+(k-i)).choose (k-i) else 0) +
    M*(t+(k+1-i)).choose (k+1-i)

theorem margin_add (a M t : ℕ) (hi : i ≤ k) :
    margin a M k t i + margin a M k (t+1) (i+1) = margin a M k (t+1) i := by
  have h (r : ℕ) : (t+(r+1)).choose (r+1) + (t+1+r).choose r =
      (t+1+(r+1)).choose (r+1) := by
    rw [show t+1+(r+1)=t+(r+1)+1 by omega,Nat.choose_succ_succ,add_comm,
        show t+1+r=t+(r+1) by omega]
  unfold margin
  rw [add_add_add_comm]
  congr 1
  · rcases hi.eq_or_lt with h'|h'
    · subst i; simp
    · simp only [ite_eq_left hi,ite_eq_left (show i+1 ≤ k from h')]
      rw [← Nat.mul_add, show k-i=k-(i+1)+1 by omega, h]
  · rw [← Nat.mul_add, show k+1-i=k+1-(i+1)+1 by omega, h]

theorem margin_prop {M : ℕ} (r : ℕ → ℕ → ℤ)
    (h₀ : ∀ i ≤ k, (r 0 i).natAbs ≤ a) (hl : ∀ t, (r t (k+1)).natAbs = M)
    (hs : ∀ t < m, ∀ i, r t i = r (t+1) i + r (t+1) (i+1))
    (ht : t ≤ m) (hi : i ≤ k+1) : (r t i).natAbs ≤ margin a M k t i := by
  induction t generalizing i with
  | zero =>
    rcases hi.eq_or_lt with rfl|hi
    · simp [hl,margin]
    · have hi' : i ≤ k := Nat.le_of_lt_succ hi
      simp only [margin,ite_eq_left hi',Nat.zero_add,Nat.choose_self,mul_one]
      exact (h₀ i hi').trans (Nat.le_add_right _ _)
  | succ t ih =>
    induction hi using Nat.decreasingInduction with
    | self => simp [hl,margin]
    | of_succ i hi hi' =>
      have hu : t < m := ht
      have hj : i ≤ k := Nat.le_of_lt_succ hi
      rw [← margin_add a M t hj,eq_sub_of_add_eq (hs t hu i).symm]
      exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (ih (by omega) hi.le) hi')

theorem left_loss (hk : 0 < k) (ht : D*k < a) (hy : Y ≤ D*(U/a))
    (hs : Slopes k m (coeff a D U Y)) (hu : t ≤ m) :
    let c := coeff a D U Y
    ((↑(U+Y*t) : ℤ) - ↑(a+D*t)*↑(back k c t 0)).natAbs ≤
      a*(t+k).choose k + D*(k+1)*c k * (t+(k+1)).choose (k+1) := by
  let c := coeff a D U Y
  let r (t : ℕ) := defect (a+D*t) D (U+Y*t) Y (back k c t)
  have h₀ (i : ℕ) (hi : i ≤ k) : (r 0 i).natAbs ≤ a := by
    simpa only [r,c,mul_zero,add_zero] using at_origin ht hy hi
  have hl (t : ℕ) : (r t (k+1)).natAbs = D*(k+1)*c k := last_loss _ _ _ _ t hk c
  have hx (t : ℕ) (h : t < m) (i : ℕ) : r t i = r (t+1) i + r (t+1) (i+1) := by
    unfold r
    rw [Nat.mul_succ,Nat.mul_succ,← add_assoc,← add_assoc U]
    exact defect_step _ _ _ _ _ _ (back_add hs h) _
  have hb := margin_prop r h₀ hl hx hu (Nat.zero_le _)
  simpa only [r,defect,c,margin,Nat.sub_zero,ite_eq_left (Nat.zero_le k)] using hb

end


section

def ways (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => ways n i * (n-i) / (i+1)

def total (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => total n i + ways n (i+1)

theorem ways_eq (n i : ℕ) : ways n i = n.choose i := by
  induction i with
  | zero => simp [ways]
  | succ i ih =>
    rw [ways,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

theorem total_eq (n i : ℕ) : total n i = poly (fun _ => 1) n i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [total,ih,poly.eq_2,ways_eq,Nat.one_mul]

theorem ceiling {n a D U Y L R W i : ℕ} (hlt : R*n < L)
    (ha : L ≤ a) (hd : D ≤ R) (hu : U ≤ W) (hi : i ≤ n) :
    coeff a D U Y i ≤ coeff L R W 0 i := by
  induction i with
  | zero => exact Nat.div_le_div hu ha (by omega)
  | succ i ih =>
    have h₁ := Nat.mul_le_mul_left R hi
    have h₂ := Nat.mul_le_mul_right (i+1) hd
    rw [coeff.eq_2,coeff.eq_2,show (if i = 0 then (0:ℕ) else 0) = 0 from by simp,
      Nat.sub_zero]
    exact Nat.div_le_div ((Nat.sub_le _ _).trans (Nat.mul_le_mul h₂ (ih (by omega))))
      (by omega) (by omega)

theorem controlled {n a D U Y i : ℕ} (ht : D*n < a) (hy : Y ≤ D*(U/a)) (hi : i ≤ n) :
    let c := coeff a D U Y
    ∃ v ≤ a * poly (fun _ => 1) n i, a * poly c n i + bias Y i * n + v +
      D*(i+1)*c i * n.choose (i+1) = U + D*n*poly c n i := by
  let c := coeff a D U Y
  induction i with
  | zero =>
    have hp : 0 < a := by omega
    refine ⟨U % a, ?_, ?_⟩
    · simpa only [poly,Nat.mul_one] using (Nat.mod_lt U hp).le
    · change a*(U/a)+0*n+U % a+D*(0+1)*(U/a)*n.choose (0+1) = U+D*n*(U/a)
      rw [Nat.zero_mul,Nat.add_zero,Nat.div_add_mod,Nat.choose_one_right]
      ring
  | succ i ih =>
    obtain ⟨v,hv,he⟩ := ih (by omega)
    let b := if i = 0 then Y else 0
    let t := D*(i+1)
    let s := (t*c i-b) % (a-t)
    have ht' : t < a := lt_of_le_of_lt (Nat.mul_le_mul_left D hi) ht
    have h₁ : b ≤ t*c i := by
      unfold b
      split
      · subst i
        simpa only [t,c,coeff,Nat.zero_add,Nat.mul_one] using hy
      · exact Nat.zero_le _
    have h₂ : s ≤ a :=
      (Nat.mod_lt _ (Nat.sub_pos_of_lt ht')).le.trans (Nat.sub_le _ _)
    have h₃ : a*c (i+1) + b + s = t*(c i+c (i+1)) := by
      have hx : (a-t)*c (i+1) + s = t*c i - b := by
        change (a-t)*((t*c i-b)/(a-t))+(t*c i-b) % (a-t)=t*c i-b
        exact Nat.div_add_mod _ _
      rw [Nat.sub_mul] at hx
      rw [Nat.mul_add]
      have := Nat.mul_le_mul_right (c (i+1)) ht'.le
      omega
    refine ⟨v + s*n.choose (i+1),?_,?_⟩
    · rw [poly.eq_2,Nat.one_mul,Nat.mul_add]
      exact Nat.add_le_add hv (Nat.mul_le_mul_right _ h₂)
    · change a*poly c n (i+1) + bias Y (i+1)*n + (v+s*n.choose (i+1)) +
          D*(i+1+1)*c (i+1)*n.choose (i+1+1) = U + D*n*poly c n (i+1)
      have hb : bias Y (i+1)*n = bias Y i*n + b*n.choose (i+1) := (bias_step _ _ _).symm
      calc
        _ = (a*poly c n i + bias Y i*n+v) +
          (a*c (i+1)+b+s)*n.choose (i+1) + D*(i+1+1)*c (i+1)*n.choose (i+1+1) := by
            rw [poly.eq_2,hb]
            ring
        _ = (a*poly c n i + bias Y i*n + v + D*(i+1)*c i*n.choose (i+1)) +
              D*c (i+1)*(n*n.choose (i+1)) := by
            rw [h₃,mul_choose]
            unfold t
            ring
        _ = _ := by
            rw [he,poly.eq_2]
            ring

def distance (x k : ℕ) :=
  max (total x k) (ways (x+k) k)

def loss (a D U Y x k : ℕ) :=
  a*distance x k + D*(k+1)*coeff a D U Y k*ways (x+(k+1)) (k+1)

variable {a D U Y x k m n j w E : ℕ}

theorem right_edge (hk : 0 < k) (hi : k ≤ x) (ht : D*x < a)
    (hy : Y ≤ D*(U/a)) (he : loss a D U Y x k ≤ (a-D*x)*E) :
    let p := poly (coeff a D U Y) x k
    U ≤ Y*x+(a-D*x)*(p+E) ∧ (a-D*x)*p ≤ U := by
  let c := coeff a D U Y
  let p := poly c x k
  obtain ⟨r,hr,hm⟩ := controlled ht hy hi
  change a*p + bias Y k*x + r + D*(k+1)*c k*x.choose (k+1) = U+D*x*p at hm
  rw [show bias Y k = Y by simp [bias,hk.ne']] at hm
  have h₀ : r + D*(k+1)*c k*x.choose (k+1) ≤ (a-D*x)*E := by
    unfold loss distance at he
    rw [total_eq,ways_eq,ways_eq] at he
    apply le_trans _ he
    exact Nat.add_le_add (hr.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.le_add_right _ _)))
  have h₁ : (a-D*x)*p + Y*x + r + D*(k+1)*c k*x.choose (k+1) = U := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right p ht.le
    omega
  change U ≤ Y*x+(a-D*x)*(p+E) ∧ (a-D*x)*p ≤ U
  rw [Nat.mul_add]
  omega

theorem left_edge (hk : 0 < k) (hi : k ≤ x) (ht : D*x < a)
    (hy : Y ≤ D*(U/a)) (hs : Slopes k m (coeff a D U Y))
    (he : loss a D U Y x k ≤ (a-D*x)*E) {t : ℕ} (hu : t ≤ m) (hm : m ≤ x)
    (hw : U+Y*t = (a+D*t)*w) :
    let v := back k (coeff a D U Y) t 0
    w ≤ v+E ∧ v ≤ w+E := by
  have htk := lt_of_le_of_lt (Nat.mul_le_mul_left D hi) ht
  let c := coeff a D U Y
  let v := back k c t 0
  have hv : ((↑(U+Y*t) : ℤ) - ↑(a+D*t)*↑v).natAbs ≤ (a+D*t)*E := by
    apply le_trans (left_loss hk htk hy hs hu)
    refine le_trans ?_ (le_trans he (Nat.mul_le_mul_right E (by omega)))
    unfold loss distance
    rw [ways_eq,ways_eq]
    exact Nat.add_le_add (Nat.mul_le_mul_left a
      ((Nat.choose_le_choose k (Nat.add_le_add_right (hu.trans hm) k)).trans (le_max_right _ _)))
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.add_le_add_right (hu.trans hm) _)))
  change w ≤ v+E ∧ v ≤ w+E
  rw [← Int.natCast_mul] at hv
  have hp : 0 < a+D*t := by omega
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hp <;> rw [Nat.mul_add] <;> omega

theorem close_to (hk : 0 < k) (hi : k ≤ x) (ht : D*x < a)
    (hy : Y ≤ D*(U/a)) (hs : Slopes k m (coeff a D U Y))
    (he : loss a D U Y x k ≤ (a-D*x)*E) (hm : m ≤ x) (hj : j ≤ m+x)
    (hw : U+Y*m = Y*j + (a+D*m-D*j)*w) :
    let p := poly (back k (coeff a D U Y) m) j k
    w ≤ p+E ∧ p ≤ w+E := by
  dsimp only
  rcases le_total j m with hj'|hj'
  · rw [before_center hs hj']
    have h₁ := Nat.mul_le_mul_left D hj'
    have h₂ := Nat.mul_le_mul_left Y hj'
    apply left_edge hk hi ht hy hs he (Nat.sub_le _ _) hm
    rw [Nat.mul_sub,Nat.mul_sub,show a+(D*m-D*j)=a+D*m-D*j by omega]
    omega
  · rw [after_center hs hj']
    have h₁ := Nat.mul_le_mul_left D hj'
    have h₂ := Nat.mul_le_mul_left Y hj'
    have hw' : U = Y*(j-m)+(a-D*(j-m))*w := by
      rw [Nat.mul_sub,Nat.mul_sub,show a-(D*j-D*m)=a+D*m-D*j by omega]
      omega
    have hu := (right_edge hk hi ht hy he).1
    obtain ⟨hl,hr⟩ := envelope hk hi hy ht hu (by omega) hw'
    exact ⟨hr,hl.trans (Nat.le_add_right _ _)⟩

end


section

def permit (b s n k E L R W m beta : ℕ) : Prop :=
  R*n < L ∧ E+E+1152921504606846976 < bit s ∧
    m ≤ n-m ∧ (m+1)*(R*(k+1)) ≤ L-R*m ∧
    L*distance (n-m) (k+1) + R*(k+2)*coeff (L-R*m) R W 0 (k+1)*
      ways (n-m+(k+2)) (k+2) ≤ (L-R*n)*E ∧
    2*W+(L-R*n)*(2*E+1) ≤ (L-R*n)*((bit b-1)*(1152921504606846976+1)) ∧
    Nat.shiftLeft beta (b*m) ≡ 1 [MOD (bit b-1)^(k+2)]

instance (b s n k E L R W m beta : ℕ) : Decidable (permit b s n k E L R W m beta) := by
  unfold permit Nat.ModEq
  infer_instance

def Suits (b s n k E L R W m beta : ℕ) :=
  Valid b s n k E ∧ permit b s n k E L R W m beta

structure Plan extends Size where
  L : ℕ
  R : ℕ
  W : ℕ
  m : ℕ
  beta : ℕ
  checked : permit b s n k E L R W m beta

theorem Plan.good (p : Plan) : Suits p.b p.s p.n p.k p.E p.L p.R p.W p.m p.beta :=
  ⟨p.valid,p.checked⟩

theorem scale_up {p q x y v w : ℕ} (hp : 0 < p) (hq : p ≤ q) (hv : v ≤ w)
    (h : w + p*x ≤ p*y) : v + q*x ≤ q*y := by
  have hxy : x ≤ y :=
    Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_left _ _) h) hp
  have hd := Nat.mul_le_mul_left (q-p) hxy
  nth_rw 1 [show q = p+(q-p) by omega]
  rw [show q*y = p*y + (q-p)*y by rw [← Nat.add_mul,Nat.add_sub_of_le hq],
    Nat.add_mul]
  omega

theorem allowance {L a R D n E S J I : ℕ}
    (hlt : R*n < L) (ha : L ≤ a) (hd : D ≤ R) (hij : I ≤ J)
    (hs : L*S + J ≤ (L - R*n)*E) : a*S + I ≤ (a-D*n)*E := by
  have ht := Nat.mul_le_mul_right n hd
  have hs' : J+R*n*E+L*S ≤ L*E := by
    have := Nat.mul_le_mul_right E hlt.le
    rw [Nat.sub_mul] at hs
    omega
  have hv := scale_up (q := a) (x := S) (y := E) (v := I+D*n*E)
    (by omega) ha (Nat.add_le_add hij (Nat.mul_le_mul_right E ht)) hs'
  rw [Nat.sub_mul]
  omega

theorem certified {b s n k E L R W m beta a D U Y : ℕ}
    (hv : Suits b s n k E L R W m beta)
    (ha : L ≤ a) (hd : D ≤ R) (hu : U ≤ W) (hn : Y*n ≤ U)
    (hy : Y ≤ D*((U-m*Y)/(a-m*D))) :
    let c := coeff (a-m*D) D (U-m*Y) Y
    let f := shift (back (k+1) c m) E
    Slopes (k+1) m c ∧ 2*poly f n (k+1)+1 ≤ (bit b-1)*(1152921504606846976+1) ∧
    ∀ j w, j < n → U = Y*j+(a-D*j)*w →
      w ≤ poly f j (k+1) ∧ poly f j (k+1) ≤ w+(E+E) := by
  obtain ⟨hv,ht,_,hm,hk,he,hf,_⟩ := hv
  let A := a-m*D
  let V := U-m*Y
  let c := coeff A D V Y
  have hi : k+1 ≤ n-m := by have := hv.degree; omega
  have hm' : m ≤ n := by omega
  have h₀ := Nat.mul_le_mul_right n hd
  have h₁ : D*n < a := by omega
  have h₂ : R*(n-m) < L-R*m := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left R hm'
    omega
  have h₃ : L-R*m ≤ A := by
    have := Nat.mul_le_mul_right m hd
    unfold A
    rw [Nat.mul_comm m]
    omega
  have h₄ : D*(n-m) < A := lt_of_le_of_lt (Nat.mul_le_mul_right _ hd) (h₂.trans_le h₃)
  have h₅ : A-D*(n-m) = a-D*n := by
    unfold A
    rw [Nat.mul_sub,Nat.mul_comm m D]
    have := Nat.mul_le_mul_left D hm'
    omega
  have h₆ : A+D*m = a := by
    unfold A
    rw [Nat.mul_comm m D]
    have := Nat.mul_le_mul_left D hm'
    omega
  have h₇ : V+Y*m = U := by
    unfold V
    rw [Nat.mul_comm m Y]
    have := Nat.mul_le_mul_left Y hm'
    omega
  have hV := (Nat.sub_le U (m*Y)).trans hu
  have hc := ceiling (Y := Y) h₂ h₃ hd hV hi
  have hpay : loss A D V Y (n-m) (k+1) ≤ (A-D*(n-m))*E := by
    rw [h₅]
    have h := allowance ht ha hd (Nat.mul_le_mul_right (ways (n-m+(k+2)) (k+2))
      (Nat.mul_le_mul (Nat.mul_le_mul_right (k+2) hd) hc)) he
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le a (m*D))) _).trans h
  have hs : Slopes (k+1) m c := slopes
    ((Nat.mul_le_mul_left (m+1) (Nat.mul_le_mul_right (k+1) hd)).trans (hk.trans h₃))
    (lt_of_le_of_lt (Nat.mul_le_mul_left D hi) h₄) hy
  dsimp only
  refine ⟨hs,?_,?_⟩
  · rw [poly_shift,after_center hs hm']
    let p := poly c (n-m) (k+1)
    have hp : (a-D*n)*p ≤ U := by
      rw [← h₅]
      exact (right_edge (Nat.succ_pos _) hi h₄ hy hpay).2.trans (Nat.sub_le _ _)
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt h₁)
    have hx := scale_up (show 0 < L-R*n by omega)
      (show L-R*n ≤ a-D*n by omega) (Nat.mul_le_mul_left 2 hu) hf
    calc
      _ = 2*((a-D*n)*p) + (a-D*n)*(2*E+1) := by change (a-D*n)*(2*(p+E)+1) = _; ring
      _ ≤ 2*U + (a-D*n)*(2*E+1) := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) _
      _ ≤ _ := hx
  · intro j w hj hw
    rw [poly_shift]
    obtain ⟨h,h'⟩ := close_to (j := j) (w := w) (Nat.succ_pos _) hi h₄ hy hs hpay hm
      (by omega) (by rw [h₆,h₇]; exact hw)
    exact ⟨h,by rw [← Nat.add_assoc w]; exact Nat.add_le_add_right h' E⟩

end

def advance (d a D : ℕ) (g : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ p => g p)
    (fun _ go i c p =>
      let j := Nat.add i 1
      let u := Nat.mul D j
      let t := Nat.div (Nat.mul u c) (Nat.sub a u)
      go j t (Nat.add (Nat.mul d p) t))

def send (d k a D U Y E : ℕ) (g : ℕ → Bool) : Bool :=
  let c := Nat.div U a
  let t := Nat.div (Nat.sub (Nat.mul D c) Y) (Nat.sub a D)
  advance d a D g k 1 t (Nat.add (Nat.mul d (Nat.add c E)) t)

theorem advance_eq (n d a D : ℕ) (g : ℕ → Bool)
    (k i r c v p : ℕ) :
    advance d a D g k i c p = accumulate n d a D (fun _ => g) k i r c v p := by
  induction k generalizing i r c v p with
  | zero => rfl
  | succ k ih =>
    let j := i+1
    let u := D*j
    let r' := r*(n-i)/j
    let t := u*c/(a-u)
    exact ih j r' t (v+t*r') (d*p+t)

theorem send_eq (n d k a D U Y E : ℕ) (g : ℕ → Bool) :
    send d k a D U Y E g =
      g (numer (shift (coeff a D U Y) E) d 0 (k+1)) := by
  have h : send d k a D U Y E g = evaluate n d k a D U Y E (fun _ => g) := by
    unfold send evaluate
    exact advance_eq _ _ _ _ _ _ _ _ _ _ _
  rw [h,evaluate_eq]

/- These translations of send at small degrees substitute each coefficient
   directly. The identity in rapid_eq certifies the resulting expressions. -/
def send7 (d a D U Y E : ℕ) (g : ℕ → Bool) : Bool :=
  g (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.div U a) E)) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))))
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))))
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))))
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))))
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))))
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))))
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))))
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8))))

def send8 (d a D U Y E : ℕ) (g : ℕ → Bool) : Bool :=
  g (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.div U a) E)) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))))
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))))
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))))
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))))
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))))
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))))
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))))
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))))
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9))))

def send9 (d a D U Y E : ℕ) (g : ℕ → Bool) : Bool :=
  g (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.div U a) E)) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))))
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))))
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))))
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))))
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))))
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))))
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))))
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))))
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))))
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10))))

def send10 (d a D U Y E : ℕ) (g : ℕ → Bool) : Bool :=
  g (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.div U a) E)) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))))
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))))
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))))
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))))
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))))
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))))
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))))
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))))
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))))
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10)))))
      (Nat.div (Nat.mul (Nat.mul D 11)
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10)))) (Nat.sub a (Nat.mul D 11))))

def send11 (d a D U Y E : ℕ) (g : ℕ → Bool) : Bool :=
  g (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.div U a) E)) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))))
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))))
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))))
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))))
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))))
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))))
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))))
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))))
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))))
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10)))))
      (Nat.div (Nat.mul (Nat.mul D 11)
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10)))) (Nat.sub a (Nat.mul D 11)))))
      (Nat.div (Nat.mul (Nat.mul D 12)
      (Nat.div (Nat.mul (Nat.mul D 11)
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10)))) (Nat.sub a (Nat.mul D 11)))) (Nat.sub a (Nat.mul D 12))))

def send12 (d a D U Y E : ℕ) (g : ℕ → Bool) : Bool :=
  g (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.mul d (Nat.add (Nat.div U a) E)) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))))
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))))
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))))
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))))
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))))
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))))
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))))
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))))
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))))
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10)))))
      (Nat.div (Nat.mul (Nat.mul D 11)
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10)))) (Nat.sub a (Nat.mul D 11)))))
      (Nat.div (Nat.mul (Nat.mul D 12)
      (Nat.div (Nat.mul (Nat.mul D 11)
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10)))) (Nat.sub a (Nat.mul D 11)))) (Nat.sub a (Nat.mul D 12)))))
      (Nat.div (Nat.mul (Nat.mul D 13)
      (Nat.div (Nat.mul (Nat.mul D 12)
      (Nat.div (Nat.mul (Nat.mul D 11)
      (Nat.div (Nat.mul (Nat.mul D 10)
      (Nat.div (Nat.mul (Nat.mul D 9)
      (Nat.div (Nat.mul (Nat.mul D 8)
      (Nat.div (Nat.mul (Nat.mul D 7)
      (Nat.div (Nat.mul (Nat.mul D 6)
      (Nat.div (Nat.mul (Nat.mul D 5)
      (Nat.div (Nat.mul (Nat.mul D 4)
      (Nat.div (Nat.mul (Nat.mul D 3)
      (Nat.div (Nat.mul (Nat.mul D 2) (Nat.div (Nat.sub (Nat.mul D (Nat.div U a)) Y) (Nat.sub a D))) (Nat.sub a (Nat.mul D 2)))) (Nat.sub a (Nat.mul D 3)))) (Nat.sub a (Nat.mul D 4)))) (Nat.sub a (Nat.mul D 5)))) (Nat.sub a (Nat.mul D 6)))) (Nat.sub a (Nat.mul D 7)))) (Nat.sub a (Nat.mul D 8)))) (Nat.sub a (Nat.mul D 9)))) (Nat.sub a (Nat.mul D 10)))) (Nat.sub a (Nat.mul D 11)))) (Nat.sub a (Nat.mul D 12)))) (Nat.sub a (Nat.mul D 13))))

def rapid (d k a D U Y E : ℕ) (g : ℕ → Bool) : Bool :=
  cond (Bool.and (Nat.ble 7 k) (Nat.ble k 12))
    ((cond (Nat.ble 10 k) (cond (Nat.ble 11 k) (cond (Nat.ble 12 k) send12 send11) send10) (cond (Nat.ble 8 k) (cond (Nat.ble 9 k) send9 send8) send7)) d a D U Y E g)
    (send d k a D U Y E g)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rapid_eq (d k a D U Y E : ℕ) (g : ℕ → Bool) :
    rapid d k a D U Y E g = send d k a D U Y E g := by
  unfold rapid
  by_cases hk : (Nat.ble 7 k && Nat.ble k 12) = true
  · simp only [Bool.and_eq_true,Nat.ble_eq] at hk
    obtain ⟨hx,ht⟩ := hk
    interval_cases k <;> rfl
  · rw [Bool.eq_false_iff.mpr hk]
    rfl

def scaled (b n k beta p : ℕ) : ℕ :=
  Nat.add (Nat.mul p (Nat.div (Nat.shiftLeft beta (Nat.mul b n)) (Nat.pow (Nat.sub (bit b) 1) (Nat.add k 2)))) (Nat.div (Nat.mul p (Nat.mod (Nat.shiftLeft beta (Nat.mul b n)) (Nat.pow (Nat.sub (bit b) 1) (Nat.add k 2)))) (Nat.pow (Nat.sub (bit b) 1) (Nat.add k 2)))

def screen (b s n k E L R W m beta a D U Y : ℕ) (g : ℕ → Bool) :=
  Bool.and (Nat.ble L a)
    (Bool.and (Nat.ble D R)
      (Bool.and (Nat.ble U W)
        (Bool.and (Nat.ble (Nat.mul Y n) U)
          (Bool.and (Nat.ble Y (Nat.mul D (Nat.div (Nat.sub U (Nat.mul m Y)) (Nat.sub a (Nat.mul m D)))))
            (rapid (Nat.sub (bit b) 1) k (Nat.sub a (Nat.mul m D)) D (Nat.sub U (Nat.mul m Y)) Y E
              (fun z => g (mask b s n (Nat.add (Nat.add E E) 1152921504606846976)
                (scaled b n k beta z))))))))

theorem scaled_eq (b n k beta p : ℕ) :
    scaled b n k beta p = p * (beta * (2^b)^n) / (bit b-1)^(k+2) := by
  let d := (bit b-1)^(k+2)
  let x := beta <<< (b*n)
  change p * (x/d) + p * (x % d) / d = _
  rw [scaled_div,←pow_mul]
  unfold x
  rw [Nat.shiftLeft_eq]

theorem hit_by_shift {c : ℕ → ℕ} {m k n E j d M w beta : ℕ}
    (hs : Slopes k m c) (hz : beta*(d+1)^m ≡ 1 [MOD d^(k+1)])
    (hd : 2 ≤ d) (hk : 2*k ≤ n)
    (hfit : 2*poly (shift (back k c m) E) n k < d*(1152921504606846976+1))
    (hm : M ∣ d+1) (hj : j < n)
    (he : M*w ≤ poly (shift (back k c m) E) j k ∧
       poly (shift (back k c m) E) j k ≤ M*w+(E+E)) :
    (numer (shift c E) d 0 k * (beta*(d+1)^n) / d^(k+1)) /
      (d+1)^(n-(j+1)) % (d+1) % M ≤ E+E+1152921504606846976 := by
  obtain ⟨u,hu,he'⟩ := with_carry _ hd hk hfit hj
  rw [beta_digit hs hz (by omega), he', Nat.mod_mod_of_dvd _ hm]
  let p := poly (shift (back k c m) E) j k
  have hx : u+p = u+p-M*w+M*w := by omega
  change (u+p) % M ≤ _
  rw [hx, Nat.add_mul_mod_self_left]
  exact (Nat.mod_le _ _).trans (by omega)

theorem screen_spec {b s n k E L R W m beta a D U Y : ℕ} {g : ℕ → Bool}
    (hv : Suits b s n k E L R W m beta)
    (h : screen b s n k E L R W m beta a D U Y g = true) :
    ∃ z, g z = true ∧ ∀ j w, j < n → U = Y*j + (a-D*j)*(bit s*w) →
      z.testBit (b*(n-(j+1))+s) = true := by
  simp only [screen,rapid_eq,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨ha,hd,hu,hn,hy,hg⟩ := h
  rw [send_eq n] at hg
  obtain ⟨hs,hf,he⟩ := certified hv ha hd hu hn hy
  let d := 2^b-1
  have hb := hv.1.base
  have hdeg := hv.1.degree
  have hh := hv.2.2.1
  have hz := hv.2.2.2.2.2.2.2
  rw [bit_eq] at hb hf hh
  have hdb : 2 ≤ d := by unfold d; omega
  have hd' : d+1 = 2^b := Nat.sub_add_cancel (by omega)
  change beta <<< (b*m) ≡ 1 [MOD (bit b-1)^(k+2)] at hz
  rw [Nat.shiftLeft_eq,pow_mul,bit_eq] at hz
  have hβ : beta*(d+1)^m ≡ 1 [MOD d^(k+1+1)] := by rw [hd']; exact hz
  let c := coeff (a-m*D) D (U-m*Y) Y
  rw [scaled_eq,bit_eq] at hg
  refine ⟨markers b s n (E+E+1152921504606846976)
    (numer (shift c E) d 0 (k+1) * (beta*(d+1)^n) / d^(k+1+1)),?_,?_⟩
  · rw [hd',← mask_eq (by omega : 1 < 2^b)]
    exact hg
  · intro j w hj hw
    apply markers_spec hv.1.width hh (by omega)
    have hm : 2^s ∣ d+1 := by rw [hd']; exact Nat.pow_dvd_pow 2 hv.1.width.le
    have hh' := he j (bit s*w) hj hw
    rw [bit_eq] at hh'
    have hx := hit_by_shift hs hβ hdb hdeg hf hm hj hh'
    rw [hd'] at hx ⊢
    exact hx

def batch (b s n k E L R W m beta a D U Y : ℕ) (test : ℕ → Bool) : Bool :=
  screen b s n k E L R W m beta a D U Y
    (visit b s (locate b s) (fun i => test (Nat.sub n (Nat.add i 1))) 256)

theorem batch_spec {b s n k E L R W m beta a D U Y : ℕ} {test : ℕ → Bool}
    (hv : Suits b s n k E L R W m beta) (h : batch b s n k E L R W m beta a D U Y test = true)
    {j w : ℕ} (hj : j < n) (hw : U = Y*j + (a-D*j)*(bit s*w)) :
    test j = true := by
  obtain ⟨v,hv',hm⟩ := screen_spec hv h
  have hu := visit_spec (by have := hv.1.width; omega) hv' (hm j w hj hw)
  change test (n-(n-(j+1)+1)) = true at hu
  rwa [show n-(n-(j+1)+1) = j by omega] at hu


noncomputable def run (b s n k E L R W m beta d T F y H x : ℕ) : Bool :=
  batch b s n k E L R W m beta (Nat.sub (Nat.mul d x) T) (Nat.mul d H) (Nat.shiftLeft (Nat.sub (Nat.mul T (Nat.sub x 1)) 3) s) (Nat.shiftLeft (Nat.mul T H) s) (trial d T F y (Nat.sub (Nat.mul d x) T) (Nat.mul d H))

theorem run_spec {b s n k E L R W m beta d T F y H x z w : ℕ}
    (hv : Suits b s n k E L R W m beta) (hr : run b s n k E L R W m beta d T F y H x = true)
    (h : LastPair d T F z w) (he : T*(z+w) = d*(z*w) + T + 3)
    (hy : y < z) {j : ℕ} (hj : j < n) (hx : x = z + H*j) : False := by
  have hz := h.pz.one_lt
  have h₁ : d*x-T-d*H*j = d*z-T := by
    rw [hx, Nat.mul_add, Nat.mul_assoc]; omega
  have h₂ : T*(x-1)-3 = T*H*j + (d*z-T)*w := by
    rw [show x-1 = (z-1)+H*j by omega, Nat.mul_add, ← Nat.mul_assoc T H,
      h.identity he]
    omega
  unfold run at hr
  have hl := batch_spec (w := w) hv hr hj (by
    change ((T*(x-1)-3) <<< s) = ((T*H) <<< s)*j + (d*x-T-d*H*j)*(bit s*w)
    rw [h₂,h₁,Nat.shiftLeft_eq,Nat.shiftLeft_eq,bit_eq]
    ring)
  change (!Nat.beq (F % (d*x-T-d*H*j)) 0 || pass d T F y (d*x-T-d*H*j)) = true at hl
  rw [h₁, Nat.mod_eq_zero_of_dvd h.dvd, pass_false h hy] at hl
  contradiction


/-- Split one descending progression into blocks of the indicated size. -/
def chunks (b s n k E L R W m beta d T F y H l : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun x => Nat.ble (Nat.add x 1) l)
    (fun _ g x => Bool.or (Nat.ble (Nat.add x 1) l)
      (Bool.and (run b s n k E L R W m beta d T F y H x) (g (Nat.sub x (Nat.mul H n)))))

theorem chunks_spec {b s n k E L R W m beta d T F y H l N x z w : ℕ}
    (hv : Suits b s n k E L R W m beta)
    (hr : chunks b s n k E L R W m beta d T F y H l N x = true)
    (h : LastPair d T F z w) (he : T*(z+w) = d*(z*w) + T + 3)
    (hy : y < z) (hl : l ≤ z) {j : ℕ} (hx : x = z + H*j) : False := by
  induction N generalizing x j with
  | zero =>
    change Nat.ble (x+1) l = true at hr
    rw [Nat.ble_eq] at hr
    omega
  | succ N ih =>
    change (Nat.ble (x+1) l || (run b s n k E L R W m beta d T F y H x &&
      chunks b s n k E L R W m beta d T F y H l N (x-H*n))) = true at hr
    rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at hr
    rcases hr with h₁ | ⟨h₁,h₂⟩
    · omega
    rcases lt_or_ge j n with hj|hj
    · exact run_spec hv h₁ h he hy hj hx
    · apply ih (j := j-n) h₂
      have := Nat.mul_le_mul_left H hj
      rw [Nat.mul_sub]
      omega

def line (b s n k E L R W m beta d T F y H l r i : ℕ) :=
  chunks b s n k E L R W m beta d T F y H l 40 (Nat.add (Nat.mul H (Nat.div r H)) i)

theorem line_spec {b s n k E L R W m beta d T F y H l r z w : ℕ} (hv : Suits b s n k E L R W m beta)
    (hr : line b s n k E L R W m beta d T F y H l r (z % H) = true)
    (h : LastPair d T F z w) (he : T*(z+w) = d*(z*w) + T + 3)
    (hy : y < z) (hl : l ≤ z) (hu : z ≤ r) : False := by
  unfold line at hr
  apply chunks_spec hv hr h he hy hl (j := r/H-z/H)
  change H*(r/H)+z % H = z + H*(r/H-z/H)
  rw [Nat.mul_sub]
  have := Nat.div_add_mod z H
  have := Nat.mul_le_mul_left H (show z/H ≤ r/H from Nat.div_le_div_right hu)
  omega

def writeLine (p : Plan) (d T F y l r H i : ℕ) :=
  line p.b p.s p.n p.k p.E p.L p.R p.W p.m p.beta d T F y H l r i

def row (p p' : Plan) (lo hi y : ℕ) :=
  Wheel.run y (fun H => cond (Nat.beq H 30)
    (writeLine p (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.sub (Nat.mul (Nat.mul 4294967295 y) (Nat.mul 4294967296 (Nat.sub y 1))) (Nat.mul 3 (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)))) y (Alpha.first (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) hi) (Alpha.last (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) lo) H) (writeLine p' (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.sub (Nat.mul (Nat.mul 4294967295 y) (Nat.mul 4294967296 (Nat.sub y 1))) (Nat.mul 3 (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)))) y (Alpha.first (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) hi) (Alpha.last (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) lo) H))

theorem row_spec {p p' : Plan} {lo hi y z w : ℕ} (h : Frame 17 257 65537 y z w)
    (hl : 0 < lo) (hr : lo ≤ rad8 17 257 65537 y z w) (hh : rad8 17 257 65537 y z w ≤ hi)
    (hc : row p p' lo hi y = true) : False := by
  obtain ⟨h₁,h₂⟩ := h.sides.z_interval hl hr hh
  obtain ⟨H,hH,hc⟩ := Wheel.run_spec h hc
  simp only [Bool.cond_eq_ite] at hc
  split at hc
  · exact line_spec p.good hc h.lastPair h.sum h.yz h₁ h₂
  · exact line_spec p'.good hc h.lastPair h.sum h.yz h₁ h₂

def listTest (f : ℕ → Bool) (x step : ℕ) : ℕ → Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun j prev => prev ∧ f (x+step*j) = true)

theorem series {l h x k n : ℕ} (p p' : Plan)
    (ht : 0 < l ∧ 131072 < x ∧ x % 30 = 0)
    (hc : listTest (Slice.check16 17 257 65537 (row p p' l h) k) x (30*2^k) n) :
    Slice 17 257 65537 l h x (x+(30*2^k)*n) := by
  induction n with
  | zero =>
    intro y z w _ _ _ h₁ h₂
    omega
  | succ n ih =>
    change listTest _ _ _ n ∧
      Slice.check16 17 257 65537 (row p p' l h) k (x+30*2^k*n) = true at hc
    have hu : (x+30*2^k*n) % 30 = 0 := by rw [Nat.mul_assoc,Nat.add_mul_mod_self_left,ht.2.2]
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Slice.join (ih hc.1) (Slice.certify16 (fun _ _ _ hf => row_spec hf ht.1)
      (ht.2.1.trans_le (Nat.le_add_right _ _)) hu hc.2)

def quickRow (stride : ℕ) (p : Plan) (lo hi y : ℕ) :=
  cond (Nat.beq stride 2) ((writeLine p (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.sub (Nat.mul (Nat.mul 4294967295 y) (Nat.mul 4294967296 (Nat.sub y 1))) (Nat.mul 3 (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)))) y (Alpha.first (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) hi) (Alpha.last (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) lo)) 2 1) (Bool.and ((writeLine p (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.sub (Nat.mul (Nat.mul 4294967295 y) (Nat.mul 4294967296 (Nat.sub y 1))) (Nat.mul 3 (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)))) y (Alpha.first (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) hi) (Alpha.last (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) lo)) 6 1) ((writeLine p (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.sub (Nat.mul (Nat.mul 4294967295 y) (Nat.mul 4294967296 (Nat.sub y 1))) (Nat.mul 3 (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)))) y (Alpha.first (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) hi) (Alpha.last (Nat.sub (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y)) (Nat.mul 4294967296 (Nat.sub y 1)) (Nat.mul 4294967295 y) lo)) 6 5))

theorem quickRow_spec {p : Plan} {stride lo hi y z w : ℕ} (h : Frame 17 257 65537 y z w)
    (hl : 0 < lo) (hr : lo ≤ rad8 17 257 65537 y z w) (hh : rad8 17 257 65537 y z w ≤ hi)
    (hc : quickRow stride p lo hi y = true) : False := by
  obtain ⟨h₁,h₂⟩ := h.sides.z_interval hl hr hh
  have hy := h.sixth.grow
  have hz := h.yz
  have h₃ : z % 2 ≠ 0 := prime_remainder h.lastPair.pz 2 (by decide) (by omega)
  have h₄ : z % 3 ≠ 0 := prime_remainder h.lastPair.pz 3 (by decide) (by omega)
  simp only [quickRow, Bool.cond_eq_ite] at hc
  split at hc
  · conv at hc => lhs; arg 9; rw [show 1 = z % 2 by omega]
    exact line_spec p.good hc h.lastPair h.sum h.yz h₁ h₂
  · rw [Bool.and_eq_true] at hc
    rcases (show z % 6 = 1 ∨ z % 6 = 5 by omega) with hu|hu
    · have hj := hc.1
      conv at hj => lhs; arg 9; rw [← hu]
      exact line_spec p.good hj h.lastPair h.sum h.yz h₁ h₂
    · have hj := hc.2
      conv at hj => lhs; arg 9; rw [← hu]
      exact line_spec p.good hj h.lastPair h.sum h.yz h₁ h₂

theorem swift {l h x k n : ℕ} (stride : ℕ) (p : Plan)
    (ht : 0 < l ∧ 131072 < x ∧ x % 30 = 0)
    (hc : listTest (Slice.check16 17 257 65537 (quickRow stride p l h) k) x (30*2^k) n) :
    Slice 17 257 65537 l h x (x+(30*2^k)*n) := by
  induction n with
  | zero =>
    intro y z w _ _ _ h₁ h₂
    omega
  | succ n ih =>
    change listTest _ _ _ n ∧
      Slice.check16 17 257 65537 (quickRow stride p l h) k (x+30*2^k*n) = true at hc
    have hu : (x+30*2^k*n) % 30 = 0 := by rw [Nat.mul_assoc,Nat.add_mul_mod_self_left,ht.2.2]
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Slice.join (ih hc.1) (Slice.certify16 (fun _ _ _ hf => quickRow_spec hf ht.1)
      (ht.2.1.trans_le (Nat.le_add_right _ _)) hu hc.2)

end
end Zed12.Ranged

/-!
# Rechecking an initial interval with narrower bounds

The large tables use a common lower endpoint to justify their coverage.
This test partitions the first part of each radical interval again, using
the actual range of possible sixth primes in the current block. The
remaining part is passed to the search for integral pairs.
-/

namespace Zed12.Trim
open Axes
noncomputable section

def atGap (q x : ℕ) := Nat.sub (Nat.mul (lead 17 257 q) x) (C5 17 257 q)

def region (q l h x t : ℕ) :=
  let u := atGap q x
  Bool.and (Nat.ble 2 q) (Bool.and (Nat.ble 1 (lead 17 257 q))
    (Bool.and (Nat.ble 1 u)
      (prism 19 17 257 q q l h u (atGap q (Nat.sub t 1)))))

theorem region_ok {q l h x t : ℕ} (ht : region q l h x t = true) :
    Slice 17 257 q l h x t := by
  intro y z w hf hl hh hx hy
  simp only [region,Bool.and_eq_true,Nat.ble_eq] at ht
  obtain ⟨hi,hg,hu,hp⟩ := ht
  have he : gap (A5 17 257 q) (C5 17 257 q) y = atGap q y :=
    Nat.eq_sub_of_add_eq hf.gap_formula
  apply prism_spec hi hg hu hp q (le_refl _) (le_refl _) y z w hf hl hh
  · rw [he]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hx) _
  · rw [he]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (show y ≤ t-1 by omega)) _

def bisect (g : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) g fun _ f l r =>
    let x := Nat.shiftRight (Nat.add l r) 1
    Bool.and (f l x) (f (Nat.add x 1) r)

theorem bisect_spec {g : ℕ → ℕ → Bool} {k l r a : ℕ}
    (h : bisect g k l r = true) (hl : l ≤ a) (hr : a ≤ r) :
    ∃ i j, i ≤ a ∧ a ≤ j ∧ g i j = true := by
  induction k generalizing l r with
  | zero => exact ⟨l,r,hl,hr,h⟩
  | succ k ih =>
    let x := Nat.shiftRight (Nat.add l r) 1
    change (bisect g k l x && bisect g k (x+1) r) = true at h
    rw [Bool.and_eq_true] at h
    rcases le_or_gt a x with hh|hh
    · exact ih h.1 hl hh
    · exact ih h.2 hh hr

def trimTest (q l h x t u v : ℕ) :=
  bisect (fun a b => bisect (fun i j => region q a b i (Nat.add j 1)) v x (Nat.sub t 1))
    u l h

theorem omit_ok {q l h x t u v : ℕ} (hc : trimTest q l h x t u v = true) :
    Slice 17 257 q l h x t := by
  intro y z w hf hl hh hx hy
  obtain ⟨a,b,ha,hb,h⟩ := bisect_spec hc hl hh
  obtain ⟨i,j,hi,hj,h'⟩ := bisect_spec h hx (show y ≤ t-1 by omega)
  exact region_ok h' _ _ _ hf ha hb hi (Nat.lt_succ_of_le hj)

theorem crop {q l h x t : ℕ} (r u v : ℕ) (hc : trimTest q l (r-1) x t u v = true)
    (hn : Slice 17 257 q r h x t) : Slice 17 257 q l h x t := by
  intro y z w hf hl hh hx hy
  rcases le_or_gt r (rad8 17 257 q y z w) with hr|hr
  · exact hn _ _ _ hf hr hh hx hy
  · exact omit_ok hc _ _ _ hf hl (by omega) hx hy

end
end Zed12.Trim


namespace Zed12.Route
noncomputable section

/- Share the bounds on d*z-T across each subinterval of the sixth prime.
   Rounding down the lower endpoint and using the least gap gives a safe
   interval for z on every row, including the two endpoints. -/
def Success (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :=
  ∀ {y z w x X}, Frame 17 257 65537 y z w → x ≤ z → z ≤ X →
    f (gap 4294967295 4294967296 y) (4294967296*(y-1)) (4294967295*y) y x X = true → False

def group (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (base l h k x : ℕ) :=
  let t := Nat.add x (Nat.shiftLeft 30 k)
  let u := Nat.sub x 4294967296
  let v := Nat.sub t 4294967296
  let m := Nat.sub (Thin.left 4294967295 4294967296 h u v) 1
  let N := Nat.div (Nat.add (Nat.sub (Thin.right 4294967295 4294967296 l u v) m) (Nat.sub u 1)) u
  Bool.and (Nat.ble 1 m) <|
    Slice.lighter 17 257 65537 base (fun y =>
      let T := Nat.mul 4294967296 (Nat.sub y 1)
      let d := Nat.sub y 4294967296
      let i := Nat.add (Nat.div (Nat.add T m) d) 1
      g d T (Nat.mul 4294967295 y) y i (Nat.add i N)) k x

theorem interval {d T m u M z : ℕ} (h₀ : 0 < u) (hd : u ≤ d)
    (h₁ : m < d*z-T) (h₂ : d*z-T ≤ M) :
    (T+m)/d+1 ≤ z ∧ z ≤ (T+m)/d+1+(M-m+(u-1))/u := by
  have hp : 0 < d := h₀.trans_le hd
  have hlow : (T+m)/d < z := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; omega)
  have hm : T+m < d*((T+m)/d+1) := Nat.lt_mul_div_succ _ hp
  let N := (M-m+(u-1))/u
  have hn : M-m+(u-1) < u*(N+1) := Nat.lt_mul_div_succ _ h₀
  have ho := Nat.mul_le_mul_right N hd
  rw [Nat.mul_succ] at hn
  refine ⟨hlow,le_of_mul_le_mul_left ?_ hp⟩
  rw [Nat.mul_add d ((T+m)/d+1)]
  change _ ≤ _ + d*N
  omega

theorem shared {l r x k base y z w : ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hf : Success f) (hb : base = bulk14 ∨ base = bulk16 ∨ base = bulk17)
    (hh : 0 < l) (hx₀ : 4294967296 < x) (hx₁ : x % 30 = 0)
    (hc : group f base l r k x = true)
    (h : Frame 17 257 65537 y z w)
    (hl : l ≤ rad8 17 257 65537 y z w) (hr : rad8 17 257 65537 y z w ≤ r)
    (hx : x ≤ y) (ht : y < x+30*2^k) : False := by
  let U := x-4294967296
  let V := x+30*2^k-4294967296
  let m := Thin.left 4294967295 4294967296 r U V - 1
  let M := Thin.right 4294967295 4294967296 l U V
  let N := (M-m+(U-1))/U
  let d := gap 4294967295 4294967296 y
  let T := 4294967296*(y-1)
  have hd : d + 4294967296 = y := by
    have h' : d + 4294967296 = 1*y := h.gap_formula
    rw [one_mul] at h'
    exact h'
  have hu : 0 < U := by unfold U; omega
  have hd₁ : U ≤ d := by unfold U; omega
  have hd₂ : d ≤ V := by unfold V; omega
  obtain ⟨h₁,h₂⟩ := h.thin_bds hu hh hd₁ hd₂ hl hr
  unfold group at hc
  simp only [show Nat.shiftLeft 30 k = 30*2^k from Nat.shiftLeft_eq _ _,Bool.and_eq_true,Nat.ble_eq] at hc
  have hm : 0 < Thin.left 4294967295 4294967296 r U V := by
    have : 1 ≤ m := hc.1
    unfold m at this
    omega
  obtain ⟨ha,hb'⟩ := interval (T := T) (m := m) (z := z) hu hd₁
    ((Nat.sub_lt hm (by decide : 0 < 1)).trans_le h₁) h₂
  have hy := h.sixth.prime
  have hw := Slice.six_spec hx₁ hx ht hy h.before.1 h.before.2.1 hc.2
  have hg : Nat.gcd y base = 1 := by
    rcases hb with rfl|rfl|rfl
    · exact prime_gcd14 hy (by omega)
    · exact prime_gcd16 hy (by omega)
    · exact prime_gcd17 hy (by omega)
  obtain ⟨_,_,ha',hb'',hq⟩ := h.before
  simp only [Slice.plain,hg,Nat.ble_eq,Nat.beq_eq,Bool.or_eq_true,not_composite hy,
    Bool.false_eq_true] at hw
  rcases hw with h'|h'|h'|h'|h'|h'
  · omega
  · exact ha' h'
  · have hde : y-4294967296 = d := by omega
    change f (y-4294967296) T (4294967295*y) y ((T+m)/(y-4294967296)+1)
      ((T+m)/(y-4294967296)+1+N) = true at h'
    rw [hde] at h'
    exact hf h ha hb' h'
  · exact hb'' h'
  · exact hq h'
  · exact h'

theorem from_group {x m i j : ℕ} {g : ℕ → Bool} (h : Slice.Group g m j x) (hi : i < 2^j) :
    g (x+m*i) = true := by
  have he : Slice.Group (Slice.scan m g 0) (m*2^0) j x := by
    rw [pow_zero,mul_one]
    exact h
  exact Slice.scan_spec (Slice.whole he) (by simpa using hi : i < 2^(0+j))

theorem prove {l r x k j base : ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hf : Success f) (hb : base = bulk14 ∨ base = bulk16 ∨ base = bulk17)
    (ht : 0 < l ∧ 4294967296 < x ∧ x % 30 = 0)
    (hc : Slice.Group (group f base l r k) (30*2^k) j x) :
    Slice 17 257 65537 l r x (x+30*2^(k+j)) := by
  intro y z w h hl hr hx hy
  let m := 30*2^k
  let i := (y-x)/m
  rw [pow_add,← Nat.mul_assoc] at hy
  change y < x+m*2^j at hy
  have hm : 0 < m := by unfold m; positivity
  have hi : i < 2^j := (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm]; omega)
  have hi' : m*i ≤ y-x := Nat.mul_div_le _ _
  have hi'' : y-x < m*(i+1) := Nat.lt_mul_div_succ _ hm
  rw [Nat.mul_succ] at hi''
  have hx' : (x+m*i) % 30 = 0 := by
    rw [Nat.add_mod,ht.2.2,show m*i = 30*(2^k*i) by unfold m; ring,Nat.mul_mod_right]
  exact shared hf hb ht.1 (ht.2.1.trans_le (Nat.le_add_right x (m*i))) hx'
    (from_group hc hi) h hl hr (by omega) (by change y < x+m*i+m; omega)

end
end Zed12.Route
