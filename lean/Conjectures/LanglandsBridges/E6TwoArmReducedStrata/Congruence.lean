import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Trunc
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a b : ℕ} {p q r u v : Pol k}
  {x w z x' w' : Vec k}

theorem Cong.coeff (h : Cong a p q) {j : ℕ} (hj : j < a) : p.coeff j = q.coeff j :=
  (congr_iff a p q).mp h j hj

theorem Cong.refl (a : ℕ) (p : Pol k) : Cong a p p :=
  (congr_iff a p p).mpr fun _ _ => rfl

theorem Cong.symm (h : Cong a p q) : Cong a q p :=
  (congr_iff a q p).mpr fun _ hj => (h.coeff hj).symm

theorem Cong.trans (h : Cong a p q) (h' : Cong a q r) : Cong a p r :=
  (congr_iff a p r).mpr fun _ hj => (h.coeff hj).trans (h'.coeff hj)

theorem Cong.add (h : Cong a p q) (h' : Cong a u v) : Cong a (p + u) (q + v) := by
  rw [congr_iff]
  intro j hj
  rw [coeff_add, coeff_add, h.coeff hj, h'.coeff hj]

theorem Cong.sub (h : Cong a p q) (h' : Cong a u v) : Cong a (p - u) (q - v) := by
  rw [congr_iff]
  intro j hj
  rw [coeff_sub, coeff_sub, h.coeff hj, h'.coeff hj]

theorem Cong.neg (h : Cong a p q) : Cong a (-p) (-q) := by
  rw [congr_iff]
  intro j hj
  rw [coeff_neg, coeff_neg, h.coeff hj]

theorem Cong.mul (h : Cong a p q) (h' : Cong a u v) : Cong a (p * u) (q * v) := by
  unfold Cong at *
  rw [show p * u - q * v = (p - q) * u + q * (u - v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h u) (dvd_mul_of_dvd_right h' q)

theorem Cong.pow (h : Cong a p q) (n : ℕ) : Cong a (p ^ n) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Cong.refl a 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem Cong.mono (h : Cong a p q) (hle : b ≤ a) : Cong b p q :=
  (congr_iff b p q).mpr fun _ hj => h.coeff (hj.trans_le hle)

theorem Cong.dvd_iff (h : Cong a p q) : X ^ a ∣ p ↔ X ^ a ∣ q := by
  rw [X_pow_dvd_iff, X_pow_dvd_iff]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [h.coeff hj]

theorem Cong.mul_dvd (h : Cong a p q) (hd : X ^ b ∣ u) :
    Cong (a + b) (p * u) (q * u) := by
  unfold Cong at *
  rw [pow_add, ← sub_mul]
  exact mul_dvd_mul h hd

theorem Cong.mul_left (h : Cong a p q) (r : Pol k) : Cong a (r * p) (r * q) :=
  (Cong.refl a r).mul h

theorem Cong.mul_right (h : Cong a p q) (r : Pol k) : Cong a (p * r) (q * r) :=
  h.mul (Cong.refl a r)

theorem Cong.eq_of_small (h : Cong a p q) (hp : Small a p) (hq : Small a q) : p = q := by
  simpa only [hp.trunc_eq, hq.trunc_eq] using (congr_trunc_iff a p q).mp h

theorem Cong.shift (h : Cong (a + b) p q) : Cong b (shift a p) (shift a q) := by
  rw [congr_iff]
  intro j hj
  rw [coeff_shift, coeff_shift]
  exact h.coeff (Nat.add_lt_add_left hj a)

theorem vcong.refl (a : ℕ) (x : Vec k) : vcong a x x :=
  fun i => Cong.refl a (x i)

theorem vcong.symm (h : vcong a x w) : vcong a w x :=
  fun i => (h i).symm

theorem vcong.trans (h : vcong a x w) (h' : vcong a w z) : vcong a x z :=
  fun i => (h i).trans (h' i)

theorem vcong.add (h : vcong a x w) (h' : vcong a x' w') : vcong a (x + x') (w + w') :=
  fun i => (h i).add (h' i)

theorem vcong.sub (h : vcong a x w) (h' : vcong a x' w') : vcong a (x - x') (w - w') :=
  fun i => (h i).sub (h' i)

theorem vcong.neg (h : vcong a x w) : vcong a (-x) (-w) :=
  fun i => (h i).neg

theorem vcong.divs_iff (h : vcong a x w) : divs a x ↔ divs a w :=
  forall_congr' fun i => (h i).dvd_iff

theorem vcong.mono (h : vcong a x w) (hle : b ≤ a) : vcong b x w :=
  fun i => (h i).mono hle

theorem vcong_vtr (a : ℕ) (x : Vec k) : vcong a (vtr a x) x :=
  fun i => cong_trunc a (x i)

theorem vcong_trunc_iff (a : ℕ) (x w : Vec k) : vcong a x w ↔ vtr a x = vtr a w :=
  ⟨fun h => funext fun i => (congr_trunc_iff a (x i) (w i)).mp (h i),
   fun h i => (congr_trunc_iff a (x i) (w i)).mpr (congrFun h i)⟩

theorem vsmall_vtr (a : ℕ) (x : Vec k) : vsmall a (vtr a x) :=
  fun i => small_trunc a (x i)

theorem vsmall.vtr_eq (h : vsmall a x) : vtr a x = x :=
  funext fun i => (h i).trunc_eq

theorem divs_vtr (a : ℕ) (h : divs 1 x) : divs 1 (vtr a x) := by
  intro i
  rw [X_pow_dvd_iff]
  intro j hj
  rw [vtr, coeff_trunc]
  split
  · exact (X_pow_dvd_iff.mp (h i)) j hj
  · rfl

theorem divs.mono (h : divs a x) (hle : b ≤ a) : divs b x :=
  fun i => dvd_trans (pow_dvd_pow _ hle) (h i)

theorem divs.add (h : divs a x) (h' : divs a w) : divs a (x + w) :=
  fun i => dvd_add (h i) (h' i)

theorem divs.sub (h : divs a x) (h' : divs a w) : divs a (x - w) :=
  fun i => dvd_sub (h i) (h' i)

theorem vcong.eq_of_small (h : vcong a x w) (hx : vsmall a x) (hw : vsmall a w) : x = w :=
  funext fun i => (h i).eq_of_small (hx i) (hw i)

theorem vcong.shift (h : vcong (a + b) x w) : vcong b (vshift a x) (vshift a w) :=
  fun i => (h i).shift

theorem vcong.vs (h : vcong b x w) (a : ℕ) : vcong (a + b) (vs a x) (vs a w) := by
  intro i
  change X ^ (a + b) ∣ X ^ a * x i - X ^ a * w i
  rw [pow_add, ← mul_sub]
  exact mul_dvd_mul (dvd_refl _) (h i)

theorem vshift_vs (a : ℕ) (x : Vec k) : vshift a (vs a x) = x := by
  funext i
  change shift a (X ^ a * x i) = x i
  ext j
  rw [coeff_shift, Nat.add_comm a j, coeff_X_pow_mul]

theorem vtr_vshift (a : ℕ) (x : Vec k) : vtr a x + vs a (vshift a x) = x :=
  funext fun i => trunc_shift a (x i)

theorem vsmall.vshift (h : vsmall (a + b) x) : vsmall b (vshift a x) :=
  fun i => (h i).shift

end ETS
