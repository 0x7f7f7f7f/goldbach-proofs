import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.FormalParameter

namespace HqqGaussian

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

/-- The action with the chosen additive operator as the image of i. -/
def act (J : G →+ G) (z : GaussianInt) (P : G) : G :=
  z.re • P + z.im • J P

variable (J : G →+ G)

@[simp] theorem act_zero (P : G) : act J 0 P = 0 := by
  simp [act]

@[simp] theorem act_one (P : G) : act J 1 P = P := by
  simp [act]

@[simp] theorem act_intCast (n : ℤ) (P : G) : act J n P = n • P := by
  simp [act]

@[simp] theorem act_natCast (n : ℕ) (P : G) : act J n P = n • P := by
  simp [act]

theorem act_add (z w : GaussianInt) (P : G) :
    act J (z + w) P = act J z P + act J w P := by
  simp only [act, Zsqrtd.re_add, Zsqrtd.im_add, add_smul]
  abel

theorem act_sub (z w : GaussianInt) (P : G) :
    act J (z - w) P = act J z P - act J w P := by
  simp only [act, Zsqrtd.re_sub, Zsqrtd.im_sub, sub_smul]
  abel

theorem act_mul (hJ : ∀ P, J (J P) = -P) (z w : GaussianInt) (P : G) :
    act J (z * w) P = act J z (act J w P) := by
  simp only [act, Zsqrtd.re_mul, Zsqrtd.im_mul, neg_mul, add_smul,
    mul_smul, neg_smul, smul_add, map_add, map_zsmul, hJ, smul_neg]
  abel

@[simp] theorem act_point_zero (z : GaussianInt) : act J z 0 = 0 := by
  simp [act]

theorem act_point_add (z : GaussianInt) (P Q : G) :
    act J z (P + Q) = act J z P + act J z Q := by
  simp only [act, map_add, smul_add]
  abel

/-- A fixed coefficient acts by an additive group homomorphism. -/
def actHom (z : GaussianInt) : G →+ G where
  toFun := act J z
  map_zero' := act_point_zero J z
  map_add' := act_point_add J z

theorem act_zsmul (z : GaussianInt) (n : ℤ) (P : G) :
    act J z (n • P) = n • act J z P :=
  map_zsmul (actHom J z) n P

theorem act_nsmul (z : GaussianInt) (n : ℕ) (P : G) :
    act J z (n • P) = n • act J z P :=
  map_nsmul (actHom J z) n P

theorem act_point_neg (z : GaussianInt) (P : G) :
    act J z (-P) = -act J z P :=
  map_neg (actHom J z) P

theorem act_point_sub (z : GaussianInt) (P Q : G) :
    act J z (P - Q) = act J z P - act J z Q :=
  map_sub (actHom J z) P Q

theorem map_act (K : H →+ H) (f : G →+ H) (hf : ∀ P, f (J P) = K (f P))
    (z : GaussianInt) (P : G) : f (act J z P) = act K z (f P) := by
  simp only [act, map_add, map_zsmul, hf]

theorem act_J (z : GaussianInt) (P : G) : act J z (J P) = J (act J z P) :=
  (map_act J J J (fun _ => rfl) z P).symm

theorem act_comm (hJ : ∀ P, J (J P) = -P) (z w : GaussianInt) (P : G) :
    act J z (act J w P) = act J w (act J z P) := by
  rw [← act_mul J hJ, mul_comm, act_mul J hJ]

theorem act_conj_mul (hJ : ∀ P, J (J P) = -P) (z : GaussianInt) (P : G) :
    act J (star z) (act J z P) = z.norm • P := by
  rw [← act_mul J hJ, mul_comm, ← Zsqrtd.norm_eq_mul_conj, act_intCast]

end HqqGaussian

namespace HqqGaussian

/-- Norm as a natural number, in the form used in the kernel estimate. -/
abbrev normNat (z : GaussianInt) : ℕ := (z.re ^ 2 + z.im ^ 2).toNat

theorem normNat_cast (z : GaussianInt) : (normNat z : ℤ) = z.norm := by
  rw [normNat, Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp [Zsqrtd.norm_def, pow_two]

private theorem odd_norm_of_not_dvd (z : GaussianInt)
    (h : ¬ (⟨1, 1⟩ : GaussianInt) ∣ z) : Odd (normNat z) := by
  rw [Nat.odd_iff]
  have hn : (normNat z : ℤ) = z.re ^ 2 + z.im ^ 2 :=
    Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hm : (z.re ^ 2 + z.im ^ 2) % 2 = 1 := by
    have hd : z.re % 2 ≠ z.im % 2 := by
      intro he
      apply h
      refine ⟨⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩, ?_⟩
      ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
    rw [Int.add_emod, pow_two, pow_two, Int.mul_emod, Int.mul_emod z.im]
    rcases (show z.re % 2 = 0 ∨ z.re % 2 = 1 by omega) with ha | ha
    · have hb : z.im % 2 = 1 := by omega
      norm_num [ha, hb]
    · have hb : z.im % 2 = 0 := by omega
      norm_num [ha, hb]
  omega

private theorem five_le_norm (z : GaussianInt) (ho : Odd (normNat z))
    (hu : ¬ IsUnit z) : 5 ≤ normNat z := by
  have h1 : normNat z ≠ 1 := by
    intro h
    apply hu
    apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mp
    rw [← normNat_cast, h]
    rfl
  rw [Nat.odd_iff] at ho
  by_contra h
  have hn : (normNat z : ℤ) = z.re ^ 2 + z.im ^ 2 :=
    Int.toNat_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hs : z.re ^ 2 + z.im ^ 2 = 3 := by omega
  have bound (a b : ℤ) (hab : a^2 + b^2 = 3) : a^2 ≤ 1 := by
    have ha : -1 ≤ a ∧ a ≤ 1 := by
      constructor
      · by_contra! hm
        have : a ≤ -2 := by omega
        nlinarith [sq_nonneg b]
      · by_contra! hp
        have : 2 ≤ a := by omega
        nlinarith [sq_nonneg b]
    nlinarith
  linarith [bound z.re z.im hs, bound z.im z.re (by rw [add_comm, hs])]

/-- Two elements of the same interval of length n congruent modulo n coincide. -/
private theorem fin_eq_of_dvd_sub {n : ℕ} (a b : Fin n)
    (h : (n : ℤ) ∣ (a.val : ℤ) - b.val) : a = b := by
  obtain ⟨t, ht⟩ := h
  have ha : (a.val : ℤ) < n := by exact_mod_cast a.isLt
  have hb : (b.val : ℤ) < n := by exact_mod_cast b.isLt
  have hp : 0 < (n : ℤ) := by omega
  apply Fin.ext
  rcases lt_trichotomy t 0 with ht' | ht' | ht'
  · have := mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) hp.le
    omega
  · rw [ht', mul_zero] at ht
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) hp.le
    omega

/-- A rectangular list of distinct residues modulo z, with exactly normNat z entries.
The imaginary coordinate is first recovered modulo gcd(re, im). -/
private theorem representatives (z : GaussianInt) (hz : z ≠ 0) :
    ∃ h g : ℕ, h * g = normNat z ∧
      ∃ f : Fin h × Fin g → GaussianInt, ∀ u v, z ∣ f u - f v → u = v := by
  let g := Int.gcd z.re z.im
  have ga : (g : ℤ) ∣ z.re := Int.gcd_dvd_left _ _
  have gb : (g : ℤ) ∣ z.im := Int.gcd_dvd_right _ _
  have gd : (g : ℤ) ∣ (normNat z : ℤ) := by
    rw [normNat_cast, Zsqrtd.norm_def]
    exact dvd_sub (ga.mul_right _) ((gb.mul_left _).mul_right _)
  have gn : g ∣ normNat z := by exact_mod_cast gd
  obtain ⟨h, hh⟩ := gn
  have hg : (g : ℤ) * h = z.norm := by
    rw [← Nat.cast_mul, ← hh, normNat_cast]
  have g0 : (g : ℤ) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hg
    exact (GaussianInt.norm_pos.mpr hz).ne hg
  let f : Fin h × Fin g → GaussianInt := fun u => ⟨u.1.val, u.2.val⟩
  refine ⟨h, g, by rw [mul_comm, hh], f, ?_⟩
  intro u v huv
  obtain ⟨w, hw⟩ := huv
  have hi : u.2 = v.2 := by
    apply fin_eq_of_dvd_sub
    change (g : ℤ) ∣ (f u - f v).im
    rw [hw, Zsqrtd.im_mul]
    exact dvd_add (ga.mul_right _) (gb.mul_right _)
  let t := (u.1.val : ℤ) - v.1.val
  have ht : (t : GaussianInt) = z * w := by
    rw [← hw]
    ext <;> simp [f, t, hi]
  have hc : (t : GaussianInt) * star z = (z.norm : GaussianInt) * w := by
    rw [ht, Zsqrtd.norm_eq_mul_conj]
    ring
  have ha : z.norm ∣ z.re * t := by
    refine ⟨w.re, ?_⟩
    simpa [mul_comm] using congrArg Zsqrtd.re hc
  have hb : z.norm ∣ z.im * t := by
    refine ⟨-w.im, ?_⟩
    have he := congrArg Zsqrtd.im hc
    simp only [Zsqrtd.im_smul, Zsqrtd.im_star, mul_neg] at he
    rw [mul_neg, mul_comm z.im, ← he, neg_neg]
  have hd : z.norm ∣ (g : ℤ) * t := by
    rw [show (g : ℤ) = _ from Int.gcd_eq_gcd_ab z.re z.im, add_mul,
      mul_right_comm z.re _ t, mul_right_comm z.im _ t]
    exact dvd_add (ha.mul_right _) (hb.mul_right _)
  rw [← hg] at hd
  exact Prod.ext (fin_eq_of_dvd_sub _ _ ((mul_dvd_mul_iff_left g0).mp hd)) hi

variable {G : Type} [AddCommGroup G] (J : G →+ G) (hJ : ∀ P, J (J P) = -P)

include hJ

/-- A finite order point has a nonzero principal annihilator. -/
private theorem annihilator (P : G) (hp : IsOfFinAddOrder P) :
    ∃ r : GaussianInt, r ≠ 0 ∧ ∀ z, act J z P = 0 ↔ r ∣ z := by
  let I : Ideal GaussianInt :=
    Submodule.ofLinearComb {z | act J z P = 0} ⟨0, act_zero J P⟩ (by
      intro z hz w hw a b
      change act J (a*z + b*w) P = 0
      change act J z P = 0 at hz
      change act J w P = 0 at hw
      rw [act_add, act_mul J hJ, act_mul J hJ, hz, hw, act_point_zero, act_point_zero, zero_add])
  let r := Submodule.IsPrincipal.generator I
  have hr (z : GaussianInt) : act J z P = 0 ↔ r ∣ z :=
    Submodule.IsPrincipal.mem_iff_generator_dvd I
  obtain ⟨n, hn, he⟩ := hp.exists_nsmul_eq_zero
  have hd := (hr n).mp (by rw [act_natCast, he])
  refine ⟨r, ?_, hr⟩
  intro h
  rw [h, zero_dvd_iff] at hd
  exact hn.ne' (Nat.cast_eq_zero.mp hd)

private theorem odd_of_no_two (P : G) (r : GaussianInt) (hr : r ≠ 0)
    (hAnn : ∀ z, act J z P = 0 ↔ r ∣ z)
    (hTwo : ∀ z, act J z P + act J z P = 0 → act J z P = 0)
    (z : GaussianInt) (hd : z ∣ r) : Odd (normNat z) := by
  apply odd_norm_of_not_dvd
  intro h
  let q : GaussianInt := ⟨1, 1⟩
  obtain ⟨u, hu⟩ : q ∣ r := h.trans hd
  have hu0 : u ≠ 0 := by
    intro hu0
    exact hr (by rw [hu, hu0, mul_zero])
  have hq : act J q (act J u P) = 0 := by
    rw [← act_mul J hJ, ← hu]
    exact (hAnn r).mpr (dvd_refl _)
  have h2 : act J u P + act J u P = 0 := by
    have e := act_conj_mul J hJ q (act J u P)
    rw [hq, act_point_zero, show q.norm = (2 : ℤ) by rfl, two_zsmul] at e
    exact e.symm
  have hrdiv := (hAnn u).mp (hTwo u h2)
  rw [hu] at hrdiv
  have hd1 : q ∣ 1 := (mul_dvd_mul_iff_right hu0).mp (by simpa using hrdiv)
  have hn := Zsqrtd.norm_eq_one_iff.mpr (isUnit_of_dvd_one hd1)
  exact (by norm_num [q, Zsqrtd.norm_def] : q.norm.natAbs ≠ 1) hn

/-- A common factor yields two independent copies of its residue classes. -/
private theorem kernel_lower (A B : G)
    (hDisjoint : ∀ z w, act J z A = act J w B → act J z A = 0)
    (z r s : GaussianInt) (hz : z ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hA : ∀ w, act J w A = 0 ↔ r ∣ w) (hB : ∀ w, act J w B = 0 ↔ s ∣ w)
    (ha : z ∣ r) (hb : z ∣ s) :
    ∃ S : Finset G, S.card = normNat z ^ 2 ∧ ∀ P ∈ S, act J z P = 0 := by
  classical
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  have hu := right_ne_zero_of_mul hr
  have hv := right_ne_zero_of_mul hs
  obtain ⟨h, g, hsize, f, hf⟩ := representatives z hz
  let T := Fin h × Fin g
  let F : T × T → G := fun x => act J (f x.1 * u) A + act J (f x.2 * v) B
  have hinj : Function.Injective F := by
    rintro ⟨i, j⟩ ⟨k, l⟩ he
    change act J (f i * u) A + act J (f j * v) B =
      act J (f k * u) A + act J (f l * v) B at he
    have eq : act J ((f i - f k) * u) A = act J ((f l - f j) * v) B := by
      rw [sub_mul, sub_mul, act_sub, act_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
    have hzero := hDisjoint _ _ eq
    have hleft := (mul_dvd_mul_iff_right hu).mp ((hA _).mp hzero)
    have hright := (mul_dvd_mul_iff_right hv).mp ((hB _).mp (eq.symm.trans hzero))
    exact Prod.ext (hf _ _ hleft) (hf _ _ hright).symm
  refine ⟨Finset.univ.image F, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp [T, hsize, pow_two]
  · intro P hP
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hP
    change act J z (act J (f i * u) A + act J (f j * v) B) = 0
    rw [act_point_add, ← act_mul J hJ, ← act_mul J hJ]
    have ha := (hA (z * (f i * u))).mpr ⟨f i, by ring⟩
    have hb := (hB (z * (f j * v))).mpr ⟨f j, by ring⟩
    rw [ha, hb, zero_add]

omit hJ in
private theorem nonzero_bezout {r s : GaussianInt} (hr : r ≠ 0) (hs : s ≠ 0)
    (h : IsCoprime r s) :
    ∃ α γ : GaussianInt, α ≠ 0 ∧ γ ≠ 0 ∧ α + γ = 1 ∧ r ∣ α ∧ s ∣ γ := by
  obtain ⟨x, y, he⟩ := h
  have ht : 2 * (r * s) ≠ 0 := mul_ne_zero (by decide) (mul_ne_zero hr hs)
  have hn : 1 - 2 * (r * s) ≠ 0 := by
    intro hz
    have hi := congrArg Zsqrtd.re (sub_eq_zero.mp hz)
    simp only [Zsqrtd.re_one, two_mul, Zsqrtd.re_add] at hi
    omega
  have dr : r ∣ 2 * (r * s) := (dvd_mul_right r s).mul_left _
  have ds : s ∣ 2 * (r * s) := (dvd_mul_left s r).mul_left _
  by_cases hx : x * r = 0
  · rw [hx, zero_add] at he
    have h1 : s ∣ 1 := ⟨y, he.symm.trans (mul_comm y s)⟩
    exact ⟨_, _, ht, hn, by abel, dr, dvd_sub h1 ds⟩
  by_cases hy : y * s = 0
  · rw [hy, add_zero] at he
    have h1 : r ∣ 1 := ⟨x, he.symm.trans (mul_comm x r)⟩
    exact ⟨_, _, hn, ht, sub_add_cancel _ _, dvd_sub h1 dr, ds⟩
  exact ⟨_, _, hx, hy, he, dvd_mul_left _ _, dvd_mul_left _ _⟩

/-- Complementary annihilators for two disjoint Gaussian orbits.
Only coefficients of odd norm at least five need a kernel estimate. -/
theorem bezout (A B : G) (ha : IsOfFinAddOrder A) (hb : IsOfFinAddOrder B)
    (hDisjoint : ∀ z w, act J z A = act J w B → act J z A = 0)
    (hTwo : (∀ z, act J z A + act J z A = 0 → act J z A = 0) ∨
      (∀ z, act J z B + act J z B = 0 → act J z B = 0))
    (hBound : ∀ z : GaussianInt, z ≠ 0 → Odd (normNat z) → 5 ≤ normNat z →
      ∀ S : Finset G, (∀ P ∈ S, act J z P = 0) → S.card ≤ 4 * normNat z + 1) :
    ∃ α γ : GaussianInt, α ≠ 0 ∧ γ ≠ 0 ∧ α + γ = 1 ∧
      act J α A = 0 ∧ act J γ B = 0 := by
  obtain ⟨r, hr, hA⟩ := annihilator J hJ A ha
  obtain ⟨s, hs, hB⟩ := annihilator J hJ B hb
  have hrel : IsRelPrime r s := by
    intro z hzr hzs
    have hz : z ≠ 0 := by
      rintro rfl
      exact hr (zero_dvd_iff.mp hzr)
    have ho : Odd (normNat z) := by
      rcases hTwo with h | h
      · exact odd_of_no_two J hJ A r hr hA h z hzr
      · exact odd_of_no_two J hJ B s hs hB h z hzs
    by_contra hu
    have h5 := five_le_norm z ho hu
    obtain ⟨S, hc, hker⟩ := kernel_lower J hJ A B hDisjoint z r s hz hr hs hA hB hzr hzs
    have hle := hBound z hz ho h5 S hker
    rw [hc] at hle
    nlinarith
  obtain ⟨α, γ, hα, hγ, hsum, hdiv, hdiv'⟩ := nonzero_bezout hr hs hrel.isCoprime
  exact ⟨α, γ, hα, hγ, hsum, (hA α).mpr hdiv, (hB γ).mpr hdiv'⟩

end HqqGaussian

/- A polynomial ladder for the x-coordinate. In the odd step the second
symmetric coordinate is used, so there is no division by the input x. -/
namespace HqqLadder
noncomputable section

open WeierstrassCurve Affine Polynomial
open HqqShort (C)

variable {F : Type} [Field F] {d x : F}

def first (d : F) (f g h j : F[X]) := (f*h + Polynomial.C (d^2) * (g*j))^2
def middle (d : F) (f g h j : F[X]) :=
  Polynomial.C 2 * (f*j+g*h) * (f*h - Polynomial.C (d^2) * (g*j))
def last (f g h j : F[X]) := (f*j-g*h)^2

def Represents (x : F) (f g : F[X]) (P : (HqqShort.C d).Point) : Prop :=
  ∃ v : F, v ≠ 0 ∧ f.eval x = v * P.xRep 0 ∧ g.eval x = v * P.xRep 1

variable {f g h j : F[X]} {m n : ℕ}

lemma bounds (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m)
    (hh : h.natDegree ≤ n) (hj : j.natDegree ≤ n) (d : F) :
    (first d f g h j).natDegree ≤ 2*m+2*n ∧
    (middle d f g h j).natDegree ≤ 2*m+2*n ∧
    (last f g h j).natDegree ≤ 2*m+2*n := by
  have mulb {r s : F[X]} (hr : r.natDegree ≤ m) (hs : s.natDegree ≤ n) :
      (r*s).natDegree ≤ m+n := (natDegree_mul_le).trans (Nat.add_le_add hr hs)
  have cs (a : F) (r : F[X]) (hr : r.natDegree ≤ m+n) :
      (Polynomial.C a*r).natDegree ≤ m+n := by
    exact natDegree_mul_le.trans (by simpa using hr)
  have h₁ := mulb hf hh
  have h₂ := cs (d^2) _ (mulb hg hj)
  have h₃ := mulb hf hj
  have h₄ := mulb hg hh
  have sqb (r : F[X]) (hr : r.natDegree ≤ m+n) : (r^2).natDegree ≤ 2*m+2*n := by
    rw [sq]
    exact natDegree_mul_le.trans (by omega)
  exact ⟨sqb _ ((natDegree_add_le _ _).trans (max_le h₁ h₂)),
    natDegree_mul_le.trans ((Nat.add_le_add
      (cs 2 _ ((natDegree_add_le _ _).trans (max_le h₃ h₄)))
      ((natDegree_sub_le _ _).trans (max_le h₁ h₂))).trans (by omega)),
    sqb _ ((natDegree_sub_le _ _).trans (max_le h₃ h₄))⟩

variable [DecidableEq F] {P Q : (HqqShort.C d).Point}

set_option maxHeartbeats 800000 in
lemma ladder (hp : Represents x f g P) (hq : Represents x h j Q) :
    ∃ k : F, k ≠ 0 ∧
      (first d f g h j).eval x = k * ((P+Q).sym2x (P-Q) 0) ∧
      (middle d f g h j).eval x = k * ((P+Q).sym2x (P-Q) 1) ∧
      (last f g h j).eval x = k * ((P+Q).sym2x (P-Q) 2) := by
  obtain ⟨v,hv,hf,hg⟩ := hp
  obtain ⟨w,hw,hh,hj⟩ := hq
  obtain ⟨l,hl,he⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  refine ⟨v^2*w^2*l, by positivity, ?_, ?_, ?_⟩
  · have e := congrFun he (0 : Fin 3)
    rw [mul_assoc, show l*((P+Q).sym2x (P-Q) 0) = _ from e]
    simp [first, hf, hg, hh, hj, addSubMap, Point.sym2x, b₄, b₆, b₈, HqqShort.C]
    ring
  · have e := congrFun he (1 : Fin 3)
    rw [mul_assoc, show l*((P+Q).sym2x (P-Q) 1) = _ from e]
    simp [middle, hf, hg, hh, hj, addSubMap, Point.sym2x, b₂, b₄, b₆, HqqShort.C]
    ring
  · have e := congrFun he (2 : Fin 3)
    rw [mul_assoc, show l*((P+Q).sym2x (P-Q) 2) = _ from e]
    simp [last, hf, hg, hh, hj, addSubMap, Point.sym2x]
    ring

lemma step_even (hp : Represents x f g P) :
    Represents x (first d f g f g) (middle d f g f g) (P+P) := by
  obtain ⟨k,hk,h₁,h₂,_⟩ := ladder hp hp
  rw [sub_self] at h₁ h₂
  refine ⟨k,hk,?_,?_⟩
  · simpa [Point.sym2x] using h₁
  · simpa [Point.sym2x] using h₂

lemma step_odd {y : F} (hs : (HqqShort.C d).Nonsingular x y)
    (hp : Represents x f g P) (hq : Represents x h j Q) (hd : P-Q = Point.some x y hs) :
    Represents x (middle d f g h j-X*last f g h j) (last f g h j) (P+Q) := by
  obtain ⟨k,hk,_,h₂,h₃⟩ := ladder hp hq
  rw [hd] at h₂ h₃
  refine ⟨k,hk,?_,?_⟩
  · rw [eval_sub, eval_mul, eval_X, h₂, h₃]
    simp [Point.sym2x]
    ring
  · simpa [Point.sym2x] using h₃

def Model (d : F) (n : ℕ) :=
  ∃ f g : F[X], f.natDegree+1 ≤ 2*n^2 ∧ g.natDegree+1 ≤ 2*n^2 ∧
    ∀ x y : F, ∀ hp : (HqqShort.C d).Nonsingular x y, Represents x f g (n • Point.some x y hp)

lemma model (d : F) (n : ℕ) (hn : 1 ≤ n) : Model d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · subst n
      refine ⟨X, 1, by simp, by simp, fun x y hp => ⟨1,one_ne_zero, ?_, ?_⟩⟩ <;> simp
    obtain ⟨k, hk, hnk, hcase⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ (n = 2*k ∨ n = 2*k+1) :=
      ⟨n/2, by omega⟩
    obtain ⟨h,j,hh,hj,hq⟩ := ih k hnk hk
    have hk₂ : 0 < k^2 := by positivity
    rcases hcase with hcase | hcase
    · obtain ⟨h₁, h₂, _⟩ := bounds (m := 2*k^2-1) (n := 2*k^2-1)
        (f := h) (g := j) (h := h) (j := j) (by omega) (by omega) (by omega) (by omega) d
      rw [hcase]
      refine ⟨first d h j h j,middle d h j h j,?_,?_,fun x y hp => ?_⟩
      · ring_nf; omega
      · ring_nf; omega
      · rw [mul_smul, two_nsmul]
        exact step_even (hq x y hp)
    · obtain ⟨f,g,hf,hg,hp⟩ := ih (k+1) (by omega) (by omega)
      obtain ⟨_, h₂, h₃⟩ := bounds (m := 2*(k+1)^2-1) (n := 2*k^2-1)
        (f := f) (g := g) (h := h) (j := j) (by omega) (by omega) (by omega) (by omega) d
      have hx := natDegree_mul_le (p := X) (q := last f g h j)
      rw [natDegree_X] at hx
      have hs := natDegree_sub_le (middle d f g h j) (X*last f g h j)
      rw [hcase]
      refine ⟨middle d f g h j-X*last f g h j,last f g h j,?_,?_,fun x y hxy => ?_⟩
      · ring_nf at h₂ h₃ ⊢
        omega
      · ring_nf at h₃ ⊢
        omega
      · rw [show 2*k+1 = k+1+k by omega, add_smul]
        exact step_odd hxy (hp x y hxy) (hq x y hxy) (by rw [succ_nsmul]; abel)

theorem coordinates (d : F) (n : ℕ) :
    ∃ f g : F[X], f.natDegree ≤ 2*n^2 ∧ g.natDegree ≤ 2*n^2 ∧
      ∀ x y : F, ∀ hp : (HqqShort.C d).Nonsingular x y, Represents x f g (n • Point.some x y hp) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    refine ⟨1, 0, by simp, by simp, fun x y hp => ⟨1,one_ne_zero,?_,?_⟩⟩ <;> simp
  obtain ⟨f,g,hf,hg,h⟩ := model d n hn
  exact ⟨f,g,by omega,by omega,h⟩

end
end HqqLadder

namespace HqqLadder
noncomputable section

open WeierstrassCurve Affine Polynomial HqqShort

variable {F : Type} [Field F] [DecidableEq F] {d : F}
variable {f g h j : F[X]} {x : F} {P Q : (HqqShort.C d).Point}

def cross (f g h j : F[X]) := f*j+h*g

def sy (P Q : (HqqShort.C d).Point) := P.xRep 0*Q.xRep 1 + Q.xRep 0*P.xRep 1

omit [DecidableEq F] in
lemma cross_iff (hp : Represents x f g P) (hq : Represents x h j Q) :
    (cross f g h j).eval x = 0 ↔ sy P Q = 0 := by
  obtain ⟨v,hv,hf,hg⟩ := hp
  obtain ⟨w,hw,hh,hj⟩ := hq
  have e : (cross f g h j).eval x = v*w*sy P Q := by
    rw [cross, sy, eval_add, eval_mul, eval_mul, hf, hg, hh, hj]
    ring
  rw [e, mul_eq_zero, or_iff_right (mul_ne_zero hv hw)]

lemma nat_abs (P : (HqqShort.C d).Point) (n : ℤ) :
    (n.natAbs • P).xRep = (n • P).xRep := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h, natCast_zsmul]
  · conv_rhs => rw [h, neg_smul, natCast_zsmul, Point.xRep_neg]

variable [(HqqShort.C d).IsElliptic]

lemma sy_zero {i : F} (hi : i^2 = -1) (a b : ℤ)
    (h : a • P + b • spin d i hi P = 0) :
    sy (a.natAbs • P) (b.natAbs • P) = 0 := by
  have he : a • P = -spin d i hi (b • P) := by rw [map_zsmul]; exact eq_neg_of_add_eq_zero_left h
  rw [sy, nat_abs, nat_abs, he, Point.xRep_neg]
  generalize b • P = R
  cases R with
  | zero =>
    change sy (spin d i hi 0) 0 = 0
    simp [sy]
  | some u v hR =>
    obtain ⟨h', hs⟩ := spin_some i hi hR
    rw [hs]
    simp

omit [(HqqShort.C d).IsElliptic] in
lemma even_kill {n : ℕ} (he : Even n) (ht : P+P = 0) : n • P = 0 := by
  obtain ⟨m,rfl⟩ := he
  rw [add_smul, ← smul_add, ht, smul_zero]

omit [(HqqShort.C d).IsElliptic] in
lemma odd_fix {n : ℕ} (ho : Odd n) (ht : P+P = 0) : n • P = P := by
  obtain ⟨m,rfl⟩ := ho
  rw [add_smul, even_kill (even_two_mul _) ht, one_smul, zero_add]

omit [(HqqShort.C d).IsElliptic] in
lemma sy_ne {l m : ℕ} (ho : Odd (l^2+m^2)) (k : (HqqShort.C d).Nonsingular d 0) :
    sy (l • Point.some d 0 k) (m • Point.some d 0 k) ≠ 0 := by
  have ht : Point.some d 0 k + Point.some d 0 k = 0 :=
    Point.add_self_of_Y_eq (by rw [ny, neg_zero])
  rcases Nat.even_or_odd l with hl | hl <;> rcases Nat.even_or_odd m with hm | hm
  · exact ((Nat.not_even_iff_odd.mpr ho)
      ((hl.pow_of_ne_zero two_ne_zero).add (hm.pow_of_ne_zero two_ne_zero))).elim
  · rw [even_kill hl ht, odd_fix hm ht]; simp [sy]
  · rw [odd_fix hl ht, even_kill hm ht]; simp [sy]
  · exact ((Nat.not_even_iff_odd.mpr ho) (hl.pow.add_odd hm.pow)).elim

omit [(HqqShort.C d).IsElliptic] in
lemma cardinal (s : Finset (HqqShort.C d).Point) (R : F[X]) (hn : R ≠ 0)
    (h : ∀ x y : F, ∀ hp : (HqqShort.C d).Nonsingular x y,
      Point.some x y hp ∈ s → R.eval x = 0) :
    s.card ≤ 2 * R.natDegree + 1 := by
  classical
  let S := s.erase 0
  let f (P : (HqqShort.C d).Point) := P.xRep 0
  have hf : (S : Set (HqqShort.C d).Point).MapsTo f R.roots.toFinset := by
    intro P hp
    obtain ⟨hp₀, hp⟩ := Finset.mem_erase.mp hp
    cases P with
    | zero => exact (hp₀ rfl).elim
    | some x y k =>
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (h x y k hp))
  have hs (x : F) : (S.filter (fun P => f P = x)).card ≤ 2 := by
    let T := S.filter (fun P => f P = x)
    have hrep (P : (HqqShort.C d).Point) (hp : P ∈ T) : P.xRep = ![x,1] := by
      obtain ⟨hs, hx⟩ := Finset.mem_filter.mp hp
      cases P with
      | zero => exact ((Finset.mem_erase.mp hs).1 rfl).elim
      | some u v k =>
        have hu : u = x := hx
        simp [hu]
    by_cases hne : T.Nonempty
    · obtain ⟨P,hP⟩ := hne
      have ht : T ⊆ {P,-P} := by
        intro Q hQ
        simpa only [Finset.mem_insert, Finset.mem_singleton] using
          Point.eq_or_eq_neg_of_xRep_eq_xRep ((hrep Q hQ).trans (hrep P hP).symm)
      exact (Finset.card_le_card ht).trans (Finset.card_le_two)
    · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)).le.trans (by decide)
  have hs' : S.card ≤ 2*R.natDegree := by
    rw [Finset.card_eq_sum_card_fiberwise hf]
    calc
      _ ≤ ∑ _ ∈ R.roots.toFinset, 2 := Finset.sum_le_sum fun i _ => hs i
      _ = 2*R.roots.toFinset.card := by simp [mul_comm]
      _ ≤ 2*R.natDegree := Nat.mul_le_mul_left _ (R.roots.toFinset_card_le.trans R.card_roots')
  exact (Finset.card_le_card (show s ⊆ insert 0 S from by
    intro P hP; by_cases h : P = 0 <;> simp [S, h, hP])).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hs' _))

theorem kernel {i : F} (hi : i^2 = -1) (a b : ℤ)
    (ho : Odd (a.natAbs^2+b.natAbs^2)) (s : Finset (HqqShort.C d).Point)
    (h : ∀ P ∈ s, a • P+b • spin d i hi P = 0) :
    s.card ≤ 4*(a.natAbs^2+b.natAbs^2)+1 := by
  obtain ⟨f,g,hf,hg,hp⟩ := coordinates d a.natAbs
  obtain ⟨u,v,hu,hv,hq⟩ := coordinates d b.natAbs
  have hn : cross f g u v ≠ 0 := by
    have k : (HqqShort.C d).Nonsingular d 0 := mk_curve (by ring)
    intro hz
    exact sy_ne ho k ((cross_iff (hp _ _ k) (hq _ _ k)).mp (by simp [hz]))
  have hd : (cross f g u v).natDegree ≤ 2*a.natAbs^2+2*b.natAbs^2 := by
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hf hv))
      (natDegree_mul_le.trans (by omega)))
  have h₀ := cardinal s _ hn fun x y k hs =>
    (cross_iff (hp x y k) (hq x y k)).mpr (sy_zero hi a b (h _ hs))
  omega

end
end HqqLadder

namespace HqqShort
noncomputable section

open WeierstrassCurve Affine

variable {F L : Type} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
variable {d : F} {e : L} [(C d).IsElliptic] [(C e).IsElliptic]

omit [(C d).IsElliptic] in
lemma scale_injective (f : F →+* L) (w : L) (hw : w ≠ 0) (hd : e^2 = w^4 * f d ^ 2) :
    Function.Injective (scale f w hw hd) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro (_ | ⟨x,y,h⟩)
  · exact fun _ => rfl
  · rw [scale_some]
    intro he
    contradiction

lemma scale_spin (f : F →+* L) (w : L) (hw : w ≠ 0) (hd : e^2 = w^4 * f d ^ 2)
    {i : F} {j : L} (hi : i^2 = -1) (hj : j^2 = -1) (hij : f i = j)
    (P : (C d).Point) :
    scale f w hw hd (spin d i hi P) = spin e j hj (scale f w hw hd P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    obtain ⟨k,hk⟩ := spin_some i hi h
    obtain ⟨k',hk'⟩ := spin_some j hj (transformed f w hd h)
    rw [hk, scale_some, scale_some, hk', Point.some.injEq, map_neg, map_mul, hij]
    constructor <;> ring

lemma cast_spin (f : F →+* L) [(C (f d)).IsElliptic] {i : F} {j : L}
    (hi : i^2 = -1) (hj : j^2 = -1) (hij : f i = j) (P : (C d).Point) :
    base d f (spin d i hi P) = spin (f d) j hj (base d f P) :=
  scale_spin f 1 one_ne_zero (by simp) hi hj hij P

omit [(C d).IsElliptic] in
lemma torsion_y {x y : F} {h : (C d).Nonsingular x y} (h₂ : (2 : F) ≠ 0)
    (hP : Point.some x y h + Point.some x y h = 0) : y = 0 := by
  have he : Point.some x y h = -Point.some x y h := eq_neg_of_add_eq_zero_left hP
  rw [Point.neg_some, Point.some.injEq, ny] at he
  exact (mul_eq_zero.mp (show 2*y = 0 by rw [two_mul, add_eq_zero_iff_eq_neg]; exact he.2)).resolve_left h₂

omit [(C d).IsElliptic] in
lemma double_abscissa {x y : F} (h : (C d).Nonsingular x y) (hy : y ≠ -y) :
    (Point.some x y h + Point.some x y h).xRep = ![((x^2+d^2)/(2*y))^2, 1] := by
  rw [Point.xRep_add_self_of_Y_ne h (by rwa [ny])]
  congr 1
  rw [div_pow, mul_pow (2 : F) y, on_curve h]
  simp only [b₂,b₄,b₆,b₈,C]
  ring_nf

omit [(C d).IsElliptic] in
lemma squares {x y : F} (h : (C d).Nonsingular x y) (hy : y ≠ -y) :
    let z := (Point.some x y h + Point.some x y h).xRep 0
    IsSquare z ∧ IsSquare (z-d) := by
  have h2y : 2*y ≠ 0 := by rw [two_mul, Ne, add_eq_zero_iff_eq_neg]; exact hy
  rw [double_abscissa h hy]
  change IsSquare (((x^2+d^2)/(2*y))^2) ∧ IsSquare (((x^2+d^2)/(2*y))^2 - d)
  refine ⟨IsSquare.sq _, ⟨(x^2-2*d*x-d^2)/(2*y), ?_⟩⟩
  rw [← sq, div_pow, div_pow]
  have h2ys := pow_ne_zero 2 h2y
  rw [div_sub' h2ys, div_left_inj₀ h2ys, mul_pow (2 : F) y, on_curve h]
  ring

omit [(C d).IsElliptic] in
theorem no_two_in_doubles (h₂ : (2 : F) ≠ 0) (hi : IsSquare (-1 : F)) (hd : ¬ IsSquare d)
    (P : (C d).Point) (ht : (P+P)+(P+P)=0) : P+P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hy : y = -y
    · exact Point.add_self_of_Y_eq (by rwa [ny])
    have hsq := squares h hy
    dsimp only at hsq
    generalize Point.some x y h + Point.some x y h = Q at ht hsq ⊢
    cases Q with
    | zero => rfl
    | some z w k =>
      have hw := torsion_y h₂ ht
      have hz : z=0 ∨ z=d ∨ z= -d := by
        have he := on_curve k
        rw [hw, zero_pow two_ne_zero] at he
        exact (mul_eq_zero.mp he.symm).imp_right (fun e =>
          sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp e))
      have hneg : ¬ IsSquare (-d) := fun hn => hd (by simpa using hi.mul hn)
      change IsSquare z ∧ IsSquare (z-d) at hsq
      rcases hz with rfl | rfl | rfl
      · exact (hneg (by simpa using hsq.2)).elim
      · exact (hd hsq.1).elim
      · exact (hneg hsq.1).elim

end
end HqqShort

namespace HqqShort
noncomputable section

open HqqGaussian WeierstrassCurve Affine

variable {F L : Type} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
variable {d e i : F}

omit [DecidableEq F] in
lemma finite_points [Finite F] (d : F) : Finite (C d).Point := by
  let f : (C d).Point → Option (F × F)
    | 0 => none
    | .some x y _ => some (x,y)
  apply Finite.of_injective f
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) he
  · rfl
  · contradiction
  · contradiction
  · simpa [f] using he

lemma map_torsion [Finite F] {A : Type} [AddCommGroup A]
    (f : (C d).Point →+ A) (P : (C d).Point) : IsOfFinAddOrder (f P) := by
  let _ := finite_points d
  obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite P)
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,by rw [← map_nsmul, he, map_zero]⟩

lemma gaussian_bound [(C d).IsElliptic] (hi : i^2 = -1)
    (z : GaussianInt) (ho : Odd (normNat z)) (S : Finset (C d).Point)
    (hk : ∀ P ∈ S, act (spin d i hi) z P = 0) : S.card ≤ 4*normNat z+1 := by
  have he : normNat z = z.re.natAbs^2+z.im.natAbs^2 := by
    apply Int.ofNat_inj.mp
    rw [normNat_cast, Int.natCast_add, Int.natCast_pow, Int.natCast_pow,
      Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
    simp [Zsqrtd.norm_def, pow_two]
  rw [he] at ho ⊢
  exact HqqLadder.kernel hi z.re z.im ho S hk

section
variable (f : F →+* L) [(C (f d)).IsElliptic]

lemma intersection (u : L) (hu : u ≠ 0) (h : f d ^ 2 = u^4 * f e ^ 2)
    (hu2 : u^2 = f (d/e)) (hn : ¬IsSquare (d/e))
    (A : (C d).Point) (B : (C e).Point)
    (he : base d f A = scale f u hu h B) :
    base d f A + base d f A = 0 := by
  cases A with
  | zero => rfl
  | some x y hp =>
    obtain ⟨k,hk⟩ := base_some f hp
    rw [hk] at he ⊢
    cases B with
    | zero =>
      rw [← Point.zero_def, map_zero] at he
      contradiction
    | some z w hq =>
      rw [scale_some, Point.some.injEq] at he
      have hy : f y = 0 := by
        by_contra hne
        have h₁ : f (d/e*w) ≠ 0 := by
          rw [map_mul, ← hu2]
          intro h₁
          apply hne
          rw [he.2, pow_succ', mul_assoc, h₁, mul_zero]
        have heq : f (y/(d/e*w)) = u := by
          rw [map_div₀, div_eq_iff h₁, map_mul, ← hu2, he.2]
          ring
        exact hn ⟨y/(d/e*w), f.injective (by rw [map_mul, heq, ← sq, hu2])⟩
      exact Point.add_self_of_Y_eq (by rw [ny, hy, neg_zero])

end

lemma transport_two [(C d).IsElliptic] {G : Type} [AddCommGroup G]
    (h₂ : (2 : F) ≠ 0) (hi : i^2 = -1) (hd : ¬IsSquare d)
    (J : G →+ G) (f : (C d).Point →+ G) (hf : Function.Injective f)
    (hJ : ∀ P, f (spin d i hi P) = J (f P)) (A : (C d).Point) (z : GaussianInt)
    (h : act J z (f (A+A)) + act J z (f (A+A)) = 0) : act J z (f (A+A)) = 0 := by
  rw [← map_act _ _ f hJ, act_point_add] at h ⊢
  rw [← map_add, ← map_zero f] at h
  rw [no_two_in_doubles h₂ (show IsSquare (-1 : F) from ⟨i, by rw [← sq, hi]⟩)
    hd _ (hf h), map_zero]

set_option maxHeartbeats 800000 in
theorem select [Finite F] [(C d).IsElliptic] [(C e).IsElliptic]
    (h₂ : (2 : F) ≠ 0) (hi : i^2 = -1) (hd : d ≠ 0) (he : e ≠ 0) (hne : ¬IsSquare (d/e))
    (A : (C d).Point) (B : (C e).Point) :
    ∃ α γ : GaussianInt, α ≠ 0 ∧ γ ≠ 0 ∧ α+γ = 1 ∧
      act (spin d i hi) α (A+A) = 0 ∧ act (spin e i hi) γ (B+B) = 0 := by
  classical
  let K := AlgebraicClosure F
  let f : F →+* K := algebraMap F K
  have hd' : f d ≠ 0 := (map_ne_zero_iff f f.injective).mpr hd
  have he' : f e ≠ 0 := (map_ne_zero_iff f f.injective).mpr he
  have h₂' : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff f f.injective).mpr h₂
  let _ := smooth hd' h₂'
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (f (d/e)) zero_lt_two
  have hu₀ : u ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, map_div₀] at hu
    exact div_ne_zero hd' he' hu.symm
  have hu' : f d^2 = u^4 * f e^2 := by
    rw [show u^4=(u^2)^2 by ring, hu, map_div₀, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 he')]
  have hfi : f i ^ 2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  let J := spin (f d) (f i) hfi
  let l := base d f
  let r := scale f u hu₀ hu'
  have hl : Function.Injective l := scale_injective f 1 one_ne_zero (by simp)
  have hr : Function.Injective r := scale_injective f u hu₀ hu'
  have hL (P) : l (spin d i hi P) = J (l P) := cast_spin f hi hfi rfl P
  have hR (P) : r (spin e i hi P) = J (r P) := scale_spin f u hu₀ hu' hi hfi rfl P
  have ht : (∀ z, act J z (l (A+A))+act J z (l (A+A))=0 → act J z (l (A+A))=0) ∨
      (∀ z, act J z (r (B+B))+act J z (r (B+B))=0 → act J z (r (B+B))=0) := by
    by_cases h : IsSquare d
    · exact Or.inr (transport_two h₂ hi (fun h' => hne (h.div h')) J r hr hR B)
    · exact Or.inl (transport_two h₂ hi h J l hl hL A)
  have hi' (z w : GaussianInt) (hw : act J z (l (A+A)) = act J w (r (B+B))) :
      act J z (l (A+A)) = 0 := by
    have hs : act J z (l (A+A))+act J z (l (A+A)) = 0 := by
      rw [← map_act _ _ l hL, ← map_act _ _ r hR] at hw
      rw [← map_act _ _ l hL]
      exact intersection f u hu₀ hu' hu hne _ _ hw
    rcases ht with h | h
    · exact h z hs
    · rw [hw] at hs ⊢
      exact h w hs
  obtain ⟨α,γ,ha,hg,hs,hα,hγ⟩ := bezout J (spin_sq _ hfi) _ _
    (map_torsion l (A+A)) (map_torsion r (B+B)) hi' ht
    (fun z _ ho _ => gaussian_bound hfi z ho)
  refine ⟨α,γ,ha,hg,hs,hl ?_,hr ?_⟩
  · rwa [map_act _ _ _ hL, map_zero]
  · rwa [map_act _ _ _ hR, map_zero]

end
end HqqShort
