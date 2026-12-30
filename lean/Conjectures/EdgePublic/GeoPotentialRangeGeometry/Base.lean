import Mathlib

/-!
The finite part of the potential-range geometry argument.
All maps, costs and admissibility conditions are over the coordinates of the target.
No separation assumption is used in the first variation.
-/

noncomputable section
open Finset
namespace PotentialRange

abbrev Point (d : ℕ) := Fin (d+1) → ℝ

variable {d N : ℕ}

def sphere (x : Point d) : Prop := ∑ i, (x i)^2 = 1

def chord (x y : Point d) : ℝ := Real.sqrt (∑ i, (x i-y i)^2)

def kernel (s r : ℝ) : ℝ :=
  if 0 < s then r ^ (-s) else if s = 0 then -Real.log r else -(r ^ (-s))

def admissible (s : ℝ) (x : Fin N → Point d) : Prop :=
  (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)

def cost (s : ℝ) (x : Fin N → Point d) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else kernel s (chord (x i) (x j))

def best (s : ℝ) (x : Fin N → Point d) : Prop :=
  admissible s x ∧ ∀ y : Fin N → Point d, admissible s y → cost s x ≤ cost s y

def omitted (s : ℝ) (x : Fin N → Point d) (i : Fin N) (y : Point d) : ℝ :=
  ∑ j, if i = j then 0 else kernel s (chord y (x j))

theorem chord_nn (x y : Point d) : 0 ≤ chord x y := Real.sqrt_nonneg _

theorem chord_sq (x y : Point d) : chord x y ^ 2 = ∑ i, (x i-y i)^2 := by
  exact Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)

theorem chord_dist (x y : Point d) :
    chord x y = dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (d+1))) (WithLp.toLp 2 y) := by
  simp only [chord, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

theorem chord_symm (x y : Point d) : chord x y = chord y x := by
  rw [chord_dist, chord_dist, dist_comm]

theorem chord_tri (x y z : Point d) : chord x z ≤ chord x y + chord y z := by
  simp only [chord_dist]
  exact dist_triangle _ _ _

theorem chord_self (x : Point d) : chord x x = 0 := by
  rw [chord_dist, dist_self]

theorem chord_pos {x y : Point d} (h : x ≠ y) : 0 < chord x y := by
  rw [chord_dist, dist_pos]
  exact fun e => h (congrArg WithLp.ofLp e)

theorem move_cost (s : ℝ) (x : Fin N → Point d) (i : Fin N) (y : Point d) :
    cost s (Function.update x i y) - cost s x =
    2 * (omitted s x i y - omitted s x i (x i)) := by
  let e := fun j : Fin N =>
    (if i = j then 0 else kernel s (chord y (x j))) -
    (if i = j then 0 else kernel s (chord (x i) (x j)))
  unfold cost
  rw [← sum_sub_distrib]
  calc
    _ = ∑ a, ∑ b, ((if i = a then e b else 0) + (if i = b then e a else 0)) := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b
          simp [e]
        · simp [hb, Ne.symm hb, e]
      · by_cases hb : b = i
        · subst b
          simp [ha, Ne.symm ha, e, chord_symm (x a)]
        · simp [ha, hb, Ne.symm ha, Ne.symm hb]
    _ = 2 * ∑ j, e j := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun a b : Fin N => if i = a then e b else 0)]
      simp [two_mul]
    _ = _ := by simp only [e, sum_sub_distrib, omitted]

theorem move_min {s : ℝ} {x : Fin N → Point d} (hb : best s x) (i : Fin N)
    (y : Point d) (hy : sphere y) (hf : 0 ≤ s → ∀ j, y ≠ x j) :
    omitted s x i (x i) ≤ omitted s x i y := by
  have had : admissible s (Function.update x i y) := by
    constructor
    · intro j
      by_cases hj : j = i
      · simpa [hj] using hy
      · simpa [hj] using hb.1.1 j
    · intro hs a b he
      by_cases ha : a = i
      · subst a
        by_cases h : b = i
        · exact h.symm
        · exact (hf hs b (by simpa [h] using he)).elim
      · by_cases h : b = i
        · subst b
          exact (hf hs a (by simpa [ha] using he.symm)).elim
        · exact hb.1.2 hs (by simpa [ha, h] using he)
  linarith only [hb.2 _ had, move_cost s x i y]

def scaled (s h : ℝ) (x : Fin N → Point d) (i : Fin N) (y : Point d) : ℝ :=
  ∑ j, if i = j then 0 else kernel s (chord y (x j) / h)

def total (s h : ℝ) (x : Fin N → Point d) (y : Point d) : ℝ :=
  ∑ j, kernel s (chord y (x j) / h)

theorem scaled_eq (s : ℝ) {h : ℝ} (hh : 0 < h) (x : Fin N → Point d)
    (i : Fin N) (y : Point d) (hf : 0 ≤ s → ∀ j, i ≠ j → y ≠ x j) :
    scaled s h x i y = h^s * omitted s x i y +
      ∑ j : Fin N, if i = j then 0 else if s = 0 then Real.log h else 0 := by
  unfold scaled omitted
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · simp [he]
  simp only [ite_eq_right he]
  by_cases hz : s = 0
  · subst s
    have hpos := chord_pos (hf le_rfl j he)
    simp [kernel, Real.log_div hpos.ne' hh.ne']
    ring
  · simp only [kernel, ite_eq_right hz, Real.div_rpow (chord_nn _ _) hh.le, Real.rpow_neg hh.le, div_inv_eq_mul]
    split_ifs <;> ring

theorem scaled_min {s h : ℝ} {x : Fin N → Point d} (hb : best s x)
    (hh : 0 < h) (i : Fin N) (y : Point d) (hy : sphere y)
    (hf : 0 ≤ s → ∀ j, y ≠ x j) :
    scaled s h x i (x i) ≤ scaled s h x i y := by
  rw [scaled_eq s hh x i (x i) (fun hs j hij => (hb.1.2 hs).ne hij),
      scaled_eq s hh x i y (fun hs j _ => hf hs j)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (move_min hb i y hy hf)
    (Real.rpow_nonneg hh.le s)) _

def penalty (s t : ℝ) : ℝ :=
  if 0 < s then 0 else if s = 0 then t else (2*t)^(-s)

theorem kernel_bound (s : ℝ) {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (ht : r ≤ u + v) :
    -penalty s u - penalty s v ≤ kernel s r := by
  rcases lt_trichotomy 0 s with h | h | h
  · simpa [penalty, kernel, h] using Real.rpow_nonneg hr (-s)
  · subst s
    simp only [penalty, kernel, lt_self_iff_false, ite_false, ite_true]
    rcases hr.eq_or_lt with hzero | hp
    · subst r
      rw [Real.log_zero]
      linarith
    · linarith [Real.log_le_sub_one_of_pos hp]
  · simp only [penalty, kernel, ite_eq_right h.not_gt, ite_eq_right h.ne]
    rcases le_total u v with huv | hvu
    · have h1 := Real.rpow_le_rpow hr (show r ≤ 2*v by linarith) (neg_pos.mpr h).le
      linarith [Real.rpow_nonneg (show 0 ≤ 2*u by positivity) (-s)]
    · have h1 := Real.rpow_le_rpow hr (show r ≤ 2*u by linarith) (neg_pos.mpr h).le
      linarith [Real.rpow_nonneg (show 0 ≤ 2*v by positivity) (-s)]

theorem penalized_anchor {s h : ℝ} {x : Fin N → Point d} (hb : best s x)
    (hn : 2 ≤ N) (hh : 0 < h) (o : Point d) :
    ∃ a : ℝ, (∀ j, scaled s h x j (x j) - a ≤ penalty s (chord o (x j) / h)) ∧
      ∀ y, sphere y → (0 ≤ s → ∀ j, y ≠ x j) →
        -penalty s (chord o y / h) ≤ total s h x y - a := by
  let score := fun i : Fin N => scaled s h x i (x i) - penalty s (chord o (x i) / h)
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ score hne
  refine ⟨score i, ?_, ?_⟩
  · intro j
    have hji := hi j (mem_univ _)
    unfold score at *
    linarith only [hji]
  · intro y hy hf
    have htri := div_le_div_of_nonneg_right (chord_tri y o (x i)) hh.le
    rw [chord_symm y o, add_div] at htri
    have hk := kernel_bound s (div_nonneg (chord_nn o y) hh.le)
      (div_nonneg (chord_nn o (x i)) hh.le) (div_nonneg (chord_nn y (x i)) hh.le) htri
    have hs := scaled_min hb hh i y hy hf
    have hid : total s h x y = scaled s h x i y + kernel s (chord y (x i) / h) := by
      unfold total scaled
      calc
        _ = ∑ j, ((if i = j then 0 else kernel s (chord y (x j) / h)) +
                  (if i = j then kernel s (chord y (x i) / h) else 0)) := by
              refine sum_congr rfl fun j _ => ?_
              by_cases e : i = j <;> simp [e]
        _ = _ := by simp [sum_add_distrib]
    unfold score
    linarith only [hs, hid, hk]

/- A pair of admissible displacements. The product estimate is uniform in the
other point, including at the antipode. -/
def dot (x y : Point d) : ℝ := ∑ j, x j * y j

theorem chord_sq_dot {x y : Point d} (hx : sphere x) (hy : sphere y) :
    chord x y ^ 2 = 2 - 2 * dot x y := by
  unfold sphere at hx hy
  rw [chord_sq]
  calc
    _ = ∑ i, ((x i)^2 + (y i)^2 - 2 * (x i * y i)) := by
      refine sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      unfold dot
      rw [sum_sub_distrib, sum_add_distrib, hx, hy, ← mul_sum]
      ring

theorem chord_sq_bound {x y : Point d} (hx : sphere x) (hy : sphere y) :
    chord x y ^ 2 ≤ 4 := by
  unfold sphere at hx hy
  rw [chord_sq]
  calc
    _ ≤ ∑ i, (2*(x i)^2+2*(y i)^2) := by
      refine sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (x i + y i)]
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx, hy]; norm_num

theorem tangent {x : Point d} (hd : 2 ≤ d) (hx : sphere x) :
    ∃ v : Point d, sphere v ∧ dot x v = 0 := by
  unfold sphere at hx
  have hk : ∃ k, (x k)^2 < 1 := by
    by_contra! hn
    have h : (∑ _ : Fin (d+1), (1:ℝ)) ≤ ∑ i, (x i)^2 :=
      sum_le_sum (fun i _ => hn i)
    rw [hx] at h
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    linarith
  obtain ⟨k,hk⟩ := hk
  let w : Point d := fun j => (if k = j then 1 else 0) - x k * x j
  have ho : dot x w = 0 := by
    unfold dot
    calc
      _ = ∑ j, ((if k = j then x k else 0) - x k * (x j)^2) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases he : k = j <;> simp [w, he] <;> ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hx]; simp
  have hw : ∑ j, (w j)^2 = 1 - (x k)^2 := by
    calc
      _ = ∑ j, ((if k = j then 1 - 2*(x k)^2 else 0) + (x k)^2 * (x j)^2) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases he : k = j <;> simp [w, he] <;> ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hx]; simp; ring
  let q := Real.sqrt (1 - (x k)^2)
  have hq : q^2 = 1 - (x k)^2 := Real.sq_sqrt (by linarith)
  refine ⟨fun i => w i / q, ?_, ?_⟩
  · unfold sphere
    simp only [div_pow, ← sum_div, hw, hq]
    exact div_self (by linarith)
  · unfold dot at *
    simp only [← mul_div_assoc, ← sum_div, ho, zero_div]

theorem displacements {x : Point d} (hd : 2 ≤ d) (hx : sphere x)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ a b : Point d, sphere a ∧ sphere b ∧ chord a x = t ∧ chord b x = t ∧
      ∀ w, sphere w → chord x w ^ 2 - 3*t^2 ≤ chord a w * chord b w := by
  obtain ⟨v,hv,ho⟩ := tangent hd hx
  let c := 1 - t^2/2
  have hc0 : 0 ≤ c := by unfold c; nlinarith
  have hc1 : c ≤ 1 := by unfold c; nlinarith
  let q := Real.sqrt (1-c^2)
  have hq : q^2 = 1-c^2 := Real.sq_sqrt (by nlinarith)
  let y : ℝ → Point d := fun u j => c*x j + u*v j
  have hunit (u : ℝ) (hu : u^2 = q^2) : sphere (y u) := by
    unfold sphere at hx hv ⊢
    unfold dot at ho
    calc
      _ = ∑ j, (c^2*(x j)^2 + u^2*(v j)^2 + (2*c*u)*(x j*v j)) := by
        refine sum_congr rfl fun j _ => ?_
        unfold y
        ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, hx, hv, ho, hu, hq]
        ring
  have hdot (u : ℝ) (w : Point d) : dot (y u) w = c*dot x w + u*dot v w := by
    unfold dot
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold y
    ring
  have hdist (u : ℝ) (hu : sphere (y u)) : chord (y u) x = t := by
    have hxx : dot x x = 1 := by simpa [sphere, dot, pow_two] using hx
    have hvx : dot v x = 0 := by simpa [dot, mul_comm] using ho
    have h2 := chord_sq_dot hu hx
    rw [hdot, hxx, hvx] at h2
    unfold c at h2
    nlinarith [chord_nn (y u) x]
  have ha := hunit q rfl
  have hb := hunit (-q) (neg_sq _)
  have hax := hdist q ha
  have hbx := hdist (-q) hb
  refine ⟨_, _, ha, hb, hax, hbx, ?_⟩
  intro w hw
  have hadd : chord (y q) w ^ 2 + chord (y (-q)) w ^ 2 =
      2*chord x w ^ 2 + (2-chord x w ^ 2)*t^2 := by
    rw [chord_sq_dot ha hw, chord_sq_dot hb hw, chord_sq_dot hx hw, hdot, hdot]
    unfold c
    ring
  have bound (u : ℝ) (hu : chord (y u) x = t) :
      chord (y u) w ≤ t + chord x w ∧ chord x w ≤ t + chord (y u) w := by
    constructor
    · simpa only [hu] using chord_tri (y u) x w
    · simpa only [chord_symm x (y u), hu] using chord_tri x (y u) w
  obtain ⟨ha1,ha2⟩ := bound q hax
  obtain ⟨hb1,hb2⟩ := bound (-q) hbx
  have hv1 : 0 ≤ 2*t + chord (y q) w - chord (y (-q)) w := by linarith
  have hv2 : 0 ≤ 2*t - chord (y q) w + chord (y (-q)) w := by linarith
  nlinarith only [mul_nonneg hv1 hv2, hadd,
    mul_le_mul_of_nonneg_right (chord_sq_bound hx hw) (sq_nonneg t)]

private theorem halfpow (r p : ℝ) (hr : 0 ≤ r) : (r ^ (p/2)) ^ 2 = r^p := by
  rw [← Real.rpow_two, ← Real.rpow_mul hr]
  ring_nf

theorem gain {a b r t p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hp : 0 < p) (hp2 : p < 2) (hab : r^2 - 3*t^2 ≤ a*b) :
    2*r^p - (6*r^p / r^2)*t^2 ≤ a^p + b^p := by
  have ham : 2*(a*b)^(p/2) ≤ a^p + b^p := by
    rw [Real.mul_rpow ha hb]
    nlinarith only [sq_nonneg (a^(p/2)-b^(p/2)), halfpow a p ha, halfpow b p hb]
  rcases hr.eq_or_lt with he | h
  · subst r
    simpa [Real.zero_rpow hp.ne'] using add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)
  have h2 : 0 < r^2 := by positivity
  let u := (a*b)/r^2
  have hu : 0 ≤ u := div_nonneg (mul_nonneg ha hb) h2.le
  have hsmall : 1 - 3*t^2/r^2 ≤ u := by
    have hdiv := div_le_div_of_nonneg_right hab h2.le
    rwa [sub_div, div_self h2.ne'] at hdiv
  have hup : 1 - 3*t^2/r^2 ≤ u^(p/2) := by
    rcases le_total u 1 with h1 | h1
    · exact hsmall.trans (Real.self_le_rpow_of_le_one hu h1 (by linarith))
    · exact (sub_le_self _ (by positivity)).trans (Real.one_le_rpow h1 (by linarith))
  have hprod : (a*b)^(p/2) = r^p * u^(p/2) := by
    have eq : a*b = r^2*u := by unfold u; field_simp
    rw [eq, Real.mul_rpow h2.le hu, ← Real.rpow_two, ← Real.rpow_mul hr]
    ring_nf
  rw [hprod] at ham
  calc
    _ = 2*(r^p * (1 - 3*t^2/r^2)) := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hr p)) (by norm_num)) ham

theorem small_step {p : ℝ} (hp : p < 2) (C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ C*t^2 < 2*t^p := by
  let a := (2+|C|)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := inv_lt_one_of_one_lt₀ (by linarith [abs_nonneg C])
  have hp' : 0 < 2-p := by linarith
  let t := a^((2-p)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos ha _
  refine ⟨t, ht, Real.rpow_le_one ha.le ha1.le (by positivity), ?_⟩
  have hpow : t^(2-p) = a := by
    unfold t
    rw [← Real.rpow_mul ha.le, inv_mul_cancel₀ hp'.ne', Real.rpow_one]
  have hid : t^2 = t^p * a := by
    rw [← hpow, ← Real.rpow_add ht, add_sub_cancel, Real.rpow_two]
  have hc : C*a < 2 := by
    unfold a
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith [le_abs_self C, abs_nonneg C]
  rw [hid]
  linarith only [mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos ht p)]

theorem minimizer_injective {s : ℝ} {x : Fin N → Point d}
    (hd : 2 ≤ d) (hs : -2 < s) (bestx : best s x) : Function.Injective x := by
  rcases le_or_gt 0 s with h | h
  · exact bestx.1.2 h
  intro i j he
  by_contra hij
  have hp : 0 < -s := by linarith
  have hp2 : -s < 2 := by linarith
  let M := fun k => 6 * chord (x i) (x k) ^ (-s) / chord (x i) (x k) ^ 2
  obtain ⟨t, ht, ht1, hstep⟩ := small_step hp2 (∑ k, M k)
  obtain ⟨a, b, ha, hb, hax, hbx, hprod⟩ := displacements hd (bestx.1.1 i) ht ht1
  have hma := move_min bestx i a ha (fun hle => (h.not_ge hle).elim)
  have hmb := move_min bestx i b hb (fun hle => (h.not_ge hle).elim)
  let f := fun (y : Point d) (k : Fin N) =>
    if i = k then (0:ℝ) else kernel s (chord y (x k))
  have hpair (k : Fin N) :
      (if j = k then 2*t^(-s) else 0) - M k * t^2 ≤
        (f (x i) k - f a k) + (f (x i) k - f b k) := by
    by_cases hik : i = k
    · subst k
      simp [f, M, Ne.symm hij, chord_self]
    by_cases hjk : j = k
    · subst k
      simp [f, M, hij, kernel, h.not_gt, h.ne, ← he, chord_self, hax, hbx, Real.zero_rpow hp.ne']
      linarith
    · simp only [f, M, ite_eq_right hik, ite_eq_right hjk, kernel, ite_eq_right h.not_gt, ite_eq_right h.ne]
      linarith only [gain (chord_nn a (x k)) (chord_nn b (x k)) (chord_nn (x i) (x k))
        hp hp2 (hprod (x k) (bestx.1.1 k))]
  have hsum := sum_le_sum (s := univ) (fun k _ => hpair k)
  rw [sum_sub_distrib, ← sum_mul, sum_add_distrib, sum_sub_distrib, sum_sub_distrib] at hsum
  simp only [sum_ite_eq, mem_univ, ite_true] at hsum
  unfold f at hsum
  unfold omitted at hma hmb
  linarith only [hstep, hsum, hma, hmb]

/- Scalar estimate behind the one-commutator argument. -/
theorem symbol_gap {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |a^α - b^α| ≤ η * Real.sqrt (a^α * b^α) + C * |a-b|^α := by
  let L := (1+η)^(α⁻¹)
  have hL : 1 < L := Real.one_lt_rpow (by linarith) (by positivity)
  have hLp : 0 < L := by linarith
  have hLα : L^α = 1+η := by
    unfold L
    rw [← Real.rpow_mul (by linarith : 0 ≤ 1+η), inv_mul_cancel₀ hα.ne', Real.rpow_one]
  let K := L/(L-1)
  have hK : 0 < K := div_pos hLp (by linarith)
  refine ⟨K^α, Real.rpow_pos_of_pos hK α, ?_⟩
  have ordered (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      y^α - x^α ≤ η * Real.sqrt (x^α * y^α) + K^α * (y-x)^α := by
    have hy := hx.trans hxy
    have hp := Real.rpow_nonneg hx α
    have hdiff := sub_nonneg.mpr hxy
    rcases le_or_gt y (L*x) with hsmall | hlarge
    · have hb := Real.rpow_le_rpow hy hsmall hα.le
      rw [Real.mul_rpow hLp.le hx, hLα] at hb
      have hf := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx hxy hα.le) hp)
      rw [Real.sqrt_mul_self hp] at hf
      have hpos : 0 ≤ K^α * (y-x)^α := by positivity
      linarith only [hb, mul_le_mul_of_nonneg_left hf hη.le, hpos]
    · have hk : y ≤ K * (y-x) := by
        unfold K
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < L-1)]
        linarith only [hlarge]
      have hl := Real.rpow_le_rpow hy hk hα.le
      rw [Real.mul_rpow hK.le hdiff] at hl
      have hpos : 0 ≤ η * Real.sqrt (x^α * y^α) := by positivity
      linarith only [hl, hp, hpos]
  intro a b ha hb
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab hα.le)),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
    exact ordered a b ha hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hα.le)),
        abs_of_nonneg (sub_nonneg.mpr hba), mul_comm (a^α) (b^α)]
    exact ordered b a hb hba

open Filter Topology

/- Normalize the energy and contact error by (4^j R)^d. The factor q then
equals 4^d times the iteration coefficient. The initial growth bound may
depend on the mollification index n. -/
theorem contact_iteration {q B : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (u v : ℕ → ℕ → ℝ) (hu : ∀ n j, 0 ≤ u n j)
    (growth : ∀ n, BddAbove (Set.range (u n)))
    (step : ∀ n j, u n j ≤ q * u n (j+1) + v n j)
    (bounded : ∀ n j, v n j ≤ B)
    (contact : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 0)) :
    ∀ j, Tendsto (fun n => u n j) atTop (𝓝 0) := by
  let K := B / (1-q)
  have uniform (n j : ℕ) : u n j ≤ K := by
    let supn := sSup (Set.range (u n))
    have hs (i : ℕ) : u n i ≤ supn := le_csSup (growth n) (Set.mem_range_self i)
    have hb : supn ≤ q * supn + B := by
      refine csSup_le (Set.range_nonempty (u n)) ?_
      rintro _ ⟨i,rfl⟩
      exact (step n i).trans (add_le_add (mul_le_mul_of_nonneg_left (hs _) hq) (bounded n i))
    refine (hs j).trans ?_
    exact (le_div_iff₀ (by linarith : 0 < 1-q)).mpr (by linarith only [hb])
  have geometric (m j : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, u n j ≤ q^m * K + δ := by
    induction m generalizing j with
    | zero =>
      refine Eventually.of_forall fun n => ?_
      rw [pow_zero, one_mul]
      linarith [uniform n j]
    | succ m ih =>
      have hv := (contact j).eventually_lt_const
        (mul_pos (show 0 < 1-q by linarith) hδ)
      filter_upwards [ih (j+1), hv] with n hn hn'
      rw [pow_succ]
      linarith only [step n j, mul_le_mul_of_nonneg_left hn hq, hn']
  intro j
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun m : ℕ => q^m*K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const K
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  filter_upwards [geometric m j (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n j)]
  linarith only [hn, hm]

/- Transfer of the coarse-scale and smooth-part estimates to the original
quantifiers. For negative s the influence is minus the coordinate Laplacian.
The hypotheses in UniformWindows are proved analytically in Solution.md. -/
def scale (d N : ℕ) : ℝ := (N:ℝ)^(-(1:ℝ)/d)

def coefficient (d : ℕ) (s : ℝ) : ℝ :=
  if s < 0 then (-s) * ((d:ℝ)-s-2) else 1

def correction (d : ℕ) (s h r : ℝ) : ℝ :=
  if s < 0 then ((-s) * (2*(d:ℝ)-s-2)/4) * h^2 * r^(-s) else 0

def barrier (s r : ℝ) : ℝ :=
  if s = 0 then -Real.log r else if s < 0 then r^(-s-2) else r^(-s)

def influence (d : ℕ) (s h r : ℝ) : ℝ :=
  coefficient d s * barrier s r - correction d s h r

def LocalWindow (d N : ℕ) (s B h : ℝ) (x : Fin N → Point d) (i : Fin N) : Prop :=
  let r := fun j => chord (x i) (x j) / h
  ∃ w : Fin N → ℝ, w i = 0 ∧ (∀ j, 0 ≤ w j) ∧
    (∀ j, i ≠ j → r j ≤ 1 → w j = 1) ∧
    (∀ j, w j ≠ 0 → r j ≤ B) ∧ (∑ j, w j) ≤ B ∧
    (∑ j, w j * influence d s h (r j)) ≤ B

def UniformWindows (d : ℕ) (s : ℝ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → Point d, best s x →
    ∃ h : ℝ, scale d N ≤ h ∧ (N:ℝ)*h^d ≤ B ∧
      (∀ z, sphere z → ∃ i, chord z (x i) ≤ 2*h) ∧ ∀ i, LocalWindow d N s B h x i

theorem coeff_pos (s : ℝ) (hd : 2 ≤ d) : 0 < coefficient d s := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold coefficient
  split
  · exact mul_pos (by linarith) (by linarith)
  · norm_num

theorem correction_bounds {B h r : ℝ} (s : ℝ) (hd : 2 ≤ d) (hh : 0 ≤ h)
    (hhB : h ≤ B) (hr : 0 ≤ r) (hrB : r ≤ B) :
    0 ≤ correction d s h r ∧ correction d s h r ≤ correction d s B B := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold correction
  split
  next hs =>
    have hc : 0 ≤ (-s) * (2*(d:ℝ)-s-2)/4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    have hB := hh.trans hhB
    constructor
    · positivity
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hhB 2) hc)
        (Real.rpow_le_rpow hr hrB (by linarith)) (by positivity) (by positivity)
  next => exact ⟨le_rfl, le_rfl⟩

theorem barrier_floor (s : ℝ) {r : ℝ} (hr : 0 ≤ r) : -r ≤ barrier s r := by
  unfold barrier
  split
  · rcases hr.eq_or_lt with h | h
    · simp [← h]
    · linarith [Real.log_le_sub_one_of_pos h]
  · split <;> exact (neg_nonpos.mpr hr).trans (Real.rpow_nonneg hr _)

end PotentialRange
end
