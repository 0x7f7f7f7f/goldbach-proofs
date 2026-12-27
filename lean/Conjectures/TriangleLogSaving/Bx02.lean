import Mathlib

private noncomputable def bxMass {m : ℕ} (K : Bool → Fin m → ℝ) (i : Fin m) : ℝ :=
  (K true i + K false i) / 2

private noncomputable def bxBias {m : ℕ} (K : Bool → Fin m → ℝ) (i : Fin m) : ℝ :=
  (K true i - K false i) / (K true i + K false i)

private theorem bxDecode {m : ℕ} (K : Bool → Fin m → ℝ)
    (h : ∀ x, (∀ i, 0 ≤ K x i) ∧ (∑ i, K x i) = 1) (i : Fin m) :
    bxMass K i * bxBias K i = (K true i - K false i) / 2 := by
  have ht := (h true).1 i
  have hf := (h false).1 i
  unfold bxMass bxBias
  by_cases hn : K true i + K false i = 0
  · rw [hn, show K true i - K false i = 0 by linarith]
    simp
  · field_simp

private theorem bxChannel {m : ℕ} (K : Bool → Fin m → ℝ)
    (h : ∀ x, (∀ i, 0 ≤ K x i) ∧ (∑ i, K x i) = 1) :
    (∀ i, 0 ≤ bxMass K i) ∧ (∑ i, bxMass K i) = 1 ∧
    (∀ i, |bxBias K i| ≤ 1) ∧ (∑ i, bxMass K i * bxBias K i) = 0 := by
  refine ⟨fun i => div_nonneg (add_nonneg ((h true).1 i) ((h false).1 i)) (by norm_num), ?_, ?_, ?_⟩
  · unfold bxMass
    rw [← Finset.sum_div, Finset.sum_add_distrib, (h true).2, (h false).2]
    norm_num
  · intro i
    have ht := (h true).1 i
    have hf := (h false).1 i
    unfold bxBias
    rcases (add_nonneg ht hf).eq_or_lt with he|he
    · rw [← he]; simp
    rw [abs_div, abs_of_pos he, div_le_iff₀ he, one_mul, abs_le]
    constructor <;> linarith
  · simp_rw [bxDecode K h]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, (h true).2, (h false).2]
    norm_num

private theorem bxInfo {m n : ℕ} (K : Bool → Fin m → ℝ) (L : Bool → Fin n → ℝ)
    (hK : ∀ x, (∀ i, 0 ≤ K x i) ∧ (∑ i, K x i) = 1)
    (hL : ∀ x, (∀ i, 0 ≤ L x i) ∧ (∑ i, L x i) = 1) (r : ℝ) :
    let s := fun x : Bool => if x then (1:ℝ) else -1
    let p := fun i j => ∑ x : Bool, ∑ y : Bool, (1+r*s x*s y)/4 * K x i * L y j
    (∑ i, ∑ j, if p i j = 0 then (0:ℝ) else
      p i j * Real.log (p i j / ((∑ b, p i b)*(∑ a, p a j)))) =
    ∑ i, ∑ j, bxMass K i * bxMass L j *
      ((1 + r * (bxBias K i * bxBias L j)) * Real.log (1 + r * (bxBias K i * bxBias L j))) := by
  intro s p
  have hp (i : Fin m) (j : Fin n) :
      p i j = bxMass K i * bxMass L j +
        r * (bxMass K i * bxBias K i) * (bxMass L j * bxBias L j) := by
    rw [bxDecode K hK, bxDecode L hL]
    simp [p, s, bxMass]
    ring
  obtain ⟨_, hkm, _, hku⟩ := bxChannel K hK
  obtain ⟨_, hlm, _, hlu⟩ := bxChannel L hL
  have row (i : Fin m) : (∑ j, p i j) = bxMass K i := by
    simp_rw [hp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hlm, hlu]
    ring
  have col (j : Fin n) : (∑ i, p i j) = bxMass L j := by
    simp_rw [hp]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hkm, hku]
    ring
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have fact : p i j = bxMass K i * bxMass L j * (1 + r * (bxBias K i * bxBias L j)) := by
    rw [hp]
    ring
  rw [row, col, ← mul_assoc, ← fact]
  split_ifs with he
  · rw [he, zero_mul]
  have hn : bxMass K i * bxMass L j ≠ 0 := by
    intro h0
    exact he (by rw [fact, h0, zero_mul])
  rw [fact, mul_div_cancel_left₀ _ hn]

private theorem bxMom {m : ℕ} (K : Bool → Fin m → ℝ)
    (h : ∀ x, (∀ i, 0 ≤ K x i) ∧ (∑ i, K x i) = 1) :
    |∑ i, bxMass K i * bxBias K i ^ 3| ≤ 1/4 := by
  obtain ⟨hm, ht, hb, hz⟩ := bxChannel K h
  have aux (u : ℝ) (hu : |u| ≤ 1) : |u^3 - (3/4)*u| ≤ 1/4 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hu
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ u+1 by linarith) (sq_nonneg (u-1/2))]
    · nlinarith [mul_nonneg (show 0 ≤ 1-u by linarith) (sq_nonneg (u+1/2))]
  calc
    _ = |∑ i, bxMass K i * (bxBias K i ^ 3 - (3/4)*bxBias K i)| := by
      simp_rw [mul_sub, mul_left_comm (bxMass K _) (3/4)]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]
    _ ≤ ∑ i, |bxMass K i * (bxBias K i ^ 3 - (3/4)*bxBias K i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, bxMass K i * (1/4) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hm i)]
      exact mul_le_mul_of_nonneg_left (aux _ (hb i)) (hm i)
    _ = 1/4 := by rw [← Finset.sum_mul, ht, one_mul]

private theorem bxAttain : ∃ K : Bool → Fin 2 → ℝ,
    (∀ x, (∀ i, 0 ≤ K x i) ∧ (∑ i, K x i) = 1) ∧
    (∑ i, bxMass K i * bxBias K i ^ 3) = 1/4 := by
  let K : Bool → Fin 2 → ℝ := fun x => if x then ![2/3,1/3] else ![0,1]
  refine ⟨K, ?_, ?_⟩
  · intro x
    constructor
    · intro i
      cases x <;> fin_cases i <;> norm_num [K]
    · cases x <;> norm_num [K, Fin.sum_univ_two]
  · norm_num [K, Fin.sum_univ_two, bxMass, bxBias]

private theorem bxLog (t : ℝ) (ht : |t| ≤ 1/2) :
    |(1+t)*Real.log (1+t) - (1-t)*Real.log (1-t) - 2*t + t^3/3| ≤ 2*t^4*|t| := by
  let f := fun x : ℝ => (1+x)*Real.log (1+x) - (1-x)*Real.log (1-x) - 2*x + x^3/3
  let g := fun x : ℝ => Real.log (1-x^2) + x^2
  let S := Set.Icc (-|t|) |t|
  have hd (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt f (g x) S x := by
    have h1 : 0 < 1+x := by linarith [hx.1]
    have h2 : 0 < 1-x := by linarith [hx.2]
    have hp := (Real.hasDerivAt_mul_log h1.ne').comp x ((hasDerivAt_id' x).const_add 1)
    have hm := (Real.hasDerivAt_mul_log h2.ne').comp x ((hasDerivAt_id' x).const_sub 1)
    have he := ((hp.sub hm).sub ((hasDerivAt_id' x).const_mul 2)).add
      (((hasDerivAt_id' x).pow 3).div_const 3)
    apply HasDerivAt.hasDerivWithinAt
    convert he using 1
    · rfl
    unfold g
    rw [show 1-x^2 = (1+x)*(1-x) by ring, Real.log_mul h1.ne' h2.ne']
    norm_num
    ring
  have hb (x : ℝ) (hx : x ∈ S) : ‖g x‖ ≤ 2*t^4 := by
    have hx' : |x| ≤ |t| := abs_le.mpr hx
    have hx2 : x^2 ≤ 1/4 := by
      nlinarith [sq_abs x, abs_nonneg x]
    have hp : 0 < 1 - x^2 := by linarith
    have h4 : x^4 ≤ t^4 := by
      simpa only [Even.pow_abs (by decide : Even 4)] using
        pow_le_pow_left₀ (abs_nonneg x) hx' 4
    have he : (1 - x^2)⁻¹ ≤ 1 + x^2 + 2*x^4 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2*x^2 by linarith) (show 0 ≤ x^4 by positivity)]
    rw [Real.norm_eq_abs, abs_le]
    unfold g
    constructor
    · linarith [Real.one_sub_inv_le_log_of_pos hp]
    · linarith [Real.log_le_sub_one_of_pos hp, show 0 ≤ t^4 by positivity]
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    (show (0:ℝ) ∈ S from abs_le.mp (by simp)) (show t ∈ S from abs_le.mp le_rfl)
  simpa [f, Real.norm_eq_abs] using hv

private theorem bxSum {m n : ℕ} (K : Bool → Fin m → ℝ) (L : Bool → Fin n → ℝ)
    (hK : ∀ x, (∀ i, 0 ≤ K x i) ∧ (∑ i, K x i) = 1)
    (hL : ∀ x, (∀ i, 0 ≤ L x i) ∧ (∑ i, L x i) = 1)
    (d : ℝ) (hd : 0 < d) (hd' : d < 1/2)
    (hTaylor : ∀ t : ℝ, |t| ≤ 1/2 →
      |(1+t)*Real.log (1+t) - (1-t)*Real.log (1-t) - 2*t + t^3/3| ≤ 2*|t|^5) :
    let s := fun x : Bool => if x then (1:ℝ) else -1
    let info := fun (m n : ℕ) (K : Bool → Fin m → ℝ) (L : Bool → Fin n → ℝ) (r : ℝ) =>
      let p := fun i j => ∑ x : Bool, ∑ y : Bool, (1+r*s x*s y)/4 * K x i * L y j
      ∑ i, ∑ j, if p i j = 0 then (0:ℝ) else
        p i j * Real.log (p i j / ((∑ b, p i b)*(∑ a, p a j)))
    |info m n K L d - info m n K L (-d) +
      d^3 / 3 * (∑ i, bxMass K i * (bxBias K i)^3) * (∑ j, bxMass L j * (bxBias L j)^3)| ≤
        2*d^5 := by
  intro s info
  let A := bxMass K
  let B := bxMass L
  let u := bxBias K
  let v := bxBias L
  let H := fun t : ℝ => (1+t)*Real.log (1+t)
  let E := fun t : ℝ => H t - H (-t) - 2*t + t^3/3
  have herr (t : ℝ) (ht : |t| ≤ d) : |E t| ≤ 2*d^5 := by
    have hb := (hTaylor t (ht.trans hd'.le)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 5) (by norm_num))
    simpa only [E, H, sub_eq_add_neg] using hb
  obtain ⟨hA,sA,hu,mu⟩ := bxChannel K hK
  obtain ⟨hB,sB,hv,mv⟩ := bxChannel L hL
  have eq (r : ℝ) :
      info m n K L r = ∑ i, ∑ j, A i * B j * H (r * (u i * v j)) :=
    bxInfo K L hK hL r
  have splitSum (a : ℝ) (f : Fin m → ℝ) (g : Fin n → ℝ) :
      (∑ i, ∑ j, a * f i * g j) = a * (∑ i, f i) * (∑ j, g j) := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have decomp :
      (∑ i, ∑ j, A i * B j * E (d * (u i * v j))) =
        info m n K L d - info m n K L (-d) +
        d^3 / 3 * (∑ i, A i * u i ^ 3) * (∑ j, B j * v j ^ 3) := by
    have term (i : Fin m) (j : Fin n) :
        A i * B j * E (d * (u i * v j)) =
        A i * B j * H (d * (u i * v j)) - A i * B j * H (-d * (u i * v j)) -
        2*d * (A i * u i) * (B j * v j) +
        d^3 / 3 * (A i * u i ^ 3) * (B j * v j ^ 3) := by
      unfold E
      rw [neg_mul]
      ring
    simp_rw [term, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [splitSum (2*d) (fun i => A i*u i) (fun j => B j*v j),
      splitSum (d^3/3) (fun i => A i*u i^3) (fun j => B j*v j^3), eq, eq]
    change (∑ i, A i * u i) = 0 at mu
    rw [mu, mul_zero, zero_mul, sub_zero]
  rw [← decomp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, 2*d^5 * A i * B j := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      have t : |d * (u i * v j)| ≤ d := by
        rw [abs_mul, abs_mul, abs_of_pos hd]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (mul_le_mul (hu i) (hv j) (abs_nonneg _) zero_le_one) hd.le
      have hab : 0 ≤ A i * B j := mul_nonneg (hA i) (hB j)
      rw [abs_mul, abs_of_nonneg hab]
      exact (mul_le_mul_of_nonneg_left (herr _ t) hab).trans (le_of_eq (by ring))
    _ = 2*d^5 := by
      rw [splitSum]
      change (∑ i, A i) = 1 at sA
      change (∑ j, B j) = 1 at sB
      rw [sA, sB, mul_one, mul_one]

set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.Bx02 : (open scoped Classical in
let s := fun x : Bool => if x then (1:ℝ) else -1
let ok := fun (m : ℕ) (K : Bool → Fin m → ℝ) =>
 ∀ x, (∀ i, 0 ≤ K x i) ∧ (∑ i, K x i) = 1
let info := fun (m n : ℕ) (K : Bool → Fin m → ℝ) (L : Bool → Fin n → ℝ) (r : ℝ) =>
 let p := fun i j => ∑ x : Bool, ∑ y : Bool, (1+r*s x*s y)/4 * K x i * L y j
 ∑ i, ∑ j, if p i j = 0 then (0:ℝ) else
   p i j * Real.log (p i j / ((∑ b, p i b)*(∑ a, p a j)))
let gap := fun (m n : ℕ) (K : Bool → Fin m → ℝ) (L : Bool → Fin n → ℝ) (d : ℝ) =>
 |info m n K L d - info m n K L (-d)|
∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1/2 ∧
 ∀ d : ℝ, 0 < d → d < δ →
 (∀ m n : ℕ, ∀ K L, ok m K → ok n L → gap m n K L d ≤ d^3/48+C*d^5) ∧
 (∃ K L, ok 2 K ∧ ok 2 L ∧ d^3/48-C*d^5 ≤ gap 2 2 K L d)) := by
  classical
  intro s ok info gap
  have ht : ∀ t : ℝ, |t| ≤ 1/2 →
      |(1+t)*Real.log (1+t) - (1-t)*Real.log (1-t) - 2*t + t^3/3| ≤ 2*|t|^5 := by
    intro t hh
    apply le_trans (bxLog t hh)
    rw [pow_succ |t| 4, Even.pow_abs (by decide : Even 4) t, mul_assoc]
  refine ⟨2, 1/2, by norm_num, by norm_num, le_rfl, ?_⟩
  intro d hd hd'
  constructor
  · intro m n K L hK hL
    let u := ∑ i, bxMass K i * bxBias K i ^ 3
    let v := ∑ i, bxMass L i * bxBias L i ^ 3
    let D := info m n K L d - info m n K L (-d)
    have he : |D + d^3/3 * u * v| ≤ 2*d^5 := bxSum K L hK hL d hd hd' ht
    have hu : |u| ≤ 1/4 := bxMom K hK
    have hv : |v| ≤ 1/4 := bxMom L hL
    have hb : |d^3/3 * u * v| ≤ d^3/48 := by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < d^3/3 by positivity)]
      calc
        _ ≤ d^3/3 * (1/4) * (1/4) := by gcongr
        _ = d^3/48 := by ring
    change |D| ≤ _
    rw [abs_le] at he hb ⊢
    constructor <;> linarith
  · obtain ⟨K, hK, hk⟩ := bxAttain
    refine ⟨K, K, hK, hK, ?_⟩
    let D := info 2 2 K K d - info 2 2 K K (-d)
    have he : |D + d^3/3 * (∑ i, bxMass K i * bxBias K i ^ 3) *
        (∑ i, bxMass K i * bxBias K i ^ 3)| ≤ 2*d^5 := bxSum K K hK hK d hd hd' ht
    rw [hk, abs_le] at he
    change _ ≤ |D|
    linarith [neg_le_abs D]
