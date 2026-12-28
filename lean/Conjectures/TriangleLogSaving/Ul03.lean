import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open Real Set
namespace UL03

theorem bounds {a : ℝ} (ha : 0 < a) (hp : a ≤ sin (π/12)) :
    a < 27/100 ∧ 3*a/2 < 2*a*√(1-a^2) ∧ 2*a*√(1-a^2) < 2*a := by
  have h : a < 27/100 := by
    linarith [sin_le (show 0 ≤ π/12 by positivity), pi_lt_d2]
  have hs := Real.sq_sqrt (show 0 ≤ 1-a^2 by nlinarith)
  have hn := Real.sqrt_nonneg (1-a^2)
  have hl : 3/4 < √(1-a^2) := by nlinarith
  have hu : √(1-a^2) < 1 := by nlinarith
  exact ⟨h, by nlinarith, by nlinarith⟩

theorem root_unique {a : ℝ} (ha : 0 < a) (hp : a ≤ sin (π/12)) :
    let b := 2*a*√(1-a^2)
    let root := fun x : ℝ => 0 < x ∧ x < a/2 ∧
      arcsin (b-x) = arcsin (a+x)-arcsin (a-x)+arcsin x
    ∃ x, root x ∧ ∀ y, root y → y=x := by
  intro b root
  obtain ⟨h, hl, hu⟩ := bounds ha hp
  change 3*a/2 < b at hl
  change b < 2*a at hu
  let f := fun x : ℝ => arcsin (b-x) - (arcsin (a+x)-arcsin (a-x)+arcsin x)
  have h0 : 0 < f 0 := by simpa [f] using arcsin_pos.mpr (show 0 < b by linarith)
  have he : f (a/2) < 0 := by
    have t := arcsin_lt_arcsin (x := b-a/2) (y := a+a/2)
      (by linarith) (by linarith) (by linarith)
    unfold f
    rw [show a-a/2 = a/2 by ring]
    linarith
  have hd : StrictAntiOn f (Icc 0 (a/2)) := by
    rintro u ⟨hu₀, hu₁⟩ v ⟨hv₀, hv₁⟩ huv
    unfold f
    linarith [arcsin_lt_arcsin (x := u) (y := v) (by linarith) huv (by linarith),
      arcsin_le_arcsin (show b-v ≤ b-u by linarith),
      arcsin_le_arcsin (show a+u ≤ a+v by linarith),
      arcsin_le_arcsin (show a-v ≤ a-u by linarith)]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' (show 0 ≤ a/2 by linarith)
    hc.continuousOn (show (0:ℝ) ∈ Icc (f (a/2)) (f 0) from ⟨he.le,h0.le⟩)
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, sub_eq_zero.mp hz⟩, ?_⟩
  · intro e
    rw [← e] at hz
    exact h0.ne hz.symm
  · intro e
    rw [e] at hz
    exact he.ne hz
  · rintro y ⟨hy,hy',eq⟩
    exact hd.injOn ⟨hy.le,hy'.le⟩ hx ((sub_eq_zero.mpr eq).trans hz.symm)


theorem angle_bounds {a x : ℝ} (ha : 0 < a) (hp : a ≤ sin (π/12))
    (hx : 0 < x) (hx' : x < a/2) :
    2*arcsin x ≤ arcsin (a+x)-arcsin (a-x) ∧
    arcsin (a+x)-arcsin (a-x) ≤ 3*arcsin x := by
  have h := (bounds ha hp).1
  let A := arcsin (a+x)
  let B := arcsin (a-x)
  let d := arcsin x
  have pa : 0 < A := arcsin_pos.mpr (by linarith)
  have pb : 0 < B := arcsin_pos.mpr (by linarith)
  have pd : 0 < d := arcsin_pos.mpr hx
  have ub : B ≤ π/12 := (arcsin_le_arcsin (show a-x ≤ sin (π/12) by linarith)).trans
    (arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])).le
  have ud : d ≤ B := arcsin_le_arcsin (by linarith)
  have sa : sin A = a+x := sin_arcsin (by linarith) (by linarith)
  have sb : sin B = a-x := sin_arcsin (by linarith) (by linarith)
  have sd : sin d = x := sin_arcsin (by linarith) (by linarith)
  have cb : 9/10 ≤ cos B := by
    have nn : 0 ≤ cos B := cos_arcsin_nonneg _
    have eq := sin_sq_add_cos_sq B
    rw [sb] at eq
    nlinarith
  have cd : 1-x^2 ≤ cos d := by
    have nn : 0 ≤ cos d := cos_arcsin_nonneg _
    have eq := sin_sq_add_cos_sq d
    rw [sd] at eq
    nlinarith [cos_le_one d]
  have c3 : 1-5*x^2 ≤ cos (3*d) := by
    have eq := sin_sq_add_cos_sq d
    rw [sd] at eq
    rw [cos_three_mul]
    nlinarith only [cd, mul_le_mul_of_nonneg_right (cos_le_one d) (sq_nonneg x),
      congrArg (fun r : ℝ => r * cos d) eq]
  have s3 : 29/10*x ≤ sin (3*d) := by
    rw [sin_three_mul, sd]
    have xx : x^2 ≤ 1/40 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right xx hx.le]
  change 2*d ≤ A-B ∧ A-B ≤ 3*d
  constructor
  · by_contra! hn
    have ht := sin_lt_sin_of_lt_of_le_pi_div_two (x := A) (y := B+2*d)
      (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
    rw [sa, sin_add, sb, sin_two_mul, sd] at ht
    have hc : cos d * cos B ≤ 1 :=
      (mul_le_mul_of_nonneg_right (cos_le_one d) (by linarith)).trans (by simpa using cos_le_one B)
    nlinarith only [ht, mul_le_mul_of_nonneg_left (cos_le_one (2*d))
      (show 0 ≤ a-x by linarith), mul_le_mul_of_nonneg_left hc hx.le]
  · by_contra! hn
    have ht := sin_lt_sin_of_lt_of_le_pi_div_two (x := B+3*d) (y := A)
      (by linarith [pi_pos]) (arcsin_le_pi_div_two _) (by linarith)
    rw [sa, sin_add, sb] at ht
    have prod := mul_le_mul cb s3 (by positivity) (by linarith)
    have loss : (a-x)*x ≤ 1/10 := by nlinarith [sq_nonneg (a-2*x)]
    nlinarith only [ht, prod, mul_le_mul_of_nonneg_left c3 (show 0 ≤ a-x by linarith),
      mul_le_mul_of_nonneg_right loss hx.le, hx]

end UL03


open Real
namespace UL03

noncomputable def wave (t : ℝ) : ℂ := ⟨sin t, cos t⟩
noncomputable def phase (z : ℂ) := if 0 ≤ z.im then arcsin z.re else -arcsin z.re

theorem phase_abs (z : ℂ) : |phase z| = arcsin |z.re| := by
  have h : |arcsin z.re| = arcsin |z.re| := by
    rcases le_total 0 z.re with u|u
    · rw [abs_of_nonneg u, abs_of_nonneg (by simpa using arcsin_le_arcsin u : 0 ≤ arcsin z.re)]
    · rw [abs_of_nonpos u, arcsin_neg,
        abs_of_nonpos (by simpa using arcsin_le_arcsin u : arcsin z.re ≤ 0)]
  unfold phase
  split <;> simpa using h

theorem wave_phase {z : ℂ} (hz : ‖z‖ = 1) :
    wave (phase z) = z ∨ wave (phase z) = -z := by
  have hn := Complex.normSq_eq_norm_sq z
  rw [hz, Complex.normSq_apply] at hn
  have hs := sin_arcsin (x := z.re) (by nlinarith) (by nlinarith)
  have hc : cos (arcsin z.re) = |z.im| := by
    rw [cos_arcsin, show 1-z.re^2 = z.im^2 by nlinarith, sqrt_sq_eq_abs]
  unfold phase
  split
  next h =>
    left
    exact Complex.ext hs (hc.trans (abs_of_nonneg h))
  next h =>
    right
    apply Complex.ext
    · change sin (-arcsin z.re) = -z.re
      rw [sin_neg, hs]
    · change cos (-arcsin z.re) = -z.im
      rw [cos_neg, hc, abs_of_neg (lt_of_not_ge h)]

theorem wave_pair (x y : ℝ) :
    wave x * wave y = (⟨-cos (x+y), sin (x+y)⟩ : ℂ) := by
  apply Complex.ext <;> simp [wave, cos_add, sin_add, Complex.mul_re, Complex.mul_im]

private theorem pair_sign {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    wave (phase z) * wave (phase w) = z*w ∨
    wave (phase z) * wave (phase w) = -(z*w) := by
  rcases wave_phase hz with u|u <;> rcases wave_phase hw with v|v <;> simp [u,v]

theorem tetra {z w u v : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (eq : z*w = u*v)
    (small : |phase z| + |phase w| + |phase u| + |phase v| < π) :
    phase z + phase w = phase u + phase v := by
  have h := pair_sign hz hw
  have k := pair_sign hu hv
  rw [eq] at h
  have e : wave (phase z) * wave (phase w) = wave (phase u) * wave (phase v) ∨
      wave (phase z) * wave (phase w) = -(wave (phase u) * wave (phase v)) := by
    rcases h with h|h <;> rcases k with k|k <;> simp [h,k]
  rw [wave_pair, wave_pair] at e
  have bound : |phase z + phase w - (phase u + phase v)| < π := by
    linarith [abs_sub (phase z + phase w) (phase u + phase v),
      abs_add_le (phase z) (phase w), abs_add_le (phase u) (phase v)]
  apply sub_eq_zero.mp
  apply (sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp bound).1 (abs_lt.mp bound).2).mp
  rw [sin_sub]
  rcases e with e|e
  · have r := congrArg Complex.re e
    have i := congrArg Complex.im e
    simp only [neg_inj] at r
    simp only at i
    rw [r,i]
    ring
  · have r := congrArg Complex.re e
    have i := congrArg Complex.im e
    simp only [Complex.neg_re, neg_neg] at r
    simp only [Complex.neg_im] at i
    rw [i, ← r]
    ring

theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  have h := Complex.normSq_eq_norm_sq (wave x)
  rw [Complex.normSq_apply] at h
  change sin x * sin x + cos x * cos x = _ at h
  nlinarith [sin_sq_add_cos_sq x, norm_nonneg (wave x)]

theorem readout (x y z : ℝ) :
    (wave x * wave y * star (wave z)).re = sin (x+y-z) := by
  rw [wave_pair, Complex.mul_re, sin_sub]
  change -cos (x+y) * sin z - sin (x+y) * -cos z = _
  ring

theorem faces {a b c d e f : ℂ} (hb : ‖b‖ = 1) (he : ‖e‖ = 1) :
    (a*d*star b)*(b*f*star c) = (a*e*star c)*(d*f*star e) := by
  have inv (z : ℂ) (h : ‖z‖ = 1) : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    simp
  calc
    _ = a*d*f*star c*(b*star b) := by ring
    _ = a*d*f*star c*(e*star e) := by rw [inv b hb, inv e he]
    _ = _ := by ring

end UL03

open Real
namespace UL03

private theorem transport {p q r d B : ℝ} (h : d < B)
    (hp : B ≤ |p|) (hq : B ≤ |q|) (hr : B ≤ |r|)
    (hu : |p-r| ≤ 2*d) (hv : |q-r| ≤ 2*d) :
    (0 < p ↔ 0 < q) := by
  rw [abs_le] at hu hv
  rw [le_abs] at hp hq hr
  rcases hr with hr|hr <;> rcases hp with hp|hp <;> rcases hq with hq|hq <;>
    constructor <;> intro <;> linarith

theorem cycle_bound {m : ℕ} (hm : 8 ≤ m) (he : Even m)
    {A B d s : ℝ} (hd : 0 ≤ d) (hb : d < B)
    (p q r : ℕ → ℝ)
    (edge : ∀ i, 1 ≤ i → i ≤ m →
      (B ≤ |p i| ∧ |p i| ≤ A) ∧ (B ≤ |q i| ∧ |q i| ≤ A) ∧ B ≤ |r i| ∧
      |p i-r i| ≤ 2*d ∧ |q i-r i| ≤ 2*d)
    (adj : ∀ i, 1 ≤ i → i < m → |p i + q (i+1)| ≤ 2*d)
    (special : |s - (p m + q 1)| ≤ d) :
    |s| ≤ A-B+d := by
  have same (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) : 0 < p i ↔ 0 < q i := by
    obtain ⟨u,v,w,l,k⟩ := edge i hi hi'
    exact transport hb u.1 v.1 w l k
  have step (i : ℕ) (hi : 1 ≤ i) (hi' : i < m) :
      0 < q (i+1) ↔ ¬ 0 < q i := by
    rw [← same i hi hi'.le]
    have u := (edge i hi hi'.le).1.1
    have v := (edge (i+1) (by omega) hi').2.1.1
    have w := abs_le.mp (adj i hi hi')
    rw [le_abs] at u v
    rcases u with u|u <;> rcases v with v|v <;> constructor <;> intro <;> linarith
  have odd (n : ℕ) (hn : 2*n+1 ≤ m) : 0 < q (2*n+1) ↔ 0 < q 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,
        step _ (by omega) (by omega), step _ (by omega) (by omega), not_not]
      exact ih (by omega)
  have flip : 0 < p m ↔ ¬ 0 < q 1 := by
    rw [same m (by omega) le_rfl]
    obtain ⟨n,hn⟩ := he
    have e : m = 2*(n-1)+1+1 := by omega
    exact (e.symm ▸ (step (2*(n-1)+1) (by omega) (by omega)).trans
      (not_congr (odd (n-1) (by omega))) : 0 < q m ↔ ¬ 0 < q 1)
  obtain ⟨u,v⟩ := (edge m (by omega) le_rfl).1
  obtain ⟨w,z⟩ := (edge 1 le_rfl (by omega)).2.1
  rw [le_abs] at u w
  rw [abs_le] at v z special ⊢
  by_cases h : 0 < p m
  · have k := flip.mp h
    rcases u with u|u <;> rcases w with w|w <;> constructor <;> linarith
  · have k := not_not.mp (mt flip.mpr h)
    rcases u with u|u <;> rcases w with w|w <;> constructor <;> linarith

theorem root_lower {a b x y : ℝ} (ha : a < 27/100)
    (hx : 0 < x) (hx' : x < a/2) (hy : 0 ≤ y)
    (eq : arcsin (b-x) = arcsin (a+x)-arcsin (a-x)+arcsin x)
    (bound : arcsin (b-y) ≤ arcsin (a+y)-arcsin (a-y)+arcsin y) : x ≤ y := by
  by_contra! h
  linarith [arcsin_lt_arcsin (show -1 ≤ y by linarith) h (by linarith),
    arcsin_le_arcsin (show b-x ≤ b-y by linarith),
    arcsin_le_arcsin (show a+y ≤ a+x by linarith),
    arcsin_le_arcsin (show a-x ≤ a-y by linarith)]
end UL03

namespace UL03
noncomputable section
abbrev Mat := ℕ → ℕ → ℂ
def shape (S : Finset ℕ) (H : Mat) :=
 (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
  H j i = star (H i j) ∧ ‖H i j‖ = 1
def edge (m i j : ℕ) := if j=i+1 ∨ (i=1 ∧ j=m) then (1:ℕ) else 0
def target (m : ℕ) (a b : ℝ) (i j k : ℕ) :=
 if i=1 ∧ j=2 ∧ k=m then b else
 if edge m i j + edge m i k + edge m j k = 1 then
  (if i=1 ∧ k=m then -a else a) else 0
def face (H : Mat) (i j k : ℕ) := H i j * H j k * H k i
def signed (s : Bool) (x : ℝ) := if s then -x else x
def entry (s : Bool) (x : ℝ) := if s then -wave x else wave x
def mat (s : ℕ → ℕ → Bool) (u : ℕ → ℕ → ℝ) : Mat := fun i j =>
 if i < j then entry (s i j) (u i j) else
 if j < i then star (entry (s j i) (u j i)) else 0

theorem valid (S : Finset ℕ) (s u) : shape S (mat s u) := by
  have e (p x) : ‖entry p x‖ = 1 := by cases p <;> simp [entry,wave_norm]
  constructor
  · intros; simp [mat]
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with t|t <;> simp [mat,t,not_lt.mpr t.le,e]

theorem reading (s u) {i j k : ℕ} (h : i < j) (g : j < k) :
    (face (mat s u) i j k).re =
    sin (signed (s i j) (signed (s j k) (signed (s i k) (u i j + u j k - u i k)))) := by
  simp only [face,mat,h,g,h.trans g,not_lt.mpr (h.trans g).le, ite_true,ite_false]
  cases s i j <;> cases s j k <;> cases s i k <;>
    simp only [entry,signed,Bool.false_eq_true,ite_false,ite_true,star_neg,neg_mul,mul_neg,neg_neg,Complex.neg_re,readout,sin_neg]

def cut (t i j : ℕ) := decide (j=i+1 ∧ ((i < t ∧ i % 2=1) ∨ (t ≤ i ∧ i % 2=0)))
def exactAngle (m t : ℕ) (z : ℝ) (i j : ℕ) :=
 if j=i+1 then signed (cut t i j) z else if i=1 ∧ j=m then z else 0

set_option maxHeartbeats 8000000 in
theorem proper {m t i j k : ℕ} (hm : 8 ≤ m) (he : m % 2=0)
    (ht : 1 ≤ t) (ht' : t ≤ m) (hi : 1 ≤ i) (hk : k ≤ m)
    (ij : i < j) (jk : j < k) (ti : i ≠ t) (tj : j ≠ t) (tk : k ≠ t)
    (z : ℝ) :
    (face (mat (cut t) (exactAngle m t z)) i j k).re =
    target m (sin z) (sin (2*z)) i j k := by
  rw [reading _ _ ij jk]
  simp only [exactAngle, signed, cut, decide_eq_true_eq, target, edge]
  repeat' (first | (exfalso; omega) | split)
  all_goals norm_num [sin_neg, ← two_mul]


def flip (i j : ℕ) := decide (j=i+1 ∧ i % 2=0)
def approxAngle (m : ℕ) (A B d : ℝ) (i j : ℕ) :=
 if j=i+1 then
   if i=1 then A else if i=2 then d-A else if i % 2=1 then B+d else -B-d
 else if i=1 ∧ j=m then B else if i=2 ∧ j=m then d else 0

set_option maxHeartbeats 20000000 in
theorem upper {m i j k : ℕ} (hm : 8 ≤ m) (he : m % 2=0)
    (hi : 1 ≤ i) (hk : k ≤ m) (ij : i < j) (jk : j < k)
    {A B d a b : ℝ} (hd : 0 ≤ d)
    (lo : 2*d ≤ A-B) (up : A-B ≤ 3*d)
    (ok : ℝ → ℝ → Prop)
    (sp : ok b (A+d-B))
    (pos : ∀ z, B ≤ z → z ≤ A → ok a z)
    (neg : ∀ z, -A ≤ z → z ≤ -B → ok (-a) z)
    (zero : ∀ z, -d ≤ z → z ≤ d → ok 0 z) :
    let s := flip
    let u := approxAngle m A B d
    ok (target m a b i j k)
      (signed (s i j) (signed (s j k) (signed (s i k) (u i j + u j k - u i k)))) := by
  intro s u
  have n₁ : k ≠ i+1 := by omega
  have n₂ : j ≠ m := by omega
  have n₃ : j ≠ 1 := by omega
  simp only [s,u,approxAngle,signed,flip,decide_eq_true_eq,target,edge,
    n₁,n₂,n₃,false_and,and_false,false_or,or_false,ite_false]
  repeat' (first | (exfalso; omega) | split)
  all_goals first | exact sp | refine pos _ ?_ ?_ | refine neg _ ?_ ?_ | refine zero _ ?_ ?_
  all_goals linarith only [hd,lo,up]

def wrap (m n : ℕ) := if n ≤ m then n else n-m
def F (m : ℕ) (H : Mat) (i j k : ℕ) := face H (wrap m i) (wrap m j) (wrap m k)
def C (m : ℕ) (a b : ℝ) (i j k : ℕ) :=
 if i=m ∧ j=i+1 ∧ k=i+2 then b else
 if (j=i+1 ∧ k≠j+1) ∨ (j≠i+1 ∧ k=j+1) then a else 0
def fits (m : ℕ) (a b y : ℝ) (H : Mat) :=
 ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, ∀ k ∈ Finset.Icc 1 m,
 i < j → j < k → |(face H i j k).re - target m a b i j k| ≤ y

theorem rot (H : Mat) (i j k : ℕ) : face H i j k = face H j k i := by
  unfold face
  ring

set_option maxHeartbeats 10000000 in
theorem window {m i j k : ℕ} {a b y : ℝ} {H : Mat}
    (hm : 8 ≤ m) (ha : 0 < a) (hb : 0 < b) (fit : fits m a b y H)
    (hi : 1 ≤ i) (ij : i < j) (jk : j < k) (hk : k ≤ m+6) (span : k ≤ i+6) :
    abs (|(F m H i j k).re| - C m a b i j k) ≤ y := by
  have h (u v w : ℕ) (hu : 1 ≤ u) (uv : u < v) (vw : v < w) (hw : w ≤ m)
      (e : |target m a b u v w| = C m a b i j k) :
      abs (|(face H u v w).re| - C m a b i j k) ≤ y := by
    rw [← e]
    exact (abs_abs_sub_abs_le _ _).trans (fit u (Finset.mem_Icc.mpr ⟨hu,by omega⟩)
      v (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) w (Finset.mem_Icc.mpr ⟨by omega,hw⟩) uv vw)
  unfold F wrap
  split <;> split <;> split
  all_goals try omega
  all_goals first
    | refine h _ _ _ (by omega) (by omega) (by omega) (by omega) ?_
    | rw [rot]; refine h _ _ _ (by omega) (by omega) (by omega) (by omega) ?_
    | rw [rot,rot]; refine h _ _ _ (by omega) (by omega) (by omega) (by omega) ?_
  all_goals simp only [target,edge,C]
  all_goals repeat' (first | (exfalso; omega) | split)
  all_goals simp [abs_of_pos ha,abs_of_pos hb]


theorem pair {m i j : ℕ} {H : Mat} (hm : 8 ≤ m)
    (sh : shape (Finset.Icc 1 m) H) (hi : 1 ≤ i) (ij : i < j)
    (hj : j ≤ m+6) (span : j ≤ i+6) :
    H (wrap m j) (wrap m i) = star (H (wrap m i) (wrap m j)) ∧
    ‖H (wrap m i) (wrap m j)‖ = 1 := by
  apply sh.2 <;> simp only [Finset.mem_Icc,wrap] <;> split_ifs <;> omega

theorem unitF {m i j k : ℕ} {H : Mat} (hm : 8 ≤ m)
    (sh : shape (Finset.Icc 1 m) H) (hi : 1 ≤ i) (ij : i < j) (jk : j < k)
    (hk : k ≤ m+6) (span : k ≤ i+6) : ‖F m H i j k‖ = 1 := by
  obtain ⟨e,h⟩ := pair hm sh hi (ij.trans jk) hk span
  unfold F face
  rw [norm_mul,norm_mul,e,norm_star,h,
      (pair hm sh hi ij (by omega) (by omega)).2,
      (pair hm sh (by omega) jk hk (by omega)).2,one_mul,one_mul]

def P (m : ℕ) (H : Mat) (i j k : ℕ) := phase (F m H i j k)

theorem small {m i j k : ℕ} {a b y : ℝ} {H : Mat}
    (hm : 8 ≤ m) (ha : 0 < a) (hb : a < b) (lim : b+y < 7/10)
    (fit : fits m a b y H)
    (hi : 1 ≤ i) (ij : i < j) (jk : j < k) (hk : k ≤ m+6) (span : k ≤ i+6) :
    |P m H i j k| < π/4 := by
  rw [P, phase_abs]
  have t := (abs_le.mp (window hm ha (ha.trans hb) fit hi ij jk hk span)).2
  have u : C m a b i j k ≤ b := by unfold C; split_ifs <;> linarith
  have s : (7:ℝ)/10 < sin (π/4) := by
    rw [sin_pi_div_four]
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  exact (arcsin_lt_arcsin (by linarith [abs_nonneg (F m H i j k).re])
    (show |(F m H i j k).re| < sin (π/4) by linarith) (sin_le_one _)).trans_eq
      (arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos]))


theorem four {m i j k l : ℕ} {a b y : ℝ} {H : Mat}
    (hm : 8 ≤ m) (ha : 0 < a) (hb : a < b) (lim : b+y < 7/10)
    (fit : fits m a b y H) (sh : shape (Finset.Icc 1 m) H)
    (hi : 1 ≤ i) (ij : i < j) (jk : j < k) (kl : k < l)
    (hl : l ≤ m+6) (span : l ≤ i+6) :
    P m H i j k + P m H i k l = P m H i j l + P m H j k l := by
  apply tetra
  · exact unitF hm sh hi ij jk (by omega) (by omega)
  · exact unitF hm sh hi (ij.trans jk) kl hl span
  · exact unitF hm sh hi ij (jk.trans kl) hl span
  · exact unitF hm sh (by omega) jk kl hl (by omega)
  · unfold F face
    obtain ⟨e,h⟩ := pair hm sh hi (ij.trans jk) (by omega) (by omega)
    obtain ⟨f,g⟩ := pair hm sh (by omega) (jk.trans kl) hl (by omega)
    rw [e,f,(pair hm sh hi (ij.trans (jk.trans kl)) hl span).1]
    exact faces h g
  · change |P m H i j k| + |P m H i k l| + |P m H i j l| + |P m H j k l| < π
    linarith only [small hm ha hb lim fit hi ij jk (by omega) (by omega),
      small hm ha hb lim fit hi (ij.trans jk) kl hl span,
      small hm ha hb lim fit hi ij (jk.trans kl) hl span,
      small hm ha hb lim fit (by omega) jk kl hl (by omega)]


set_option maxHeartbeats 4000000 in
theorem lower {m : ℕ} {a b y : ℝ} {H : Mat}
    (hm : 8 ≤ m) (he : Even m) (ha : 0 < a) (hb : a < b) (lim : b+y < 7/10)
    (hy : 0 ≤ y) (hy' : y < a/2)
    (fit : fits m a b y H) (sh : shape (Finset.Icc 1 m) H) :
    arcsin (b-y) ≤ arcsin (a+y)-arcsin (a-y)+arcsin y := by
  let p := fun i => P m H i (i+1) (i+4)
  let q := fun i => P m H i (i+1) (i+3)
  let r := fun i => P m H i (i+1) (i+6)
  have z {i j k : ℕ} (hi : 1 ≤ i) (ij : i < j) (jk : j < k)
      (hk : k ≤ m+6) (span : k ≤ i+6) (e : C m a b i j k = 0) :
      |P m H i j k| ≤ arcsin y := by
    have g := (abs_le.mp (window hm ha (ha.trans hb) fit hi ij jk hk span)).2
    rw [e,sub_zero] at g
    rw [P,phase_abs]
    exact arcsin_le_arcsin g
  have side (i k : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) (hk : i+3 ≤ k) (hk' : k ≤ i+6) :
      arcsin (a-y) ≤ |P m H i (i+1) k| ∧ |P m H i (i+1) k| ≤ arcsin (a+y) := by
    have g := abs_le.mp (window hm ha (ha.trans hb) fit hi (Nat.lt_succ_self i)
      (show i+1 < k by omega) (by omega) hk')
    rw [show C m a b i (i+1) k = a by unfold C; split_ifs <;> first | rfl | omega] at g
    rw [P,phase_abs]
    constructor <;> apply arcsin_le_arcsin <;> linarith
  have link (i k : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) (hk : i+3 ≤ k) (hk' : k ≤ i+4) :
      |P m H i (i+1) k - r i| ≤ 2*arcsin y := by
    have g := four hm ha hb lim fit sh hi (Nat.lt_succ_self i) (show i+1 < k by omega)
      (show k < i+6 by omega) (by omega) le_rfl
    have u := abs_le.mp (z hi (show i < k by omega) (show k < i+6 by omega)
      (by omega) le_rfl (by unfold C; split_ifs <;> first | rfl | omega))
    have v := abs_le.mp (z (show 1 ≤ i+1 by omega) (show i+1 < k by omega)
      (show k < i+6 by omega) (by omega) (by omega)
      (by unfold C; split_ifs <;> first | rfl | omega))
    unfold r
    rw [abs_le]
    constructor <;> linarith only [g,u,v]

  have pivot (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) :
      |P m H i (i+1) (i+2) - (p i + q (i+1))| ≤ arcsin y := by
    have g := four hm ha hb lim fit sh hi (Nat.lt_succ_self i) (Nat.lt_succ_self (i+1))
      (show i+2 < i+4 by omega) (by omega) (by omega)
    have u := abs_le.mp (z hi (show i < i+2 by omega) (show i+2 < i+4 by omega)
      (by omega) (by omega) (by unfold C; split_ifs <;> first | rfl | omega))
    change |P m H i (i+1) (i+2) - (P m H i (i+1) (i+4) + P m H (i+1) (i+2) (i+4))| ≤ _
    rw [abs_le]
    constructor <;> linarith only [g,u]
  have sm : q (m+1) = q 1 := by
    simp only [q,P,F,wrap]
    split_ifs <;> first | omega | (congr 2 <;> omega)
  have special := pivot m (by omega) le_rfl
  rw [sm] at special
  have g := (abs_le.mp (window hm ha (ha.trans hb) fit (show 1 ≤ m by omega)
    (Nat.lt_succ_self m) (Nat.lt_succ_self (m+1)) (by omega) (by omega))).1
  rw [show C m a b m (m+1) (m+2) = b by simp [C]] at g
  have lb : arcsin (b-y) ≤ |P m H m (m+1) (m+2)| := by
    rw [P,phase_abs]
    apply arcsin_le_arcsin
    linarith
  refine lb.trans (cycle_bound hm he (by simpa using arcsin_le_arcsin hy)
    (arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)) p q r ?_ ?_ special)
  · intro i hi hi'
    exact ⟨side i (i+4) hi hi' (by omega) (by omega),
      side i (i+3) hi hi' le_rfl (by omega), (side i (i+6) hi hi' (by omega) le_rfl).1,
      link i (i+4) hi hi' (by omega) le_rfl, link i (i+3) hi hi' le_rfl (by omega)⟩
  · intro i hi hi'
    have u := abs_le.mp (pivot i hi hi'.le)
    have v := abs_le.mp (z hi (Nat.lt_succ_self i) (Nat.lt_succ_self (i+1)) (by omega)
      (by omega) (by unfold C; split_ifs <;> first | rfl | omega))
    rw [abs_le]
    constructor <;> linarith only [u,v]



theorem sin_band {l u z : ℝ} (hl : -1 ≤ l) (h : l ≤ u) (hu : u ≤ 1)
    (hz : arcsin l ≤ z) (hz' : z ≤ arcsin u) : l ≤ sin z ∧ sin z ≤ u := by
  have e := arcsin_le_pi_div_two u
  have f := neg_pi_div_two_le_arcsin l
  have t := sin_le_sin_of_le_of_le_pi_div_two f (hz'.trans e) hz
  have v := sin_le_sin_of_le_of_le_pi_div_two (f.trans hz) e hz'
  rw [sin_arcsin hl (h.trans hu)] at t
  rw [sin_arcsin (hl.trans h) hu] at v
  exact ⟨t,v⟩

theorem fitUpper {m : ℕ} {a b x : ℝ} (hm : 8 ≤ m) (he : m % 2=0)
    (ha : 0 < a) (hp : a ≤ sin (π/12)) (hb : a < b) (hb' : b < 2*a)
    (hx : 0 < x) (hx' : x < a/2)
    (eq : arcsin (b-x) = arcsin (a+x)-arcsin (a-x)+arcsin x) :
    fits m a b x (mat flip (approxAngle m (arcsin (a+x)) (arcsin (a-x)) (arcsin x))) := by
  intro i hi j _ k hk ij jk
  have u := (bounds ha hp).1
  obtain ⟨lo,up⟩ := angle_bounds ha hp hx hx'
  rw [reading _ _ ij jk]
  apply upper (a:=a) (b:=b) (ok:=fun c z => |sin z-c| ≤ x) hm he (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hk).2 ij jk
    (arcsin_nonneg.mpr hx.le) lo up
  · rw [show arcsin (a+x)+arcsin x-arcsin (a-x) = arcsin (b-x) by linarith,
        sin_arcsin (by linarith) (by linarith),abs_le]
    constructor <;> linarith
  · intro z l r
    have := sin_band (by linarith) (by linarith) (by linarith) l r
    rw [abs_le]
    constructor <;> linarith
  · intro z l r
    have := sin_band (l:=a-x) (u:=a+x) (z:=-z) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    rw [sin_neg] at this
    rw [abs_le]
    constructor <;> linarith
  · intro z l r
    have := sin_band (l:=-x) (by linarith) (by linarith) (by linarith)
      (by rwa [arcsin_neg]) r
    rw [abs_le]
    constructor <;> linarith
end
end UL03
open UL03

theorem Conjectures.TriangleLogSaving.Ul03 : (open scoped Classical in
let shape := fun (S : Finset ℕ) (H : ℕ → ℕ → ℂ) =>
 (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
  H j i = star (H i j) ∧ ‖H i j‖ = 1
let tri := fun (S : Finset ℕ) (P : ℕ → ℕ → ℕ → Prop) =>
 ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → P i j l
let val := fun (H : ℕ → ℕ → ℂ) (i j l : ℕ) => (H i j * H j l * H l i).re
let exactOn := fun (c : ℕ → ℕ → ℕ → ℝ) (S : Finset ℕ) =>
 ∃ H, shape S H ∧ tri S (fun i j l => val H i j l = c i j l)
∀ m : ℕ, 8 ≤ m → Even m → ∀ a : ℝ, 0 < a → a ≤ Real.sin (Real.pi/12) →
let b := 2*a*Real.sqrt (1-a^2)
let V := Finset.Icc 1 m
let edge := fun i j : ℕ => if j=i+1 ∨ (i=1 ∧ j=m) then (1:ℕ) else 0
let c := fun i j k : ℕ =>
 if i=1 ∧ j=2 ∧ k=m then b else
 if edge i j + edge i k + edge j k = 1 then
  (if i=1 ∧ k=m then -a else a) else 0
let fit := fun x : ℝ => 0 ≤ x ∧ ∃ H, shape V H ∧ tri V (fun i j k => |val H i j k - c i j k| ≤ x)
(∀ S : Finset ℕ, S ⊂ V → exactOn c S) ∧
(let root := fun x : ℝ => 0 < x ∧ x < a/2 ∧
 Real.arcsin (b-x) = Real.arcsin (a+x)-Real.arcsin (a-x)+Real.arcsin x
 ∃ x, root x ∧ (∀ y, root y → y=x) ∧ fit x ∧ ∀ y, fit y → x ≤ y)) := by
  intro shape' tri val exactOn m hm he a ha hp b V edge' c fit
  obtain ⟨u,v,w⟩ := bounds ha hp
  have hb : a < b := by unfold b; linarith
  have even : m % 2=0 := by obtain ⟨n,h⟩ := he; omega
  constructor
  · intro S hS
    obtain ⟨t,ht,nt⟩ := Finset.exists_of_ssubset hS
    obtain ⟨ht₁,ht₂⟩ := Finset.mem_Icc.mp ht
    refine ⟨mat (cut t) (exactAngle m t (arcsin a)), valid _ _ _, ?_⟩
    intro i hi j hj k hk ij jk
    have h := proper hm even ht₁ ht₂ (Finset.mem_Icc.mp (hS.1 hi)).1
      (Finset.mem_Icc.mp (hS.1 hk)).2 ij jk (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) (by rintro rfl; contradiction) (arcsin a)
    rw [sin_two_mul,cos_arcsin,sin_arcsin (by linarith) (by linarith)] at h
    exact h
  · intro root
    obtain ⟨x,hx,uniq⟩ := root_unique ha hp
    obtain ⟨hx₁,hx₂,eq⟩ := hx
    refine ⟨x,⟨hx₁,hx₂,eq⟩,uniq,?_,?_⟩
    · exact ⟨hx₁.le,_,valid V _ _,fitUpper hm even ha hp hb w hx₁ hx₂ eq⟩
    · intro y hy
      obtain ⟨hy,H,sh,g⟩ := hy
      by_cases h : x ≤ y
      · exact h
      apply root_lower u hx₁ hx₂ hy eq
      exact lower hm he ha hb (by linarith) hy (by linarith) g sh
