import Mathlib

namespace TG
noncomputable section
open scoped Classical
def L  :=
  Real.log
def Z (T : ℝ) :=
  T * L T / (2*Real.pi)
def ls (f : ℝ → ℝ) (v : ℝ) :=
  ∀ ε : ℝ, 0 < ε → (∃ X : ℝ, ∀ T : ℝ, X ≤ T → f T ≤ v+ε) ∧
 (∀ X : ℝ, ∃ T : ℝ, X ≤ T ∧ v-ε ≤ f T)
variable (G : ℝ → Finset ℝ) (m : ℝ → ℝ → ℕ)
def pairs (T : ℝ) (f : ℝ → ℝ) :=
  (∑ y ∈ G T, ∑ z ∈ G T, (m T y : ℝ) * m T z * f (y-z)) / Z T
def D (T : ℝ) :=
  (∑ y ∈ G T, (m T y:ℝ)^2) / Z T
def B (T r : ℝ) :=
  pairs G m T (fun d => if 0 < |L T*d| ∧ |L T*d| ≤ r then 1 else 0)
def F (T a : ℝ) :=
  pairs G m T (fun d => 4 * Real.cos (a*L T*d) / (4+d^2))
def ω (T u : ℝ) :=
  ‖∑ y ∈ G T, (m T y:ℂ) * Complex.exp (Complex.I * (u*y:ℝ))‖^2 / Z T
def b  :=
  L 2
def g (v : ℝ) :=
  Real.sinh (max (b-|v|) 0)
def H (T u : ℝ) :=
  (∫ v in (-b)..b, g v ^ 2 * ω G m T (u-v)) / (∫ v in (-b)..b, g v ^ 2)
def X (T a : ℝ) :=
  (∫ t in a..(2*a), F G m T t) / a
def Y (T a : ℝ) :=
  let w := fun j : ℕ => 1 + (j:ℝ)/(L T)^2
  let J := (Finset.range (⌈2*a*(L T)^2⌉₊+1)).filter fun j => a ≤ w j ∧ w j < 2*a
  (∑ j ∈ J, H G m T (L T + (j:ℝ)/L T)) / (a*(L T)^2)
def O (T t : ℝ) := ω G m T (L T*t)
def W (T a δ : ℝ) := (∫ t in (a-δ*a)..(2*a+δ*a), O G m T t)/a
end
end TG

namespace TG
open Finset
noncomputable section
def decay (i : ℤ) : ℝ := 1/(1+|(i:ℝ)|)^2
def totalDecay := ∑' i : ℤ, decay i
lemma dec_pos (i : ℤ) : 0 < decay i := by unfold decay; positivity
lemma row (J : Finset ℤ) (i : ℤ) : ∑ j ∈ J, decay (i-j) ≤ totalDecay := by
  have hs : Summable decay := by
    refine Summable.of_nonneg_of_le (fun i => (dec_pos i).le) ?_
      ((Real.summable_one_div_int_pow (p:=2)).mpr (by decide) |>.add ((hasSum_ite_eq (0:ℤ) (1:ℝ)).summable))
    intro j
    by_cases h : j = 0
    · subst j; norm_num [decay]
    have hj : (j:ℝ) ≠ 0 := by exact_mod_cast h
    unfold decay
    simp only [Pi.add_apply,if_neg h,if_neg (Ne.symm h),add_zero]
    rw [← sq_abs (j:ℝ)]
    gcongr
    linarith
  have h := hs.sum_le_tsum (J.image (fun j => i-j)) (fun j _ => (dec_pos j).le)
  rw [sum_image (by intro a _ b _ e; simp at e; exact e)] at h
  exact h
lemma energy (J : Finset ℤ) (v : ℤ → ℝ) :
    ∑ i ∈ J, ∑ j ∈ J, v i*v j*decay (i-j) ≤ (∑ i ∈ J, v i^2)*totalDecay := by
  let t (i j : ℤ) := v i^2*decay (i-j)
  have h : ∑ i ∈ J, ∑ j ∈ J, t i j ≤ (∑ i ∈ J, v i^2)*totalDecay := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    unfold t
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row J i) (sq_nonneg _)
  have g : ∑ i ∈ J, ∑ j ∈ J, v i*v j*decay (i-j) ≤
      ∑ i ∈ J, ∑ j ∈ J, (t i j + t j i)/2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have e : decay (j-i) = decay (i-j) := by unfold decay; rw [← neg_sub i j,Int.cast_neg,abs_neg]
    unfold t
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (v i-v j)) (dec_pos (i-j)).le]
  simp only [← sum_div,sum_add_distrib] at g
  rw [show (∑ i ∈ J, ∑ j ∈ J, t j i) = ∑ i ∈ J, ∑ j ∈ J, t i j from sum_comm] at g
  linarith
end
end TG

namespace TG
open Finset
lemma bin_sum (S : Finset ℝ) (w : ℝ → ℝ) (p : ℝ → ℤ) (f : ℤ → ℤ → ℝ) :
    let J := S.image p
    let v := fun i => ∑ x ∈ S.filter (fun x => p x = i), w x
    (∑ x ∈ S, ∑ y ∈ S, w x*w y*f (p x) (p y)) =
     ∑ i ∈ J, ∑ j ∈ J, v i*v j*f i j := by
  intro J v
  have h (g : ℤ → ℝ) : ∑ x ∈ S, w x*g (p x) = ∑ i ∈ J, v i*g i := by
    have hm : ∀ x ∈ S, p x ∈ J := fun x hx => mem_image_of_mem p hx
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun i _ => ?_
    unfold v
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  calc
    _ = ∑ x ∈ S, w x*(∑ j ∈ J, v j*f (p x) j) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← h (f (p x)),mul_sum]
      exact sum_congr rfl fun y _ => mul_assoc _ _ _
    _ = _ := by
      rw [h (fun i => ∑ j ∈ J, v j*f i j)]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
end TG

namespace TG
open Finset
lemma count_bins (S : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ w x) (p : ℝ → ℤ) :
    (∑ x ∈ S, ∑ y ∈ S, w x*w y*decay (p x-p y)) ≤
      (∑ x ∈ S, ∑ y ∈ S, w x*w y*(if p x = p y then (1:ℝ) else 0))*totalDecay := by
  rw [bin_sum S w p (fun i j => decay (i-j)),bin_sum S w p (fun i j => if i = j then 1 else 0)]
  dsimp only
  apply (energy _ _).trans
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp [mul_ite,hi,sq]
lemma floor_bound (x y : ℝ) : 1+|((⌊x⌋-⌊y⌋:ℤ):ℝ)| ≤ 2+|x-y| := by
  rw [Int.cast_sub,← le_sub_iff_add_le',abs_le]
  constructor <;> linarith [Int.floor_le x, Int.floor_le y, Int.lt_floor_add_one x,
    Int.lt_floor_add_one y,le_abs_self (x-y),neg_le_abs (x-y)]
lemma floor_close (x y : ℝ) (h : ⌊x⌋ = ⌊y⌋) : |x-y| ≤ 1 := by
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  rw [h] at hx hx'
  exact abs_le.mpr (by constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y])
lemma total_pos : 0 < totalDecay := by
  have hh := row {0} 0
  simpa using (lt_of_lt_of_le (by simp [dec_pos] : 0 < ∑ j ∈ ({0}:Finset ℤ), decay (0-j)) hh)
end TG

namespace TG
open Finset
noncomputable section
variable (G : ℝ → Finset ℝ) (m : ℝ → ℝ → ℕ)
def mass (T r : ℝ) := pairs G m T (fun d => if |L T*d| ≤ r then 1 else 0)
def farMass (T r : ℝ) := pairs G m T (fun d => if r < |L T*d| then 1/(L T*d)^2 else 0)
lemma normZ {T : ℝ} (h : 3 ≤ T) : 0 < Z T := by
  have ht : 0 < T := by linarith
  have hl : 0 < L T := Real.log_pos (by linarith)
  unfold Z
  positivity
lemma dominated {T C A : ℝ} (ht : 3 ≤ T) (hc : mass G m T 1 ≤ C) (ha : 0 ≤ A)
    (f : ℝ → ℝ) (hf : ∀ x y : ℝ, f (x-y) ≤ decay (⌊L T*x⌋-⌊L T*y⌋)*A) :
    pairs G m T f ≤ C*totalDecay*A := by
  let w (x : ℝ) := (m T x:ℝ)
  let p (x : ℝ) := ⌊L T*x⌋
  have hw (x) : 0 ≤ w x := by unfold w; positivity
  have hZ := normZ ht
  have h1 : (∑ x ∈ G T, ∑ y ∈ G T, w x*w y*(if p x = p y then (1:ℝ) else 0)) ≤ C*Z T := by
    apply le_trans _ ((div_le_iff₀ hZ).mp hc)
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw _) (hw _))
    simp only [mul_sub]
    split
    · next h => rw [if_pos (floor_close _ _ h)]
    · split <;> norm_num
  apply (div_le_iff₀ hZ).mpr
  calc
    _ ≤ (∑ x ∈ G T, ∑ y ∈ G T, w x*w y*decay (p x-p y))*A := by
      simp only [sum_mul]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [mul_assoc (w x*w y)]
      exact mul_le_mul_of_nonneg_left (hf _ _) (mul_nonneg (hw _) (hw _))
    _ ≤ C*Z T*totalDecay*A := mul_le_mul_of_nonneg_right
      ((count_bins (G T) w hw p).trans (mul_le_mul_of_nonneg_right h1 total_pos.le)) ha
    _ = _ := by ring
lemma mass_control {T C r : ℝ} (ht : 3 ≤ T) (hc : mass G m T 1 ≤ C) :
    mass G m T r ≤ C*totalDecay*(2+r)^2 := by
  apply dominated G m ht hc (sq_nonneg _)
  intro x y
  rw [mul_sub]
  split
  · next h =>
      have h1 := (floor_bound (L T*x) (L T*y)).trans (add_le_add le_rfl h)
      unfold decay
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_left₀ (by positivity) h1 _
  · exact mul_nonneg (dec_pos _).le (sq_nonneg _)
lemma far_control {T C r : ℝ} (ht : 3 ≤ T) (hc : mass G m T 1 ≤ C) (hr : 0 < r) :
    farMass G m T r ≤ C*totalDecay*(1+2/r)^2 := by
  apply dominated G m ht hc (sq_nonneg _)
  intro x y
  rw [mul_sub]
  split
  · next h =>
      have hd := hr.trans h
      have hb : 2+|L T*x-L T*y| ≤ (1+2/r)*|L T*x-L T*y| := by
        field_simp
        simp only [mul_sub]; linarith
      have h1 := pow_le_pow_left₀ (by positivity) ((floor_bound (L T*x) (L T*y)).trans hb) 2
      rw [mul_pow,sq_abs] at h1
      unfold decay
      rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hd)) (by positivity),one_mul]
      exact h1
  · exact mul_nonneg (dec_pos _).le (sq_nonneg _)
end
end TG

namespace TG
open Finset
variable (G : ℝ → Finset ℝ) (m : ℝ → ℝ → ℕ)
lemma mass_split {T r : ℝ} (ht : 3 ≤ T) (hr : 0 ≤ r) :
    mass G m T r = D G m T + B G m T r := by
  have hl : 0 < L T := Real.log_pos (by linarith)
  unfold mass D B pairs
  rw [← add_div,← sum_add_distrib]
  apply congrArg (· / Z T)
  apply sum_congr rfl
  intro y hy
  have e : (∑ z ∈ G T, if y = z then (m T y:ℝ)^2 else 0) = (m T y:ℝ)^2 := by simp [hy]
  rw [← e,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases he : y = z
  · subst z
    simp [hr,sq]
  · have h : 0 < |L T*(y-z)| := abs_pos.mpr (mul_ne_zero hl.ne' (sub_ne_zero.mpr he))
    simp only [if_neg he,h,true_and,zero_add]
lemma mass_mono {T r s : ℝ} (ht : 3 ≤ T) (h : r ≤ s) :
    mass G m T r ≤ mass G m T s := by
  apply div_le_div_of_nonneg_right _ (normZ ht).le
  refine sum_le_sum fun y _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  dsimp only
  split
  · next hx => rw [if_pos (hx.trans h)]
  · split <;> norm_num
private lemma p_nn {T : ℝ} (ht : 3 ≤ T) {f : ℝ → ℝ} (hf : ∀ d, 0 ≤ f d) :
    0 ≤ pairs G m T f :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
    (by positivity) (hf _)) (normZ ht).le
lemma mass_nn {T : ℝ} (ht : 3 ≤ T) (r : ℝ) : 0 ≤ mass G m T r := by
  apply p_nn G m ht
  intro d
  split <;> norm_num
lemma far_nn {T : ℝ} (ht : 3 ≤ T) (r : ℝ) : 0 ≤ farMass G m T r := by
  apply p_nn G m ht
  intro d
  split <;> positivity
lemma d_nn {T : ℝ} (ht : 3 ≤ T) : 0 ≤ D G m T :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (normZ ht).le
lemma q_nn {T c : ℝ} (ht : 3 ≤ T) (hc : c = 0 ∨ c = 1) (r : ℝ) :
    0 ≤ (1-c)*D G m T + B G m T r := by
  apply add_nonneg (mul_nonneg (by rcases hc with rfl|rfl <;> norm_num) (d_nn G m ht))
  apply p_nn G m ht
  intro d
  split <;> norm_num
end TG

namespace TG
noncomputable section
open Finset MeasureTheory Filter intervalIntegral
private def kv (x : ℝ) := g x ^ 2
private def area := ∫ x in (-b)..b, kv x
private def varK (x : ℝ) := kv (min x 0) - kv (max x 0)
private lemma hb0 : 0 < b := Real.log_pos (by norm_num)
private lemma kc : Continuous kv := by unfold kv g; fun_prop
private lemma kn (x : ℝ) : 0 ≤ kv x := sq_nonneg _
private lemma kz (x : ℝ) (h : b ≤ |x|) : kv x = 0 := by
  simp [kv,g,max_eq_right (sub_nonpos.mpr h)]
private lemma ap : 0 < area := by
  have h := hb0
  apply intervalIntegral.integral_pos (by linarith) kc.continuousOn (fun x _ => kn x)
  refine ⟨0,⟨by linarith,h.le⟩,?_⟩
  unfold kv g
  exact pow_pos (Real.sinh_pos_iff.mpr (by simpa [max_eq_left h.le] using h)) _
private lemma kmono {x y : ℝ} (h : |y| ≤ |x|) : kv x ≤ kv y := by
  apply pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (le_max_right _ _))
  exact Real.sinh_le_sinh.mpr (max_le_max (by linarith) le_rfl)
private lemma kdec (x : ℝ) : kv x = kv (min x 0) + kv (max x 0) - kv 0 := by
  rcases le_total x 0 with h|h
  · rw [min_eq_left h,max_eq_right h]; ring
  · rw [min_eq_right h,max_eq_left h]; ring
private lemma kdiff {x y z : ℝ} (h : x ≤ y) (h' : y ≤ z) :
    |kv y - kv x| ≤ varK z - varK x := by
  have lo {s t : ℝ} (hst : s ≤ t) : kv (min s 0) ≤ kv (min t 0) := by
    apply kmono
    rw [abs_of_nonpos (min_le_right _ _),abs_of_nonpos (min_le_right _ _)]
    exact neg_le_neg (min_le_min hst le_rfl)
  have hi {s t : ℝ} (hst : s ≤ t) : kv (max t 0) ≤ kv (max s 0) := by
    apply kmono
    rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
    exact max_le_max hst le_rfl
  unfold varK
  exact abs_le.mpr (by constructor <;> linarith [lo h,lo h',hi h,hi h',kdec x,kdec y])
private lemma cellK {x z h : ℝ} (hh : 0 < h) (he : z - x = h) :
    |(∫ y in x..z, kv y) - h*kv x| ≤ h*(varK z - varK x) := by
  have hz : x ≤ z := by linarith
  have hi : IntervalIntegrable kv volume x z := kc.intervalIntegrable _ _
  let v := varK z - varK x
  have hl := integral_mono_on hz (intervalIntegrable_const (c := kv x - v)) hi
    (fun y hy => by have h1 := (abs_le.mp (kdiff hy.1 hy.2)).1; unfold v; linarith)
  have hu := integral_mono_on hz hi (intervalIntegrable_const (c := kv x + v))
    (fun y hy => by have h1 := (abs_le.mp (kdiff hy.1 hy.2)).2; unfold v; linarith)
  rw [intervalIntegral.integral_const,smul_eq_mul,he] at hl hu
  unfold v at hl hu
  exact abs_le.mpr (by constructor <;> linarith)
private lemma gridK {x : ℕ → ℝ} {h : ℝ} (hh : 0 < h)
    (hx : ∀ j, x (j+1) - x j = h) (p q : ℕ) (hpq : p ≤ q) :
    |(∫ y in x p..x q, kv y) - h*(∑ j ∈ Ico p q, kv (x j))| ≤
      h*(varK (x q) - varK (x p)) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    rw [sum_Ico_succ_top hq, ← integral_add_adjacent_intervals
      (kc.intervalIntegrable (x p) (x q)) (kc.intervalIntegrable (x q) (x (q+1)))]
    obtain ⟨h1,h2⟩ := abs_le.mp ih
    obtain ⟨h3,h4⟩ := abs_le.mp (cellK hh (hx q))
    exact abs_le.mpr (by constructor <;> linarith)
private lemma extendK {f : ℝ → ℝ} (hc : Continuous f) {u v s t : ℝ}
    (hu : u ≤ s) (hv : t ≤ v) (hz : ∀ x, x ≤ s ∨ t ≤ x → f x = 0) :
    (∫ x in u..v, f x) = ∫ x in s..t, f x := by
  have h1 : (∫ x in u..s, f x) = 0 := by
    calc
      _ = ∫ _x in u..s, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hu]
        exact fun x hx => hz x (.inl hx.2)
      _ = _ := by simp
  have h2 : (∫ x in t..v, f x) = 0 := by
    calc
      _ = ∫ _x in t..v, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hv]
        exact fun x hx => hz x (.inr hx.1)
      _ = _ := by simp
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable u s) (hc.intervalIntegrable s v),
    ← integral_add_adjacent_intervals (hc.intervalIntegrable s t) (hc.intervalIntegrable t v),h1,h2,
    zero_add,add_zero]
private lemma gridBounds {u : ℕ → ℝ} {h δ : ℝ} (hh : 0 < h)
    (hx : ∀ j, u (j+1) - u j = h) (p q : ℕ) (hpq : p ≤ q)
    (hsmall : h*(2*kv 0) ≤ δ*area) (t : ℝ) :
    let S := h*(∑ j ∈ Ico p q, kv (u j-t))
    S ≤ (1+δ)*area ∧ (u p + b ≤ t → t ≤ u q - b → (1-δ)*area ≤ S) := by
  intro S
  let x := fun j => u j-t
  have hs : ∀ j, x (j+1)-x j=h := fun j => by unfold x; linarith [hx j]
  have hm : Monotone x := monotone_nat_of_le_succ (fun j => by linarith [hs j])
  have hmax (r : ℝ) : kv r ≤ kv 0 := kmono (by simp)
  have he : |(∫ y in x p..x q, kv y) - S| ≤ δ*area := by
    apply (gridK hh hs p q hpq).trans
    apply le_trans _ hsmall
    apply mul_le_mul_of_nonneg_left _ hh.le
    unfold varK
    linarith [hmax (min (x q) 0),hmax (max (x p) 0),kn (max (x q) 0),kn (min (x p) 0)]
  have ha {r s : ℝ} (hr : r ≤ -b) (hs : b ≤ s) : (∫ y in r..s, kv y) = area := by
    apply extendK kc hr hs
    intro y hy
    apply kz
    rcases hy with hy|hy
    · linarith [neg_le_abs y]
    · exact hy.trans (le_abs_self _)
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor
  · have hi := intervalIntegral.integral_mono_interval (min_le_left (x p) (-b)) (hm hpq)
      (le_max_left (x q) b) (Filter.Eventually.of_forall kn)
      (kc.intervalIntegrable _ _ (μ := volume))
    rw [ha (min_le_right _ _) (le_max_right _ _)] at hi
    linarith
  · intro h1 h2
    rw [ha (by unfold x; linarith) (by unfold x; linarith)] at hu
    linarith
private lemma gridCompare {u : ℕ → ℝ} {h δ : ℝ} (hh : 0 < h)
    (hx : ∀ j, u (j+1)-u j=h) {p q : ℕ} (hpq : p ≤ q)
    (hsmall : h*(2*kv 0) ≤ δ*area)
    {r s r' s' : ℝ} (hr : r ≤ u p-b) (hs : u q+b ≤ s)
    (hr' : u p+b ≤ r') (hs' : s' ≤ u q-b) (hrs : r' ≤ s')
    {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ t, 0 ≤ f t) :
    let J := h*(∑ j ∈ Ico p q, ∫ v in (-b)..b, kv v * f (u j-v))
    (1-δ)*area*(∫ t in r'..s', f t) ≤ J ∧ J ≤ (1+δ)*area*(∫ t in r..s, f t) := by
  intro J
  have hm : Monotone u := monotone_nat_of_le_succ (fun j => by linarith [hx j])
  let K := fun j t => kv (u j-t) * f t
  have hk (j : ℕ) : Continuous (K j) := (kc.comp (continuous_const.sub continuous_id)).mul hc
  have aux (j : ℕ) (hj : j ∈ Ico p q) :
      (∫ v in (-b)..b, kv v * f (u j-v)) = ∫ t in r..s, K j t := by
    obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
    rw [extendK (hk j) (s := u j-b) (t := u j+b)
      (by linarith [hm hj1]) (by linarith [hm hj2.le])]
    · have e := intervalIntegral.integral_comp_sub_left (a := -b) (b := b) (K j) (u j)
      rw [sub_neg_eq_add] at e
      rw [← e]
      simp [K]
    · intro t ht
      unfold K
      rw [kz,zero_mul]
      rcases ht with ht | ht
      · linarith [le_abs_self (u j-t)]
      · linarith [neg_le_abs (u j-t)]
  let S := fun t => h*(∑ j ∈ Ico p q, kv (u j-t))
  let P := fun t => S t * f t
  have eq (t : ℝ) : P t = h*(∑ j ∈ Ico p q, K j t) := by unfold P S K; rw [mul_assoc,sum_mul]
  have cont : Continuous P := by
    simp_rw [show P = _ from funext eq]
    exact continuous_const.mul (continuous_finsetSum (Ico p q) fun j _ => hk j)
  have pos (t : ℝ) : 0 ≤ P t := by
    exact mul_nonneg (mul_nonneg hh.le (sum_nonneg fun j _ => kn _)) (hn t)
  have hJ : J = ∫ t in r..s, P t := by
    unfold J
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (f := K) (fun j _ => (hk j).intervalIntegrable _ _)]
    exact congrArg (h * ·) (sum_congr rfl aux)
  rw [hJ,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  have hb := hb0
  have h1 : r ≤ r' := by linarith
  have h2 : s' ≤ s := by linarith
  constructor
  · apply le_trans _ (intervalIntegral.integral_mono_interval h1 hrs h2
      (Filter.Eventually.of_forall pos) (cont.intervalIntegrable _ _))
    apply intervalIntegral.integral_mono_on hrs ((continuous_const.mul hc).intervalIntegrable _ _)
      (cont.intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul_of_nonneg_right ((gridBounds hh hx p q hpq hsmall t).2
      (hr'.trans ht.1) (ht.2.trans hs')) (hn t)
  · apply intervalIntegral.integral_mono_on (h1.trans (hrs.trans h2)) (cont.intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _)
    intro t _
    exact mul_le_mul_of_nonneg_right (gridBounds hh hx p q hpq hsmall t).1 (hn t)
private lemma gridIco {a l : ℝ} (ha : 2 ≤ a) (hl : 0 < l) :
    ((range (⌈2*a*l^2⌉₊+1)).filter fun j : ℕ => a ≤ 1 + (j:ℝ)/l^2 ∧ 1 + (j:ℝ)/l^2 < 2*a) =
      Ico ⌈(a-1)*l^2⌉₊ ⌈(2*a-1)*l^2⌉₊ := by
  ext j
  rw [mem_filter,mem_range,mem_Ico,Nat.ceil_le,Nat.lt_ceil]
  have hp := sq_pos_of_pos hl
  have he : a ≤ 1+(j:ℝ)/l^2 ↔ (a-1)*l^2 ≤ j := by
    rw [← le_div_iff₀ hp]
    constructor <;> intro h <;> linarith
  have he' : 1+(j:ℝ)/l^2 < 2*a ↔ (j:ℝ) < (2*a-1)*l^2 := by
    rw [← div_lt_iff₀ hp]
    constructor <;> intro h <;> linarith
  rw [he,he']
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_lt (Nat.lt_ceil.mpr (by linarith [h.2])),h⟩⟩
private lemma gridceil {a l : ℝ} (ha : 1 ≤ a) (hl : 0 < l) :
    l*a ≤ l+(⌈(a-1)*l^2⌉₊:ℝ)/l ∧ l+(⌈(a-1)*l^2⌉₊:ℝ)/l ≤ l*a+1/l := by
  have h1 := Nat.le_ceil ((a-1)*l^2)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ (a-1)*l^2 by exact mul_nonneg (by linarith) (sq_nonneg _))
  have he : l*a = l+(a-1)*l^2/l := by field_simp; ring
  rw [he,add_assoc,← add_div]
  exact ⟨add_le_add le_rfl (div_le_div_of_nonneg_right h1 hl.le),add_le_add le_rfl (div_le_div_of_nonneg_right h2.le hl.le)⟩
set_option maxHeartbeats 700000 in
theorem y_sandwich (G : ℝ → Finset ℝ) (m : ℝ → ℝ → ℕ) {a δ : ℝ}
    (ha : 2 ≤ a) (hd : 0 < δ) (hd' : δ < 1/4) :
    ∀ᶠ T in Filter.atTop, (1-δ)*W G m T a (-δ) ≤ Y G m T a ∧
      Y G m T a ≤ (1+δ)*W G m T a δ := by
  have ha0 : 0 < a := by linarith
  have hap := ap
  have ht : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop (1:ℝ)),
    ht.eventually (eventually_ge_atTop ((1+b)/(δ*a))),
    ht.eventually (eventually_ge_atTop ((2*kv 0)/(δ*area)))] with T hT hL hv he
  let l := L T
  have hl : 0 < l := lt_of_lt_of_le zero_lt_one hL
  have hh : 0 < 1/l := by positivity
  have hs : (1/l)*(2*kv 0) ≤ δ*area := by
    rw [one_div,inv_mul_le_iff₀ hl]
    exact (div_le_iff₀ (by positivity)).mp he
  have hb : 1/l+b ≤ l*(δ*a) := by
    have h1 : 1/l ≤ 1 := by rw [div_le_iff₀ hl,one_mul]; exact hL
    exact (add_le_add h1 le_rfl).trans ((div_le_iff₀ (by positivity)).mp hv)
  let p := ⌈(a-1)*l^2⌉₊
  let q := ⌈(2*a-1)*l^2⌉₊
  let u := fun j : ℕ => l + (j:ℝ)/l
  have hpq : p ≤ q := Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hu : ∀ j, u (j+1)-u j=1/l := by intro j; unfold u; push_cast; ring
  have hp : l*a ≤ u p ∧ u p ≤ l*a+1/l := gridceil (by linarith) hl
  have hq : l*(2*a) ≤ u q ∧ u q ≤ l*(2*a)+1/l := gridceil (by linarith) hl
  have hw : Continuous (ω G m T) := by
    unfold ω
    exact Continuous.div_const (Continuous.pow (Continuous.norm
      (continuous_finsetSum (G T) fun i _ => by fun_prop)) _) _
  have hw' : ∀ t, 0 ≤ ω G m T t := by
    have hz : 0 < Z T := by
      change 0 < T*l/(2*Real.pi)
      have : 0 < T := by linarith
      positivity
    intro t
    exact div_nonneg (sq_nonneg _) hz.le
  have hg := gridCompare hh hu hpq hs (r := l*(a-δ*a)) (s := l*(2*a+δ*a))
    (r' := l*(a-(-δ)*a)) (s' := l*(2*a+(-δ)*a))
    (by linarith [hp.1]) (by linarith [hq.2]) (by linarith [hp.2]) (by linarith [hq.1])
    (by apply mul_le_mul_of_nonneg_left _ hl.le; nlinarith) hw hw'
  let c := area*(a*l)
  have hc : 0 < c := by unfold c; positivity
  have ey : c * Y G m T a = (1/l)*(∑ j ∈ Ico p q,
      ∫ v in (-b)..b, kv v * ω G m T (u j-v)) := by
    unfold Y
    dsimp only
    rw [gridIco ha hl]
    change c * ((∑ j ∈ Ico p q, (∫ v in (-b)..b, kv v * ω G m T (u j-v))/area)/(a*l^2)) = _
    rw [← Finset.sum_div]
    unfold c
    field_simp
  have ew (z : ℝ) : c*((1+z)*W G m T a z) =
      (1+z)*area*(∫ t in l*(a-z*a)..l*(2*a+z*a), ω G m T t) := by
    unfold W O c
    rw [intervalIntegral.integral_comp_mul_left _ hl.ne', smul_eq_mul]
    field_simp
  constructor
  · apply (mul_le_mul_iff_right₀ hc).mp
    rw [ey,sub_eq_add_neg 1, ew]
    exact hg.1
  · apply (mul_le_mul_iff_right₀ hc).mp
    rw [ey, ew]
    exact hg.2
end
end TG

namespace TG


private def upperSet (f : ℝ → ℝ) : Set ℝ := {u | ∃ X : ℝ, ∀ T : ℝ, X ≤ T → f T ≤ u}

private noncomputable def topVal (f : ℝ → ℝ) : ℝ := sInf (upperSet f)

private lemma topVal_ls {f : ℝ → ℝ} (h : ∃ l u X : ℝ, ∀ T : ℝ, X ≤ T → l ≤ f T ∧ f T ≤ u) :
    ls f (topVal f) := by
  obtain ⟨l,u,X,hX⟩ := h
  have hb : BddBelow (upperSet f) := by
    refine ⟨l,?_⟩
    rintro a ⟨Y,hY⟩
    exact (hX (max X Y) (le_max_left _ _)).1.trans (hY _ (le_max_right _ _))
  have he : (upperSet f).Nonempty := ⟨u,X,fun T ht => (hX T ht).2⟩
  intro ε hε
  constructor
  · obtain ⟨v,⟨Y,hY⟩,hv⟩ := exists_lt_of_csInf_lt he
      (show sInf (upperSet f) < topVal f + ε from lt_add_of_pos_right _ hε)
    exact ⟨Y,fun T ht => (hY T ht).trans hv.le⟩
  · intro Y
    by_contra h
    have hx : topVal f - ε ∈ upperSet f := by
      refine ⟨Y,fun T ht => (lt_of_not_ge ?_).le⟩
      exact fun hT => h ⟨T,ht,hT⟩
    exact (not_le.mpr (sub_lt_self (topVal f) hε)) (csInf_le hb hx)

private lemma topVal_le {f g : ℝ → ℝ} {u v : ℝ} (hf : ls f u) (hg : ls g v)
    (h : ∀ T : ℝ, 3 ≤ T → f T ≤ g T) : u ≤ v := by
  by_contra! hn
  have e : 0 < (u-v)/3 := by linarith
  obtain ⟨X,hX⟩ := (hg _ e).1
  obtain ⟨T,hT,ht⟩ := (hf _ e).2 (max X 3)
  obtain ⟨h1,h2⟩ := max_le_iff.mp hT
  linarith [hX T h1,h T h2]

private lemma inf_small {h : ℝ → ℝ} (hn : ∀ r : ℝ, 0 < r → 0 ≤ h r)
    (hm : ∀ r s : ℝ, 0 < r → r ≤ s → h r ≤ h s) :
    ∃ v : ℝ, (∀ r : ℝ, 0 < r → v ≤ h r) ∧
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ h r ≤ v + ε := by
  let S : Set ℝ := {w | ∃ r : ℝ, 0 < r ∧ h r = w}
  have he : S.Nonempty := ⟨h 1,1,one_pos,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro w ⟨r,hr,rfl⟩
    exact hn r hr
  refine ⟨sInf S,fun r hr => csInf_le hb ⟨r,hr,rfl⟩,?_⟩
  intro ε hε
  obtain ⟨w,⟨r,hr,rfl⟩,hw⟩ := exists_lt_of_csInf_lt he (lt_add_of_pos_right (sInf S) hε)
  have h0 := lt_min hr one_pos
  exact ⟨min r 1,h0,min_le_right _ _,(hm _ _ h0 (min_le_left _ _)).trans hw.le⟩

private lemma topVal_compare {f g h : ℝ → ℝ} {u v w E Z : ℝ} (hf : ls f u)
    (hg : ls g v) (hh : ls h w)
    (hZ : ∀ T : ℝ, Z ≤ T → f T ≤ g T + E ∧ 3*h T - 2*g T - E ≤ f T) :
    u ≤ v + E ∧ 3*w - 2*v - E ≤ u := by
  constructor
  · by_contra! h0
    have e : 0 < (u-v-E)/3 := by linarith
    obtain ⟨X,hX⟩ := (hg _ e).1
    obtain ⟨T,hT,ht⟩ := (hf _ e).2 (max X Z)
    obtain ⟨h1,h2⟩ := max_le_iff.mp hT
    linarith [hX T h1,(hZ T h2).1]
  · by_contra! h0
    have e : 0 < (3*w - 2*v - E - u)/7 := by linarith
    obtain ⟨X,hX⟩ := (hg _ e).1
    obtain ⟨Y,hY⟩ := (hf _ e).1
    obtain ⟨T,hT,ht⟩ := (hh _ e).2 (max X (max Y Z))
    obtain ⟨h1,h2⟩ := max_le_iff.mp hT
    obtain ⟨h2,h3⟩ := max_le_iff.mp h2
    linarith [hX T h1,hY T h2,(hZ T h3).2]

private lemma choose_scales {C A r ε : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hr : 0 < r) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/10 ∧ ∃ X : ℝ, 2 ≤ X ∧ ∀ a : ℝ, X ≤ a →
      δ/(6*a) ≤ r ∧ 10*δ*C + 10*A/(δ*a^2) ≤ ε := by
  let δ := min (1/20) (ε/(20*C))
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ < 1/10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hd2 : δ*(20*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hd,hd1,max 2 (max (δ/r) (20*A/(ε*δ))),le_max_left _ _,?_⟩
  intro a ha
  obtain ⟨ha,hm⟩ := max_le_iff.mp ha
  obtain ⟨hr',ha'⟩ := max_le_iff.mp hm
  have ha0 : 0 < a := by linarith
  have h1 := (div_le_iff₀ hr).mp hr'
  have h2 := (div_le_iff₀ (by positivity)).mp ha'
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · linarith [mul_pos hr ha0]
  · have h3 : 10*A/(δ*a^2) ≤ ε/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have h4 := mul_le_mul_of_nonneg_right (show a ≤ a^2 by nlinarith) (mul_pos he hd).le
      linarith
    linarith
theorem finish (P Q : ℝ → ℝ → ℝ) (C : ℝ) (hC : 0 < C)
    (hq : ∀ r : ℝ, 0 < r → ∃ M X : ℝ, ∀ T : ℝ, X ≤ T → Q T r ≤ M)
    (hn : ∀ T : ℝ, 3 ≤ T → ∀ r : ℝ, 0 < r → 0 ≤ Q T r)
    (hm : ∀ T : ℝ, 3 ≤ T → ∀ r s : ℝ, 0 < r → r ≤ s → Q T r ≤ Q T s)
    (hs : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ A : ℝ, 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ < 1/10 → ∀ a : ℝ, 2 ≤ a → δ/(6*a) ≤ r →
      ∃ X : ℝ, ∀ T : ℝ, X ≤ T →
        P T a ≤ Q T r + 10*δ*C + 10*A/(δ*a^2) ∧
        3*Q T (δ/(6*a)) - 2*Q T r - 10*δ*C - 10*A/(δ*a^2) ≤ P T a) :
    ∃ f h : ℝ → ℝ, (∀ a : ℝ, 2 ≤ a → ls (fun T => P T a) (f a)) ∧
      (∀ r : ℝ, 0 < r → ls (fun T => Q T r) (h r)) ∧
      ∃ v : ℝ, ∀ ε : ℝ, 0 < ε →
        (∃ a₀ : ℝ, 2 ≤ a₀ ∧ ∀ a : ℝ, a₀ ≤ a → |f a-v| ≤ ε) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → |h r-v| ≤ ε)
    := by
  let f := fun a => topVal (fun T => P T a)
  let h := fun r => topVal (fun T => Q T r)
  have hh (r : ℝ) (hr : 0 < r) : ls (fun T => Q T r) (h r) := by
    obtain ⟨M,X,hX⟩ := hq _ hr
    exact topVal_ls ⟨0,M,max X 3,fun T ht =>
      ⟨hn T (max_le_iff.mp ht).2 _ hr, hX _ (max_le_iff.mp ht).1⟩⟩
  have hf (a : ℝ) (ha : 2 ≤ a) : ls (fun T => P T a) (f a) := by
    obtain ⟨A,hA,h1⟩ := hs 1 one_pos le_rfl
    obtain ⟨M,X,hX⟩ := hq 1 one_pos
    have ha0 : 0 < a := by linarith
    obtain ⟨Y,hY⟩ := h1 (1/20) (by norm_num) (by norm_num) a ha
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
    apply topVal_ls
    refine ⟨-2*M - 10*(1/20)*C - 10*A/((1/20)*a^2),
      M + 10*(1/20)*C + 10*A/((1/20)*a^2),max 3 (max X Y),?_⟩
    intro T ht
    obtain ⟨h3,hxy⟩ := max_le_iff.mp ht
    obtain ⟨hx,hy⟩ := max_le_iff.mp hxy
    have h0 := hn T h3 ((1/20)/(6*a)) (by positivity)
    have h2 := hX T hx
    obtain ⟨hu,hl⟩ := hY T hy
    constructor <;> linarith
  have h0 (r : ℝ) (hr : 0 < r) : 0 ≤ h r := by
    have hz : ls (fun _ => 0) 0 := by
      intro ε he
      exact ⟨⟨0,fun _ _ => by linarith⟩,fun X => ⟨X,le_rfl,by linarith⟩⟩
    exact topVal_le hz (hh r hr) (fun T hT => hn T hT r hr)
  have hm' (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) : h r ≤ h s :=
    topVal_le (hh r hr) (hh s (hr.trans_le hrs)) (fun T ht => hm T ht r s hr hrs)
  obtain ⟨v,hv,hv'⟩ := inf_small h0 hm'
  refine ⟨f,h,hf,hh,v,?_⟩
  intro ε he
  obtain ⟨r,hr,hr1,hvr⟩ := hv' (ε/4) (by positivity)
  constructor
  · obtain ⟨A,hA,h1⟩ := hs r hr hr1
    obtain ⟨δ,hd,hd1,X,hX,hscale⟩ := choose_scales hC hA hr (show 0 < ε/4 by positivity)
    refine ⟨X,hX,?_⟩
    intro a ha
    have ha2 := hX.trans ha
    have ha0 : 0 < a := by linarith
    obtain ⟨hu,he'⟩ := hscale a ha
    obtain ⟨Y,hY⟩ := h1 δ hd hd1 a ha2 hu
    have hs0 : 0 < δ/(6*a) := by positivity
    have hlim := topVal_compare (E:=10*δ*C + 10*A/(δ*a^2)) (Z:=Y)
      (hf _ ha2) (hh _ hr) (hh _ hs0) (by
        intro T hT
        obtain ⟨hhi,hlo⟩ := hY T hT
        constructor <;> linarith)
    obtain ⟨hhi,hlo⟩ := hlim
    exact abs_le.mpr ⟨by linarith [hv _ hs0],by linarith⟩
  · refine ⟨r,hr,?_⟩
    intro s hs hsr
    exact abs_le.mpr ⟨by linarith [hv _ hs],by linarith [hm' _ _ hs hsr]⟩
end TG

namespace TG
open Finset
open scoped ComplexConjugate
noncomputable section
private def gram (x y : ℝ) : ℂ := 2/(2+Complex.I*((x-y:ℝ):ℂ))

private lemma gram_star (x y : ℝ) : conj (gram x y) = gram y x := by
  unfold gram
  rw [map_div₀,map_ofNat,map_add,map_ofNat,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

private lemma gram_pivot (x y t : ℝ) :
    gram x y = gram x t * conj (gram y t) +
      (1 - gram x t) * conj (1 - gram y t) * gram x y := by
  rw [map_sub,map_one,gram_star]
  have hn (a b : ℝ) : (2:ℂ)+Complex.I*((a-b:ℝ):ℂ) ≠ 0 := by
    intro he
    apply_fun Complex.re at he
    norm_num [Complex.mul_re] at he
  have haux (A B C : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
      (h : C = A+B-2) :
      2/C = 2/A * (2/B) + (1-2/A) * (1-2/B) * (2/C) := by
    field_simp
    rw [h]
    ring
  exact haux _ _ _ (hn x t) (hn t y) (hn x y) (by push_cast; ring)

private lemma gram_pos (s : Finset ℝ) (u : ℝ → ℂ) :
    0 ≤ (∑ x ∈ s, ∑ y ∈ s, u x * conj (u y) * gram x y).re := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert t s ht ih =>
    let f := fun x => u x * gram x t
    let v := fun x => u x * (1 - gram x t)
    let S := insert t s
    have he : (∑ x ∈ S, ∑ y ∈ S, u x * conj (u y) * gram x y) =
        (∑ x ∈ S, f x) * conj (∑ x ∈ S, f x) +
        ∑ x ∈ S, ∑ y ∈ S, v x * conj (v y) * gram x y := by
      rw [map_sum,sum_mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [←sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      unfold f v
      rw [map_mul,map_mul]
      calc
        _ = u x * conj (u y) * (gram x t * conj (gram y t) +
          (1 - gram x t) * conj (1 - gram y t) * gram x y) := by rw [←gram_pivot]
        _ = _ := by ring
    have hv : v t = 0 := by simp [v,gram]
    have he' : (∑ x ∈ S, ∑ y ∈ S, v x * conj (v y) * gram x y) =
        ∑ x ∈ s, ∑ y ∈ s, v x * conj (v y) * gram x y := by
      simp [S,sum_insert ht,hv]
    change 0 ≤ (∑ x ∈ S, ∑ y ∈ S, u x * conj (u y) * gram x y).re
    rw [he,he',Complex.add_re,Complex.mul_conj,Complex.ofReal_re]
    exact add_nonneg (Complex.normSq_nonneg _) (ih v)

private lemma gram_real (x y : ℝ) : (gram x y).re = 4/(4+(x-y)^2) := by
  unfold gram
  rw [Complex.div_re,Complex.normSq_apply]
  norm_num [Complex.mul_re,Complex.mul_im,sq]

private lemma gram_real_pos (s : Finset ℝ) (u : ℝ → ℂ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, (u x * conj (u y)).re * (4/(4+(x-y)^2)) := by
  have h := add_nonneg (gram_pos s u) (gram_pos s (fun x => conj (u x)))
  rw [←zero_add (0:ℝ)] at h
  have hh : 0 ≤ (2:ℝ) * ∑ x ∈ s, ∑ y ∈ s, (u x * conj (u y)).re * (4/(4+(x-y)^2)) := by
    refine le_trans (by simp : (0:ℝ) ≤ 0+0) (h.trans_eq ?_)
    rw [Complex.re_sum,Complex.re_sum,←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.re_sum,Complex.re_sum,←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [←gram_real,starRingEnd_self_apply,←Complex.add_re,←add_mul]
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
    ring
  linarith

private def wave (u : ℝ) (m : ℝ → ℕ) (y : ℝ) :=
  (m y:ℂ) * Complex.exp (Complex.I * (u*y:ℝ))

private lemma wave_re (u : ℝ) (m : ℝ → ℕ) (x y : ℝ) :
    (wave u m x * conj (wave u m y)).re = (m x:ℝ) * m y * Real.cos (u*(x-y)) := by
  unfold wave
  rw [map_mul,Complex.conj_natCast,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    mul_mul_mul_comm,←Complex.exp_add]
  have he : Complex.I * ((u*x:ℝ):ℂ) + -Complex.I * ((u*y:ℝ):ℂ) =
      ((u*(x-y):ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_mul,
    Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

lemma F_nn (G : ℝ → Finset ℝ) (m : ℝ → ℝ → ℕ) (T t : ℝ) (hT : 3 ≤ T) : 0 ≤ F G m T t := by
  unfold F pairs
  have hL : 0 < L T := Real.log_pos (by linarith)
  have h0 : 0 < T := by linarith
  apply div_nonneg _ (by unfold Z; positivity)
  refine (gram_real_pos (G T) (wave (t*L T) (m T))).trans_eq ?_
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [wave_re]
  ring

lemma O_exp (G : ℝ → Finset ℝ) (m : ℝ → ℝ → ℕ) (T t : ℝ) :
    O G m T t = pairs G m T (fun d => Real.cos (t*(L T*d))) := by
  unfold O ω pairs
  change ‖∑ x ∈ G T, wave (L T*t) (m T) x‖^2 / Z T = _
  have hh (w : ℂ) : ‖w‖^2 = (w * conj w).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [hh,map_sum,sum_mul_sum,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [wave_re,mul_comm (L T) t,mul_assoc t]
end
end TG

namespace TG
open MeasureTheory Real Set Filter
noncomputable section
open intervalIntegral

private def bx (a δ l r : ℝ) (f : ℝ → ℝ) :=
  (∫ x in 0..δ*a, ∫ t in l+x..r+x, f t)/(δ*a^2)

private lemma shift_cont {f : ℝ → ℝ} (hf : Continuous f) (l r : ℝ) :
    Continuous (fun x : ℝ => ∫ t in l+x..r+x, f t) := by
  have h := continuous_primitive (μ := volume) (f := f) (fun a b => hf.intervalIntegrable a b) 0
  have E : ∀ x : ℝ, (∫ t in l+x..r+x, f t) =
      (∫ t in 0..r+x, f t) - ∫ t in 0..l+x, f t := fun x => by
    linarith [integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable 0 (l+x))
      (hf.intervalIntegrable (l+x) (r+x))]
  simp_rw [E]
  exact (h.comp (continuous_const.add continuous_id)).sub (h.comp (continuous_const.add continuous_id))

private lemma bx_mono {a δ l r : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < a) (hd : 0 < δ) (hlr : l ≤ r)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc l (r+δ*a), f t ≤ g t) :
    bx a δ l r f ≤ bx a δ l r g := by
  unfold bx
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine integral_mono_on (by positivity) ((shift_cont hf l r).intervalIntegrable _ _)
    ((shift_cont hg l r).intervalIntegrable _ _) ?_
  intro x hx
  refine integral_mono_on (by linarith) (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) ?_
  exact fun t ht => h t ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩

private lemma bx_const (a δ l r c : ℝ) (ha : 0 < a) (hd : 0 < δ) :
    bx a δ l r (fun _ => c) = (r-l)/a*c := by
  unfold bx
  simp_rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_add_right_eq_sub]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

private lemma bx_upper {a δ : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hd : 0 < δ)
    (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) {u v : ℝ}
    (hu : a-δ*a ≤ u) (hv : v ≤ 2*a+δ*a) (huv : u ≤ v) :
    (∫ t in u..v, f t)/a ≤ bx a δ (a-2*δ*a) (2*a+δ*a) f := by
  have h : (∫ _x in 0..δ*a, ∫ t in u..v, f t) ≤
      ∫ x in 0..δ*a, ∫ t in a-2*δ*a+x..2*a+δ*a+x, f t := by
    refine integral_mono_on (by positivity) intervalIntegrable_const
      ((shift_cont hf _ _).intervalIntegrable _ _) ?_
    intro x hx
    exact integral_mono_interval (by linarith [hx.2]) huv (by linarith [hx.1])
      (Eventually.of_forall hn) (hf.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  unfold bx
  rw [le_div_iff₀ (by positivity)]
  convert h using 1
  field_simp

private lemma bx_lower {a δ : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hd : 0 < δ) (he : δ < 1/10)
    (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) {u v : ℝ}
    (hu : u ≤ a+δ*a) (hv : 2*a-δ*a ≤ v) :
    bx a δ (a+δ*a) (2*a-2*δ*a) f ≤ (∫ t in u..v, f t)/a := by
  have h : (∫ x in 0..δ*a, ∫ t in a+δ*a+x..2*a-2*δ*a+x, f t) ≤
      ∫ _x in 0..δ*a, ∫ t in u..v, f t := by
    refine integral_mono_on (by positivity) ((shift_cont hf _ _).intervalIntegrable _ _)
      intervalIntegrable_const ?_
    intro x hx
    exact integral_mono_interval (by linarith [hx.1]) (by nlinarith) (by linarith [hx.2])
      (Eventually.of_forall hn) (hf.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  unfold bx
  rw [div_le_iff₀ (by positivity)]
  convert h using 1
  field_simp

private lemma bx_cos {a δ l r u : ℝ} (hu : u ≠ 0) :
    bx a δ l r (fun t => cos (t*u)) =
    ((-cos ((r+δ*a)*u) + cos (r*u)) - (-cos ((l+δ*a)*u) + cos (l*u))) /
      (δ*a^2*u^2) := by
  have hc (x : ℝ) : (∫ t in l+x..r+x, cos (t*u)) =
        sin ((r+x)*u)/u - sin ((l+x)*u)/u := by
    apply integral_eq_sub_of_hasDerivAt (f := fun t => sin (t*u)/u) _ (by
      exact (by fun_prop : Continuous (fun t : ℝ => cos (t*u))).intervalIntegrable _ _)
    intro t _
    convert (((hasDerivAt_id' t).mul_const u).sin.div_const u) using 1
    field_simp
  have hs (v : ℝ) : (∫ x in 0..δ*a, sin ((v+x)*u)) =
      (-cos ((v+δ*a)*u) + cos (v*u))/u := by
    rw [show (-cos ((v+δ*a)*u) + cos (v*u))/u =
        (-cos ((v+δ*a)*u))/u - (-cos ((v+0)*u))/u by ring]
    apply integral_eq_sub_of_hasDerivAt (f := fun x => -cos ((v+x)*u)/u) _ (by
      exact (by fun_prop : Continuous (fun x : ℝ => sin ((v+x)*u))).intervalIntegrable _ _)
    intro x _
    convert ((((hasDerivAt_id' x).const_add v).mul_const u).cos.neg.div_const u) using 1
    field_simp
  unfold bx
  simp_rw [hc]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
      intervalIntegral.integral_div, hs, hs]
  ring

private lemma bx_far {a δ l r u c : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (hu : u ≠ 0) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    |bx a δ l r (fun t => c * cos (t*u))| ≤ 4/(δ*a^2)*(1/u^2) := by
  rw [show bx a δ l r (fun t => c * cos (t*u)) =
      c * bx a δ l r (fun t => cos (t*u)) by
    unfold bx
    simp_rw [intervalIntegral.integral_const_mul]
    ring, bx_cos hu, abs_mul, abs_of_nonneg hc, abs_div, abs_of_pos (by positivity : 0 < δ*a^2*u^2)]
  refine (mul_le_of_le_one_left (by positivity) hc').trans ?_
  rw [div_mul_div_comm, mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith [neg_one_le_cos ((r+δ*a)*u), cos_le_one ((r+δ*a)*u),
    neg_one_le_cos (r*u), cos_le_one (r*u), neg_one_le_cos ((l+δ*a)*u),
    cos_le_one ((l+δ*a)*u), neg_one_le_cos (l*u), cos_le_one (l*u)]

private lemma bx_size {a δ l r u c : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (hl : l ≤ r) (hw : r-l ≤ (1+3*δ)*a) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    |bx a δ l r (fun t => c * cos (t*u))| ≤ 1+3*δ := by
  have h : ∀ t : ℝ, |c * cos (t*u)| ≤ 1 := by
    intro t
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc').trans (abs_cos_le_one _)
  have hw' := (div_le_iff₀ ha).mpr hw
  rw [abs_le]
  constructor
  · have H := bx_mono ha hd hl (continuous_const (y := (-1 : ℝ)))
      (by fun_prop : Continuous (fun t => c * cos (t*u))) (fun t _ => (abs_le.mp (h t)).1)
    rw [bx_const _ _ _ _ _ ha hd] at H
    linarith
  · have H := bx_mono ha hd hl (by fun_prop : Continuous (fun t => c * cos (t*u)))
      continuous_const (fun t _ => (abs_le.mp (h t)).2)
    rw [bx_const _ _ _ _ _ ha hd] at H
    linarith

private lemma bx_near {a δ u c : ℝ} (ha : 0 < a) (hd : 0 < δ) (he : δ < 1/10)
    (hu : |u| ≤ δ/(6*a)) (hc : 1-δ ≤ c) :
    1-5*δ ≤ bx a δ (a+δ*a) (2*a-2*δ*a) (fun t => c * cos (t*u)) := by
  have H : ∀ t ∈ Icc (a+δ*a) (2*a-2*δ*a+δ*a), 1-2*δ ≤ c * cos (t*u) := by
    intro t ht
    have ht' : |t*u| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ t by linarith [ht.1, mul_pos hd ha])]
      nlinarith [(le_div_iff₀ (by positivity : 0 < 6*a)).mp hu,
        mul_le_mul_of_nonneg_right (show t ≤ 6*a by linarith [ht.2, mul_pos hd ha]) (abs_nonneg u)]
    have h := abs_cos_sub_cos_le (t*u) 0
    rw [cos_zero, sub_zero] at h
    have h' : 1-δ ≤ cos (t*u) := by linarith [(abs_le.mp (h.trans ht')).1]
    nlinarith [mul_le_mul hc h' (by linarith) (by linarith)]
  have hh := bx_mono ha hd (show a+δ*a ≤ 2*a-2*δ*a by nlinarith)
    continuous_const (by fun_prop : Continuous (fun t => c * cos (t*u))) H
  rw [bx_const _ _ _ _ _ ha hd, show (2*a-2*δ*a-(a+δ*a))/a = 1-3*δ by field_simp; ring] at hh
  nlinarith

private lemma bx_sum (a δ l r : ℝ) {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    bx a δ l r (fun t => ∑ i ∈ S, f i t) = ∑ i ∈ S, bx a δ l r (f i) := by
  unfold bx
  have h (x : ℝ) : (∫ t in l+x..r+x, ∑ i ∈ S, f i t) =
      ∑ i ∈ S, ∫ t in l+x..r+x, f i t :=
    intervalIntegral.integral_finsetSum (fun i _ => (hf i).intervalIntegrable _ _)
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum
    (f := fun i x => ∫ t in l+x..r+x, f i t)
    (fun i _ => (shift_cont (hf i) l r).intervalIntegrable _ _), Finset.sum_div]

variable (G : ℝ → Finset ℝ) (m : ℝ → ℝ → ℕ)

private lemma bx_pairs (T a δ l r : ℝ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ d, Continuous (f d)) :
    bx a δ l r (fun t => pairs G m T (fun d => f d t)) =
    pairs G m T (fun d => bx a δ l r (f d)) := by
  have hdiv (g : ℝ → ℝ) : bx a δ l r (fun t => g t / Z T) = bx a δ l r g / Z T := by
    unfold bx
    simp_rw [intervalIntegral.integral_div]
    ring
  unfold pairs
  rw [hdiv, bx_sum _ _ _ _ _ (fun y t => ∑ z ∈ G T, (m T y : ℝ) * m T z * f (y-z) t)
    (fun y => continuous_finsetSum _ fun z _ => continuous_const.mul (hf _))]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [bx_sum _ _ _ _ _ (fun z t => (m T y : ℝ)*m T z*f (y-z) t)
    (fun z => continuous_const.mul (hf _))]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold bx
  simp_rw [intervalIntegral.integral_const_mul]
  ring

private lemma cmp_pairs {T : ℝ} (hZ : 0 < Z T) (f g : ℝ → ℝ) (hf : ∀ d, f d ≤ g d) :
    pairs G m T f ≤ pairs G m T g := by
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (hf _) (by positivity)) hZ.le

private lemma plus_pairs (T : ℝ) (f g : ℝ → ℝ) :
    pairs G m T (fun d => f d + g d) = pairs G m T f + pairs G m T g := by
  simp only [pairs, mul_add, Finset.sum_add_distrib, add_div]

private lemma sub_pairs (T : ℝ) (f g : ℝ → ℝ) :
    pairs G m T (fun d => f d - g d) = pairs G m T f - pairs G m T g := by
  simp only [pairs, mul_sub, Finset.sum_sub_distrib, sub_div]

private lemma mul_pairs (T c : ℝ) (f : ℝ → ℝ) :
    pairs G m T (fun d => c * f d) = c * pairs G m T f := by
  unfold pairs
  rw [← mul_div_assoc]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring

private lemma one_kernel (T a δ r : ℝ) (hZ : 0 < Z T) (ha : 0 < a)
    (hd : 0 < δ) (he : δ < 1/10) (hr : δ/(6*a) ≤ r)
    (f c : ℝ → ℝ)
    (hf : ∀ t, f t = pairs G m T (fun d => c d * cos (t*(L T*d))))
    (hn : ∀ t, 0 ≤ f t) (hc : ∀ d, 0 ≤ c d) (hc' : ∀ d, c d ≤ 1)
    (hcn : ∀ d, |L T*d| ≤ δ/(6*a) → 1-δ ≤ c d)
    (u v w z : ℝ)
    (hu : a-δ*a ≤ u) (hv : v ≤ 2*a+δ*a) (huv : u ≤ v)
    (hw : w ≤ a+δ*a) (hz : 2*a-δ*a ≤ z) :
    let K := fun s : ℝ => pairs G m T (fun d => if |L T*d| ≤ s then 1 else 0)
    let M := pairs G m T (fun d => if r < |L T*d| then 1/(L T*d)^2 else 0)
    let up := (1+3*δ)*K r + 4/(δ*a^2)*M
    let lo := (1-5*δ)*K (δ/(6*a)) - (1+3*δ)*(K r - K (δ/(6*a))) - 4/(δ*a^2)*M
    (∫ t in u..v, f t)/a ≤ up ∧ lo ≤ (∫ t in w..z, f t)/a := by
  dsimp only
  have hf' : Continuous f := by
    rw [funext hf]
    unfold pairs
    fun_prop
  have hx (p q : ℝ) : bx a δ p q f =
      pairs G m T (fun d => bx a δ p q (fun t => c d * cos (t*(L T*d)))) := by
    rw [funext hf]
    exact bx_pairs G m T a δ p q (fun d t => c d * cos (t*(L T*d))) (fun d => by fun_prop)
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  constructor
  · refine (bx_upper ha hd hf' hn hu hv huv).trans ?_
    rw [hx, ← mul_pairs, ← mul_pairs, ← plus_pairs]
    apply cmp_pairs G m hZ
    intro d
    by_cases h : |L T*d| ≤ r
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), mul_one, mul_zero, add_zero]
      exact (abs_le.mp (bx_size ha hd (by nlinarith) (by nlinarith) (hc d) (hc' d))).2
    · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), mul_zero, zero_add]
      exact (abs_le.mp (bx_far ha hd (abs_pos.mp (hr'.trans (lt_of_not_ge h))) (hc d) (hc' d))).2
  · refine le_trans ?_ (bx_lower ha hd he hf' hn hw hz)
    rw [hx, ← sub_pairs G m T (fun d => if |L T*d| ≤ r then 1 else 0),
      ← mul_pairs, ← mul_pairs, ← mul_pairs, ← sub_pairs, ← sub_pairs]
    apply cmp_pairs G m hZ
    intro d
    by_cases h : |L T*d| ≤ r
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), mul_zero, sub_zero]
      by_cases h' : |L T*d| ≤ δ/(6*a)
      · rw [ite_eq_left h', sub_self, mul_zero, sub_zero, mul_one]
        exact bx_near ha hd he h' (hcn d h')
      · rw [ite_eq_right h', mul_zero, sub_zero, mul_one, zero_sub]
        exact (abs_le.mp (bx_size ha hd (by nlinarith) (by nlinarith) (hc d) (hc' d))).1
    · have h' : ¬ |L T*d| ≤ δ/(6*a) := fun H => h (H.trans hr)
      rw [ite_eq_right h', ite_eq_right h, ite_eq_left (lt_of_not_ge h), sub_self, mul_zero, mul_zero,
        sub_self, zero_sub]
      exact (abs_le.mp (bx_far ha hd (abs_pos.mp (hr'.trans (lt_of_not_ge h))) (hc d) (hc' d))).1
theorem kernel (T a δ r : ℝ) (hT : 3 ≤ T) (ha : 2 ≤ a)
    (hd : 0 < δ) (hd' : δ < 1/10) (hr : δ/(6*a) ≤ r) :
    let K := fun s : ℝ => pairs G m T (fun d => if |L T*d| ≤ s then 1 else 0)
    let M := pairs G m T (fun d => if r < |L T*d| then 1/(L T*d)^2 else 0)
    let up := (1+3*δ)*K r + 4/(δ*a^2)*M
    let lo := (1-5*δ)*K (δ/(6*a)) - (1+3*δ)*(K r - K (δ/(6*a))) - 4/(δ*a^2)*M
    X G m T a ≤ up ∧ lo ≤ X G m T a ∧ W G m T a δ ≤ up ∧ lo ≤ W G m T a (-δ) := by
  have ht : 0 < T := by linarith
  have hl : 0 < L T := Real.log_pos (by linarith)
  have hZ : 0 < Z T := by unfold Z; positivity
  have ha' : 0 < a := by linarith
  have hda : 0 < δ*a := by positivity
  have hF (t : ℝ) : F G m T t =
      pairs G m T (fun d => 4/(4+d^2)*cos (t*(L T*d))) := by
    unfold F
    congr 1
    ext d
    ring
  have hcn (d : ℝ) (hu : |L T*d| ≤ δ/(6*a)) : 1-δ ≤ 4/(4+d^2) := by
    have hi : T⁻¹ ≤ 1/2 := by rw [← one_div, div_le_div_iff₀ ht (by norm_num)]; linarith
    have hl' : 1/2 ≤ L T := by unfold L; linarith [Real.one_sub_inv_le_log_of_pos ht]
    rw [abs_mul, abs_of_pos hl] at hu
    have hh : |d| ≤ δ := by
      have h : δ/(6*a) ≤ δ/2 := div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith)
      nlinarith [hu.trans h, mul_le_mul_of_nonneg_right hl' (abs_nonneg d)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs d, mul_self_le_mul_self (abs_nonneg d) hh, mul_nonneg hd.le (sq_nonneg d)]
  have hX := one_kernel G m T a δ r hZ ha' hd hd' hr (F G m T)
    (fun d => 4/(4+d^2)) hF (fun t => F_nn G m T t hT) (fun _ => by positivity)
    (fun d => (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg d])) hcn
    a (2*a) a (2*a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hW := one_kernel G m T a δ r hZ ha' hd hd' hr (O G m T)
    (fun _ => 1) (fun t => by simpa only [one_mul] using O_exp G m T t)
    (fun t => by unfold O ω; positivity) (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun _ _ => by linarith) (a-δ*a) (2*a+δ*a) (a-(-δ)*a) (2*a+(-δ)*a)
    le_rfl le_rfl (by linarith) (by linarith) (by linarith)
  exact ⟨hX.1, hX.2, hW.1, hW.2⟩
end
end TG

namespace TG
theorem sandwich {r v M δ a C A R : ℝ}
    (hd : 0 < δ) (hd' : δ < 1/10) (ha : 2 ≤ a)
    (hr : r ≤ C) (hv : 0 ≤ v) (hvr : v ≤ r) (hm : 0 ≤ M) (hmA : M ≤ A)
    (hu : R ≤ (1+δ)*((1+3*δ)*r + 4/(δ*a^2)*M))
    (hl : (1-δ)*((1-5*δ)*v - (1+3*δ)*(r-v) - 4/(δ*a^2)*M) ≤ R) :
    R ≤ r + 10*δ*C + 10*A/(δ*a^2) ∧ 3*v - 2*r - 10*δ*C - 10*A/(δ*a^2) ≤ R
    := by
  have ha0 : 0 < a := by linarith
  have hden : 0 < δ*a^2 := by positivity
  have h0 : 0 ≤ r := hv.trans hvr
  have h1 : 10*δ*r ≤ 10*δ*C := mul_le_mul_of_nonneg_left hr (by positivity)
  have h2 : (1+δ)*(1+3*δ) ≤ 1+10*δ := by nlinarith
  have h3 : (1-δ)*(1+3*δ) ≤ 2 := by nlinarith
  have h4 : 1-6*δ ≤ (1-δ)*(1-5*δ) := by nlinarith
  have h5 : 6*δ*v ≤ 10*δ*r := by
    linarith [mul_le_mul_of_nonneg_left hvr hd.le,mul_nonneg hd.le h0]
  have he : (1+δ)*(4/(δ*a^2)*M) ≤ 10*A/(δ*a^2) := by
    rw [div_mul_eq_mul_div,mul_div_assoc',div_le_div_iff_of_pos_right hden]
    nlinarith
  have he' : (1-δ)*(4/(δ*a^2)*M) ≤ 10*A/(δ*a^2) :=
    (mul_le_mul_of_nonneg_right (by linarith : 1-δ ≤ 1+δ) (by positivity)).trans he
  constructor
  · linarith only [hu,he,h1,mul_le_mul_of_nonneg_right h2 h0]
  · linarith only [hl,he',h1,h5,mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr hvr),
      mul_le_mul_of_nonneg_right h4 hv]
end TG

namespace TG

theorem bridgeTG (G : ℝ → Finset ℝ) (m : ℝ → ℝ → ℕ) (R : ℝ → ℝ → ℝ)
    (hR : R = X G m ∨ R = Y G m) {T a δ r C A : ℝ}
    (hT : 3 ≤ T) (ha : 2 ≤ a) (hd : 0 < δ) (hd' : δ < 1/10)
    (hr : δ/(6*a) ≤ r) (hc : mass G m T r ≤ C) (hm : farMass G m T r ≤ A)
    (hy : (1-δ)*W G m T a (-δ) ≤ Y G m T a ∧ Y G m T a ≤ (1+δ)*W G m T a δ) :
    R T a ≤ mass G m T r + 10*δ*C + 10*A/(δ*a^2) ∧
    3*mass G m T (δ/(6*a)) - 2*mass G m T r - 10*δ*C - 10*A/(δ*a^2) ≤ R T a := by
  obtain ⟨hxu,hxl,hwu,hwl⟩ := kernel G m T a δ r hT ha hd hd' hr
  have hx : 0 ≤ X G m T a := by
    unfold X
    apply div_nonneg _ (by linarith)
    exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => F_nn G m T t hT)
  have he : 0 ≤ 1-δ := by linarith
  apply sandwich hd hd' ha hc (mass_nn G m hT _) (mass_mono G m hT hr) (far_nn G m hT _) hm
  · rcases hR with rfl|rfl
    · exact (le_mul_of_one_le_left hx (by linarith : 1 ≤ 1+δ)).trans
        (mul_le_mul_of_nonneg_left hxu (by positivity))
    · exact hy.2.trans (mul_le_mul_of_nonneg_left hwu (by positivity))
  · rcases hR with rfl|rfl
    · exact (mul_le_mul_of_nonneg_left hxl he).trans (mul_le_of_le_one_left hx (by linarith))
    · exact (mul_le_mul_of_nonneg_left hwl he).trans hy.1
end TG

open Filter TG
set_option maxHeartbeats 700000 in
theorem Conjectures.TriangleLogSaving.Tg01 : (open scoped Classical in
let L := Real.log
let Z := fun T : ℝ => T * L T / (2*Real.pi)
let ls := fun (f : ℝ → ℝ) (v : ℝ) =>
 ∀ ε : ℝ, 0 < ε → (∃ X : ℝ, ∀ T : ℝ, X ≤ T → f T ≤ v+ε) ∧
 (∀ X : ℝ, ∃ T : ℝ, X ≤ T ∧ v-ε ≤ f T)
∀ G : ℝ → Finset ℝ, ∀ m : ℝ → ℝ → ℕ,
 (∀ T : ℝ, 3 ≤ T → ∀ y ∈ G T, 0 < y ∧ y ≤ T ∧ 0 < m T y) →
 let pairs := fun (T : ℝ) (f : ℝ → ℝ) =>
  (∑ y ∈ G T, ∑ z ∈ G T, (m T y : ℝ) * m T z * f (y-z)) / Z T
 (∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T →
    pairs T (fun d => if |L T*d| ≤ 1 then 1 else 0) ≤ C) →
 let D := fun T => (∑ y ∈ G T, (m T y:ℝ)^2) / Z T
 let B := fun T r => pairs T (fun d => if 0 < |L T*d| ∧ |L T*d| ≤ r then 1 else 0)
 let F := fun T a => pairs T (fun d => 4 * Real.cos (a*L T*d) / (4+d^2))
 let ω := fun T (u : ℝ) =>
  ‖∑ y ∈ G T, (m T y:ℂ) * Complex.exp (Complex.I * (u*y:ℝ))‖^2 / Z T
 let b := L 2
 let g := fun v : ℝ => Real.sinh (max (b-|v|) 0)
 let H := fun T u => (∫ v in (-b)..b, g v ^ 2 * ω T (u-v)) / (∫ v in (-b)..b, g v ^ 2)
 let X := fun T (a : ℝ) => (∫ t in a..(2*a), F T t) / a
 let Y := fun T (a : ℝ) =>
  let w := fun j : ℕ => 1 + (j:ℝ)/(L T)^2
  let J := (Finset.range (⌈2*a*(L T)^2⌉₊+1)).filter fun j => a ≤ w j ∧ w j < 2*a
  (∑ j ∈ J, H T (L T + (j:ℝ)/L T)) / (a*(L T)^2)
 ∀ c : ℝ, (c = 0 ∨ c = 1) → ∀ R : ℝ → ℝ → ℝ, (R = X ∨ R = Y) →
  ∃ f h : ℝ → ℝ, (∀ a : ℝ, 2 ≤ a → ls (fun T => R T a - c*D T) (f a)) ∧
   (∀ r : ℝ, 0 < r → ls (fun T => (1-c)*D T+B T r) (h r)) ∧
   ∃ v : ℝ, ∀ ε : ℝ, 0 < ε →
    (∃ a₀ : ℝ, 2 ≤ a₀ ∧ ∀ a : ℝ, a₀ ≤ a → |f a-v| ≤ ε) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → |h r-v| ≤ ε)) := by
  intro L₀ Z₀ ls₀ G m _ pairs₀ hb D₀ B₀ F₀ ω₀ b₀ g₀ H₀ X₀ Y₀ c hc R hR
  obtain ⟨C,hC,hbound⟩ := hb
  let Q (T r : ℝ) := (1-c)*D G m T + B G m T r
  have eq (T r : ℝ) (ht : 3 ≤ T) (hr : 0 ≤ r) :
      Q T r = mass G m T r - c*D G m T := by
    rw [mass_split G m ht hr]
    unfold Q
    ring
  refine TG.finish (fun T a => R T a - c*D G m T) Q C hC ?_ ?_ ?_ ?_
  · intro r hr
    refine ⟨C*totalDecay*(2+r)^2,3,fun T ht => ?_⟩
    rw [eq T r ht hr.le]
    have hc0 : 0 ≤ c := by rcases hc with e|e <;> rw [e] <;> norm_num
    exact (sub_le_self _ (mul_nonneg hc0 (d_nn G m ht))).trans (mass_control G m ht (hbound T ht))
  · exact fun T ht r _ => q_nn G m ht hc r
  · intro T ht r s hr hrs
    rw [eq T r ht hr.le,eq T s ht (hr.le.trans hrs)]
    exact sub_le_sub (mass_mono G m ht hrs) le_rfl
  · intro r hr hr1
    have hp := total_pos
    refine ⟨C*totalDecay*(1+2/r)^2,by positivity,?_⟩
    intro δ hd hd' a ha hv
    obtain ⟨t,ht⟩ := Filter.eventually_atTop.1 (y_sandwich G m ha hd (by linarith))
    refine ⟨max 3 t,fun T hT => ?_⟩
    have h3 := (le_max_left _ _).trans hT
    have hk : mass G m T r ≤ C := (mass_mono G m h3 hr1).trans (hbound T h3)
    have hf := far_control G m h3 (hbound T h3) hr
    obtain ⟨u,v⟩ := bridgeTG G m R hR h3 ha hd hd' hv hk hf (ht T ((le_max_right _ _).trans hT))
    have ha0 : 0 < a := by linarith
    rw [eq T r h3 hr.le,eq T (δ/(6*a)) h3 (by positivity)]
    constructor <;> linarith
