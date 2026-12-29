import Conjectures.Collatz.InverseUniformGrowth.G086
section
 



noncomputable section

namespace Ternary.Syracuse.Geometric

open Finset Filter Real
open scoped Topology

variable {K n m : ℕ} {q : ℝ}

open Ternary.ModBlock


 
def normalizer (K : ℕ) : ℝ := ∑ i : Fin K, (3/4 : ℝ)^i.val

def weights (K : ℕ) (i : Fin K) : ℝ := (3/4 : ℝ)^i.val / normalizer K

 
def mass (K n : ℕ) : (Fin n → Fin K) → ℝ := iid (weights K) n


 
def mu (K : ℕ) : Family 3 := (model K).dist (weights K)

theorem normalizer_bounds (hK : 5 ≤ K) : 3 ≤ normalizer K ∧ normalizer K ≤ 4 := by
  have he : normalizer K = ∑ j ∈ range K, (3/4 : ℝ)^j :=
    Fin.sum_univ_eq_sum_range _ _
  rw [he]
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hK)
      (fun j _ _ => by positivity))
    norm_num [sum_range_succ]
  · have h := geom_sum_mul_neg (3/4 : ℝ) K
    linarith only [h,show (0:ℝ) ≤ (3/4:ℝ)^K by positivity]

theorem weights_law (hK : 5 ≤ K) : Law (weights K) := by
  have h0 : 0 < normalizer K := lt_of_lt_of_le (by norm_num) (normalizer_bounds hK).1
  refine ⟨fun i => div_nonneg (by positivity) h0.le, ?_⟩
  simp only [weights, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ h0.ne'

theorem mass_law (hK : 5 ≤ K) (n : ℕ) : Law (mass K n) := iid_law (weights_law hK) _

theorem tower (hK : 5 ≤ K) (hq : 1 < q) : Tower (mu K) q :=
  (model K).tower (weights_law hK) hq

theorem mu_law (hK : 5 ≤ K) (n : ℕ) : Law (mu K n) := (model K).dist_law (weights_law hK) n

theorem weights_le (hK : 5 ≤ K) (i : Fin K) : weights K i ≤ (3:ℝ)⁻¹ := by
  have h := (normalizer_bounds hK).1
  have he := pow_le_one₀ (n := i.val) (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
  rw [weights, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h)]
  linarith only [h,he]

theorem weights_ge (hK : 5 ≤ K) (i : Fin K) :
    (3:ℝ)⁻¹ * (3/4 : ℝ)^(i.val+1) ≤ weights K i := by
  obtain ⟨hl,hu⟩ := normalizer_bounds hK
  rw [weights, pow_succ, le_div_iff₀ (lt_of_lt_of_le (by norm_num) hl)]
  have hp : 0 ≤ (3/4:ℝ)^i.val := by positivity
  linarith only [mul_le_mul_of_nonneg_left hu hp]

theorem mass_ge (hK : 5 ≤ K) (v : Fin n → Fin K) :
    (3:ℝ)⁻¹ ^ n * (3/4:ℝ)^(letters v).sum ≤ mass K n v := by
  have h := Finset.prod_le_prod₀ (s := univ)
    (fun i _ => by positivity) (fun i _ => weights_ge hK (v i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow_eq_pow_sum] at h
  simpa only [letters,List.sum_reverse,List.sum_ofFn,mass,iid] using h

theorem input_moment (hK : 5 ≤ K) (hq : 1 < q) (n : ℕ) :
    moment q (mass K n) ≤ (3:ℝ)^(-((q-1)*n)) := by
  let _ : Nonempty (Fin K) := ⟨⟨0,by omega⟩⟩
  have hw := weights_law hK
  have hpeak : peak (weights K) ≤ (3:ℝ)⁻¹ := by
    obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty (weights K)
    exact h.le.trans (weights_le hK i)
  have hm := (peak_sandwich hw hq).2.trans
    (Real.rpow_le_rpow (peak_pos hw).le hpeak (sub_nonneg.mpr hq.le))
  rw [mass, iid_moment hw, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3), ← inv_pow]
  rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3)] at hm
  exact pow_le_pow_left₀ (moment_pos hw q).le hm n

theorem letter_exp (hK : 5 ≤ K) :
    ∑ i : Fin K, weights K i * (9/8:ℝ)^(i.val+1) ≤ 3 := by
  have he (i : Fin K) : weights K i * (9/8:ℝ)^(i.val+1) =
      ((9/8)/normalizer K) * (27/32:ℝ)^i.val := by
    rw [weights, pow_succ, show (27/32:ℝ) = (3/4)*(9/8) by norm_num, mul_pow]
    ring
  simp only [he, ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (27/32:ℝ)^i) K]
  have ht := geom_sum_mul_neg (27/32:ℝ) K
  have hn := (normalizer_bounds hK).1
  rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hn)]
  linarith only [ht,hn,show 0 ≤ (27/32:ℝ)^K by positivity]

theorem product_exp (hK : 5 ≤ K) (n : ℕ) :
    (∑ v, mass K n v * (9/8:ℝ)^(letters v).sum) ≤ 3^n := by
  let f := fun i : Fin K => weights K i * (9/8:ℝ)^(i.val+1)
  have he (v : Fin n → Fin K) :
      mass K n v * (9/8:ℝ)^(letters v).sum = ∏ j, f (v j) := by
    simp only [mass, iid, letters, List.sum_reverse, List.sum_ofFn, f,
      prod_mul_distrib, prod_pow_eq_pow_sum]
  simp only [he]
  rw [← Fintype.prod_sum (fun _ : Fin n => f), prod_const, card_univ, Fintype.card_fin]
  have h0 : 0 ≤ ∑ i, f i :=
    sum_nonneg fun i _ => mul_nonneg ((weights_law hK).nonneg _) (by positivity)
  exact pow_le_pow_left₀ h0 (letter_exp hK) n

 
theorem tail_mass (hK : 5 ≤ K) (n : ℕ) :
    (∑ v, if 20*n < (letters v).sum then mass K n v else 0) ≤ ((3:ℝ)⁻¹)^n := by
  apply le_of_mul_le_mul_left _ (show 0 < (9/8:ℝ)^(20*n) by positivity)
  rw [mul_sum]
  refine le_trans ?_ ((product_exp hK n).trans ?_)
  · apply sum_le_sum
    intro v _
    have h0 := (mass_law hK n).nonneg v
    split
    next hs =>
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 9/8) hs.le) h0
    next => exact (mul_zero _).le.trans (mul_nonneg h0 (by positivity))
  · rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end Ternary.Syracuse.Geometric
end
end

section
 



noncomputable section

namespace Ternary.Syracuse.Rows

open Finset Real

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] {a : X → ℝ} {q : ℝ}


 
def row (a : X → ℝ) (f : X → Y) (y : Y) (x : X) : ℝ :=
  if 0 < push f a y then (if f x = y then a x else 0) / push f a y else a x

omit [Fintype Y] in
theorem row_law (ha : Law a) (f : X → Y) (y : Y) : Law (row a f y) := by
  by_cases h : 0 < push f a y
  · constructor
    · intro x
      simp only [row,h,ite_true]
      apply div_nonneg _ h.le
      split
      · exact ha.nonneg _
      · exact le_rfl
    · simp only [row, h, ite_true, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ h.ne'
  · have he : row a f y = a := funext (fun _ => by simp [row,h])
    exact he.symm ▸ ha

theorem row_mul (ha : Law a) (f : X → Y) (y : Y) (x : X) :
    push f a y * row a f y x = if f x = y then a x else 0 := by
  rcases ((ha.push f).nonneg y).eq_or_lt with h | h
  · rw [← h, zero_mul]
    split
    next hx =>
      rcases (ha.nonneg x).eq_or_lt with hx0 | hx0
      · exact hx0
      · exact False.elim (((push_pos_iff ha f y).mpr ⟨x,hx,hx0⟩).ne h)
    next => rfl
  · simp only [row,h,ite_true,mul_div_cancel₀ _ h.ne']

omit [Fintype Y] in
theorem row_support (f : X → Y) (y : Y) (h : 0 < push f a y) {x : X}
    (hx : 0 < row a f y x) : f x = y := by
  by_contra hn
  simp [row, h, hn] at hx

private theorem power_split {x : ℝ} (hx : 0 ≤ x) (hq : 1 < q) :
    x ^ q = x * x^(q-1) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : q ≠ 0), zero_mul]
  rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']


 
theorem moment_injective_support (ha : Law a) (hq : 1 < q) (g : X → Z)
    (hinj : ∀ x x', 0 < a x → 0 < a x' → g x = g x' → x = x') :
    moment q (push g a) = moment q a := by
  have he (x : X) (hx : 0 < a x) : push g a (g x) = a x := by
    unfold push
    rw [sum_eq_single x]
    · simp
    · intro u _ hu
      split
      next h =>
        exact (ha.nonneg u).eq_or_lt.elim Eq.symm
          (fun hp => False.elim (hu (hinj u x hp hx h)))
      next => rfl
    · simp
  have ht : moment q (push g a) =
      ∑ z, push g a z * (push g a z)^(q-1) :=
    sum_congr rfl (fun z _ => power_split ((ha.push g).nonneg z) hq)
  rw [ht, push_sum g a (fun z => (push g a z)^(q-1))]
  apply sum_congr rfl
  intro x _
  rw [power_split (ha.nonneg x) hq]
  rcases (ha.nonneg x).eq_or_lt with h | h
  · simp [← h]
  · rw [he x h]


 
theorem row_charge (ha : Law a) (hq : 1 < q) (f : X → Y) (g : X → Z) (y : Y)
    (hinj : ∀ x x', f x = y → f x' = y → g x = g x' → x = x') :
    (push f a y)^q * moment q (push g (row a f y)) ≤ push f (fun x => a x ^ q) y := by
  rcases ((ha.push f).nonneg y).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : q ≠ 0), zero_mul]
    apply sum_nonneg
    intro x _
    split
    · exact rpow_nonneg (ha.nonneg _) _
    · exact le_rfl
  have hr := row_law ha f y
  have hi (x x' : X) (hx : 0 < row a f y x) (hx' : 0 < row a f y x') :
      g x = g x' → x = x' :=
    hinj x x' (row_support f y h hx) (row_support f y h hx')
  rw [moment_injective_support hr hq g hi, moment, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← Real.mul_rpow h.le (hr.nonneg _), row_mul ha]
  split <;> simp [Real.zero_rpow (by linarith : q ≠ 0)]

section
variable {G : Type*} [Fintype G] [CommRing G] {b : G → ℝ}
    (u : X → Gˣ) (r : X → G)

 
def mix (a : X → ℝ) (b : G → ℝ) (z : G) : ℝ :=
  ∑ x, a x * b ((u x).val * (z-r x))

theorem mix_law (ha : Law a) (hb : Law b) : Law (mix u r a b) where
  nonneg _ := sum_nonneg fun x _ => mul_nonneg (ha.nonneg x) (hb.nonneg _)
  total := by
    unfold mix
    rw [sum_comm]
    refine (sum_congr rfl ?_).trans ha.total
    intro x _
    rw [← mul_sum]
    have he : ∑ z, b ((u x).val * (z-r x)) = 1 := by
      simp only [sub_eq_add_neg]
      exact (Equiv.sum_comp ((Equiv.addRight (-r x)).trans (Units.mulLeft (u x))) b).trans
        hb.total
    rw [he, mul_one]

theorem mix_moment (ha : Law a) (hb : Law b) (hq : 1 < q) :
    moment q (mix u r a b) ≤ moment q b := by
  unfold moment mix
  simp only [sub_eq_add_neg]
  exact mixture_of_permutations hb hq ha
    (fun x => (Equiv.addRight (-r x)).trans (Units.mulLeft (u x)))

theorem mix_convolution [DecidableEq G] (ha : Law a) (b : G → ℝ)
    (v : Gˣ) (hv : ∀ x, 0 < a x → u x = v) :
    mix u r a b = convolve (fun z => b (v.val*z)) (push r a) := by
  funext z
  have h := push_sum r a (fun t => b (v.val*(z-t)))
  unfold mix convolve left shear independent
  have he : ∑ x, a x * b ((u x).val * (z-r x)) = ∑ x, a x * b (v.val*(z-r x)) := by
    apply sum_congr rfl
    intro x _
    rcases (ha.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · rw [hv x h]
  rw [he, ← h]
  exact sum_congr rfl (by intro i _; exact mul_comm _ _)

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype G] in
 
theorem recombine (ha : Law a) (f : X → Y) (label : X → J) (b : G → ℝ)
    (y : Y) (z : G) :
    (∑ j, push (pair f label) a (y,j) *
      mix u r (row a (pair f label) (y,j)) b z) =
    ∑ x, a x * (if f x = y then b ((u x).val * (z-r x)) else 0) := by
  simp only [mix, mul_sum, ← mul_assoc, row_mul ha]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : f x = y <;> simp [pair, h, ite_mul]

end

variable {J : Type*} [Fintype J] [DecidableEq J]


 
def cost (a : X → ℝ) (f : X → Y) (label : X → J) (g : X → Z)
    (tail : J) (q : ℝ) (y : Y) (i : J) : ℝ :=
  if i = tail ∨ push (pair f label) a (y,i) = 0 then 1
  else moment q (push g (row a (pair f label) (y,i)))

theorem total_charge (ha : Law a) (hq : 1 < q) (f : X → Y) (label : X → J)
    (g : X → Z) (tail : J)
    (hs : ∀ y i, i ≠ tail → ∀ x x',
      pair f label x = (y,i) → pair f label x' = (y,i) → g x = g x' → x = x') :
    (∑ y, ∑ i, (push (pair f label) a (y,i))^q * cost a f label g tail q y i) ≤
      moment q a + (push label a tail)^q := by
  let P := pair f label
  let w := push P a
  let A := push P (fun x => a x^q)
  have hw : Law w := ha.push _
  have hA (s) : 0 ≤ A s := by
    apply sum_nonneg
    intro x _
    split
    · exact rpow_nonneg (ha.nonneg _) _
    · exact le_rfl
  have hpt (y : Y) (i : J) :
      w (y,i)^q * cost a f label g tail q y i ≤ A (y,i) +
      if i = tail then w (y,i)^q else 0 := by
    unfold cost
    by_cases hi : i = tail
    · simp only [hi, true_or, ite_true, mul_one]
      exact le_add_of_nonneg_left (hA _)
    have hi' : ¬i = tail := hi
    simp only [hi',false_or,ite_false,add_zero]
    split
    next hw0 =>
      change w (y,i) = 0 at hw0
      rw [hw0, Real.zero_rpow (by linarith : q ≠ 0), zero_mul]
      exact hA _
    next => exact row_charge ha hq _ g _ (hs y i hi)
  have hsum : ∑ y, ∑ i, A (y,i) = moment q a := by
    rw [← Fintype.sum_prod_type]
    simpa only [mul_one,A,moment] using push_sum P (fun x => a x^q) (fun _ => 1)
  have ht : ∑ y, w (y,tail)^q ≤ (push label a tail)^q := by
    have he : ∑ y, w (y,tail) = push label a tail := congrFun (right_push f label a) tail
    rw [← he]
    exact moment_le_mass (w := fun y => w (y,tail)) (fun y => hw.nonneg _) hq
  have htot := sum_le_sum (s := univ) (fun y _ =>
    sum_le_sum (s := univ) (fun i _ => hpt y i))
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hsum] at htot
  exact htot.trans (add_le_add le_rfl ht)

end Ternary.Syracuse.Rows
end
end

section
 



noncomputable section

namespace Ternary.Syracuse.Geometric

open Finset Filter Real
open scoped Topology

variable {K n m : ℕ} {q : ℝ}

open Ternary.ModBlock Ternary.Words Ternary.Syracuse.Rows

 
def tail (n : ℕ) : Fin (20*n+2) := ⟨20*n+1, by omega⟩

def tag (v : Fin n → Fin K) : Fin (20*n+2) :=
  ⟨min (letters v).sum (20*n+1), by omega⟩

theorem tag_tail (v : Fin n → Fin K) :
    tag v = tail n ↔ 20*n < (letters v).sum := by
  rw [Fin.ext_iff]
  simp only [tag,tail]
  omega

theorem short_tag {v : Fin n → Fin K} {i : Fin (20*n+2)}
    (h : tag v = i) (hi : i ≠ tail n) : (letters v).sum = i.val ∧ (letters v).sum ≤ 20*n := by
  subst i
  rw [ne_eq,tag_tail] at hi
  simp only [tag]
  omega

 
def slope (m : ℕ) (v : Fin n → Fin K) : (ZMod (3^m))ˣ :=
  (unit_two m (letters v).sum).unit


 
theorem separated_row (y : ZMod (3^n)) (i : Fin (20*n+2)) (hi : i ≠ tail n)
    (u v : Fin n → Fin K)
    (hu : pair ((model K).code n) tag u = (y,i))
    (hv : pair ((model K).code n) tag v = (y,i))
    (hr : (model K).offset n (20*n) u = (model K).offset n (20*n) v) : u = v := by
  have hlow : residue n (letters u) = residue n (letters v) :=
    congrArg Prod.fst (hu.trans hv.symm)
  obtain ⟨hs,hle⟩ := short_tag (v := u) (congrArg Prod.snd hu) hi
  obtain ⟨hs',_⟩ := short_tag (v := v) (congrArg Prod.snd hv) hi
  have hall : residue (n+20*n) (letters u) = residue (n+20*n) (letters v) := by
    rw [← ModBlock.low_self (residue _ (letters u)), ← ModBlock.low_self (residue _ (letters v)),
      ModBlock.low_split n (20*n)]
    refine ⟨?_,hr⟩
    change (↑(Words.low (n+20*n) (letters u)) : ZMod (3^n)) =
      ↑(Words.low (n+20*n) (letters v))
    rw [split_low, split_low n (20*n) (letters v), Words.low, Words.low, hlow]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  exact letters_injective (separation (K := 20) (valid_letters u) (valid_letters v)
    (by simp) (hs.trans hs'.symm) (by simpa using hle) (by simp; omega) hall)

theorem tag_mass (hK : 5 ≤ K) (n : ℕ) :
    push tag (mass K n) (tail n) ≤ (3:ℝ)⁻¹^n := by
  simpa only [push, tag_tail] using tail_mass hK n

theorem tag_charge (hK : 5 ≤ K) (hq : 1 < q) (n : ℕ) :
    (push tag (mass K n) (tail n))^q ≤ (3:ℝ)^(-((q-1)*n)) := by
  have he := Real.rpow_le_rpow (((mass_law hK n).push tag).nonneg _) (tag_mass hK n)
    (zero_lt_one.trans hq).le
  refine he.trans ?_
  rw [inv_pow, Real.inv_rpow (by positivity : 0 ≤ (3:ℝ)^n), ← Real.rpow_natCast_mul
    (by norm_num : (0:ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])

theorem component (hK : 5 ≤ K) (hq : 1 < q) (y : ZMod (3^n)) (i : Fin (20*n+2)) :
    Component (mu K) q m
      (mix (slope m) ((model K).offset n m)
        (row (mass K n) (pair ((model K).code n) tag) (y,i)) (mu K m))
      (cost (mass K n) ((model K).code n) tag ((model K).offset n m) (tail n) q y i) := by
  let f := pair ((model K).code n) tag
  let a := row (mass K n) f (y,i)
  have hw := mass_law hK n
  have ha : Law a := row_law hw f _
  unfold cost
  split
  next => exact Or.inl ⟨rfl, mix_moment _ _ ha (mu_law hK _) hq⟩
  next hh =>
    obtain ⟨hi,hp⟩ := not_or.mp hh
    have hw' : 0 < push f (mass K n) (y,i) := lt_of_le_of_ne
      ((hw.push f).nonneg _) (Ne.symm hp)
    let u := (unit_two m i.val).unit
    have he (v : Fin n → Fin K) (hv : 0 < a v) : slope m v = u := by
      have h : tag v = i := congrArg Prod.snd (row_support f _ hw' hv)
      exact congrArg (fun d => (unit_two m d).unit) (short_tag h hi).1
    refine Or.inr ⟨push ((model K).offset n m) a,u,0,ha.push _,?_,rfl⟩
    simp only [add_zero]
    exact mix_convolution _ _ ha _ _ he


 
theorem joint_recombine (hK : 5 ≤ K) (n m : ℕ) (y : ZMod (3^n)) (z : ZMod (3^m)) :
    push (splitEquiv 3 n m) (mu K (n+m)) (y,z) =
      ∑ i, push (pair ((model K).code n) tag) (mass K n) (y,i) *
        mix (slope m) ((model K).offset n m)
          (row (mass K n) (pair ((model K).code n) tag) (y,i)) (mu K m) z := by
  rw [recombine _ _ (mass_law hK _)]
  refine ((model K).split_distribution (weights K) n m y z).trans ?_
  apply sum_congr rfl
  intro v _
  by_cases h : (model K).code n v = y
  · rw [← h]
    rfl
  · simp only [h,ite_false,mul_zero]


 
theorem grouped (hK : 5 ≤ K) (hq : 1 < q) (n : ℕ) :
    Grouped (mu K) q n (20*n) (20*n+2) (2*(3:ℝ)^(-((q-1)*n))) := by
  let f := (model K).code n
  let g := (model K).offset n (20*n)
  let w := mass K n
  let a := row w (pair f tag)
  have hw : Law w := mass_law hK n
  refine ⟨fun y i => push (pair f tag) w (y,i),
    fun y i => mix (slope (20*n)) g (a (y,i)) (mu K (20*n)),
    cost w f tag g (tail n) q, fun y i => (hw.push _).nonneg _, ?_,
    fun y i => mix_law _ _ (row_law hw _ _) (mu_law hK _),
    fun y i => component hK hq y i, joint_recombine hK _ _, ?_⟩
  · intro y
    exact congrFun (left_push f tag w) y
  · have hc := total_charge hw hq f tag g (tail n) separated_row
    refine hc.trans ?_
    rw [two_mul]
    exact add_le_add (input_moment hK hq n) (tag_charge hK hq n)

end Ternary.Syracuse.Geometric
end
end
