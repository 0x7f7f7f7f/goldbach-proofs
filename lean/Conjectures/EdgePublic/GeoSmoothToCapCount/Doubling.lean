import Conjectures.EdgePublic.GeoSmoothToCapCount.Operators

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]
variable {cl : Bool}


def price (d : ℕ) (s r B t : ℝ) := (t / B)^s * (r / t)^(d-1)
def rate (d : ℕ) (s : ℝ) := (2:ℝ)^s / 2^(d-1)
def unitCost (d : ℕ) (a L : ℝ) := L * crossC d a * rimC d * 2^d / lowMoment d a

lemma rate_pos (d : ℕ) (s : ℝ) : 0 < rate d s := by unfold rate;positivity
lemma unitCost_pos (hd : 2 ≤ d) (hL : 0 < L) (a : ℝ) : 0 < unitCost d a L := by
  have := crossPos hd a
  have := rimCpos hd
  have := lowMoment_pos hd a
  unfold unitCost
  positivity

lemma price_pos (d : ℕ) (s : ℝ) (hr : 0 < r) (hb : 0 < B) (ht : 0 < t) :
    0 < price d s r B t := by unfold price;positivity
lemma price_twice (d : ℕ) (s r : ℝ) (hb : 0 < B) (ht : 0 < t) :
    price d s r B (2*t) = rate d s * price d s r B t := by
  unfold price rate
  rw [mul_div_assoc,Real.mul_rpow (by norm_num) (by positivity),div_pow,mul_pow,div_pow]
  field_simp

omit [NeZero N] in
lemma estimateStep (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-d)) (hb : 0 < B) (ht : B ≤ t) (ht' : t ≤ 2)
    (hu : 0 < u) (hu' : u ≤ 2) (hur : u ≤ r) (hut : u ≤ 2*t)
    (hL : 0 < L) (hx : DiskAccuracy x a B s L) (z : S d) (cl : Bool) :
    |obs x a t (flag z r cl - Qavg a u (flag z r cl))| ≤
    unitCost d a L * price d s r B t := by
  have ht0 := hb.trans_le ht
  have hr := hu.trans_le hur
  have h0 := flagInt z r cl
  have hi := h0.sub (avgInt a u h0)
  have he := obsBound hd (show 0 ≤ a by linarith [Nat.cast_nonneg (α:=ℝ) d]) hx hb ht ht' hi
  have hh := (avgError hd ha hu hu' hr.le z cl).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_pos hr hu).le
      (show r+u ≤ 2*r by linarith) (d-1)) (rimCpos hd).le) hut hu.le
        (mul_pos (rimCpos hd) (pow_pos (mul_pos two_pos hr) _)).le) (crossPos hd a).le)
  apply le_of_mul_le_mul_right _ (mul_pos (lowMoment_pos hd a) (pow_pos ht0 d))
  apply he.trans
  apply (mul_le_mul_of_nonneg_left hh (mul_pos hL (Real.rpow_pos_of_pos (div_pos ht0 hb) s)).le).trans
  unfold unitCost price
  rw [div_pow,mul_pow,show (2:ℝ)^d = 2^(d-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)],
    show t^d = t^(d-1)*t by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  have := lowMoment_pos hd a
  exact le_of_eq (by field_simp)

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]
variable {cl : Bool}


def priceC (d : ℕ) (s a L : ℝ) :=
  unitCost d a L * (1 + rate d s) + L * 2^d / (Afunc d 2 * lowMoment d a)
lemma priceC_pos (hd : 2 ≤ d) (hL : 0 < L) (a s : ℝ) :
    0 < priceC d s a L := by
  have := unitCost_pos hd hL a
  have := rate_pos d s
  have := Afunc_pos hd two_pos le_rfl
  have := lowMoment_pos hd a
  unfold priceC
  positivity

omit [NeZero N] in
lemma obsCoarse (hd : 2 ≤ d) (ha : 0 ≤ a) (hb : 0 < B) (ht : B ≤ t) (ht' : t ≤ 2)
    (hr : 0 ≤ r) (hr' : r ≤ 2) (hrt : r ≤ 2*t) (hL : 0 < L) (hx : DiskAccuracy x a B s L)
    (z : S d) (cl : Bool) :
    |obs x a t (flag z r cl)| ≤ priceC d s a L * (t / B)^s := by
  have ht0 := hb.trans_le ht
  have hh := obsBound hd ha hx hb ht ht' (flagInt z r cl)
  have he := (flagL1 hd hr hr' z cl).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hr hrt d) (Afunc_pos hd two_pos le_rfl).le)
  have hw := Real.rpow_pos_of_pos (div_pos ht0 hb) s
  have hl := lowMoment_pos hd a
  have hf := Afunc_pos hd two_pos le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (mul_pos (unitCost_pos hd hL a) (add_pos one_pos (rate_pos d s))).le) hw.le)
  apply le_of_mul_le_mul_right _ (mul_pos hl (pow_pos ht0 d))
  apply (hh.trans (mul_le_mul_of_nonneg_left he (mul_pos hL hw).le)).trans
  rw [mul_pow]
  exact le_of_eq (by field_simp)

omit [NeZero N] in
lemma obsTwice (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-d)) (hb : 0 < B) (ht : B ≤ t)
    (hr : r ≤ 2) (hrt : 2*t ≤ r) (hL : 0 < L) (hx : DiskAccuracy x a B s L)
    (z : S d) (cl : Bool) :
    |obs x a t (flag z r cl)| ≤ priceC d s a L * price d s r B t +
       |obs x a (2*t) (flag z r cl)| := by
  have ht0 := hb.trans_le ht
  have ht' : t ≤ 2 := by linarith
  have h1 := estimateStep hd ha hb ht ht' (mul_pos two_pos ht0) (hrt.trans hr) hrt le_rfl hL hx z cl
  have h2 := estimateStep (r:=r) hd ha hb (show B ≤ 2*t by linarith) (hrt.trans hr) ht0 ht'
    (by linarith) (by linarith) hL hx z cl
  rw [price_twice _ _ _ hb ht0] at h2
  rw [← sub_le_iff_le_add]
  apply (abs_sub_abs_le_abs_sub _ _).trans
  rw [obsStep x a t (2*t) (flagInt _ _ _)]
  apply ((abs_sub _ _).trans (add_le_add h1 h2)).trans
  have h3 := mul_nonneg (show 0 ≤ L * 2^d / (Afunc d 2 * lowMoment d a) from
    (div_pos (by positivity) (mul_pos (Afunc_pos hd two_pos le_rfl) (lowMoment_pos hd a))).le)
    (price_pos d s ((mul_pos two_pos ht0).trans_le hrt) hb ht0).le
  unfold priceC
  linarith only [h3]

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]
variable {cl : Bool}


def loss (d : ℕ) (s t : ℝ) :=
  if s < (d:ℝ)-1 then (1+t)^(d-1)
  else if s = (d:ℝ)-1 then (1+t)^(d-1)*Real.log (2+t) else (1+t)^s

def logCost := 1 + 1 / Real.log 2
lemma logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma logCostOne : 1 ≤ logCost := le_add_of_nonneg_right (one_div_pos.mpr logTwo).le
lemma logCostPos : 0 < logCost := zero_lt_one.trans_le logCostOne

lemma lossMono (d : ℕ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ u) :
    loss d s t ≤ loss d s u := by
  unfold loss
  have he := add_le_add_right hu (1:ℝ)
  have h1 := pow_le_pow_left₀ (add_nonneg zero_le_one ht) he (d-1)
  split_ifs
  · exact h1
  · exact mul_le_mul h1 (Real.log_le_log (by positivity) (by linarith))
      (Real.log_nonneg (by linarith)) (pow_nonneg (by linarith) _)
  exact Real.rpow_le_rpow (by positivity) he hs

lemma lossDom (hd : 2 ≤ d) (s : ℝ) (ht : 0 ≤ t) :
    (1+t)^(d-1) ≤ logCost * loss d s t := by
  have h1 : 1 ≤ 1+t := by linarith
  have h2 : 0 < (1+t)^(d-1) := by positivity
  unfold loss
  split_ifs with hs he
  · exact le_mul_of_one_le_left h2.le logCostOne
  · have h3 : 1 ≤ logCost * Real.log (2+t) := by
      have hh := Real.log_le_log two_pos (show 2 ≤ 2+t by linarith)
      apply le_trans _ (mul_le_mul_of_nonneg_left hh logCostPos.le)
      unfold logCost
      rw [add_mul,one_div,inv_mul_cancel₀ logTwo.ne',one_mul]
      linarith [logTwo]
    rw [mul_left_comm]
    exact le_mul_of_one_le_right h2.le h3
  · apply le_trans _ (le_mul_of_one_le_left (Real.rpow_pos_of_pos (by positivity) s).le logCostOne)
    rw [← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (not_lt.mp hs)

lemma lossFloor (hd : 2 ≤ d) (s : ℝ) (ht : 0 ≤ t) :
    1 ≤ logCost * loss d s t := (one_le_pow₀ (le_add_of_nonneg_right ht)).trans (lossDom hd s ht)
lemma lossPos (hd : 2 ≤ d) (s : ℝ) (ht : 0 ≤ t) : 0 < loss d s t :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (lossFloor hd s ht)) logCostPos.le

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]
variable {cl : Bool}


def ScaleBound (d : ℕ) (s B r C : ℝ) (F : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, B ≤ t → t ≤ r → price d s r B t ≤ F t) ∧
  (∀ t : ℝ, B ≤ t → 2*t ≤ r → price d s r B t + F (2*t) ≤ F t) ∧
  F B ≤ C * loss d s (r / B)

def HasScaleBound (d : ℕ) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B r : ℝ, 0 < B → B ≤ r → ∃ F : ℝ → ℝ, ScaleBound d s B r C F

lemma priceBase (hb : 0 < B) (d : ℕ) (s r : ℝ) : price d s r B B = (r / B)^(d-1) := by
  simp only [price,div_self hb.ne',Real.one_rpow,one_mul]

lemma rateEq (hd : 2 ≤ d) (s : ℝ) : rate d s = (2:ℝ)^(s-((d:ℝ)-1)) := by
  rw [rate,Real.rpow_sub two_pos,← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]

lemma budgetLow (hd : 2 ≤ d) (hs : s < (d:ℝ)-1) : HasScaleBound d s := by
  have hu : rate d s < 1 := by
    rw [rateEq hd]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C := 1 / (1 - rate d s)
  have hc : 0 < C := one_div_pos.mpr (sub_pos.mpr hu)
  have hh : 1 ≤ C := (le_div_iff₀ (sub_pos.mpr hu)).mpr (by linarith [rate_pos d s])
  refine ⟨C,hc,?_⟩
  intro B r hb hr
  refine ⟨fun t => C*price d s r B t,?_,?_,?_⟩
  · exact fun t ht _ => le_mul_of_one_le_left (price_pos d s (hb.trans_le hr) hb (hb.trans_le ht)).le hh
  · intro t ht _
    dsimp only
    rw [price_twice _ _ _ hb (hb.trans_le ht)]
    have he : C*(1-rate d s) = 1 := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    linarith only [congrArg (fun w : ℝ => w * price d s r B t) he]
  dsimp only
  rw [priceBase hb,loss,ite_eq_left hs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (hb.trans_le hr).le hb.le)
    (by linarith) _) hc.le

lemma priceTop (hd : 2 ≤ d) (hs : (d:ℝ)-1 ≤ s) (hb : 0 < B) (ht : 0 < t) (hr : t ≤ r) :
    price d s r B t ≤ (r / B)^s := by
  have hh := Real.rpow_le_rpow_of_exponent_le ((one_le_div ht).mpr hr) hs
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ d),Real.rpow_natCast] at hh
  apply (mul_le_mul_of_nonneg_left hh (Real.rpow_pos_of_pos (div_pos ht hb) s).le).trans
  rw [← Real.mul_rpow (div_pos ht hb).le (div_pos (ht.trans_le hr) ht).le,
    show t / B * (r / t) = r / B by field_simp]

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]
variable {cl : Bool}


lemma budgetHigh (hd : 2 ≤ d) (hs : (d:ℝ)-1 < s) : HasScaleBound d s := by
  have hu : 1 < rate d s := by
    rw [rateEq hd]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  let C := 1 / (rate d s - 1)
  have hc : 0 < C := one_div_pos.mpr (sub_pos.mpr hu)
  refine ⟨1+C,by positivity,?_⟩
  intro B r hb hr
  have hr' := hb.trans_le hr
  refine ⟨fun t => (r / B)^s+C*((r / B)^s-price d s r B t),?_,?_,?_⟩
  · intro t ht hu'
    dsimp only
    have hh := priceTop hd hs.le hb (hb.trans_le ht) hu'
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.mpr hh)))
  · intro t ht _
    dsimp only
    rw [price_twice _ _ _ hb (hb.trans_le ht)]
    have he : C*(rate d s - 1) = 1 := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    linarith only [congrArg (fun w : ℝ => w * price d s r B t) he]
  dsimp only
  rw [loss,ite_eq_right (not_lt.mpr hs.le),ite_eq_right hs.ne']
  have h1 : (2:ℝ) ≤ d := by exact_mod_cast hd
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_pos hr' hb).le (le_add_of_nonneg_left zero_le_one) (show 0 ≤ s by linarith))
    (add_pos one_pos hc).le)
  linarith only [mul_pos hc (price_pos d s hr' hb hb)]

lemma budgetCritical (hd : 2 ≤ d) (hs : s = (d:ℝ)-1) : HasScaleBound d s := by
  have hu : rate d s = 1 := by rw [rateEq hd,hs,sub_self,Real.rpow_zero]
  have hl := logTwo
  refine ⟨2 / Real.log 2,by positivity,?_⟩
  intro B r hb hr
  have hr' := hb.trans_le hr
  refine ⟨fun t => price d s r B t * ((Real.log 2 + Real.log (r / t)) / Real.log 2),?_,?_,?_⟩
  · intro t ht ht'
    have ht0 := hb.trans_le ht
    apply le_mul_of_one_le_right (price_pos d s hr' hb ht0).le
    rw [le_div_iff₀ hl,one_mul]
    exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ht0).mpr ht'))
  · intro t ht _
    have ht0 := hb.trans_le ht
    dsimp only
    rw [price_twice _ _ _ hb ht0,hu,one_mul,show r / (2*t) = r / t / 2 by ring,
      Real.log_div (div_pos hr' ht0).ne' two_ne_zero]
    exact le_of_eq (by field_simp;ring)
  dsimp only
  have h1 := div_pos hr' hb
  rw [priceBase hb,loss,hs,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
  have h2 : (r / B)^(d-1) ≤ (1+r / B)^(d-1) :=
    pow_le_pow_left₀ h1.le (le_add_of_nonneg_left zero_le_one) _
  have h3 : Real.log 2 + Real.log (r / B) ≤ 2 * Real.log (2+r / B) := by
    linarith [Real.log_le_log two_pos (show 2 ≤ 2+r / B by linarith),
      Real.log_le_log h1 (show r / B ≤ 2+r / B by linarith)]
  have h4 := Real.log_nonneg ((one_le_div hb).mpr hr)
  apply (mul_le_mul h2 (div_le_div_of_nonneg_right h3 hl.le) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

lemma budgetAll (hd : 2 ≤ d) (s : ℝ) : HasScaleBound d s := by
  rcases lt_trichotomy s ((d:ℝ)-1) with h|h|h
  · exact budgetLow hd h
  · exact budgetCritical hd h
  exact budgetHigh hd h

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]
variable {cl : Bool}


omit [NeZero N] in
lemma obsIter (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-d)) (hb : 0 < B) (hr : r ≤ 2)
    (hL : 0 < L) (hx : DiskAccuracy x a B s L) (z : S d) (cl : Bool)
    {C : ℝ} {F : ℝ → ℝ} (hf : ScaleBound d s B r C F)
    (n : ℕ) (t : ℝ) (ht : B ≤ t) (ht' : t ≤ r) (hn : r ≤ 2^n*t) :
    |obs x a t (flag z r cl)| ≤ priceC d s a L * F t := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have he := hb.trans_le ht
    apply (obsCoarse hd (by linarith [Nat.cast_nonneg (α:=ℝ) d]) hb ht (ht'.trans hr)
      (he.trans_le ht').le hr (by linarith) hL hx z cl).trans
    apply mul_le_mul_of_nonneg_left _ (priceC_pos hd hL a s).le
    exact (le_mul_of_one_le_right (Real.rpow_pos_of_pos (div_pos he hb) s).le
      (one_le_pow₀ ((one_le_div he).mpr ht'))).trans (hf.1 t ht ht')
  | succ n ih =>
    have he := hb.trans_le ht
    by_cases h : 2*t ≤ r
    · rw [pow_succ,mul_assoc] at hn
      apply (obsTwice hd ha hb ht hr h hL hx z cl).trans
      apply (add_le_add_right (ih (2*t) (by linarith) h hn) _).trans
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hf.2.1 t ht h) (priceC_pos hd hL a s).le
    apply (obsCoarse hd (by linarith [Nat.cast_nonneg (α:=ℝ) d]) hb ht (ht'.trans hr)
      (he.trans_le ht').le hr (le_of_not_ge h) hL hx z cl).trans
    apply mul_le_mul_of_nonneg_left _ (priceC_pos hd hL a s).le
    exact (le_mul_of_one_le_right (Real.rpow_pos_of_pos (div_pos he hb) s).le
      (one_le_pow₀ ((one_le_div he).mpr ht'))).trans (hf.1 t ht ht')

lemma obsTotal (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-d)) (hL : 0 < L) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {N : ℕ} {x : Fin N → S d}, 0 < B → B ≤ 2 →
    DiskAccuracy x a B s L → ∀ z r cl, 0 ≤ r → r ≤ 2 →
      |obs x a B (flag z r cl)| ≤ C * loss d s (r / B) := by
  obtain ⟨C,hc,h⟩ := budgetAll hd s
  have hp := priceC_pos hd hL a s
  have hl := logCostPos
  refine ⟨priceC d s a L * max C logCost,by positivity,?_⟩
  intro B N x hb hb' hx z r cl hr hr'
  rw [mul_assoc]
  have hpos := lossPos hd s (div_nonneg hr hb.le)
  rcases le_total B r with h1|h1
  · obtain ⟨F,hF⟩ := h B r hb h1
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r / B) (show (1:ℝ)<2 by norm_num)
    rw [div_lt_iff₀ hb] at hn
    apply (obsIter hd ha hb hr' hL hx z cl hF n B le_rfl h1 hn.le).trans
    exact mul_le_mul_of_nonneg_left (hF.2.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)) hp.le
  apply (obsCoarse hd (by linarith [Nat.cast_nonneg (α:=ℝ) d]) hb le_rfl hb' hr hr'
    (by linarith) hL hx z cl).trans
  rw [div_self hb.ne',Real.one_rpow]
  exact mul_le_mul_of_nonneg_left ((lossFloor hd s (div_nonneg hr hb.le)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)) hp.le

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]
variable {cl : Bool}


lemma rawTotal (hd : 2 ≤ d) (ha : (d:ℝ) < 2*(a-d)) (hL : 0 < L) (hM : 0 < M) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ} {N : ℕ} {x : Fin N → S d}, 0 < B → B ≤ 2 →
    countB d N B ≤ M → DiskAccuracy x a B s L → ∀ z r cl, 0 ≤ r → r ≤ 2 →
      |raw x (flag z r cl)| ≤ C * loss d s (r / B) := by
  obtain ⟨C,hc,h⟩ := obsTotal hd ha hL s
  have hu := edgeCostPos hd hL hM a
  have hl := logCostPos
  refine ⟨edgeCost d a L M * logCost + C,by positivity,?_⟩
  intro B N x hb hb' hm hx z r cl hr hr'
  have he := (rawError hd ha hb hb' hr hL hM hm hx z cl).trans
    (mul_le_mul_of_nonneg_left (lossDom hd s (div_nonneg hr hb.le)) hu.le)
  have h1 := h hb hb' hx z r cl hr hr'
  linarith only [he,h1,abs_sub_abs_le_abs_sub (raw x (flag z r cl)) (obs x a B (flag z r cl))]

lemma lossDegree (hd : 2 ≤ d) (p t : ℝ) : loss d (degree p) t = loss d (2*p) t := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  by_cases hp : 0 < p
  · rw [degree,expo,ite_eq_left hp,add_zero]
  have h1 : degree p < (d:ℝ)-1 := by unfold degree expo; rw [ite_eq_right hp];linarith
  simp only [loss,h1,show 2*p < (d:ℝ)-1 by linarith,ite_true]

omit [NeZero N] in
lemma rawSmall (x : Fin N → S d) (z : S d) (r : ℝ) (cl : Bool) :
    |raw x (flag z r cl)| ≤ N := by
  have h1 := Finset.sum_nonneg (s:=Finset.univ) fun i _ => flagNonneg z r cl (x i)
  have h2 := Finset.sum_le_sum (s:=Finset.univ) fun i _ => flagLe z r cl (x i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h2
  have h3 := integral_nonneg (μ:=sigma d) (flagNonneg z r cl)
  have h4 := integral_mono (flagInt z r cl) (integrable_const (1:ℝ)) (flagLe z r cl)
  rw [integral_const,probReal_univ,one_smul] at h4
  unfold raw
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) h3,
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) N)]

end CapSmooth
end

noncomputable section
namespace CapSmooth
open GeoLogCrit Filter Topology MeasureTheory CapScale
open scoped RealInnerProductSpace
variable {d N : ℕ} {p t u s m q a b r L V B M R c : ℝ}
variable {x : Fin N → S d} {i j : Fin N} {z : S d} {g : S d → ℝ}
variable {f : S d → S d → ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]
variable {η : ℝ} [NeZero N]
variable {cl : Bool}


lemma totalRaw (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ x : Fin N → S d, Opt (2*p) x →
      ∀ z r cl, 0 ≤ r → r ≤ 2 → |raw x (flag z r cl)| ≤ C * loss d (2*p) (r / naturalB d N) := by
  obtain ⟨k,h⟩ := makeParams hd hl hp
  obtain ⟨η,A,L,hη,hη',ha,hA,hL,hT⟩ := terminal h k rfl
  let M := (2:ℝ)^d * A
  have hm : 0 < M := mul_pos (by positivity) (zero_lt_one.trans_le ha)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(d:ℝ) - p)
  have ha' : (d:ℝ) < 2*(indexP p n-d) := by unfold indexP;linarith [h.hd']
  obtain ⟨U,hu,hh⟩ := diskFinal h n (by linarith [h.hd']) hm
  obtain ⟨C,hc,hc'⟩ := rawTotal hd ha' hu hm (degree p)
  refine ⟨max C (L*logCost),hc.trans_le (le_max_left _ _),?_⟩
  intro N hn x ho z r cl hr hr'
  have : NeZero N := ⟨by omega⟩
  have h0 := naturalPos d N
  rw [← lossDegree hd]
  have h1 := lossPos hd (degree p) (div_nonneg hr h0.le)
  rcases le_total L (N:ℝ) with hN|hN
  · obtain ⟨hback,B,hs,hb,hb'⟩ := hT hN ho
    have hb0 := hs.pos
    have hx := hh ho hback hs (hA.trans (mul_le_mul_of_nonneg_left hb hη.le))
      ((mul_le_of_le_one_left (countPos d N hb0).le hη').trans hb')
    apply (hc' hb0 hs.small hb' hx z r cl hr hr').trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) h1.le)
    exact mul_le_mul_of_nonneg_left (lossMono d (deg_nn _) (div_nonneg hr hb0.le)
      (div_le_div_of_nonneg_left hr h0 (naturalLower hd hb0 (ha.trans hb)))) hc.le
  have hl' : 0 ≤ L := by linarith
  apply (rawSmall x z r cl).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) h1.le)
  rw [mul_assoc]
  exact hN.trans (le_mul_of_one_le_right hl' (lossFloor hd _ (div_nonneg hr h0.le)))

lemma finalRaw (hd : 2 ≤ d) (hl : -2 < s) (hp : s < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ x : Fin N → S d, Opt s x →
      ∀ z r cl, 0 ≤ r → r ≤ 2 → |raw x (flag z r cl)| ≤ C * loss d s (r / naturalB d N) := by
  have h := totalRaw hd (show -1 < s / 2 by linarith) (by linarith)
  rw [show 2*(s / 2) = s by ring] at h
  exact h

end CapSmooth
end
