import Mathlib
import Conjectures.LanglandsBridges.PureStepCriticalFlags.Coordinates

/- Quadratic constraints from the extremal identity tested on root vectors. -/

noncomputable section
namespace CriticalE6
namespace PureCalc
variable {k : Type} [Field k]

variable [CharP k 2]

def component (c : ℤ → k) (q : k) (y d : D) : k :=
  get c (d-y) + if pack d = pack y then q * (y 1 : k) else 0

def double (c : ℤ → k) (q : k) (y z s : D) : k :=
  if norm s = 1 ∧ norm (z-s) = 1 then component c q y (z-s) else 0

def extra (c : ℤ → k) (q : k) (x y z r : D) : k :=
  if pack r = pack (-x) then (b x z : k) * component c q y z else double c q y z (x+r)

def weighted (F : D → k) (Q : k) (l s b r u a p t q w v j : k) :=
  l * (F (-θ)) +
  s * (F (-(![3,1,2,1,2,1] : D))) +
  b * (F (-(![2,1,2,1,1,0] : D)) + F (-(![2,1,1,0,2,1] : D)) + F (-(![2,1,1,1,1,1] : D))) +
  r * (F (-(![1,0,1,1,1,1] : D))) +
  u * (F (-(![1,0,1,0,1,0] : D)) + F (-(![1,0,1,1,0,0] : D)) + F (-(![1,0,0,0,1,1] : D))) +
  a * (F (e 1)) +
  p * (F (![1,1,1,0,1,0] : D) + F (![1,1,1,1,0,0] : D) + F (![1,1,0,0,1,1] : D)) +
  t * (F θ) + q * Q +
  w * (F (-pureR 1100) + F (-pureR 11)) +
  v * (F (-pureR 1000) + F (-pureR 100) + F (-pureR 10) + F (-pureR 1)) +
  j * (F (pureR 101010) + F (pureR 101100) + F (pureR 100011))

omit [CharP k 2] in
lemma cf_full_get (l s b r u a p t q w v j : k) (d : D) :
    cf d (full l s b r u a p t q w v j) = get (fs l s b r u a p t q w v j) d := by
  by_cases hd : root d
  · rw [get, ite_eq_left ((norm_root _).mpr hd), cf_full _ _ _ _ _ _ _ _ _ _ _ _ _ hd]
  · rw [get, ite_eq_right (mt (norm_root _).mp hd), cf_nonroot _ hd]

omit [CharP k 2] in
private lemma fcomponent (Y : M k) (q : k) (c : ℤ → k)
    (hc : ∀ d, cf d Y = get c d) (ht : Y.1 = q • (H θ : M k).1)
    (y : D) (hy : root y) (d : D) (hd : root d) :
    cf d (br (E y) Y) = component c q y d := by
  have hp : pair y Y = q * (y 1 : k) := by
    have hp' : pair y Y = pair y (q • H θ) := by simp only [pair_apply, Prod.smul_fst, ht]
    rw [hp', map_smul, pair_H, b_symm, b_theta, smul_eq_mul]
  rw [cf_br_E _ _ hd hy, hc, hp, component]
  simp only [root_eq hd hy]

omit [CharP k 2] in
private lemma fdouble (Y : M k) (q : k) (c : ℤ → k)
    (hc : ∀ d, cf d Y = get c d) (ht : Y.1 = q • (H θ : M k).1)
    (y z : D) (hy : root y) (hz : root z) (hy0 : cf (-y) Y = 0) (s : D) :
    cf z (br (E s) (br (E y) Y)) = double c q y z s := by
  by_cases hs : root s
  · rw [cf_br_E _ _ hz hs, pair_br_E _ _ hy, hy0, mul_zero, ite_self, add_zero]
    by_cases hd : root (z-s)
    · rw [double, ite_eq_left ⟨(norm_root _).mpr hs, (norm_root _).mpr hd⟩,
        fcomponent _ q c hc ht _ hy _ hd]
    · rw [double, ite_eq_right (fun h => hd ((norm_root _).mp h.2)), cf_nonroot _ hd]
  · rw [E_nonroot _ hs, map_zero, LinearMap.zero_apply, map_zero, double,
      ite_eq_right (fun h => hs ((norm_root _).mp h.1))]

omit [CharP k 2] in
private lemma qa (Y : M k) (q : k) (c : ℤ → k)
    (hc : ∀ d, cf d Y = get c d) (ht : Y.1 = q • (H θ : M k).1)
    (x y z : D) (hx : root x) (hy : root y) (hz : root z) (hy0 : cf (-y) Y = 0)
    (T : M k →ₗ[k] k) (hT : ∀ Z, T Z = cf z (br (br (E x) Z) (br (E y) Y)))
    (r : D) (hr : root r) : T (E r) = extra c q x y z r := by
  rw [hT, br_EE _ _ hx hr, extra]
  by_cases h : r = -x
  · rw [ite_eq_left h, ite_eq_left (congrArg pack h), diag_br _ _ hz,
      fcomponent _ q c hc ht _ hy _ hz]
  · rw [ite_eq_right h, ite_eq_right (mt (root_eq hr ((root_neg_iff _).mpr hx)).mpr h),
      fdouble _ q c hc ht _ _ hy hz hy0]

omit [CharP k 2] in
private lemma weighted_apply (T : M k →ₗ[k] k) (F : D → k) (Q : k)
    (he : ∀ d, root d → T (E d) = F d) (hh : T (H θ) = Q)
    (l s b r u a p t q w v j : k) :
    T (full l s b r u a p t q w v j) = weighted F Q l s b r u a p t q w v j := by
  simp only [full, shape, map_add, map_smul, smul_eq_mul, weighted, hh,
    he (-θ) ((norm_root _).mp (by decide)),
    he (-(![3,1,2,1,2,1] : D)) ((norm_root _).mp (by decide)),
    he (-(![2,1,2,1,1,0] : D)) ((norm_root _).mp (by decide)),
    he (-(![2,1,1,0,2,1] : D)) ((norm_root _).mp (by decide)),
    he (-(![2,1,1,1,1,1] : D)) ((norm_root _).mp (by decide)),
    he (-(![1,0,1,1,1,1] : D)) ((norm_root _).mp (by decide)),
    he (-(![1,0,1,0,1,0] : D)) ((norm_root _).mp (by decide)),
    he (-(![1,0,1,1,0,0] : D)) ((norm_root _).mp (by decide)),
    he (-(![1,0,0,0,1,1] : D)) ((norm_root _).mp (by decide)),
    he (e 1) ((norm_root _).mp (by decide)),
    he (![1,1,1,0,1,0] : D) ((norm_root _).mp (by decide)),
    he (![1,1,1,1,0,0] : D) ((norm_root _).mp (by decide)),
    he (![1,1,0,0,1,1] : D) ((norm_root _).mp (by decide)),
    he θ ((norm_root _).mp (by decide)),
    he (-pureR 1100) ((norm_root _).mp (by decide)),
    he (-pureR 11) ((norm_root _).mp (by decide)),
    he (-pureR 1000) ((norm_root _).mp (by decide)),
    he (-pureR 100) ((norm_root _).mp (by decide)),
    he (-pureR 10) ((norm_root _).mp (by decide)),
    he (-pureR 1) ((norm_root _).mp (by decide)),
    he (pureR 101010) ((norm_root _).mp (by decide)),
    he (pureR 101100) ((norm_root _).mp (by decide)),
    he (pureR 100011) ((norm_root _).mp (by decide))]

def criticalQ (Y : M k) : Prop :=
  ∀ x y : D, root x → root y → cf (-x) Y = 0 → cf (-y) Y = 0 →
    x + y ≠ 0 → cf (-(x+y)) Y = 0 → br (br (E x) Y) (br (E y) Y) = 0

lemma critOf (Y : M k) (L : M k →ₗ[k] k)
    (hl : ∀ d : D, root d → L (E d) = cf (-d) Y)
    (hx : ∀ x y : M k, br (br Y x) (br Y y) =
      L x • br Y y + L y • br Y x + L (br x y) • Y) :
    criticalQ Y := by
  intro x y h1 h2 h3 h4 h5 h6
  have h7 : L (br (E x) (E y)) = 0 := by
    rw [br_EE _ _ h1 h2, ite_eq_right (show y ≠ -x by intro he; exact h5 (by rw [he, add_neg_cancel]))]
    by_cases hxy : root (x+y)
    · rw [hl _ hxy, h6]
    · rw [E_nonroot _ hxy, map_zero]
  rw [br_comm (E x) Y, br_comm (E y) Y, hx, hl _ h1, hl _ h2, h3, h4, h7,
    zero_smul, zero_smul, zero_smul, zero_add, zero_add]

lemma quadTest (l s b r u a p t q w v j : k)
    (hy : criticalQ (full l s b r u a p t q w v j))
    (x y z : D) (hx : norm x = 1) (hr : norm y = 1) (hz : norm z = 1)
    (hne : pack x ≠ pack (-y))
    (h1 : get (fs l s b r u a p t q w v j) (-x) = 0)
    (h2 : get (fs l s b r u a p t q w v j) (-y) = 0)
    (h3 : get (fs l s b r u a p t q w v j) (-(x+y)) = 0) :
    let c := fs l s b r u a p t q w v j
    weighted (extra c q x y z) ((x 1 : k) * double c q y z x)
      l s b r u a p t q w v j = 0 := by
  let Y := full l s b r u a p t q w v j
  let c := fs l s b r u a p t q w v j
  have hc : ∀ d, cf d Y = get c d := cf_full_get _ _ _ _ _ _ _ _ _ _ _ _
  have ht : Y.1 = q • (H θ : M k).1 := by simp [Y, full, shape, E]
  replace hx := (norm_root _).mp hx
  replace hr := (norm_root _).mp hr
  replace hz := (norm_root _).mp hz
  have hy0 : cf (-y) Y = 0 := (hc _).trans h2
  let T := (cf z).comp ((br (br (E y) Y)).comp (br (E x)))
  have hT (Z : M k) : T Z = cf z (br (br (E x) Z) (br (E y) Y)) := by
    unfold T
    rw [LinearMap.comp_apply, LinearMap.comp_apply, br_comm (br (E y) Y)]
  have hH : T (H θ) = (x 1 : k) * double c q y z x := by
    rw [hT, br_EH _ _ hx, b_symm, b_theta, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, fdouble _ q c hc ht _ _ hr hz hy0]
  dsimp only
  rw [← weighted_apply T _ _ (qa Y q c hc ht _ _ _ hx hr hz hy0 T hT) hH]
  change T Y = 0
  rw [hT, hy _ _ hx hr ((hc _).trans h1) hy0
    (fun he => hne (congrArg pack (eq_neg_of_add_eq_zero_left he))) ((hc _).trans h3), map_zero]

end PureCalc
end CriticalE6
end

noncomputable section
namespace CriticalE6
namespace PureCalc
variable {k : Type} [Field k]

variable [CharP k 2]

private lemma eq_add_zero_char {a b : k} (h : a+b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

set_option maxHeartbeats 2000000 in
private lemma test_ww (l s b r u a p t q w v j : k)
    (hc : criticalQ (full l s b r u a p t q w v j)) : w = 0 := by
  let c := fs l s b r u a p t q w v j
  have h := quadTest l s b r u a p t q w v j hc
    (-pureR 101000) (-pureR 110010) (-pureR 212121) (by decide) (by decide) (by decide) (by decide)
    (fs_p101000 l s b r u a p t q w v j)
    (fs_p110010 l s b r u a p t q w v j)
    (fs_p211010 l s b r u a p t q w v j)
  change l * (0) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * (0 + 0 + 0) +
    t * (0) + q * (((0 : ℤ) : k) * 0) +
    w * (0 + (c (-1100) + 0)) +
    v * (0 + 0 + (0 + 0) + 0) +
    j * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_m1100] at h
  simpa [mul_comm] using h

set_option maxHeartbeats 2000000 in
private lemma test_vv (l s b r u a p t q w v j : k)
    (hc : criticalQ (full l s b r u a p t q w v j)) : v = 0 := by
  let c := fs l s b r u a p t q w v j
  have h := quadTest l s b r u a p t q w v j hc
    (-pureR 101110) (-pureR 110010) (-pureR 212121) (by decide) (by decide) (by decide) (by decide)
    (fs_p101110 l s b r u a p t q w v j)
    (fs_p110010 l s b r u a p t q w v j)
    (by rfl)
  change l * (0) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * (0 + 0 + 0) +
    t * (0) + q * (((0 : ℤ) : k) * (0 + 0)) +
    w * (0 + 0) +
    v * (0 + 0 + 0 + (c (-1000) + 0)) +
    j * (0 + (0 + 0) + 0) = 0 at h
  unfold c at h
  simp [fs_m1000] at h
  simpa [mul_comm] using h

set_option maxHeartbeats 2000000 in
private lemma test_jj (l s b r u a p t q w v j : k)
    (hc : criticalQ (full l s b r u a p t q w v j)) : j = 0 := by
  let c := fs l s b r u a p t q w v j
  have h := quadTest l s b r u a p t q w v j hc
    (-pureR 101111) (-pureR 212110) (-pureR 111111) (by decide) (by decide) (by decide) (by decide)
    (fs_p101111 l s b r u a p t q w v j)
    (fs_p212110 l s b r u a p t q w v j)
    (by rfl)
  change l * (0) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * (0 + 0 + 0) +
    t * (0) + q * (((0 : ℤ) : k) * (0 + 0)) +
    w * (0 + 0) +
    v * (0 + 0 + 0 + 0) +
    j * (0 + (c 101010 + 0) + (0 + 0)) = 0 at h
  unfold c at h
  simp [fs_p101010] at h
  simpa [mul_comm] using h

set_option maxHeartbeats 2000000 in
private lemma test_lr (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : l*r = 0 := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (pureR 111011) (pureR 211121) (-pureR 101100) (by decide) (by decide) (by decide) (by decide)
    (fs_m111011 l s b r u a p t q 0 0 0)
    (fs_m211121 l s b r u a p t q 0 0 0)
    (by rfl)
  change l * ((c (-101111) + 0)) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * (0 + 0 + 0) +
    t * (0) + q * (((1 : ℤ) : k) * (0 + 0)) +
    0 * (0 + 0) +
    0 * ((0 + 0) + 0 + 0 + (0 + 0)) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_m101111] at h
  simpa [mul_comm] using h

set_option maxHeartbeats 2000000 in
private lemma test_lu (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : l*u = b^2 := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (-pureR 1100) (pureR 211121) (-pureR 212111) (by decide) (by decide) (by decide) (by decide)
    (fs_p1100 l s b r u a p t q 0 0 0)
    (fs_m211121 l s b r u a p t q 0 0 0)
    (by rfl)
  change l * (0) +
    s * (0) +
    b * (0 + (c (-211111) + 0) + 0) +
    r * (0) +
    u * (0 + 0 + (c (-322121) + 0)) +
    a * (0) +
    p * (0 + 0 + 0) +
    t * (0) + q * (((0 : ℤ) : k) * (0 + 0)) +
    0 * (0 + 0) +
    0 * (0 + 0 + 0 + 0) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_m211111, fs_m322121] at h
  apply eq_add_zero_char
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
private lemma test_la (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : l*a = s*q + b*u := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (pureR 110000) (pureR 101011) (-pureR 101110) (by decide) (by decide) (by decide) (by decide)
    (fs_m110000 l s b r u a p t q 0 0 0)
    (fs_m101011 l s b r u a p t q 0 0 0)
    (fs_m211011 l s b r u a p t q 0 0 0)
  change l * ((c 10000 + 0)) +
    s * (0) +
    b * (0 + 0 + (c (-101010) + 0)) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * (0 + 0 + 0) +
    t * (0) + q * (((1 : ℤ) : k) * (c (-312121) + 0)) +
    0 * (0 + 0) +
    0 * (0 + 0 + 0 + 0) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_p10000, fs_m101010, fs_m312121] at h
  apply eq_add_zero_char
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
private lemma test_lp (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : l*p = b*q := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (-pureR 212121) (pureR 211121) (-pureR 212111) (by decide) (by decide) (by decide) (by decide)
    (fs_p212121 l s b r u a p t q 0 0 0)
    (fs_m211121 l s b r u a p t q 0 0 0)
    (fs_p1000 l s b r u a p t q 0 0 0)
  change l * (0) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * ((c (-322121) + 0) + 0 + 0) +
    t * (0) + q * (((-1 : ℤ) : k) * (c (-211111) + 0)) +
    0 * (0 + 0) +
    0 * (0 + 0 + 0 + 0) +
    0 * ((c (-312121) + 0) + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_m322121, fs_m211111, fs_m312121, CharTwo.neg_eq] at h
  apply eq_add_zero_char
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
private lemma test_lt (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : l*t = q^2 := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (-pureR 212121) (pureR 111011) (-pureR 101110) (by decide) (by decide) (by decide) (by decide)
    (fs_p212121 l s b r u a p t q 0 0 0)
    (fs_m111011 l s b r u a p t q 0 0 0)
    (fs_p101110 l s b r u a p t q 0 0 0)
  change l * (0) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * ((c (-111010) + 0) + 0 + 0) +
    t * ((c (-322121) + 0)) + q * (((-1 : ℤ) : k) * (0 + q * ((1 : ℤ) : k))) +
    0 * (0 + 0) +
    0 * (0 + 0 + 0 + 0) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_m111010, fs_m322121, CharTwo.neg_eq] at h
  apply eq_add_zero_char
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
private lemma test_sp (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : s*p + b*a = u^2 := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (-pureR 1100) (pureR 101011) (-pureR 101110) (by decide) (by decide) (by decide) (by decide)
    (fs_p1100 l s b r u a p t q 0 0 0)
    (fs_m101011 l s b r u a p t q 0 0 0)
    (by rfl)
  change l * (0) +
    s * (0) +
    b * (0 + (c 10000 + 0) + 0) +
    r * (0) +
    u * (0 + 0 + (c (-101010) + 0)) +
    a * (0) +
    p * (0 + (c (-312121) + 0) + 0) +
    t * (0) + q * (((0 : ℤ) : k) * (0 + 0)) +
    0 * (0 + 0) +
    0 * (0 + 0 + 0 + 0) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_p10000, fs_m101010, fs_m312121] at h
  apply eq_add_zero_char
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
private lemma test_st (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : s*t = u*p + a*q := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (-pureR 212121) (pureR 101011) (-pureR 101110) (by decide) (by decide) (by decide) (by decide)
    (fs_p212121 l s b r u a p t q 0 0 0)
    (fs_m101011 l s b r u a p t q 0 0 0)
    (fs_p111110 l s b r u a p t q 0 0 0)
  change l * (0) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * ((c (-101010) + 0) + 0 + 0) +
    t * ((c (-312121) + 0)) + q * (((-1 : ℤ) : k) * (c 10000 + 0)) +
    0 * (0 + 0) +
    0 * (0 + 0 + 0 + 0) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_m101010, fs_m312121, fs_p10000, CharTwo.neg_eq] at h
  apply eq_add_zero_char
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
private lemma test_ut (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : u*t = p^2 := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (-pureR 212121) (-pureR 111000) (-pureR 101011) (by decide) (by decide) (by decide) (by decide)
    (fs_p212121 l s b r u a p t q 0 0 0)
    (fs_p111000 l s b r u a p t q 0 0 0)
    (by rfl)
  change l * (0) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * ((c 111100 + 0) + 0 + 0) +
    t * ((c (-100011) + 0)) + q * (((-1 : ℤ) : k) * (0 + 0)) +
    0 * (0 + 0) +
    0 * (0 + 0 + 0 + 0) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_p111100, fs_m100011] at h
  apply eq_add_zero_char
  convert h using 1
  ring

set_option maxHeartbeats 2000000 in
private lemma test_ru (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : r*u = 0 := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (pureR 100010) (-pureR 110000) (-pureR 212111) (by decide) (by decide) (by decide) (by decide)
    (fs_m100010 l s b r u a p t q 0 0 0)
    (fs_p110000 l s b r u a p t q 0 0 0)
    (by rfl)
  change l * (0) +
    s * (0) +
    b * (0 + (0 + 0) + 0) +
    r * (0) +
    u * ((c (-101111) + 0) + 0 + (0 + 0)) +
    a * ((c (-212121) + 0)) +
    p * (0 + 0 + 0) +
    t * (0) + q * (((0 : ℤ) : k) * (0 + 0)) +
    0 * (0 + 0) +
    0 * (0 + 0 + 0 + 0) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_m101111, fs_m212121] at h
  exact mul_eq_zero.mpr h.symm

set_option maxHeartbeats 2000000 in
private lemma test_rp (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : r*p = 0 := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (-pureR 211110) (-pureR 111000) (-pureR 312121) (by decide) (by decide) (by decide) (by decide)
    (fs_p211110 l s b r u a p t q 0 0 0)
    (fs_p111000 l s b r u a p t q 0 0 0)
    (by rfl)
  change l * (0) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * (0 + (c (-101111) + 0) + 0) +
    t * (0) + q * (((-1 : ℤ) : k) * (0 + 0)) +
    0 * (0 + (c 10000 + 0)) +
    0 * ((0 + 0) + 0 + 0 + (0 + 0)) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_m101111, fs_p10000] at h
  exact mul_eq_zero.mpr h.symm

set_option maxHeartbeats 2000000 in
private lemma test_rt (l s b r u a p t q : k)
    (hc : criticalQ (full l s b r u a p t q 0 0 0)) : r*t = 0 := by
  let c := fs l s b r u a p t q 0 0 0
  have h := quadTest l s b r u a p t q 0 0 0 hc
    (-pureR 211110) (-pureR 111000) (-pureR 101100) (by decide) (by decide) (by decide) (by decide)
    (fs_p211110 l s b r u a p t q 0 0 0)
    (fs_p111000 l s b r u a p t q 0 0 0)
    (by rfl)
  change l * (0) +
    s * (0) +
    b * (0 + 0 + 0) +
    r * (0) +
    u * (0 + 0 + 0) +
    a * (0) +
    p * (0 + 0 + 0) +
    t * ((c (-101111) + 0)) + q * (((-1 : ℤ) : k) * (0 + 0)) +
    0 * (0 + 0) +
    0 * ((0 + 0) + 0 + 0 + (0 + 0)) +
    0 * (0 + 0 + 0) = 0 at h
  unfold c at h
  simp [fs_m101111] at h
  exact mul_eq_zero.mpr h.symm

lemma scalar_test (l s b r u a p t q w v j : k)
    (hc : criticalQ (full l s b r u a p t q w v j)) :
    w = 0 ∧ v = 0 ∧ j = 0 ∧ eqns l s b r u a p t q := by
  have hw := test_ww l s b r u a p t q w v j hc
  have hv := test_vv l s b r u a p t q w v j hc
  have hj := test_jj l s b r u a p t q w v j hc
  rw [hw, hv, hj] at hc
  exact ⟨hw, hv, hj, test_lr l s b r u a p t q hc,
    test_lu l s b r u a p t q hc,
    test_la l s b r u a p t q hc,
    test_lp l s b r u a p t q hc,
    test_lt l s b r u a p t q hc,
    test_sp l s b r u a p t q hc,
    test_st l s b r u a p t q hc,
    test_ut l s b r u a p t q hc,
    test_ru l s b r u a p t q hc,
    test_rp l s b r u a p t q hc,
    test_rt l s b r u a p t q hc⟩

end PureCalc
end CriticalE6
end

noncomputable section
namespace CriticalE6
open PureCalc

variable {k : Type} [Field k] [CharP k 2]

lemma lin_shape (Y : M k) (hy : lin Y) (L : M k →ₗ[k] k)
    (hl : ∀ d : D, root d → L (E d) = cf (-d) Y)
    (hx : ∀ x y : M k, br (br Y x) (br Y y) =
      L x • br Y y + L y • br Y x + L (br x y) • Y) :
    ∃ l s b r u a p t q : k, Y = shape l s b r u a p t q ∧ eqns l s b r u a p t q := by
  obtain ⟨l,s,b,r,u,a,p,t,q,w,v,j,he⟩ := lin_full Y hy
  have hc := critOf Y L hl hx
  rw [he] at hc
  obtain ⟨hw,hv,hj,heq⟩ := scalar_test l s b r u a p t q w v j hc
  rw [hw, hv, hj, full_zero] at he
  exact ⟨l,s,b,r,u,a,p,t,q,he,heq⟩

end CriticalE6
end
