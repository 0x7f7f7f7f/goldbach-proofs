import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Spectral
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.BridgeLemmas
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Frame
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Tripod
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Even

section
noncomputable section
namespace Arbor.Cubic

open BridgeLemmas ScalarMasterCubicG

variable {W : Type*} [Fintype W] [Nonempty W]

theorem abs_avg_bound (f : W → ℝ) :
    avg (fun x => |f x|) ≤ Real.sqrt (avg (fun x => f x ^ 2)) := by
  have h := dot_cauchy (fun x => |f x|) (fun _ => 1)
  rw [dot_one, dot_self, dot_self] at h
  simp only [sq_abs, one_pow, spe_avg_const, mul_one] at h
  exact Real.le_sqrt_of_sq_le h

theorem negpart_avg (f : W → ℝ) :
    2 * avg (fun x => max (-f x) 0) ≤ Real.sqrt (avg (fun x => f x ^ 2)) - avg f := by
  calc
    _ = avg (fun x => |f x|) - avg f := by
      rw [← spe_avg_sub, ← spe_avg_smul]
      apply spe_avg_congr
      intro x
      rcases le_total 0 (f x) with hp|hn
      · rw [abs_of_nonneg hp, max_eq_right (neg_nonpos.mpr hp)]; ring
      · rw [abs_of_nonpos hn, max_eq_left (neg_nonneg.mpr hn)]; ring
    _ ≤ _ := by linarith only [abs_avg_bound f]

theorem bump_cmp {y r : ℝ} (hy : y ≤ 69/100) :
    (max (r - 69/100) 0)^2 ≤ (r - y)^2 := by
  rcases le_total r (69/100) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),sq,zero_mul]
    exact sq_nonneg _
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2

def penalty (u v cU : ℝ) (L Q Y Y₀ : W → ℝ) (x : W) : ℝ :=
  u * max (-L x) 0 + v * (1/10 * Q x ^ 2 + cU * (Y x - Y₀ x)^2)

theorem average_penalty (u v cU : ℝ) (hu : 0 ≤ u) (L Q Y Y₀ : W → ℝ) :
    2 * avg (penalty u v cU L Q Y Y₀) ≤
      u * (Real.sqrt (avg (fun x => L x ^ 2)) - avg L) +
      v * (1/5 * avg (fun x => Q x ^ 2) + 2*cU*avg (fun x => (Y x - Y₀ x)^2)) := by
  unfold penalty
  simp only [spe_avg_add, spe_avg_smul]
  linarith only [mul_le_mul_of_nonneg_left (negpart_avg L) hu]

theorem from_affine {A : W → W → Prop} {f L Q Y Y₀ : W → ℝ} {u v cU m : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ cU) (hY : ∀ x, Y₀ x ≤ 69/100)
    (h : ∀ x, f x ≤ Real.exp m * (1 + L x + u * max (-L x) 0 +
        v * (1 / 10 * Q x ^ 2 + cU * (max (Y x - 69/100) 0)^2))) :
    Bound A f m L (-avg L - (u * (Real.sqrt (avg (fun x => L x ^ 2)) - avg L) +
      v * (1/5 * avg (fun x => Q x ^ 2) + 2*cU*avg (fun x => (Y x - Y₀ x)^2)))) := by
  refine bound_weaken (affine_bound (E := penalty u v cU L Q Y Y₀) ?_ ?_) ?_
  · intro x
    unfold penalty
    have hm := le_max_right (-L x) (0:ℝ)
    positivity
  · intro x
    refine le_trans (h x) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos m).le)
    unfold penalty
    rw [← add_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bump_cmp (r := Y x) (hY x)) hc)) hv)
  · linarith only [average_penalty u v cU hu L Q Y Y₀]

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic

open BridgeLemmas ScalarMasterCubicG

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}

theorem clip_template (sp : SpeSplit A (bias A)) (P R : ℝ → ℝ)
    (hP : ∀ z ∈ Set.Icc (0 : ℝ) (49/120), |P z| ≤ z)
    (hR : ∀ z ∈ Set.Icc (0 : ℝ) (49/120), |R z| ≤ 1)
    (x : W) : sp.pair P R x ≤ 69/100 := by
  have h0 := hP 0 (by constructor <;> norm_num)
  have heq : P 0 = 0 := abs_nonpos_iff.mp h0
  have hpt := sp.point_sq_pair P R heq x
  have he (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) (49/120)) :
      P z ^ 2 / z + R z ^ 2 ≤ 1+49/120 := by
    have hr := pow_le_pow_left₀ (abs_nonneg _) (hR z hz) 2
    rw [sq_abs, one_pow] at hr
    have hb : P z ^ 2 / z ≤ z := by
      rcases hz.1.eq_or_lt with h|h
      · simp [← h]
      rw [div_le_iff₀ h, ← sq]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hP z hz) 2
    linarith only [hb,hr,hz.2]
  have hs := hpt.trans (sp.moment_le_const he)
  rw [dot_self] at hs
  have hh : avg (fun x => bias A x ^ 2) ≤ 1/3 := skew_bias_sq_le A
  nlinarith only [hs,hh,sq_nonneg (sp.pair P R x - 69/100)]

def discount (ell : ℝ) : ℝ := Real.exp (-(3 / 5) * max (-ell) 0)

theorem discount_range (ell : ℝ) : 0 < discount ell ∧ discount ell ≤ 1 := by
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right _ _)

theorem weight_nn (tier : CubicGTier) (ell l : ℝ) : 0 ≤ tier.cU ell l := by
  cases tier <;> unfold CubicGTier.cU <;> split_ifs <;> norm_num

def price (I : (ℝ → ℝ) → ℝ) (ell cU : ℝ)
    (P B Qr Qi Yr Yi : ℝ → ℝ) : ℝ :=
  I B - ((1 - discount ell) * (Real.sqrt (I (fun z => P z ^ 2 + z * B z ^ 2)) + I B) +
    discount ell * (1/5 * I (fun z => Qr z ^ 2 + z * Qi z ^ 2) +
      2*cU*I (fun z => Yr z ^ 2 + z * Yi z ^ 2)))

theorem price_le (sp : SpeSplit A (bias A)) (ell cU : ℝ) (hc : 0 ≤ cU)
    (P B Qr Qi Yr Yi : ℝ → ℝ) :
    price sp.moment ell cU P B Qr Qi Yr Yi ≤ sp.moment B := by
  have hh := negpart_avg (sp.pair P B)
  rw [sp.avg_pair, sp.sq_pair, sub_neg_eq_add] at hh
  have hl : 0 ≤ 2 * avg (fun x => max (-sp.pair P B x) 0) :=
    mul_nonneg (by norm_num) (spe_avg_nn fun x => le_max_right _ _)
  have hs := hl.trans hh
  have hr (p b : ℝ → ℝ) : 0 ≤ sp.moment (fun z => p z ^ 2 + z * b z ^ 2) := by
    rw [← sp.sq_pair]
    exact spe_avg_nn fun _ => sq_nonneg _
  unfold price
  apply sub_le_self
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (discount_range _).2) hs)
    (mul_nonneg (discount_range _).1.le (add_nonneg (mul_nonneg (by norm_num) (hr _ _))
      (mul_nonneg (by positivity) (hr _ _))))

theorem fold_bound (sp : SpeSplit A (bias A)) {f L Q Y Y₀ : W → ℝ} {ell cU m : ℝ}
    {P B Qr Qi Yr Yi : ℝ → ℝ}
    (hc : 0 ≤ cU) (hY : ∀ x, Y₀ x ≤ 69/100)
    (hL : L = sp.pair P B) (hQ : Q = sp.pair Qr Qi)
    (hR : (fun x => Y x - Y₀ x) = sp.pair Yr Yi)
    (h : ∀ x, f x ≤ Real.exp m * (1 + L x + (1 - discount ell) * max (-L x) 0 +
        discount ell * (1 / 10 * Q x ^ 2 + cU * (max (Y x - 69/100) 0)^2))) :
    Bound A f m L (price sp.moment ell cU P B Qr Qi Yr Yi) := by
  have hf := from_affine (A := A) (sub_nonneg.mpr (discount_range ell).2)
    (discount_range ell).1.le hc hY h
  rw [hL, hQ, sp.avg_pair, neg_neg, sp.sq_pair, sp.sq_pair, sub_neg_eq_add] at hf
  have he : avg (fun x => (Y x - Y₀ x)^2) = sp.moment (fun z => Yr z ^ 2 + z * Yi z ^ 2) := by
    rw [← sp.sq_pair, ← hR]
  rw [he, ← hL] at hf
  exact hf

theorem product_le (tier : CubicGTier) {m₁ m₂ m₃ l₁ l₂ l₃ i j k f : ℝ}
    (hi : |i| ≤ 1-l₁) (hj : |j| ≤ 1-l₂) (hk : |k| ≤ 1-l₃)
    (hne : tier.AllowsNeg l₃)
    (hf : f ≤ (Real.exp m₁ * (1+i-l₁)) * (Real.exp m₂ * (1+j-l₂)) *
        (Real.exp m₃ * (1+k-l₃))) :
    let ell := (l₁ + l₂) / 2
    let T := (i + j) / 2
    let L := 2*T + k
    let Q := (5/2)*(k+7/5*T)
    let Y := T+k
    f ≤ Real.exp (cubicGParentM tier m₁ l₁ m₂ l₂ m₃ l₃) *
      (1 + L + (1 - discount ell) * max (-L) 0 +
        discount ell * (1 / 10 * Q ^ 2 + tier.cU ell l₃ * (max (Y - 69/100) 0)^2)) := by
  intro ell T L Q Y
  let m := cubicGParentM tier m₁ l₁ m₂ l₂ m₃ l₃
  have h := cubicG_three_child_product_bound tier (m_i := m₁) (m_j := m₂) (m_l := m₃)
    (abs_le.mp hi).1 (abs_le.mp hi).2 (abs_le.mp hj).1 (abs_le.mp hj).2 hne
    (abs_le.mp hk).1 (abs_le.mp hk).2
  have hQ : 1 / 10 * Q ^ 2 = 5 / 8 * (k + 7/5*T)^2 := by unfold Q; ring
  rw [hQ]
  refine hf.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Real.exp_pos m).le))
  simp only [← mul_assoc]
  rw [← Real.exp_add]
  rw [show ∀ x y : ℝ, x + (y - x) = y by intros; ring, Real.exp_add, Real.exp_add]
  ring

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic

open BridgeLemmas ScalarMasterCubicG

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}

def qr (P H : ℝ → ℝ) (z : ℝ) := 7/4 * P z + 3/4 * H z
def yr (P H : ℝ → ℝ) (z : ℝ) := (P z + H z)/2
def rel (P H R : ℝ → ℝ) (z : ℝ) := yr P H z - R z

omit [Nonempty W] in
theorem lin_evaluations (sp : SpeSplit A (bias A)) (P B G D : ℝ → ℝ)
    (U V : W → ℝ) (hl : ∀ x, 2 * U x + V x = sp.pair P B x)
    (hneg : V = sp.pair G D) :
    (fun x => (5/2) * (V x + 7/5 * U x)) = sp.pair (qr P G) (qr B D) ∧
    (fun x => U x + V x) = sp.pair (yr P G) (yr B D) := by
  constructor
  · unfold qr
    rw [sp.pair_add, sp.pair_smul, sp.pair_smul, ← hneg]
    funext x
    simp only [Pi.add_apply,Pi.smul_apply, smul_eq_mul, ← hl]
    ring
  · have hh (F G : ℝ → ℝ) : yr F G = (fun z => (1/2:ℝ) * (F z + G z)) := by
      funext z; unfold yr; ring
    rw [hh, hh B, sp.pair_smul, sp.pair_add, ← hneg]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hl]
    ring

def nodePrice (I : (ℝ → ℝ) → ℝ) (ell cU : ℝ)
    (P B G D Y₀ Y₁ : ℝ → ℝ) :=
  price I ell cU P B (qr P G) (qr B D) (rel P G Y₀) (rel B D Y₁)

theorem spectral_fold (sp : SpeSplit A (bias A)) (tier : CubicGTier)
    (P B G D Y₀ Y₁ : ℝ → ℝ)
    {m₁ m₂ m₃ l₁ l₂ l₃ : ℝ} {i j k f : W → ℝ}
    (ht₀ : ∀ z ∈ Set.Icc (0:ℝ) (49/120), |Y₀ z| ≤ z)
    (ht₁ : ∀ z ∈ Set.Icc (0:ℝ) (49/120), |Y₁ z| ≤ 1)
    (hi : ∀ x, |i x| ≤ 1-l₁) (hj : ∀ x, |j x| ≤ 1-l₂) (hk : ∀ x, |k x| ≤ 1-l₃)
    (hne : tier.AllowsNeg l₃)
    (hsum : ∀ x, i x + j x + k x = sp.pair P B x) (hneg : k = sp.pair G D)
    (hf : ∀ x, f x ≤ (Real.exp m₁ * (1+i x-l₁)) * (Real.exp m₂ * (1+j x-l₂)) *
        (Real.exp m₃ * (1+k x-l₃))) :
    let ell := (l₁ + l₂) / 2
    Bound A f (cubicGParentM tier m₁ l₁ m₂ l₂ m₃ l₃) (sp.pair P B)
      (nodePrice sp.moment ell (tier.cU ell l₃) P B G D Y₀ Y₁) := by
  intro ell
  let U := fun x => (i x + j x)/2
  have hl (x) : 2 * U x + k x = sp.pair P B x := by rw [← hsum]; dsimp [U]; ring
  obtain ⟨hQ,hY⟩ := lin_evaluations sp P B G D U k hl hneg
  refine fold_bound (L := sp.pair P B) (Y := fun x => U x + k x) sp (weight_nn tier ell l₃)
    (clip_template sp Y₀ Y₁ ht₀ ht₁) rfl hQ ?_ ?_
  · unfold rel
    rw [sp.pair_sub, ← hY]
    rfl
  · intro x
    rw [← hl]
    exact product_le tier (hi x) (hj x) (hk x) hne (hf x)

theorem three_prod {a b c r s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a ≤ r) (h2 : b ≤ s) (h3 : c ≤ t) : a * b * c ≤ r * s * t :=
  mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc
    (mul_nonneg (ha.trans h1) (hb.trans h2))

structure Triple {n : ℕ} (i j k : Fin n) : Prop where
  cover : Finset.univ = ({i,j,k} : Finset (Fin n))
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

variable {n : ℕ} {i j k : Fin n}

theorem Triple.sum (ht : Triple i j k) (f : Fin n → ℝ) :
    ∑ a, f a = f i + f j + f k := by
  rw [ht.cover]
  simp [ht.ij,ht.ik,ht.jk,add_assoc]

theorem Triple.prod (ht : Triple i j k) (f : Fin n → ℝ) :
    ∏ a, f a = f i * f j * f k := by
  rw [ht.cover]
  simp [ht.ij,ht.ik,ht.jk,mul_assoc]

theorem three_bound (sp : SpeSplit A (bias A)) (tier : CubicGTier)
    (s t : Fin n → Bool) (c : Fin n → Chart) (v : Entry) (Y₀ Y₁ : ℝ → ℝ)
    (ht : Triple i j k) (ha : v.a = Chart.row c s) (hb : v.b = Chart.col c t)
    (ht₀ : ∀ z ∈ Set.Icc (0:ℝ) (49/120), |Y₀ z| ≤ z)
    (ht₁ : ∀ z ∈ Set.Icc (0:ℝ) (49/120), |Y₁ z| ≤ 1)
    {m₁ m₂ m₃ l₁ l₂ l₃ : ℝ}
    (hi : Duo sp (c i) m₁ l₁) (hj : Duo sp (c j) m₂ l₂) (hk : Duo sp (c k) m₃ l₃)
    (hne : tier.AllowsNeg l₃) :
    let ell := (l₁ + l₂) / 2
    Bound A (msg (skew A) (Chart.node n s t c v).signed)
      (cubicGParentM tier m₁ l₁ m₂ l₂ m₃ l₃) (sp.pair v.a v.b)
      (nodePrice sp.moment ell (tier.cU ell l₃) v.a v.b
        ((c k).entry.first (s k)) ((c k).entry.second (t k)) Y₀ Y₁) := by
  intro ell
  refine spectral_fold sp tier _ _ _ _ Y₀ Y₁ ht₀ ht₁
    (fun x => (hi.out (s i) (t i) x).2.2) (fun x => (hj.out (s j) (t j) x).2.2)
    (fun x => (hk.out (s k) (t k) x).2.2) hne ?_ rfl ?_
  · intro x
    rw [ha, hb, ← Chart.outFun_sum, ht.sum]
  · intro x
    rw [Chart.input_prod, ht.prod]
    obtain ⟨a,b,_⟩ := hi.out (s i) (t i) x
    obtain ⟨d,e,_⟩ := hj.out (s j) (t j) x
    obtain ⟨f,g,_⟩ := hk.out (s k) (t k) x
    exact three_prod a d f b e g

theorem three_duo (sp : SpeSplit A (bias A)) (tier : CubicGTier)
    (s t : Fin n → Bool) (c : Fin n → Chart) (v : Entry) (Y₀ Y₁ : ℝ → ℝ)
    (ht : Triple i j k) (ha : v.a = Chart.row c s) (hb : v.b = Chart.col c t)
    (ht₀ : ∀ z ∈ Set.Icc (0:ℝ) (49/120), |Y₀ z| ≤ z)
    (ht₁ : ∀ z ∈ Set.Icc (0:ℝ) (49/120), |Y₁ z| ≤ 1)
    {m₁ m₂ m₃ l₁ l₂ l₃ : ℝ}
    (hi : Duo sp (c i) m₁ l₁) (hj : Duo sp (c j) m₂ l₂) (hk : Duo sp (c k) m₃ l₃)
    (hne : tier.AllowsNeg l₃) :
    let ell := (l₁ + l₂) / 2
    let lam := nodePrice sp.moment ell (tier.cU ell l₃) v.a v.b
        ((c k).entry.first (s k)) ((c k).entry.second (t k)) Y₀ Y₁
    Duo sp (Chart.node n s t c v) (cubicGParentM tier m₁ l₁ m₂ l₂ m₃ l₃) lam ∧
    lam ≤ sp.moment v.b := by
  intro ell lam
  refine ⟨⟨three_bound sp tier s t c v Y₀ Y₁ ht ha hb ht₀ ht₁ hi hj hk hne, ?_⟩,
    price_le sp ell _ (weight_nn _ _ _) _ _ _ _ _ _⟩
  have h := three_bound sp.opposite tier s t c v Y₀ Y₁ ht ha hb ht₀ ht₁
    hi.swap hj.swap hk.swap hne
  have same : sp.opposite.moment = sp.moment := funext sp.opposite_moment
  dsimp only at h
  rw [same] at h
  exact h

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic
open BridgeLemmas Fund

def tr (v r : Entry) (z : ℝ) := (Jet.line v.a z - 1 + z*r.x z)/2

def ti (v r : Entry) (t : Bool) (z : ℝ) :=
  (v.x z + bandSign t * Jet.line r.a z)/2

def output (I : (ℝ → ℝ) → ℝ) (ell cU : ℝ) (v r : Entry) (t : Bool) :=
  nodePrice I ell cU v.a v.b (r.first false) (r.second t) (tr v r) (ti v r t)

def energy (v : Entry) (z : ℝ) := v.a z ^ 2 + z * (v.b z)^2

def expense (v r : Entry) (t : Bool) (cU z : ℝ) :=
  1/5 * ((qr v.a (r.first false) z)^2 + z * (qr v.b (r.second t) z)^2) +
    2 * cU * ((rel v.a (r.first false) (tr v r) z)^2 +
       z * (rel v.b (r.second t) (ti v r t) z)^2) - v.b z

theorem template_r {v r : Entry} (hv : Chart.cond v) (ha : v.a 0 = 1) (hr : Chart.cond r)
    (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (49/120)) : |tr v r z| ≤ z := by
  have hx : 0 ≤ r.x z ∧ r.x z ≤ 1 := Budget.line_range hr.2 hz
  have hlo := hv.1.slope_lower
  have hhi := hv.1.slope_upper
  rw [ha] at hlo hhi
  unfold tr Jet.line
  rw [ha,abs_le]
  constructor <;> linarith only [mul_nonneg hz.1 hx.1,mul_le_mul_of_nonneg_left hx.2 hz.1,
    mul_le_mul_of_nonneg_left hlo hz.1, mul_le_mul_of_nonneg_left hhi hz.1, hz.1]

theorem template_i {v r : Entry} (hv : Chart.cond v) (hr : Chart.cond r) (t : Bool)
    (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (49/120)) : |ti v r t z| ≤ 1 := by
  have hx : 0 ≤ v.x z ∧ v.x z ≤ 1 := Budget.line_range hv.2 hz
  have hA := Budget.line_range hr.1 hz
  cases t <;> simp [ti, bandSign, abs_le] <;> constructor <;>
    linarith only [hx.1,hx.2,hA.1,hA.2]

theorem expense_eq (v r : Entry) (t : Bool) (cU θ z : ℝ) :
    θ * expense v r t cU z =
      HighRow.vCost z θ cU (bandSign t * r.a 0) (v.x z) (v.e z) (v.a z - 1) (v.F z)
        (r.x z) (r.e z) (bandSign t * (r.a z - r.a 0)) (bandSign t * r.F z) := by
  have hm : bandSign false = -1 := rfl
  unfold expense HighRow.vCost qr rel yr tr ti Entry.first Entry.second Entry.F Entry.e
  rw [hm]
  ring

theorem expense_mono {v r : Entry} {t : Bool} {c₁ c₂ θ z : ℝ} (hz : 0 ≤ z)
    (hθ : 0 ≤ θ) (hc : c₁ ≤ c₂) :
    θ * expense v r t c₁ z ≤ θ * expense v r t c₂ z := by
  apply mul_le_mul_of_nonneg_left _ hθ
  unfold expense
  apply sub_le_sub_left_or
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)
where
  sub_le_sub_left_or {a b c d : ℝ} (h : b ≤ c) : a + b - d ≤ a + c - d := by linarith

variable {W : Type*} [Fintype W] {A : W → W → Prop}

theorem output_eq (sp : SpeSplit A (bias A)) (ell cU : ℝ) (v r : Entry) (t : Bool) :
    -output sp.moment ell cU v r t =
    (1-discount ell)*Real.sqrt (sp.moment (energy v)) +
    discount ell * sp.moment (expense v r t cU) := by
  unfold output nodePrice price expense energy
  conv_rhs => rhs; rhs; rw [sp.moment_sub, sp.moment_add, sp.moment_smul, sp.moment_smul]
  ring

variable [Nonempty W] {n : ℕ} {i j k : Fin n}

theorem transmit (sp : SpeSplit A (bias A)) (tier : CubicGTier)
    (s t : Fin n → Bool) (c : Fin n → Chart) (v : Entry)
    (ht : Triple i j k) (ha : v.a = Chart.row c s) (hb : v.b = Chart.col c t)
    (hv : Chart.cond v) (h1 : v.a 0 = 1) (hr : Chart.cond (c k).entry) (hs : s k = false)
    {m₁ m₂ m₃ l₁ l₂ l₃ : ℝ}
    (hi : Duo sp (c i) m₁ l₁) (hj : Duo sp (c j) m₂ l₂) (hk : Duo sp (c k) m₃ l₃)
    (hne : tier.AllowsNeg l₃) :
    let ell := (l₁ + l₂) / 2
    let lam := output sp.moment ell (tier.cU ell l₃) v (c k).entry (t k)
    Duo sp (Chart.node n s t c v) (cubicGParentM tier m₁ l₁ m₂ l₂ m₃ l₃) lam ∧
    lam ≤ sp.moment v.b := by
  intro ell lam
  have h := three_duo sp tier s t c v _ _ ht ha hb (template_r hv h1 hr)
    (template_i hv hr (t k)) hi hj hk hne
  dsimp only at h
  rw [hs] at h
  exact h

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic

open Fund HighRow GlobalTree

variable {W : Type*} [Fintype W] {A : W → W → Prop}

theorem discount_lower (ell : ℝ) :
    (1 - discount ell) * (169 / 120) ≤ 169 / 200 * max (-ell) 0 := by
  unfold discount
  linarith only [Real.add_one_le_exp (-(3/5) * max (-ell) 0)]

theorem sq_young {θ t E : ℝ} (ht : 0 < t) (he : 0 ≤ E) :
    θ * Real.sqrt E ≤ t * E + θ^2/(4*t) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*t)]
  have h := sq_nonneg (2*t*Real.sqrt E - θ)
  rw [show (2*t*Real.sqrt E-θ)^2 = 4*t^2*(Real.sqrt E)^2-4*t*θ*Real.sqrt E+θ^2 by ring,
    Real.sq_sqrt he] at h
  linarith only [h]

theorem integrate_v (sp : SpeSplit A (bias A)) {θ : ℝ}
    {exp spent bank cred : ℝ → ℝ}
    (h : ∀ z, 0 < z → z ≤ q → θ * exp z + spent z ≤ bank z + cred z) :
    θ * sp.moment exp + sp.moment spent ≤ sp.moment bank + sp.moment cred := by
  rw [← sp.moment_smul, ← sp.moment_add, ← sp.moment_add]
  exact moment_mono_pos sp h

theorem integrate_u [Nonempty W] (sp : SpeSplit A (bias A)) {θ t : ℝ}
    {v : Entry} {spent bank cred : ℝ → ℝ} (ht : 0 < t) (hθ : θ^2/(4*t) ≤ 169/120)
    (h : ∀ z, 0 < z → z ≤ q →
      t * energy v z + spent z ≤ bank z + cred z + 3*(169/120 - θ^2/(4*t))) :
    θ * Real.sqrt (sp.moment (energy v)) + sp.moment spent ≤
      sp.moment bank + sp.moment cred + 169/120 := by
  have he : 0 ≤ sp.moment (energy v) := by
    apply moment_nonneg_pos
    intro z hz _
    unfold energy
    positivity
  have hu := integrate_v (exp := energy v) (spent := spent) (bank := bank)
    (cred := fun z => cred z + 3*(169/120 - θ^2/(4*t))) (θ := t) sp
    (fun z hz hzq => by rw [← add_assoc]; exact h z hz hzq)
  rw [sp.moment_add cred, sp.moment_const] at hu
  have hm : dot (bias A) (bias A) ≤ 1/3 := by
    rw [dot_self]
    exact skew_bias_sq_le A
  have hq := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (sub_nonneg.mpr hθ))
  linarith only [sq_young (θ := θ) ht he,hu,hq]

theorem blend {A B Z Y δ ell : ℝ}
    (hU : ell < 0 → A + Z ≤ Y + 169/120)
    (hV : B + Z ≤ Y)
    (hδ : δ = discount ell) :
    (1-δ)*A + δ*B + Z ≤ Y + 169/200 * max (-ell) 0 := by
  subst δ
  rcases lt_or_ge ell 0 with h|h
  · have hd := discount_range ell
    linarith only [mul_le_mul_of_nonneg_left (hU h) (sub_nonneg.mpr hd.2),
      mul_le_mul_of_nonneg_left hV hd.1.le, discount_lower ell]
  · simpa only [discount, max_eq_right (neg_nonpos.mpr h), mul_zero, Real.exp_zero,
      sub_self, zero_mul, zero_add, one_mul, add_zero] using hV

theorem balance [Nonempty W] (sp : SpeSplit A (bias A))
    {v r : Entry} {t : Bool} {ell cU θ τ m cap : ℝ}
    {spent bank cred : ℝ → ℝ} (ht : 0 < τ) (hθ : θ^2/(4*τ) ≤ 169/120)
    (hU : ell < 0 → ∀ z, 0 < z → z ≤ q →
      τ * energy v z + spent z ≤ bank z + cred z + 3*(169/120 - θ^2/(4*τ)))
    (hV : ∀ z, 0 < z → z ≤ q →
      θ * expense v r t cU z + spent z ≤ bank z + cred z)
    (hpay : m + sp.moment cred + 169/200 * max (-ell) 0 ≤ cap) :
    Pay sp m (output sp.moment ell cU v r t) (cap + sp.moment bank) θ spent := by
  have hb := blend (A := θ * Real.sqrt (sp.moment (energy v))) (ell := ell)
    (fun h => integrate_u sp ht hθ (hU h)) (integrate_v sp hV) rfl
  unfold Pay
  have he := output_eq sp ell cU v r t
  linarith only [congrArg (fun x => θ*x) he,hb,hpay]

theorem tier_sq {θ d t : ℝ} (h : Tier θ d t) :
    0 < t ∧ θ^2/(4*t) ≤ 169/120 ∧ 0 ≤ θ := by
  rcases h with ⟨h0,h1,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have hu := pow_le_pow_left₀ (by linarith : 0 ≤ θ) h1 2
    exact ⟨by norm_num,by linarith,by linarith⟩
  · norm_num

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic

open Fund HighRow GlobalTree

def target (v : Entry) (θ d z : ℝ) :=
  spent z θ d (-v.d) (v.x z) (v.e z) (v.a z - 1) (v.F z)

def supply (v i j k : Entry) (χ s z : ℝ) :=
  bank z χ s (v.x z) (v.e z) (v.a z - 1) (v.F z) (k.x z) (i.x z + j.x z) (k.e z)

def useV (v i j k : Entry) (t : Bool) (cW a z : ℝ) :=
  vCred cW a (v.x z) (v.e z) (k.x z) (i.x z + j.x z) (k.e z)
    (bandSign t * (k.a z - k.a 0)) (bandSign t * k.F z)

def pays (θ : ℝ) (v i j k : Entry) (t : Bool) (d χ s cU cW a z : ℝ) :=
  VGoal z θ d χ s (-v.d) (v.x z) (v.e z) (v.a z-1) (v.F z)
    (k.x z) (i.x z+j.x z) (k.e z) (bandSign t * (k.a z-k.a 0))
    (bandSign t * k.F z) (bandSign t * k.a 0) cU cW a

structure Pattern (v i j k : Entry) (t : Bool)
    (n χ s cU a : ℝ) (cW : ℝ → ℝ) : Prop where
  vb : v.b 0 = 1
  slope : 0 ≤ -v.d ∧ -v.d ≤ 2
  ch : 1 ≤ χ
  se : 0 ≤ s
  domain : ∀ z, 0 < z → z ≤ q →
    HighRow.Shape z n (k.x z) (i.x z+j.x z) (v.a z-1) (v.F z)
  kind : ∀ z, 0 < z → z ≤ q →
    Kind z n (bandSign t * k.a 0) χ s cU (cW z) a (k.x z) (k.e z)
      (bandSign t * (k.a z-k.a 0)) (bandSign t * k.F z)

def VRule : Prop :=
  ∀ {z n X W R F E δ x e θ d τ χ s N f a₀ cU cW a : ℝ},
    HighRow.Shape z n X W R F → Tier θ d τ → 0 ≤ δ → δ ≤ 2 → x = 1-z*δ →
    Kind z n a₀ χ s cU cW a X E N f → VGoal z θ d χ s δ x e R F X W E N f a₀ cU cW a

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {v i j k : Entry} {t : Bool} {n χ s cU a : ℝ} {cW : ℝ → ℝ}

theorem Pattern.xform (h : Pattern v i j k t n χ s cU a cW) (z : ℝ) :
    v.x z = 1-z*(-v.d) := by
  unfold Entry.x Jet.line Entry.d
  rw [h.vb]
  ring

theorem Pattern.upay (h : Pattern v i j k t n χ s cU a cW)
    {θ d τ z : ℝ} (ht : Tier θ d τ) (hz : 0 < z) (hu : z ≤ q) :
    τ * energy v z + target v θ d z ≤ supply v i j k χ s z +
      (21/50 * (i.x z + j.x z) + 9/40*k.x z) + 3*(169/120 - θ^2/(4*τ)) := by
  have hl := row_u (e := v.e z) (E := k.e z) (h.domain z hz hu) ht
    h.slope.1 h.slope.2 (h.xform z) h.ch h.se
  unfold UGoal uCost uCred at hl
  rw [show 1+(v.a z-1) = v.a z by ring, show v.x z+v.e z = v.b z by unfold Entry.e;ring] at hl
  unfold energy target supply
  rw [add_assoc _ (21/50 * _ + _)]
  exact hl

theorem Pattern.vpay (h : Pattern v i j k t n χ s cU a cW) (hv : VRule)
    {θ d τ z u : ℝ} (ht : Tier θ d τ) (hz : 0 < z) (hu : z ≤ q) (hc : u ≤ cU) :
    θ * expense v k t u z + target v θ d z ≤ supply v i j k χ s z +
      useV v i j k t (cW z) a z := by
  have hl := hv (e := v.e z) (h.domain z hz hu) ht h.slope.1 h.slope.2 (h.xform z)
    (h.kind z hz hu)
  have ho := expense_mono (v := v) (r := k) (t := t) hz.le (tier_sq ht).2.2 hc
  apply le_trans (add_le_add_left ho _)
  rw [expense_eq]
  exact hl

structure Credit (v i j k : Entry) (t : Bool) (cW : ℝ → ℝ) (a ell : ℝ)
    (cred : ℝ → ℝ) : Prop where
  u : ell < 0 → ∀ z, 0 < z → z ≤ q →
    21/50*(i.x z+j.x z)+9/40*k.x z ≤ cred z
  vbound : ∀ z, 0 < z → z ≤ q → useV v i j k t (cW z) a z ≤ cred z

theorem Pattern.offer [Nonempty W] (h : Pattern v i j k t n χ s cU a cW) (hv : VRule)
    {m cap θ d τ ell u : ℝ} {cred bank' : ℝ → ℝ}
    (ht : Tier θ d τ) (hc : u ≤ cU) (hd : Credit v i j k t cW a ell cred)
    (hb : ∀ z, 0 < z → z ≤ q → supply v i j k χ s z ≤ bank' z)
    (hm : m + sp.moment cred + 169/200 * max (-ell) 0 ≤ cap) :
    Pay sp m (output sp.moment ell u v k t) (cap + sp.moment bank') θ (target v θ d) := by
  refine balance sp (tier_sq ht).1 (tier_sq ht).2.1 ?_ ?_ hm
  · intro hn z hz hu
    exact (h.upay ht hz hu).trans
      (add_le_add_left (add_le_add (hb z hz hu) (hd.u hn z hz hu)) _)
  · intro z hz hu
    exact (h.vpay hv ht hz hu hc).trans (add_le_add (hb z hz hu) (hd.vbound z hz hu))

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic

open Fund HighRow

structure Angles (v i j k : Entry) : Prop where
  cv : Chart.cond v
  ci : Chart.cond i
  cj : Chart.cond j
  ck : Chart.cond k
  va : v.a 0 = 1
  vb : v.b 0 = 1
  row : ∀ z, v.a z - 1 = -z*(i.b z + j.b z - k.b z)

variable {v i j k : Entry} {z n : ℝ}

def Width (j : Entry) (n : ℝ) : Prop := (n = 1 ∧ j.b = fun _ => 0) ∨ n = 2

theorem Angles.upper (h : Angles v i j k) (hn : Width j n) {z : ℝ} (hz : 0 ≤ z)
    (hu : z ≤ q) : 0 ≤ i.x z + j.x z ∧ i.x z + j.x z ≤ n := by
  have hi : 0 ≤ i.x z ∧ i.x z ≤ 1 := Budget.line_range h.ci.2 ⟨hz,hu⟩
  have hj : 0 ≤ j.x z ∧ j.x z ≤ 1 := Budget.line_range h.cj.2 ⟨hz,hu⟩
  refine ⟨add_nonneg hi.1 hj.1,?_⟩
  rcases hn with ⟨rfl,hj0⟩|rfl
  · have h0 : j.x z = 0 := by simp [Entry.x, Jet.line, Jet.slope, hj0]
    rw [h0, add_zero]; exact hi.2
  · linarith only [hi.2,hj.2]

theorem Angles.slope (h : Angles v i j k) :
    Jet.slope v.a = -(i.b q+j.b q-k.b q) := by
  unfold Jet.slope
  rw [h.va, h.row, div_eq_iff Jet.q_pos.ne']
  change -q * (i.b q+j.b q-k.b q) = -(i.b q+j.b q-k.b q) * q
  ring

theorem Angles.ends (h : Angles v i j k) (hn : Width j n) :
    0 ≤ i.b q+j.b q-k.b q ∧ i.b q+j.b q-k.b q ≤ n := by
  have he := h.cv.1.slope_upper
  rw [h.va,h.slope] at he
  refine ⟨by linarith only [he],?_⟩
  have hi := h.ci.2.2.2.2.1
  have hj := h.cj.2.2.2.2.1
  have hk := h.ck.2.2.2.1
  change i.b q ≤ 1 at hi
  change j.b q ≤ 1 at hj
  change 0 ≤ k.b q at hk
  rcases hn with ⟨rfl,h0⟩|rfl
  · rw [h0]; linarith only [hi,hk]
  · linarith only [hi,hj,hk]

theorem angle_line (v : Entry) (z : ℝ) :
    v.x z = (1-z/q)*v.b 0 + z/q*v.b q := by
  unfold Entry.x Jet.line Jet.slope
  change v.b 0 + z * ((v.b q - v.b 0) / q) = _
  ring

theorem Angles.gap (h : Angles v i j k) (hn : Width j n)
    (hz : 0 < z) (hu : z ≤ q) (hw : i.x z + j.x z < k.x z) :
    1 - 2*z ≤ k.x z ∧ k.x z ≤ 1-(1/q-n)*z ∧ k.x z-(i.x z+j.x z) ≤ 1-z/q := by
  have hh : 0 ≤ z / q := div_nonneg hz.le q_pos.le
  have hl := mul_nonneg hh (h.ends hn).1
  have hx := sub_nonneg.mpr ((div_le_one q_pos).mpr hu)
  have he : i.x z + j.x z - k.x z =
      (1-z/q)*(i.b 0 + j.b 0 - k.b 0) + z/q*(i.b q+j.b q-k.b q) := by
    rw [angle_line i,angle_line j,angle_line k]
    ring
  have hbit : i.b 0 + j.b 0 - k.b 0 < 0 := by
    by_contra! hpos
    linarith only [hw,he,hl,mul_nonneg hx hpos]
  have hb : i.b 0 = 0 ∧ j.b 0 = 0 ∧ k.b 0 = 1 := by
    rcases h.ci.2.2.1 with hi|hi <;> rcases h.cj.2.2.1 with hj|hj <;>
      rcases h.ck.2.2.1 with hk|hk <;> norm_num [hi,hj,hk] at hbit
    exact ⟨hi,hj,hk⟩
  have hs := h.ck.2.slope_lower
  rw [hb.2.2] at hs
  have ha : 1-2*z ≤ k.x z := by
    unfold Entry.x Jet.line
    rw [hb.2.2]
    linarith only [mul_le_mul_of_nonneg_left hs hz.le]
  have hd : k.b q ≤ n*q := by
    have hi := h.ci.2.slope_upper
    have hj := h.cj.2.slope_upper
    rw [hb.1] at hi
    rw [hb.2.1] at hj
    unfold Jet.slope at hi hj
    rw [hb.1, div_le_iff₀ Jet.q_pos] at hi
    rw [hb.2.1, div_le_iff₀ Jet.q_pos] at hj
    have he' := (h.ends hn).1
    unfold q at *
    norm_num [Jet.q] at hi hj
    rcases hn with ⟨rfl,hj0⟩|rfl
    · rw [hj0] at he'; linarith only [he',hi]
    · linarith only [he',hi,hj]
  rw [hb.1,hb.2.1,hb.2.2] at he
  refine ⟨ha,?_,by linarith only [he,hl]⟩
  rw [angle_line, hb.2.2]
  have hq : q ≠ 0 := q_pos.ne'
  have eq : z/q*(n*q) = z*n := by field_simp
  have hdiv : z/q = 1/q*z := by ring
  linarith only [mul_le_mul_of_nonneg_left hd hh,eq,hdiv]

theorem Angles.shape (h : Angles v i j k) (hn : Width j n)
    (hz : 0 < z) (hu : z ≤ q) :
    HighRow.Shape z n (k.x z) (i.x z+j.x z) (v.a z-1) (v.F z) := by
  have hk : 0 ≤ k.x z ∧ k.x z ≤ 1 := Budget.line_range h.ck.2 ⟨hz.le,hu⟩
  have hw := h.upper hn hz.le hu
  refine ⟨hz,hu,hn.imp_left And.left,hk.1,hk.2,hw.1,hw.2,?_,?_,h.gap hn hz hu⟩
  · unfold Entry.F Jet.line
    rw [h.va,h.slope]
    linarith only [mul_nonneg hz.le (h.ends hn).1]
  · unfold Entry.F Jet.line
    rw [h.va,h.slope]
    linarith only [mul_le_mul_of_nonneg_left (h.ends hn).2 hz.le]

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic

open Fund HighRow

theorem g_funded (v : Entry) {z : ℝ} (_hz : 0 ≤ z) (hu : z ≤ q) (hv : Chart.cond v) :
    beta z * z * |v.e z| ≤ v.G z := by
  have hb : 0 ≤ v.b 0 := by rcases hv.2.2.1 with h|h <;> linarith only [h]
  have he : 0 ≤ Fund.eps z := mul_nonneg
    (sub_nonneg.mpr ((div_le_one q_pos).mpr hu)) (le_max_left _ _)
  exact le_add_of_nonneg_right (mul_nonneg he hb)

theorem Angles.transfer {v i j k : Entry} (h : Angles v i j k)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ q) :
    beta z * (|v.a z - 1 - z*k.e z + z * (i.x z+j.x z-k.x z)| + z*|k.e z|) ≤
      i.G z + j.G z + k.G z := by
  have eq : v.a z - 1 - z*k.e z + z*(i.x z+j.x z-k.x z) = -(z*(i.e z+j.e z)) := by
    rw [h.row]
    unfold Entry.e
    ring
  rw [eq,abs_neg,abs_mul,abs_of_nonneg hz]
  have hb := mul_nonneg (beta_pos hz).le hz
  linarith only [mul_le_mul_of_nonneg_left (abs_add_le (i.e z) (j.e z)) hb,
    g_funded i hz hu h.ci, g_funded j hz hu h.cj, g_funded k hz hu h.ck]

theorem k_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ K z :=
  le_trans (by positivity : 0 ≤ (2:ℝ)/3 + 1/(12*z)) (le_max_left _ _)

variable {n : ℕ} {i j k : Fin n}

theorem charge {v : Entry} {u : Fin n → Chart} (s t : Fin n → Bool)
    (ht : Triple i j k) (h : Angles v (u i).entry (u j).entry (u k).entry)
    {ω χ r χ' : ℝ} (hω : 20/9 ≤ ω) (hχ : χ ≤ χ')
    (hr : 1+r ≤ (u i).act + (u j).act + (u k).act - (Chart.node n s t u v).act)
    (z : ℝ) (hz : 0 < z) (hu : z ≤ q) :
    supply v (u i).entry (u j).entry (u k).entry χ r z ≤
       (Chart.node n s t u v).charge χ' ω z := by
  unfold supply bank
  rw [Chart.charge, ht.sum, ht.sum (fun i => (u i).act)]
  have he : v.M z = Fund.M z 1 (v.x z) (v.e z) := by unfold Entry.M;rw [h.vb]
  rw [he]
  have hl : 0 ≤ Fund.C z := le_trans (by norm_num) (C_lower hz.le)
  have hs := mul_le_mul_of_nonneg_left hr hl
  have hb := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hχ (sq_nonneg (v.e z)))
      (mul_le_mul_of_nonneg_right hω (sq_nonneg (v.F z)))) (k_nn hz.le)
  linarith only [hs,hb,h.transfer hz.le hu]

theorem angles_of_three {v : Entry} {c : Fin n → Chart}
    {s : Fin n → Bool} (ht : Triple i j k) (hv : Chart.cond v)
    (hc : ∀ a, Chart.cond (c a).entry) (hb : v.b 0 = 1)
    (ha : v.a = Chart.row c s) (hi : s i = true) (hj : s j = true) (hk : s k = false) :
    Angles v (c i).entry (c j).entry (c k).entry := by
  have row (z : ℝ) : v.a z-1 = -z*((c i).entry.b z + (c j).entry.b z - (c k).entry.b z) := by
    rw [ha, Chart.row, ht.sum, hi, hj, hk]
    simp only [bandSign, ↓reduceIte, Bool.false_eq_true]
    ring
  exact ⟨hv,hc i,hc j,hc k,by linarith only [row 0],hb,row⟩

end Arbor.Cubic
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.Cubic
open GlobalTree OrientSign

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ} {i j k : Fin n}

structure Stub (p : Chart) : Prop where
  inactive : ¬p.shape.Active
  shape : p.shape = Shape.tip.single
  a : p.entry.a = (fun _ => 1)
  b : p.entry.b = (fun _ => 0)

theorem Stub.x {p : Chart} (h : Stub p) (z : ℝ) : p.entry.x z = 0 := by
  simp [Entry.x,Jet.line,Jet.slope,h.b]

theorem Stub.e {p : Chart} (h : Stub p) (z : ℝ) : p.entry.e z = 0 := by
  rw [Entry.e,h.x,h.b,sub_zero]

theorem Stub.F {p : Chart} (h : Stub p) (z : ℝ) : p.entry.F z = 0 := by
  simp [Entry.F,Jet.line,Jet.slope,h.a]

theorem Stub.J {p : Chart} (h : Stub p) (z : ℝ) : p.entry.J z = 0 := by
  simp [Entry.J,h.a]

inductive Tag (r : Frame n) (i j k : Fin n) : Prop where
  | oneNeg (ai : (r.kids i).entry.a 0 = 0) (aj : (r.kids j).entry.a 0 = 0)
      (ak : (r.kids k).entry.a 0 = 1) (tk : r.t k = true) (chi : 67/50 ≤ r.χ)
  | onePos (ai : (r.kids i).entry.a 0 = 1) (aj : (r.kids j).entry.a 0 = 0)
      (ak : (r.kids k).entry.a 0 = 0) (ti : r.t i = true) (chi : 67/50 ≤ r.χ)
  | allHigh (ai : (r.kids i).entry.a 0 = 1) (aj : (r.kids j).entry.a 0 = 1)
      (ak : (r.kids k).entry.a 0 = 1) (ii : (r.kids i).shape.Active)
      (jj : (r.kids j).shape.Active) (kk : (r.kids k).shape.Active)
      (count : (Shape.live (nodes r.x)).card = 3)
  | oNeg (ai : (r.kids i).entry.a 0 = 1) (aj : (r.kids j).entry.a 0 = 1)
      (ak : (r.kids k).entry.a 0 = 1) (ii : (r.kids i).shape.Active)
      (jj : (r.kids j).shape.Active) (ok : Stub (r.kids k))
      (ti : r.t i = true) (tj : r.t j = true) (tk : r.t k = false)
      (count : (Shape.live (nodes r.x)).card = 2)
  | oPos (ai : (r.kids i).entry.a 0 = 1) (aj : (r.kids j).entry.a 0 = 1)
      (ak : (r.kids k).entry.a 0 = 1) (ii : (r.kids i).shape.Active)
      (oj : Stub (r.kids j)) (kk : (r.kids k).shape.Active)
      (ti : r.t i = true) (tj : r.t j = false) (tk : r.t k = true)
      (count : (Shape.live (nodes r.x)).card = 2)

structure Label (r : Frame n) (d : Fin n → Bool) (g ω : ℝ) (i j k : Fin n) : Prop where
  triple : Triple i j k
  signI : d i = true
  signJ : d j = true
  signK : d k = false
  angles : Angles (r.tree d g).entry (r.kids i).entry (r.kids j).entry (r.kids k).entry
  basic : 1 ≤ r.χ
  live : 2 ≤ (Shape.live (nodes r.x)).card
  rate : 20/9 ≤ ω
  cost : 1 + 0 ≤ (r.kids i).act + (r.kids j).act + (r.kids k).act - (r.tree d g).act
  tag : Tag r i j k

theorem Triple.exchange (ht : Triple i j k) : Triple j i k := by
  refine ⟨?_,ht.ij.symm,ht.jk,ht.ik⟩
  rw [ht.cover,insert_comm]

theorem triple_sign (hn : n = 3) (d : Fin n → Bool)
    (hs : (∑ i, bandSign (d i)) = grandBit (Fintype.card (Fin n))) :
    ∃ i j k, Triple i j k ∧ d i = true ∧ d j = true ∧ d k = false := by
  subst n
  have tri (i j k : Fin 3) (ha : i ≠ j) (hb : i ≠ k) (hc : j ≠ k) : Triple i j k := by
    refine ⟨(eq_univ_of_card _ ?_).symm,ha,hb,hc⟩
    simp [ha,hb,hc]
  rw [(tri 0 1 2 (by decide) (by decide) (by decide)).sum] at hs
  cases h0 : d 0 <;> cases h1 : d 1 <;> cases h2 : d 2 <;>
    norm_num [h0,h1,h2,grandBit] at hs
  · exact ⟨1,2,0,tri _ _ _ (by decide) (by decide) (by decide),h1,h2,h0⟩
  · exact ⟨0,2,1,tri _ _ _ (by decide) (by decide) (by decide),h0,h2,h1⟩
  exact ⟨0,1,2,tri _ _ _ (by decide) (by decide) (by decide),h0,h1,h2⟩

theorem child_bit (hl : r.Legal) (i : Fin n) :
    (r.kids i).entry.a 0 = grandBit (r.x i).n :=
  (hl.seals i).inside.1

theorem child_cond (hl : r.Legal) (i : Fin n) : Chart.cond (r.kids i).entry :=
  ((hl.children i).close_valid (hl.seals i).inside).cond_at

theorem stub_of_dead (hl : r.Legal) (ha : (r.kids i).entry.a 0 = 1)
    (hd : ¬(r.kids i).shape.Active) : Stub (r.kids i) := by
  have hx : ¬(r.x i).shape.Active := hd
  have ho : Odd (r.x i).n := by
    rw [child_bit hl, grandBit] at ha
    by_contra h
    simp [h] at ha
  have hs : (r.x i).shape = Shape.tip.single := by
    rcases (hl.children i).pruned.inactive hx with he | he
    · have hz : (r.x i).n = 0 := congrArg Shape.arity he
      exact (by rw [hz] at ho; simp at ho)
    exact he
  refine ⟨hd,hs,?_,((hl.children i).dead hx).1⟩
  change Chart.row (r.x i).kid (r.s i) = _
  rw [(r.x i).row_raw (r.s i) (hl.seals i).count,grandBit,ite_eq_left ho]
  funext z
  have hz : (r.x i).raw (r.s i) z = 0 := by
    apply sum_eq_zero
    intro j _
    have hh : ¬((r.x i).kid j).shape.Active := fun h => hx (Shape.active_node.mpr (.inr ⟨j,h⟩))
    rw [((hl.children i).zero j hh).1,mul_zero]
  rw [hz,mul_zero,sub_zero]

theorem tree_bit (hl : r.Legal) (ho : Odd (Shape.high (nodes r.x)).card)
    (d : Fin n → Bool) (g : ℝ) : (r.tree d g).entry.b 0 = 1 := by
  change r.stage.b 0 = 1
  rw [hl.tag_eq,Frame.tag,grandBit]
  apply ite_eq_left
  rw [odd_sum_iff_odd_card_odd]
  simp only [Fintype.card_fin]
  exact ho

theorem Triple.activation (ht : Triple i j k) (r : Frame n) :
    (r.kids i).act + (r.kids j).act + (r.kids k).act =
      ((Shape.live (nodes r.x)).card : ℝ) := by
  rw [← ht.sum (fun i => (r.kids i).act)]
  exact Shape.sum_active (nodes r.x)

theorem Triple.income (ht : Triple i j k) (r : Frame n)
    (d : Fin n → Bool) (g : ℝ) (v : ℝ)
    (hm : 2 + v ≤ ((Shape.live (nodes r.x)).card : ℝ)) :
    1 + v ≤ (r.kids i).act + (r.kids j).act + (r.kids k).act - (r.tree d g).act := by
  rw [ht.activation]
  have hact : (r.tree d g).act ≤ 1 := by unfold Chart.act; split <;> norm_num
  linarith only [hm,hact]

theorem Label.cost1 (x : Label r d g ω i j k) (hm : (Shape.live (nodes r.x)).card = 3) :
    1 + 1 ≤ (r.kids i).act + (r.kids j).act + (r.kids k).act - (r.tree d g).act :=
  x.triple.income r d g 1 (by rw [hm]; norm_num)

end Arbor.Cubic
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.Cubic
open GlobalTree OrientSign

variable {n : ℕ} {r : Frame n} {req : Request} {d : Fin n → Bool}
  {g ω : ℝ} {i j k : Fin n}

theorem bit_high (hl : r.Legal) {a : Fin n} (h : a ∈ Shape.high (nodes r.x)) :
    (r.kids a).entry.a 0 = 1 := by
  rw [child_bit hl,grandBit]
  exact ite_eq_left (Shape.mem_high.mp h)

theorem bit_low (hl : r.Legal) {a : Fin n} (h : a ∉ Shape.high (nodes r.x)) :
    (r.kids a).entry.a 0 = 0 := by
  rw [child_bit hl,grandBit]
  exact ite_eq_right (mt Shape.mem_high.mpr h)

theorem only_high_plus (hl : r.Legal) {a : Fin n}
    (ha : Shape.high (nodes r.x) = {a}) : r.t a = true := by
  have ht := hl.parity
  have htag : r.tag = 1 := by
    apply hl.tag_eq.symm.trans
    exact tree_bit hl (by rw [ha,card_singleton];exact odd_one) (fun _ => true) 0
  have hz (i : Fin n) (_ : i ∈ univ) (hi : i ≠ a) :
      bandSign (r.t i) * grandBit (Fintype.card (Fin (r.x i).n)) = 0 := by
    rw [Fintype.card_fin, ← child_bit hl, bit_low hl (by rw [ha,mem_singleton]; exact hi),mul_zero]
  rw [sum_eq_single a hz (by simp),htag,Fintype.card_fin,← child_bit hl,
    bit_high hl (by rw [ha];simp),mul_one] at ht
  cases h : r.t a
  · rw [h,bandSign_false] at ht
    norm_num at ht
  rfl

private theorem first_tag (hl : r.Legal) (hf : Fits (managed req) r)
    (hn : n = 3) (ht : Triple i j k) (hh : (Shape.high (nodes r.x)).card = 1) :
    Tag r i j k ∨ Tag r j i k := by
  have rule : RuleData r.x r.s r.t r.χ r.ω := hf.row
  have hc := rule.one hn hh
  obtain ⟨a,ha⟩ := card_eq_one.mp hh
  have h1 := bit_high (a := a) hl (by rw [ha];simp)
  have h0 (l : Fin n) (hne : l ≠ a) := bit_low (a := l) hl (by rw [ha,mem_singleton];exact hne)
  have hta := only_high_plus hl ha
  have hx : a ∈ ({i,j,k} : Finset (Fin n)) := ht.cover ▸ mem_univ a
  rw [mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact .inl (.onePos h1 (h0 _ ht.ij.symm) (h0 _ ht.ik.symm) hta hc)
  · exact .inr (.onePos h1 (h0 _ ht.ij) (h0 _ ht.jk.symm) hta hc)
  exact .inl (.oneNeg (h0 _ ht.ik) (h0 _ ht.jk) h1 hta hc)

private theorem high_tag (hl : r.Legal) (hf : Fits (managed req) r)
    (hn : n = 3) (ht : Triple i j k)
    (hm : 2 ≤ (Shape.live (nodes r.x)).card)
    (hh : (Shape.high (nodes r.x)).card = 3) :
    Tag r i j k ∨ Tag r j i k := by
  have hu : Shape.high (nodes r.x) = univ :=
    eq_univ_of_card _ (by simpa only [Fintype.card_fin,hn] using hh)
  have hbit (a : Fin n) := bit_high (a := a) hl (by rw [hu]; exact mem_univ _)
  have hle := Shape.live_le (nodes r.x)
  rcases (show (Shape.live (nodes r.x)).card = 3 ∨ (Shape.live (nodes r.x)).card = 2
    by omega) with h3|h2
  · have hu' : Shape.live (nodes r.x) = univ :=
      eq_univ_of_card _ (by simpa only [Fintype.card_fin,hn] using h3)
    have ha (a : Fin n) : (r.kids a).shape.Active :=
      (Shape.mem_live (c := nodes r.x) (i := a)).mp (by rw [hu']; exact mem_univ _)
    exact .inl (.allHigh (hbit _) (hbit _) (hbit _) (ha i) (ha j) (ha k) h3)
  have rule : RuleData r.x r.s r.t r.χ r.ω := hf.row
  have hturn := rule.both hn h2 hh
  obtain ⟨a,ha⟩ := trio_missing hn h2
  have hact (l : Fin n) : (r.kids l).shape.Active ↔ l ≠ a :=
    Shape.mem_live.symm.trans (ha l)
  have hx : a ∈ ({i,j,k} : Finset (Fin n)) := ht.cover ▸ mem_univ a
  have hdead : ¬(r.kids a).shape.Active := mt (hact a).mp (not_not.mpr rfl)
  have stub := stub_of_dead hl (hbit a) hdead
  have tm : r.t a = false := (hturn a).trans (decide_eq_false hdead)
  have tp (l : Fin n) (h : l ≠ a) : r.t l = true :=
    (hturn l).trans (decide_eq_true ((hact l).mpr h))
  rw [mem_insert,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact .inr (.oPos (hbit _) (hbit _) (hbit _) ((hact _).mpr ht.ij.symm) stub
      ((hact _).mpr ht.ik.symm) (tp _ ht.ij.symm) tm (tp _ ht.ik.symm) h2)
  · exact .inl (.oPos (hbit _) (hbit _) (hbit _) ((hact _).mpr ht.ij) stub
      ((hact _).mpr ht.jk.symm) (tp _ ht.ij) tm (tp _ ht.jk.symm) h2)
  exact .inl (.oNeg (hbit _) (hbit _) (hbit _) ((hact _).mpr ht.ik)
    ((hact _).mpr ht.jk) stub (tp _ ht.ik) (tp _ ht.jk) tm h2)

theorem high_triple (hl : r.Legal) (hf : Fits (managed req) r)
    (hs : Seal r.stage d g ω) (hp : Permit r.stage d ω)
    (hn : n = 3) (hm : 2 ≤ (Shape.live (nodes r.x)).card)
    (ho : Odd (Shape.high (nodes r.x)).card) :
    ∃ i j k, Label r d g ω i j k := by
  have rv := hl.seed.close_valid hs.inside
  have vc : Chart.cond (r.tree d g).entry := rv.cond_at
  have vb := tree_bit hl ho d g
  have rule : RuleData r.x r.s r.t r.χ r.ω := hf.row
  have hω : 20/9 ≤ ω := hp.odd (show Odd n by rw [hn];decide)
  have hr : (r.tree d g).entry.a = Chart.row r.kids d := rfl
  have construct (i j k : Fin n) (ht : Triple i j k) (hi : d i = true)
      (hj : d j = true) (hk : d k = false) (htag : Tag r i j k) :
      Label r d g ω i j k := by
    refine ⟨ht,hi,hj,hk,angles_of_three ht vc (child_cond hl) vb hr hi hj hk,rule.basic,
      hm,hω,ht.income r d g 0 ?_,htag⟩
    rw [add_zero]
    exact_mod_cast hm
  obtain ⟨i,j,k,ht,hi,hj,hk⟩ := triple_sign hn d hs.count
  have hle := Shape.high_le (nodes r.x)
  rw [Nat.odd_iff] at ho
  have htag : Tag r i j k ∨ Tag r j i k := by
    rcases (show (Shape.high (nodes r.x)).card = 1 ∨ (Shape.high (nodes r.x)).card = 3
      by omega) with h|h
    · exact first_tag hl hf hn ht h
    exact high_tag hl hf hn ht hm h
  rcases htag with h|h
  · exact ⟨i,j,k,construct i j k ht hi hj hk h⟩
  exact ⟨j,i,k,construct j i k ht.exchange hj hi hk h⟩

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic
open GlobalTree Fund BridgeLemmas

def deposit (v : Entry) (w : ℝ → ℝ) (a z : ℝ) := w z * v.x z + a * v.J z

def retain (v : Entry) (z : ℝ) :=
  9/40 * v.x z + 9/20 * v.J z + 2/5 * v.F z^2 + 7/25 * v.e z^2 + 49/200 * max (v.e z) 0

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {p : Chart} {cap m l : ℝ}

structure Plus (sp : SpeSplit A (bias A)) (p : Chart)
    (cap β τ a : ℝ) (w : ℝ → ℝ) (m l : ℝ) : Prop where
  step : Duo sp p m l
  lo : Pay sp m l cap β (deposit p.entry w a)
  hi : Pay sp m l cap τ (deposit p.entry (fun _ => 21/50) a)

structure Minus (sp : SpeSplit A (bias A)) (p : Chart) (cap m l : ℝ) : Prop where
  step : Duo sp p m l
  upper : l ≤ 1
  cost : (if l ≤ 0 then m - l else m - 3/4*l) + sp.moment (retain p.entry) ≤ cap

theorem from_even (h : Offers sp p cap (EvenRow.positive p.entry)) {a : ℝ}
    (ha : a ≤ 11/30) : ∃ m l, Plus sp p cap (1/2) (29/20) a cWLeafE m l := by
  obtain ⟨m,l,h1,_,h2,h3⟩ := EvenRow.take_positive h
  refine ⟨m,l,h1,h2.weaken ?_,h3.weaken ?_⟩ <;> intro z _ _ <;>
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (sq_nonneg _))

theorem from_minus [Nonempty W] (hc : Chart.cond p.entry)
    (h : Offers sp p cap (standardMenu p.entry negativeTiers (outNeg p.entry))) :
    ∃ m l, Minus sp p cap m l := by
  obtain ⟨m,l,hd,_,hp⟩ := h.to_rates
  obtain ⟨x⟩ := ‹Nonempty W›
  have he := (hd.out true true x).2.2
  refine ⟨m,l,hd,by linarith only [he,abs_nonneg (p.outFun sp true true x)],?_⟩
  have hh {θ : ℝ} (ht : θ = 3/4 ∨ θ = 1) : Pay sp m l cap θ (retain p.entry) := by
    apply (hp θ (9/20) ⟨ht,rfl⟩).weaken
    intro z hz hu
    have hx : 0 ≤ p.entry.x z := (Budget.line_range hc.2 ⟨hz.le,hu⟩).1
    unfold retain rates outNeg
    rw [max_comm (p.entry.e z) 0]
    rcases ht with rfl|rfl <;> linarith only [hx]
  split
  · simpa only [Pay,one_mul] using hh (θ := 1) (.inr rfl)
  · exact hh (.inl rfl)

theorem from_zero (h : Offers sp p cap deadMenu)
    (ha : ∀ z, p.entry.a z = p.entry.a 0) (hb : p.entry.b = fun _ => 0) :
    Minus sp p cap 0 0 := by
  refine ⟨h.dead.1,by norm_num,?_⟩
  have hh : retain p.entry = (fun _ => 0) := by
    funext z
    have hz := ha z
    have hq := ha Jet.q
    simp [retain,Entry.J,Entry.e,Entry.F,Entry.x,Jet.line,Jet.slope,hb,hz,hq]
  simpa [hh,sp.moment_const] using h.dead.2

theorem low_rate_u {z : ℝ} (h0 : 0 < z) (h1 : z ≤ q) :
    cWLeafE z ≤ 1/2 - muStar z + 9/20*z^2 := by
  have hu := pow_le_pow_left₀ h0.le h1 2
  unfold cWLeafE muStar
  split_ifs <;> apply max_le <;> nlinarith only [sq_nonneg z,hu]

def HighOffer (sp : SpeSplit A (bias A)) (p : Chart) (cap : ℝ) : Prop :=
  Offers sp p cap (standardMenu p.entry strongTiers (fun _ => 0)) ∨
    (Offers sp p cap (highLeaf sp.moment) ∧
      p.entry.a = (fun _ => 1) ∧ p.entry.b = (fun _ => 1))

theorem pos_half (hc : Chart.cond p.entry) (h : HighOffer sp p cap)
    {w : ℝ → ℝ} (hw : ∀ z, 0 < z → z ≤ q → w z ≤ 3/20)
    (hw' : ∀ z, 0 < z → z ≤ q → w z ≤ 1/2 - muStar z + 9/20*z^2)
    {τ : ℝ} (hl : 29/20 ≤ τ) (hu : τ ≤ 33/20) :
    ∃ m l, Plus sp p cap (1/2) τ 0 w m l := by
  rcases h with h|⟨h,ha,hb⟩
  · obtain ⟨m,l,hd,_,ho⟩ := h.to_rates
    have h1 := ho (1/2) 0 (.inl ⟨.inl rfl,rfl⟩)
    have h2 := ho (33/20) 0 (.inl ⟨.inr rfl,rfl⟩)
    refine ⟨m,l,hd,h1.weaken ?_,?_⟩
    · intro z hz hzq
      have hx : 0 ≤ p.entry.x z := (Budget.line_range hc.2 ⟨hz.le,hzq⟩).1
      unfold deposit rates
      linarith only [mul_le_mul_of_nonneg_right (hw z hz hzq) hx,sq_nonneg (p.entry.e z)]
    · let a := (33-20*τ)/23
      let b := (20*τ-10)/23
      have hh := h1.interp h2 (a := a) (b := b) (by unfold a; linarith)
        (by unfold b; linarith) (by unfold a b;ring)
      rw [show a*(1/2)+b*(33/20)=τ by unfold a b;ring] at hh
      apply hh.weaken
      intro z hz hzq
      have hx : 0 ≤ p.entry.x z := (Budget.line_range hc.2 ⟨hz.le,hzq⟩).1
      unfold a b rates deposit
      linarith only [mul_le_mul_of_nonneg_right hl hx, hx, sq_nonneg (p.entry.e z)]
  · obtain ⟨hd,hc'⟩ := Offers.live h
    refine ⟨0,sp.moment (fun _ => 1),hd,?_,?_⟩
    · unfold Pay
      rw [zero_sub, ← sub_eq_neg_add, ← sp.moment_smul, ← sp.moment_sub]
      refine le_trans (moment_mono_pos sp ?_) hc'
      intro z hz hzq
      simpa [Entry.x, Jet.line, Jet.slope, hb, deposit,leafCap,sub_eq_add_neg,add_assoc, add_left_comm,add_comm] using (show w z - (1/2)*1 ≤ leafCap z by
          unfold leafCap; linarith only [hw' z hz hzq])
    · unfold Pay
      rw [zero_sub, ← sub_eq_neg_add, ← sp.moment_smul, ← sp.moment_sub]
      refine le_trans (moment_mono_pos sp ?_) hc'
      intro z _ _
      simp only [deposit,Entry.x,Jet.line,Jet.slope,hb,sub_self,zero_div,mul_zero,add_zero,
        mul_one,zero_mul]
      unfold leafCap muStar
      split_ifs <;> nlinarith only [hl,sq_nonneg z]

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic
open GlobalTree Fund BridgeLemmas

variable {W : Type*} [Fintype W] {A : W → W → Prop} {sp : SpeSplit A (bias A)}
  {p : Chart} {cap m l : ℝ}

theorem pos_general (hc : Chart.cond p.entry) (h : HighOffer sp p cap) :
    ∃ m l, Plus sp p cap (1/2) (33/20) 0 (fun _ => 1/20) m l := by
  refine pos_half hc h (fun _ _ _ => by norm_num) ?_ (by norm_num) (by norm_num)
  intro z _ _
  unfold muStar
  split_ifs <;> nlinarith only [sq_nonneg z]

theorem pos_weak (hc : Chart.cond p.entry) (h : HighOffer sp p cap) :
    ∃ m l, Plus sp p cap (1/2) (29/20) 0 cWLeafE m l := by
  refine pos_half hc h ?_ (fun _ hz hq => low_rate_u hz hq) le_rfl (by norm_num)
  intro z hz hq
  have hu := pow_le_pow_left₀ hz.le hq 2
  unfold cWLeafE
  unfold q at hu
  exact max_le (by norm_num) (by linarith only [hu])

theorem pos_only {a : ℝ} (ha : a ≤ 63/400) (hc : Chart.cond p.entry)
    (h : HighOffer sp p cap) :
    ∃ m l, Plus sp p cap (3/5) (569/400) a (fun _ => 3/20) m l := by
  rcases h with h|⟨h,he,hb⟩
  · obtain ⟨m,l,hd,_,ho⟩ := h.to_rates
    have h1 := ho (1/2) 0 (.inl ⟨.inl rfl,rfl⟩)
    have h2 := ho (3/4) (9/20) (.inr ⟨.inl rfl,rfl⟩)
    have h3 := ho 1 (9/20) (.inr ⟨.inr rfl,rfl⟩)
    have h4 := ho (33/20) 0 (.inl ⟨.inr rfl,rfl⟩)
    have hL := h1.interp h2 (a := 3/5) (b := 2/5) (by norm_num) (by norm_num) (by norm_num)
    have hH := h3.interp h4 (a := 7/20) (b := 13/20) (by norm_num) (by norm_num) (by norm_num)
    rw [show (3:ℝ)/5*(1/2)+2/5*(3/4)=3/5 by norm_num] at hL
    rw [show (7:ℝ)/20*1+13/20*(33/20)=569/400 by norm_num] at hH
    refine ⟨m,l,hd,hL.weaken ?_,hH.weaken ?_⟩ <;> intro z hz hzq <;>
      have hx : 0 ≤ p.entry.x z := (Budget.line_range hc.2 ⟨hz.le,hzq⟩).1
    all_goals
      have hj : 0 ≤ p.entry.J z := sq_nonneg _
      unfold deposit rates
      linarith only [hx,hj,mul_le_mul_of_nonneg_right ha hj,sq_nonneg (p.entry.e z)]
  · obtain ⟨hd,hc'⟩ := Offers.live h
    refine ⟨0,sp.moment (fun _ => 1),hd,?_,?_⟩ <;> unfold Pay <;>
      rw [zero_sub, ← sub_eq_neg_add, ← sp.moment_smul, ← sp.moment_sub] <;>
      refine le_trans (moment_mono_pos sp ?_) hc' <;> intro z _ _
    all_goals
      simp only [deposit,Entry.J,Entry.x,Jet.line,Jet.slope,hb,he,sub_self,zero_div,mul_zero, add_zero,mul_one]
      unfold leafCap muStar
      split_ifs <;> nlinarith only [sq_nonneg z]

def earned (w : ℝ → ℝ) (ell : ℝ) (z : ℝ) := if ell ≤ 0 then 21/50 else w z

def credit (i j k : Entry) (w : ℝ → ℝ) (a b ell z : ℝ) :=
  deposit i (earned w ell) a z + deposit j (earned w ell) b z + retain k z

variable {p₁ p₂ p₃ : Chart} {m₁ m₂ m₃ l₁ l₂ l₃ cap₁ cap₂ cap₃ a b τ : ℝ}
  {w : ℝ → ℝ}

theorem upper_bill (tier : CubicGTier)
    (hi : Plus sp p₁ cap₁ tier.beta τ a w m₁ l₁)
    (hj : Plus sp p₂ cap₂ tier.beta τ b w m₂ l₂)
    (hk : Minus sp p₃ cap₃ m₃ l₃)
    (ht : 569/400 ≤ τ) :
    let ell := (l₁+l₂)/2
    cubicGParentM tier m₁ l₁ m₂ l₂ m₃ l₃ +
      sp.moment (credit p₁.entry p₂.entry p₃.entry w a b ell) +
      169/200 * max (-ell) 0 ≤ cap₁+cap₂+cap₃ := by
  intro ell
  unfold cubicGParentM credit
  rw [sp.moment_add,sp.moment_add]
  by_cases h : ell ≤ 0
  · rw [ite_eq_left h, max_eq_left (neg_nonneg.mpr h)]
    have he : earned w ell = (fun _ => 21/50) := by funext z; exact ite_eq_left h
    rw [he]
    have x := hi.hi
    have y := hj.hi
    unfold Pay at x y
    have hm := mul_le_mul_of_nonpos_right ht h
    unfold ell at hm ⊢
    linarith only [x,y,hk.cost,hm]
  · have hu := le_of_not_ge h
    rw [ite_eq_right h, max_eq_right (neg_nonpos.mpr hu)]
    have he : earned w ell = w := by funext z; exact ite_eq_right h
    rw [he]
    have x := hi.lo
    have y := hj.lo
    unfold Pay at x y
    linarith only [x,y,hk.cost]

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic

open Fund BridgeLemmas

def reserve (v k : Entry) (t : Bool) (a z : ℝ) :=
  a * (v.b z - 1 - bandSign t * (k.a z - k.a 0)) ^ 2

structure Parts (v i j k : Entry) (t : Bool) (a b c : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  split : ∀ z, reserve v k t c z ≤ a * i.J z + b * j.J z

theorem signs_sq (t : Bool) (x : ℝ) : (bandSign t * x) ^ 2 = x ^ 2 := by
  cases t <;> simp [bandSign]

theorem unpack (v i j k : Entry) (t : Bool) (w a z : ℝ) :
    useV v i j k t w a z =
      w * (i.x z + j.x z) + reserve v k t a z + retain k z := by
  unfold useV HighRow.vCred retain reserve Entry.J Entry.e
  rw [signs_sq t (k.a z - _), signs_sq t (k.F z)]
  ring

theorem take_credit {v i j k : Entry} {t : Bool} {w : ℝ → ℝ} {a b c : ℝ}
    (h : Angles v i j k) (hp : Parts v i j k t a b c)
    (hw : ∀ z, 0 < z → z ≤ q → w z ≤ 21/50) (ell : ℝ) :
    Credit v i j k t w c ell (credit i j k w a b ell) := by
  constructor
  · intro he z _ _
    have ha : 0 ≤ a*i.J z := mul_nonneg hp.a0 (sq_nonneg _)
    have hb : 0 ≤ b*j.J z := mul_nonneg hp.b0 (sq_nonneg _)
    have hc : 0 ≤ k.J z := sq_nonneg _
    have hf := le_max_right (k.e z) (0:ℝ)
    unfold credit deposit retain
    have heq : earned w ell z = 21/50 := ite_eq_left he.le
    rw [heq]
    linarith only [ha,hb,hc,hf,sq_nonneg (k.F z),sq_nonneg (k.e z)]
  · intro z hz hu
    have hx : 0 ≤ i.x z+j.x z := (h.upper (Or.inr rfl) hz.le hu).1
    have heq : w z ≤ earned w ell z := by
      unfold earned
      split
      · exact hw z hz hu
      · exact le_rfl
    rw [unpack]
    unfold credit deposit
    linarith only [hp.split z, mul_le_mul_of_nonneg_right heq hx]

theorem parts_zero (v i j k : Entry) (t : Bool) : Parts v i j k t 0 0 0 :=
  ⟨le_rfl,le_rfl,by intro z; simp [reserve]⟩

variable {n : ℕ} {r : GlobalTree.Frame n} {s : Fin n → Bool} {g ω : ℝ}
    {i j k : Fin n}

theorem Label.col (h : Label r s g ω i j k) (z : ℝ) :
    (r.tree s g).entry.b z = bandSign (r.t i) * (r.kids i).entry.a z +
      bandSign (r.t j) * (r.kids j).entry.a z + bandSign (r.t k) * (r.kids k).entry.a z := by
  exact h.triple.sum (fun m => bandSign (r.t m) * (r.kids m).entry.a z)

theorem Label.parts_even (h : Label r s g ω i j k)
    (hi : (r.kids i).entry.a 0 = 0) (hj : (r.kids j).entry.a 0 = 0) :
    Parts (r.tree s g).entry (r.kids i).entry (r.kids j).entry (r.kids k).entry (r.t k)
      (11/30) (11/30) (11/60) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro z
  have he := h.col 0
  rw [hi,hj,h.angles.vb,mul_zero,mul_zero,zero_add,zero_add] at he
  have hdiff : (r.tree s g).entry.b z-1-bandSign (r.t k)*
      ((r.kids k).entry.a z-(r.kids k).entry.a 0) =
      bandSign (r.t i) * (r.kids i).entry.a z + bandSign (r.t j) * (r.kids j).entry.a z := by
    rw [h.col z]
    linarith only [he]
  unfold reserve Entry.J
  rw [hdiff,hi,hj,sub_zero,sub_zero]
  have hn := sq_nonneg (bandSign (r.t i) * (r.kids i).entry.a z -
    bandSign (r.t j) * (r.kids j).entry.a z)
  linarith only [hn,signs_sq (r.t i) ((r.kids i).entry.a z),
    signs_sq (r.t j) ((r.kids j).entry.a z)]

theorem Label.parts_cross (h : Label r s g ω i j k) (hj : Stub (r.kids j)) :
    Parts (r.tree s g).entry (r.kids i).entry (r.kids j).entry (r.kids k).entry (r.t k)
      (63/400) 0 (63/400) := by
  refine ⟨by norm_num,le_rfl,?_⟩
  intro z
  have he := h.col 0
  rw [hj.a,h.angles.vb] at he
  have hdiff : (r.tree s g).entry.b z-1-bandSign (r.t k)*
      ((r.kids k).entry.a z-(r.kids k).entry.a 0) =
      bandSign (r.t i) * ((r.kids i).entry.a z - (r.kids i).entry.a 0) := by
    rw [h.col z,hj.a]
    linarith only [he]
  unfold reserve Entry.J
  rw [hdiff,signs_sq,zero_mul,add_zero]

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic
open Fund BridgeLemmas GlobalTree

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ} {i j k : Fin n}
    {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {cap : Fin n → ℝ}

def Result (sp : SpeSplit A (bias A)) (p : Chart) (budget : ℝ) : Prop :=
  ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
    ∀ θ y t, HighRow.Tier θ y t → Pay sp m l budget θ (target p.entry θ y)

theorem Label.local_result (h : Label r d g ω i j k) (hv : VRule)
    (tier : CubicGTier) {num χ s cU a b c τ : ℝ} {w : ℝ → ℝ}
    {m₁ m₂ m₃ l₁ l₂ l₃ : ℝ}
    (hp : Pattern (r.tree d g).entry (r.kids i).entry (r.kids j).entry (r.kids k).entry
      (r.t k) num χ s cU c w)
    (parts : Parts (r.tree d g).entry (r.kids i).entry (r.kids j).entry (r.kids k).entry
      (r.t k) a b c)
    (hχ : χ ≤ r.χ)
    (hr : 1+s ≤ (r.kids i).act + (r.kids j).act + (r.kids k).act - (r.tree d g).act)
    (hw : ∀ z, 0 < z → z ≤ q → w z ≤ 21/50)
    (ht : 569/400 ≤ τ)
    (hi : Plus sp (r.kids i) (cap i) tier.beta τ a w m₁ l₁)
    (hj : Plus sp (r.kids j) (cap j) tier.beta τ b w m₂ l₂)
    (hk : Minus sp (r.kids k) (cap k) m₃ l₃)
    (hneg : tier.AllowsNeg l₃)
    (hc : tier.cU ((l₁+l₂)/2) l₃ ≤ cU) :
    Result sp (r.tree d g) ((∑ a, cap a) + sp.moment ((r.tree d g).charge r.χ ω)) := by
  have hh := transmit sp tier d r.t r.kids (r.tree d g).entry h.triple rfl rfl h.angles.cv
    h.angles.va h.angles.ck h.signK hi.step hj.step hk.step hneg
  refine ⟨_,_,hh.1,hh.2,?_⟩
  intro θ y t htier
  rw [h.triple.sum cap]
  exact hp.offer hv htier hc (take_credit h.angles parts hw _)
    (charge d r.t h.triple h.angles h.rate hχ hr) (upper_bill tier hi hj hk ht)

omit [Nonempty W] in
theorem zero_plus {p : Chart} (h : Stub p) {amount : ℝ} (ho : Offers sp p amount deadMenu)
    (β τ : ℝ) (w : ℝ → ℝ) : Plus sp p amount β τ 0 w 0 0 := by
  refine ⟨ho.dead.1,?_,?_⟩ <;>
    simpa [Pay, deposit, h.x, SpeSplit.moment] using ho.dead.2

theorem Label.pat (h : Label r d g ω i j k)
    {num χ s cU c : ℝ} {w : ℝ → ℝ}
    (hn : Width (r.kids j).entry num) (hχ : 1 ≤ χ) (hs : 0 ≤ s)
    (hk : ∀ z, 0 < z → z ≤ q → HighRow.Kind z num (bandSign (r.t k) * (r.kids k).entry.a 0)
        χ s cU (w z) c ((r.kids k).entry.x z) ((r.kids k).entry.e z)
        (bandSign (r.t k) * ((r.kids k).entry.a z - (r.kids k).entry.a 0))
        (bandSign (r.t k) * (r.kids k).entry.F z)) :
    Pattern (r.tree d g).entry (r.kids i).entry (r.kids j).entry (r.kids k).entry
      (r.t k) num χ s cU c w := by
  have hlo := h.angles.cv.2.slope_lower
  have hhi := h.angles.cv.2.slope_upper
  rw [h.angles.vb] at hlo hhi
  exact ⟨h.angles.vb,⟨by unfold Entry.d; linarith only [hhi],
    by unfold Entry.d;linarith only [hlo]⟩,hχ,hs,fun _ hz hu => h.angles.shape hn hz hu,hk⟩

theorem cW_upper (z : ℝ) (hz : 0 < z) (hu : z ≤ q) : cWLeafE z ≤ 21/50 := by
  have hq := pow_le_pow_left₀ hz.le hu 2
  unfold q at hq
  exact max_le (by norm_num) (by linarith only [hq])

theorem half_up (ell l : ℝ) : CubicGTier.half.cU ell l ≤ 11 / 20 := by
  unfold CubicGTier.cU
  split_ifs <;> norm_num

theorem cross_up (ell l : ℝ) : CubicGTier.threeFifths.cU ell l ≤ 13 / 20 := by
  unfold CubicGTier.cU
  split_ifs <;> norm_num

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.Cubic

open Fund BridgeLemmas GlobalTree OrientSign

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ} {i j k : Fin n}
    {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {cap : Fin n → ℝ}

def Done (r : Frame n) (d : Fin n → Bool) (g ω : ℝ) (sp : SpeSplit A (bias A))
    (cap : Fin n → ℝ) :=
  Result sp (r.tree d g) ((∑ a, cap a) + sp.moment ((r.tree d g).charge r.χ ω))

theorem Label.one_neg (h : Label r d g ω i j k) (hv : VRule)
    (ai : (r.kids i).entry.a 0 = 0) (aj : (r.kids j).entry.a 0 = 0)
    (ak : (r.kids k).entry.a 0 = 1) (tk : r.t k = true) (chi : 67/50 ≤ r.χ)
    (hi : Offers sp (r.kids i) (cap i) (EvenRow.positive (r.kids i).entry))
    (hj : Offers sp (r.kids j) (cap j) (EvenRow.positive (r.kids j).entry))
    (hk : Offers sp (r.kids k) (cap k) (minusMenu (r.kids k).entry)) :
    Done r d g ω sp cap := by
  obtain ⟨m₁,l₁,pi⟩ := from_even hi le_rfl
  obtain ⟨m₂,l₂,pj⟩ := from_even hj le_rfl
  obtain ⟨m₃,l₃,pk⟩ := from_minus h.angles.ck hk
  refine h.local_result hv .half (h.pat (.inr rfl) (by norm_num) le_rfl ?_)
    (h.parts_even ai aj) chi h.cost cW_upper (by norm_num) pi pj pk pk.upper (half_up _ _)
  intro z _ _
  exact .inl ⟨rfl,rfl,rfl,rfl,rfl,.inl ⟨by simp [ak,tk,bandSign],rfl⟩⟩

theorem Label.one_pos (h : Label r d g ω i j k) (hv : VRule)
    (ak : (r.kids k).entry.a 0 = 0) (chi : 67/50 ≤ r.χ)
    (hi : HighOffer sp (r.kids i) (cap i))
    (hj : Offers sp (r.kids j) (cap j) (EvenRow.positive (r.kids j).entry))
    (hk : Offers sp (r.kids k) (cap k) (minusMenu (r.kids k).entry)) :
    Done r d g ω sp cap := by
  obtain ⟨m₁,l₁,pi⟩ := pos_weak h.angles.ci hi
  obtain ⟨m₂,l₂,pj⟩ := from_even (a := 0) hj (by norm_num)
  obtain ⟨m₃,l₃,pk⟩ := from_minus h.angles.ck hk
  refine h.local_result hv .half (h.pat (.inr rfl) (by norm_num) le_rfl ?_)
    (parts_zero _ _ _ _ _) chi h.cost cW_upper (by norm_num) pi pj pk pk.upper (half_up _ _)
  intro z _ _
  exact .inl ⟨rfl,rfl,rfl,rfl,rfl,.inr ⟨by rw [ak,mul_zero],rfl⟩⟩

theorem Label.all_high (h : Label r d g ω i j k) (hv : VRule)
    (ak : (r.kids k).entry.a 0 = 1) (count : (Shape.live (nodes r.x)).card = 3)
    (hi : HighOffer sp (r.kids i) (cap i)) (hj : HighOffer sp (r.kids j) (cap j))
    (hk : Offers sp (r.kids k) (cap k) (minusMenu (r.kids k).entry)) :
    Done r d g ω sp cap := by
  obtain ⟨m₁,l₁,pi⟩ := pos_general h.angles.ci hi
  obtain ⟨m₂,l₂,pj⟩ := pos_general h.angles.cj hj
  obtain ⟨m₃,l₃,pk⟩ := from_minus h.angles.ck hk
  refine h.local_result hv .half (h.pat (.inr rfl) le_rfl zero_le_one ?_)
    (parts_zero _ _ _ _ _) h.basic (h.cost1 count) (fun _ _ _ => by norm_num)
    (by norm_num) pi pj pk pk.upper (half_up _ _)
  intro z _ _
  exact .inr (.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,by cases htk : r.t k <;> simp [bandSign,ak]⟩)

theorem Label.o_neg (h : Label r d g ω i j k) (hv : VRule)
    (hs : Stub (r.kids k)) (tk : r.t k = false)
    (hi : HighOffer sp (r.kids i) (cap i)) (hj : HighOffer sp (r.kids j) (cap j))
    (hk : Offers sp (r.kids k) (cap k) deadMenu) :
    Done r d g ω sp cap := by
  obtain ⟨m₁,l₁,pi⟩ := pos_general h.angles.ci hi
  obtain ⟨m₂,l₂,pj⟩ := pos_general h.angles.cj hj
  have pk := from_zero hk (fun z => by rw [hs.a]) hs.b
  refine h.local_result hv .half (cU := 1/2) (h.pat (.inr rfl) le_rfl le_rfl ?_)
    (parts_zero _ _ _ _ _) h.basic h.cost (fun _ _ _ => by norm_num)
    (by norm_num) pi pj pk pk.upper ?_
  · intro z _ _
    refine .inr (.inr (.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,hs.x z,hs.e z,?_,?_⟩))
    · simp [tk,hs.a,bandSign]
    · simp [hs.a]
    · simp [hs.F]
  · simp [CubicGTier.cU]

theorem Label.o_pos (h : Label r d g ω i j k) (hv : VRule)
    (ak : (r.kids k).entry.a 0 = 1) (hs : Stub (r.kids j)) (tk : r.t k = true)
    (hi : HighOffer sp (r.kids i) (cap i)) (hj : Offers sp (r.kids j) (cap j) deadMenu)
    (hk : Offers sp (r.kids k) (cap k) (minusMenu (r.kids k).entry)) :
    Done r d g ω sp cap := by
  obtain ⟨m₁,l₁,pi⟩ := pos_only le_rfl h.angles.ci hi
  have pj := zero_plus hs hj (3/5) (569/400) (fun _ => 3/20)
  obtain ⟨m₃,l₃,pk⟩ := from_minus h.angles.ck hk
  refine h.local_result hv .threeFifths (h.pat (.inl ⟨rfl,hs.b⟩) le_rfl le_rfl ?_)
    (h.parts_cross hs) h.basic h.cost (fun _ _ _ => by norm_num)
    le_rfl pi pj pk pk.upper (cross_up _ _)
  intro z _ _
  exact .inr (.inr (.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp [ak,tk,bandSign]⟩))

end Arbor.Cubic
end
end

section
noncomputable section
namespace Arbor.GlobalTree

theorem val_nonneg {z : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q) :
    0 ≤ Fund.bval z := by
  unfold Fund.bval BridgeLemmas.rho0
  apply mul_nonneg hz.le
  apply sub_nonneg.mpr
  have hz2 := pow_le_pow_left₀ hz.le hu 2
  norm_num [Fund.q] at hu hz2
  apply le_min
  · linarith
  apply le_min <;> linarith

theorem wStar_le {z : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q) :
    wStar z ≤ Fund.bval z := by
  refine (min_le_left _ _).trans (max_le (val_nonneg hz hu) ?_)
  exact sub_le_self _ (by positivity)

theorem target_eq (v : Entry) (ha : v.a 0 = 1) (θ d z : ℝ) :
    Cubic.target v θ d z =
      rates v θ (d * (9/20)) z + d * (outNeg v z + Fund.bval z * (-v.d)) := by
  unfold Cubic.target HighRow.spent rates outNeg Entry.J
  rw [ha, max_comm (v.e z) 0]
  ring

theorem target_cost {v : Entry} (ha : v.a 0 = 1) (hb : v.b 0 = 1)
    (hd : v.d ≤ 0) {z : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q) (θ : ℝ) :
    rates v θ (9/20) z + extraPay v z ≤ Cubic.target v θ 1 z ∧
    rates v θ (9/20) z + outNeg v z ≤ Cubic.target v θ 1 z := by
  rw [target_eq v ha,one_mul,one_mul]
  have hn := neg_nonneg.mpr hd
  constructor
  · rw [extraPay,ite_eq_left hb,abs_of_nonpos hd]
    exact add_le_add le_rfl (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (wStar_le hz hu) hn))
  · exact add_le_add le_rfl (le_add_of_nonneg_right (mul_nonneg (val_nonneg hz hu) hn))

theorem target_rates {v : Entry} (ha : v.a 0 = 1) (hd : v.d ≤ 0)
    {θ d j z : ℝ} (hz : 0 < z) (hu : z ≤ Fund.q) (hd0 : 0 ≤ d) (hj : j ≤ d*(9/20)) :
    rates v θ j z + 0 ≤ Cubic.target v θ d z := by
  rw [target_eq v ha,add_zero]
  refine le_trans ?_ (le_add_of_nonneg_right ?_)
  · have hj0 : 0 ≤ v.J z := sq_nonneg _
    unfold rates
    linarith only [mul_le_mul_of_nonneg_right hj hj0]
  · have h1 := val_nonneg hz hu
    have h2 := neg_nonneg.mpr hd
    unfold outNeg
    positivity

variable {W : Type*} [Fintype W] {A : W → W → Prop}
  {sp : SpeSplit A (bias A)} {p : Chart} {ω cap : ℝ}

theorem Serves.of_cubic (ha : p.entry.a 0 = 1) (hb : p.entry.b 0 = 1)
    (hp : p.shape.Active) (hn : ¬LiveLeaf p) (hv : p.ValidTree)
    (hc : ∃ m l, Duo sp p m l ∧ l ≤ sp.moment p.entry.b ∧
      ∀ θ d τ, HighRow.Tier θ d τ → Pay sp m l cap θ (Cubic.target p.entry θ d)) :
    Serves request sp p ω cap := by
  obtain ⟨m,l,hD,hL,hP⟩ := hc
  have hd : p.entry.d ≤ 0 := by
    have hr := range_of_inside hv.cond_at.2
    rcases hr with ⟨h0,_⟩|⟨_,_,h0⟩
    · exact (zero_ne_one (h0.symm.trans hb)).elim
    exact h0
  refine Serves.of_odd ha hp hn (Offers.of_rates hD hL ?_) (Offers.of_rates hD hL ?_)
    (Offers.of_rates hD hL ?_)
  · intro θ j h
    have hh : ∃ d τ, HighRow.Tier θ d τ ∧ 0 ≤ d ∧ j ≤ d*(9/20) := by
      rcases h with ⟨ht,hj⟩|⟨ht,hj⟩
      · rcases ht with rfl|rfl
        · exact ⟨1,3/4,Or.inl (by norm_num),by norm_num,by rw [hj]; norm_num⟩
        · exact ⟨0,1,Or.inr ⟨rfl,rfl,rfl⟩,le_rfl,by rw [hj]; norm_num⟩
      · refine ⟨1,3/4,Or.inl ?_,by norm_num,by rw [hj]; norm_num⟩
        rcases ht with rfl|rfl <;> norm_num
    obtain ⟨d,τ,ht,h0,hj⟩ := hh
    exact (hP θ d τ ht).weaken fun _ hz hu => target_rates ha hd hz hu h0 hj
  · rintro θ _ ⟨ht,rfl⟩
    have h : HighRow.Tier θ 1 (3/4) := by
      left
      rcases ht with rfl|rfl <;> norm_num
    exact (hP θ 1 (3/4) h).weaken fun _ hz hu => (target_cost ha hb hd hz hu θ).2
  · rintro _ _ ⟨rfl,rfl⟩
    exact (hP 1 1 (3/4) (Or.inl (by norm_num))).weaken fun _ hz hu =>
      (target_cost ha hb hd hz hu 1).1

end Arbor.GlobalTree
end
end

section
noncomputable section
namespace Arbor.Cubic

open Fund BridgeLemmas GlobalTree OrientSign

theorem spectral_budget : VRule := by
  intro z n X W R F E δ x e θ d τ χ s N f a₀ cU cW a h ht hd hd' hx hk
  exact HighRow.row_v h ht hd hd' hx hk

variable {n : ℕ} {r : Frame n} {d : Fin n → Bool} {g ω : ℝ} {i j k : Fin n}
    {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}
    {sp : SpeSplit A (bias A)} {cap : Fin n → ℝ}

theorem Label.resolve (h : Label r d g ω i j k)
    (hr : r.Legal) (hk : ∀ u, Serves request sp (r.kids u) (r.ω u) (cap u)) :
    Done r d g ω sp cap := by
  have get (x : Fin n) (ha : (r.kids x).entry.a 0 = 1) : HighOffer sp (r.kids x) (cap x) := by
    by_cases hl : LiveLeaf (r.kids x)
    · exact .inr ⟨(hk x).high ha hl,hr.kid_leaf x ha hl⟩
    · exact .inl ((hk x).plus ha hl)
  have other (x : Fin n) (ha : (r.kids x).entry.a 0 = 0) :=
    (hk x).positive (hr.seed.tree x) ha
  cases h.tag with
  | oneNeg ai aj ak tk chi =>
    exact h.one_neg spectral_budget ai aj ak tk chi (other i ai) (other j aj) (hk k).minus
  | onePos ai aj ak _ chi =>
    exact h.one_pos spectral_budget ak chi (get i ai) (other j aj) (hk k).minus
  | allHigh ai aj ak _ _ _ count =>
    exact h.all_high spectral_budget ak count (get i ai) (get j aj) (hk k).minus
  | oNeg ai aj _ _ _ ok _ _ tk _ =>
    exact h.o_neg spectral_budget ok tk (get i ai) (get j aj) ((hk k).dead ok.inactive)
  | oPos ai _ ak _ oj _ _ _ tk _ =>
    exact h.o_pos spectral_budget ak oj tk (get i ai) ((hk j).dead oj.inactive) (hk k).minus

theorem frame_serves (hr : r.Legal) (hf : Fits plan r)
    (hs : Seal r.stage d g ω) (hp : plan.permit r.stage d ω)
    (ha : r.stage.shape.Active)
    (hn : n = 3) (hm : 2 ≤ (Shape.live (nodes r.x)).card)
    (hb : r.stage.b 0 = 1)
    (hk : ∀ u, Serves request sp (r.kids u) (r.ω u) (cap u)) :
    Serves request sp (r.tree d g) ω
      ((∑ i, cap i) + sp.moment ((r.tree d g).charge r.χ ω)) := by
  obtain ⟨i,j,k,h⟩ := high_triple (req := request) hr hf hs hp hn hm (hr.high_iff.mp hb)
  exact Serves.of_cubic h.angles.va h.angles.vb ha
    (not_leaf_of_some (r := r) d g (by omega)) (hr.seed.close_valid hs.inside) (h.resolve hr hk)

end Arbor.Cubic
end
end
