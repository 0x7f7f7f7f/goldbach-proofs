import Conjectures.EdgePublic.GeoSmoothToCapCount.Localization

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def arcW (a r : ℝ) := (bracket r)^(-a)
lemma arcW_pos (a r : ℝ) : 0 < arcW a r := Real.rpow_pos_of_pos (bracket_pos _) _
lemma arcW_diff (a r : ℝ) : HasDerivAt (arcW a)
    (-(2*r*a) * arcW a r / bracket r) r := by
  have hb : HasDerivAt bracket (2*r) r := by
    apply (((hasDerivAt_id' r).pow 2).const_add 1).congr_deriv
    norm_num
  apply (hb.rpow_const (p:=-a) (Or.inl (bracket_pos r).ne')).congr_deriv
  rw [Real.rpow_sub_one (bracket_pos _).ne']
  unfold arcW
  ring
lemma arcW_anti {a r s : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrs : r ≤ s) : arcW a s ≤ arcW a r := by
  apply Real.rpow_le_rpow_of_nonpos (bracket_pos _) _ (by linarith)
  exact add_le_add_right (pow_le_pow_left₀ hr hrs _) _
lemma arcW_norm {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    |deriv (arcW a) r| ≤ a * arcW a r := by
  rw [(arcW_diff a r).deriv, abs_div, abs_mul, abs_neg, abs_of_pos (arcW_pos _ _),
    abs_of_pos (bracket_pos _),abs_of_nonneg (by positivity : 0 ≤ 2*r*a)]
  apply (div_le_iff₀ (bracket_pos _)).mpr
  have h : 2*r ≤ bracket r := by unfold bracket; nlinarith [sq_nonneg (r-1)]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg ha (arcW_pos a r).le)]

lemma arcW_change {a r s : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrs : r < s) :
    |arcW a s - arcW a r| ≤ (s-r) * (a * arcW a r) := by
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope (arcW a) hrs
    (fun u _ => (arcW_diff a u).continuousAt.continuousWithinAt)
    (fun u _ => (arcW_diff a u).differentiableAt.differentiableWithinAt)
  have hn := arcW_norm ha (hr.trans hc.1.le)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hrs)] at hn
  rw [mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr hrs)).mp (hn.trans
    (mul_le_mul_of_nonneg_left (arcW_anti ha hr hc.1.le) ha))
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


lemma arcW_near {a r s : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |arcW a s - arcW a r| ≤ a * |s-r| * (arcW a s + arcW a r) := by
  have aux {u v : ℝ} (hu : 0 ≤ u) (h : u < v) :
      |arcW a v - arcW a u| ≤ a * |v-u| * (arcW a v + arcW a u) := by
    rw [abs_of_pos (sub_pos.mpr h)]
    apply (arcW_change ha hu h).trans
    linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr h.le)) (arcW_pos a v).le]
  rcases lt_trichotomy r s with h|h|h
  · exact aux hr h
  · simp [h]
  rw [abs_sub_comm,abs_sub_comm s r,add_comm]
  exact aux hs h

lemma Wmove {a : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (x y z : S d) :
    |W a t x z - W a t y z| ≤ a * (dist x y / t) * (W a t x z + W a t y z) := by
  apply (arcW_near (a:=a) (r:=dist y z / t) (s:=dist x z / t) ha (by positivity) (by positivity)).trans
  have h : |dist x z / t - dist y z / t| ≤ dist x y / t := by
    rw [← sub_div, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) ht.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha)
    (add_pos (Wpos a t x z) (Wpos a t y z)).le

lemma Wanti {a b : ℝ} (hab : a ≤ b) (x y : S d) : W b t x y ≤ W a t x y :=
  Real.rpow_le_rpow_of_exponent_le (bracket_ge _) (neg_le_neg hab)

lemma Worder {a : ℝ} (ha : 0 ≤ a) (ht : 0 < t) {x y z : S d}
    (h : dist x z ≤ dist y z) : W a t y z ≤ W a t x z :=
  arcW_anti ha (by positivity) (div_le_div_of_nonneg_right h ht.le)

lemma Wscale {a u : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hu : 0 < u) (hu' : u ≤ 1) (x y : S d) :
    W a (u*t) x y ≤ W a t x y := by
  unfold W weightR
  apply Real.rpow_le_rpow_of_nonpos (bracket_pos _) _ (neg_nonpos.mpr ha)
  unfold bracket
  rw [div_pow,div_pow,mul_pow]
  exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hu.le hu'))) _
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def normalP (d : ℕ) (p t : ℝ) := Real.sqrt (4+t^2)^((d:ℝ)-2*p) / scaleI d p
def maxP (d : ℕ) (p : ℝ) := (3:ℝ)^((d:ℝ)-2*p) / scaleI d p
lemma maxP_pos (hd : 2 ≤ d) (hp : 2*p < d) : 0 < maxP d p :=
  div_pos (by positivity) (scaleI_pos hd hp)
lemma normalP_pos (hd : 2 ≤ d) (hp : 2*p < d) (t : ℝ) : 0 < normalP d p t :=
  div_pos (by positivity) (scaleI_pos hd hp)
lemma normalP_le (hd : 2 ≤ d) (hp : 2*p < d) (ht : 0 < t) (ht' : t ≤ 2) :
    normalP d p t ≤ maxP d p := by
  apply div_le_div_of_nonneg_right _ (scaleI_pos hd hp).le
  apply Real.rpow_le_rpow (by positivity) _ (sub_nonneg.mpr hp.le)
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩

lemma PtoW (ht : 0 < t) (p : ℝ) (x y : S d) :
    P p t x y = normalP d p t / t^d * W (d-p) t x y := by
  rw [Wcomm, WpowK ht]
  unfold P normalP jac
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, Real.mul_rpow ht.le (by positivity)]
  have he : t ^ (2 * ((d:ℝ) - p)) = t ^ ((d:ℝ)-2*p) * t^d := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    congr 1
    ring
  rw [he]
  field_simp

lemma atomNorm (ht : 0 < t) (p : ℝ) (i j : ℕ) (x y : S d) :
    atomK p i j t x y = zeta t ^ i * (normalP d p t / t^d) * W ((d:ℝ)-p+j) t x y := by
  rw [atomK, PtoW ht, ← Wmul, Wtheta ht (j:ℝ), Real.rpow_natCast, dist_comm x y]
  ring
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


lemma atomMove (hd : 2 ≤ d) (hp : 2*p < d) (ht : 0 < t) (i j : ℕ) (x y z : S d) :
    |atomK p i j t x z - atomK p i j t y z| ≤
      ((d:ℝ)-p+j) * (dist x y / t * (P p t x z + P p t y z)) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ha : 0 < (d:ℝ)-p+j := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hn := normalP_pos hd hp t
  have hz : 0 < zeta t := theta_pos ht 2
  have hz' : zeta t ^ i ≤ 1 := pow_le_one₀ hz.le (theta_le ht 2)
  have hc : 0 ≤ normalP d p t / t^d := by positivity
  rw [atomNorm ht, atomNorm ht, ← mul_sub, abs_mul,abs_of_nonneg (by positivity : 0 ≤ zeta t ^ i *
    (normalP d p t / t^d)), PtoW ht, PtoW ht]
  have h₁ := mul_le_of_le_one_left hc hz'
  apply (mul_le_mul h₁ (Wmove ha.le ht x y z) (abs_nonneg _) hc).trans
  have hh := add_le_add (Wanti (t:=t) (a:=(d:ℝ)-p) (le_add_of_nonneg_right (Nat.cast_nonneg j)) x z)
    (Wanti (t:=t) (a:=(d:ℝ)-p) (le_add_of_nonneg_right (Nat.cast_nonneg j)) y z)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (show 0 ≤ ((d:ℝ)-p+j) * (dist x y / t) by positivity)) hc)
  exact le_of_eq (by ring)

lemma Profile.move (h : Profile p F) (hd : 2 ≤ d) (hp : 2*p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → ∀ x y z,
    |F t x z - F t y z| ≤ C * (dist x y / t * (P p t x z + P p t y z)) := by
  induction h with
  | atom i j =>
    refine ⟨(d:ℝ)-p+j,?_,fun _ ht => atomMove hd hp ht i j⟩
    linarith [Nat.cast_nonneg (α:=ℝ) j, show (2:ℝ) ≤ d by exact_mod_cast hd]
  | smul a _ ih =>
    obtain ⟨C,hc,h⟩ := ih
    refine ⟨(|a|+1)*C,by positivity,?_⟩
    intro t ht x y z
    rw [← mul_sub, abs_mul,mul_assoc]
    exact mul_le_mul (by linarith) (h t ht x y z) (abs_nonneg _) (by positivity)
  | add _ _ ih ig =>
    obtain ⟨C,hc,h⟩ := ih
    obtain ⟨D,hd',g⟩ := ig
    refine ⟨C+D,by positivity,?_⟩
    intro t ht x y z
    rw [add_mul,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h t ht x y z) (g t ht x y z))
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def A (p t : ℝ) (f : S d → ℝ) (x : S d) := smoothF (P p) (fun y => |f y|) x t
lemma A_nonneg (hd : 2 ≤ d) (hp : 2*p < d) (ht : 0 < t) (f : S d → ℝ) (x : S d) :
    0 ≤ A p t f x :=
  integral_nonneg fun y => mul_nonneg (Ppos hd hp ht x y).le (abs_nonneg _)

lemma smooth_bound (hd : 2 ≤ d) (hp : 2*p < d) (hF : Profile p F) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : S d → ℝ}, Integrable f (sigma d) →
      ∀ x t, 0 < t → |smoothF F f x t| ≤ C * A p t f x := by
  obtain ⟨C,hc,h⟩ := hF.bound hd hp
  refine ⟨C,hc,?_⟩
  intro f hf x t ht
  unfold A smoothF
  rw [← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (continuousTimes (hF.cont ht x) hf).abs
    ((continuousTimes (Pcont p ht x) hf.abs).const_mul C)
  intro y
  simp only [abs_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h t ht x y) (abs_nonneg _)

lemma smooth_move (hd : 2 ≤ d) (hp : 2*p < d) (hF : Profile p F) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : S d → ℝ}, Integrable f (sigma d) →
      ∀ x y t, 0 < t → |smoothF F f x t - smoothF F f y t| ≤
        C * (dist x y / t * (A p t f x + A p t f y)) := by
  obtain ⟨C,hc,h⟩ := hF.move hd hp
  refine ⟨C,hc,?_⟩
  intro f hf x y t ht
  have hi := continuousTimes (hF.cont ht x) hf
  have hj := continuousTimes (hF.cont ht y) hf
  have h₁ := continuousTimes (Pcont p ht x) hf.abs
  have h₂ := continuousTimes (Pcont p ht y) hf.abs
  unfold A smoothF
  rw [← integral_sub hi hj, ← integral_add h₁ h₂, ← integral_const_mul, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((hi.sub hj).abs) (((h₁.add h₂).const_mul (dist x y / t)).const_mul C)
  intro u
  simp only [Pi.sub_apply,Pi.add_apply, ← sub_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_right (h t ht x y u) (abs_nonneg (f u))).trans
  exact le_of_eq (by ring)
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def disk (μ : Measure (S d)) (a t : ℝ) (z : S d) := ∫ x, W a t x z ∂μ
lemma diskNN (μ : Measure (S d)) (a t : ℝ) (z : S d) : 0 ≤ disk μ a t z :=
  integral_nonneg fun x => (Wpos _ _ x z).le

lemma regDdisk (ht : 0 < t) (n : ℕ) (p : ℝ) (x z : S d) :
    t^(2*p) * regD p n t x z = (-2*slopeP p n) * W (indexP p n) t x z := by
  rw [WpowK ht, show 2*indexP p n = 2*p + 2*n + 2 by unfold indexP; ring,
    Real.rpow_add ht,Real.rpow_add ht,Real.rpow_mul_natCast ht.le, Real.rpow_two]
  unfold regD derivativeK
  ring

lemma smDdisk (μ ν : Measure (S d)) (ht : 0 < t) (n : ℕ) (p : ℝ) (z : S d) :
    t^(2*p) * smD μ ν p z n t = (-2*slopeP p n) *
      (disk μ (indexP p n) t z - disk ν (indexP p n) t z) := by
  unfold smD disk
  simp only [mul_sub, ← integral_const_mul, regDdisk ht]

theorem diskControl (n : ℕ) (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (c : ℝ), Adjusted μ ν p c → ∀ z t, 0 < t →
        |disk μ (indexP p n) t z - disk ν (indexP p n) t z| ≤
          C * t^(2*p) * A p t (pressure μ ν p c) z := by
  obtain ⟨H,hH,h⟩ := reconstructD d n hd hp
  obtain ⟨C,hc,hb⟩ := smooth_bound hd hp hH
  have hs := slopeP_pos hl n
  refine ⟨C / (2*slopeP p n),by positivity,?_⟩
  intro μ ν _ _ c ha z t ht
  have hx := hb (pressureInt μ ν hd hp c) z t ht
  rw [← h μ ν c ha z t ht] at hx
  have he := congrArg abs (smDdisk μ ν ht n p z)
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht _),abs_mul,neg_mul,abs_neg,
    abs_of_pos (show 0 < 2*slopeP p n by positivity)] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2*slopeP p n by positivity)
  rw [← he]
  apply (mul_le_mul_of_nonneg_left hx (Real.rpow_pos_of_pos ht (2*p)).le).trans
  apply le_of_eq
  field_simp
end CapScale
end
