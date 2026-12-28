import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.Dispersion
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkCore
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkWindow
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkGap
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRow

section FileWalkLabels

namespace AdjacentPair.Walk
open Finset
open scoped Classical
noncomputable section

def Labels (X W R : ℕ) (U : Finset ℤ) : Prop :=
  (∀ h ∈ U, (X:ℤ) ≤ h ∧ h < 2*X ∧ Even h ∧ bad h.toNat) ∧
  (∀ h ∈ U, ∀ k ∈ U, |h-k| ≤ R ∧ (W:ℤ) ∣ h-k)

variable {X W R : ℕ} {U A : Finset ℤ} {Y K ρ ξ κ : ℝ}

theorem Labels.sub (h : Labels X W R U) (ha : A ⊆ U) : Labels X W R A :=
  ⟨fun _ hx => h.1 _ (ha hx),fun _ hx _ hy => h.2 _ (ha hx) _ (ha hy)⟩

theorem Labels.diam (h : Labels X W R U) : Family.Diameter U X := by
  intro x hx y hy
  obtain ⟨ha,hb,_⟩ := h.1 x hx
  obtain ⟨hc,hd,_⟩ := h.1 y hy
  rw [abs_le]
  omega

def boxes (X W R : ℕ) := (range W) ×ˢ (range (2*X/(R+1)+1))
def color (W R n : ℕ) := (n % W,n/(R+1))

theorem color_box (hw : 0 < W) (R : ℕ) :
    ∀ x ∈ misses X, color W R x ∈ boxes X W R := by
  intro x hx
  have hu := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
  exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw),mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right hu.le))⟩

theorem color_near {x y : ℕ} (h : color W R x = color W R y) :
    |(x:ℤ)-y| ≤ R ∧ (W:ℤ) ∣ (x:ℤ)-y := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have h1' : y ≡ x [MOD W] := h1.symm
  rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd] at h1'
  refine ⟨?_,h1'⟩
  have hx := Nat.mod_add_div x (R+1)
  have hy := Nat.mod_add_div y (R+1)
  rw [h2] at hx
  have hx' := Nat.mod_lt x (by omega : 0 < R+1)
  have hy' := Nat.mod_lt y (by omega : 0 < R+1)
  rw [abs_le]
  omega

theorem pick_labels (hw : 0 < W) (hK : 0 < K)
    (hh : (boxes X W R).card * K < ((misses X).card:ℝ)) :
    ∃ U : Finset ℤ, U.Nonempty ∧ Labels X W R U ∧ K ≤ U.card := by
  obtain ⟨c,_,hc⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (color_box (X := X) hw R) (b := K) (by rwa [nsmul_eq_mul])
  let V := (misses X).filter fun x => color W R x = c
  let U := V.image (fun x : ℕ => (x:ℤ))
  have he : U.card = V.card := card_image_of_injective _ Int.ofNat_injective
  have hk : K ≤ U.card := by rw [he];exact hc.le
  refine ⟨U,card_pos.mp (by exact_mod_cast hK.trans_le hk),?_,hk⟩
  constructor
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2,_⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    obtain ⟨hl,hu⟩ := mem_Ico.mp h3
    exact ⟨by omega,by omega,by exact_mod_cast h4,by simpa⟩
  intro x hx y hy
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  exact color_near ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

def radius (X : ℕ) (ξ : ℝ) := ⌊(X:ℝ)^(1-2*ξ)⌋₊

theorem box_count (hx : 1 ≤ X) (hξ : 0 < ξ) (hw : (W:ℝ) ≤ Y) (hy : 20 ≤ Y) :
    ((boxes X W (radius X ξ)).card:ℝ) ≤ (X:ℝ)^(2*ξ)*Y^2 := by
  let R := radius X ξ
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have h1 : (1:ℝ) ≤ (X:ℝ)^(2*ξ) := Real.one_le_rpow hx' (by positivity)
  have h2 : ((2*X/(R+1):ℕ):ℝ) ≤ 2*(X:ℝ)^(2*ξ) := by
    have hr : (X:ℝ)^(1-2*ξ) ≤ ((R+1:ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (X:ℝ)^(1-2*ξ))
    calc
      _ ≤ ((2*X/(R+1):ℕ):ℝ) * ((R+1:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ 2*(X:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*X) (R+1)
      _ = _ := by rw [mul_assoc,← Real.rpow_add (by positivity),add_sub_cancel,Real.rpow_one]
  rw [boxes,card_product,card_range,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change (W:ℝ) * (((2*X/(R+1):ℕ):ℝ)+1) ≤ _
  calc
    _ ≤ Y * (3 * (X:ℝ)^(2*ξ)) := mul_le_mul hw (by linarith) (by positivity) (by positivity)
    _ = (X:ℝ)^(2*ξ) * (Y*3) := by ring
    _ ≤ _ := by rw [sq]; gcongr;linarith

theorem labels_many (hx : 1 ≤ X) (hξ : 0 < ξ) (hw : 0 < W) (hw' : (W:ℝ) ≤ Y)
    (hy : 20 ≤ Y) (hY : Y = (X:ℝ)^ρ) (he : κ + 2*ξ + 10*ρ ≤ 1/9)
    (hm : X < (misses X).card ^ 9) :
    ∃ U : Finset ℤ, U.Nonempty ∧ Labels X W (radius X ξ) U ∧
      (X:ℝ)^κ * Y^8 ≤ U.card := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hpos : 0 < (X:ℝ) := by positivity
  apply pick_labels hw (by positivity)
  have hp : (X:ℝ)^(1/9:ℝ) < (misses X).card := by
    apply lt_of_pow_lt_pow_left₀ 9 (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    exact_mod_cast hm
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right
    (box_count hx hξ hw' hy) (by positivity)).trans ?_) hp
  rw [show (X:ℝ)^(2*ξ)*Y^2 * ((X:ℝ)^κ*Y^8) =
    ((X:ℝ)^κ*(X:ℝ)^(2*ξ))*Y^10 by ring,hY,← Real.rpow_mul_natCast hpos.le,
    ← Real.rpow_add hpos,← Real.rpow_add hpos]
  apply Real.rpow_le_rpow_of_exponent_le hx'
  push_cast
  linarith only [he]

structure Choice (hu : U.Nonempty) (i j n : ℕ) (K Y : ℝ) : Prop where
  many : K * Y^6 ≤ U.card
  coarse : (Family.level hu i).law.peak * (Family.level hu (i+1)).law.support.card ≤ Y
  fine : ∀ l ≤ n, ((Family.level hu j).law.peak *
    (Family.level hu (j+1)).law.support.card)^l ≤ Y

open Filter

theorem choose (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n : ℕ, ∃ J : ℕ, ∀ᶠ X : ℕ in atTop, ∀ A : Finset ℤ, A.Nonempty →
      Family.Diameter A X → ∀ K : ℝ, K * ((X:ℝ)^ρ)^8 ≤ A.card →
      ∃ U ⊆ A, ∃ hu : U.Nonempty, ∃ i ≤ N, ∃ j ≤ J, Choice hu i j n K ((X:ℝ)^ρ) := by
  obtain ⟨σ,hσ,N,hN⟩ := Family.select hρ
  refine ⟨N,fun n => ?_⟩
  let β := min σ (ρ / (n+1:ℝ))
  have hb : 0 < β := by unfold β;positivity
  obtain ⟨τ,hτ,J,hJ⟩ := Family.select hb
  refine ⟨J,?_⟩
  filter_upwards [hN,hJ,eventually_ge_atTop 1] with X hf hg hx A ha hd K hk
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hpos : 0 < (X:ℝ) := by positivity
  obtain ⟨S,hs,hn,hsz,i,hi,hc⟩ := hf A ha hd
  obtain ⟨U,hu,hU,huz,j,hj,hf'⟩ := hg S hn (fun _ hx _ hy => hd _ (hs hx) _ (hs hy))
  have h1 (l : ℕ) (hl : l ≤ n+1) : ((X:ℝ)^β)^l ≤ (X:ℝ)^ρ := by
    rw [← Real.rpow_mul_natCast hpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    have hle : (l:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hl
    exact (mul_le_mul_of_nonneg_left hle hb.le).trans
      ((le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp (min_le_right _ _))
  have hb' : (X:ℝ)^β ≤ (X:ℝ)^ρ := by simpa using h1 1 (by omega)
  have hz := Real.rpow_le_rpow_of_exponent_le hx' (show β ≤ σ from min_le_left _ _)
  refine ⟨U,hu.trans hs,hU,i,hi,j,hj,?_,hc U hu hU (huz.trans
    (mul_le_mul_of_nonneg_right hz (by positivity))),?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < ((X:ℝ)^ρ)^2)
    rw [show ((X:ℝ)^ρ)^2 * (K * ((X:ℝ)^ρ)^6) = K * ((X:ℝ)^ρ)^8 by ring]
    refine hk.trans (hsz.trans ?_)
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (huz.trans
      (mul_le_mul_of_nonneg_right hb' (by positivity))) (by positivity)
  intro l hl
  have ht : 1 ≤ (X:ℝ)^τ := Real.one_le_rpow hx' (by positivity)
  have hsmall := hf' U Subset.rfl hU (le_mul_of_one_le_left (by positivity) ht)
  exact (pow_le_pow_left₀ (mul_nonneg (Family.level hU j).law.peak_pos.le
    (by positivity)) hsmall l).trans (h1 l (by omega))

end
end AdjacentPair.Walk

end FileWalkLabels

section FileWalkClose

namespace AdjacentPair.Walk
open Finset Real Filter
open AdjacentPair.Ord Selberg Reflect
open scoped Classical
noncomputable section

def crop (X : ℕ) (ξ : ℝ) := ⌊(X:ℝ)^(1-ξ)⌋₊

variable {X : ℕ} {ρ ξ κ r s C γ η ε : ℝ}

theorem crop_pow (X : ℕ) (ξ : ℝ) : (crop X ξ:ℝ) ≤ (X:ℝ)^(1-ξ) :=
  Nat.floor_le (by positivity)

theorem growth {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X : ℕ => (X:ℝ)^a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

theorem crop_wheel (hξ : 0 < ξ) :
    ∀ᶠ X : ℕ in atTop, crop X ξ * (wheel X)^10000 ≤ X := by
  filter_upwards [wheel_small (by positivity : 0 < ξ/10000),eventually_ge_atTop 1]
    with X hw hx
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have h : (crop X ξ:ℝ) * (wheel X:ℝ)^10000 ≤ (X:ℝ) := by
    refine (mul_le_mul (crop_pow X ξ) (pow_le_pow_left₀ (by positivity) hw _)
      (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_add hx']
    norm_num
  exact_mod_cast h

theorem radius_crop (hξ : 0 < ξ) (i : ℕ) :
    ∀ᶠ X : ℕ in atTop, (2:ℤ)^(i+1) * radius X ξ ≤ (crop X ξ:ℤ) := by
  filter_upwards [(growth hξ).eventually_ge_atTop (2^(i+1):ℝ),
    eventually_ge_atTop 1] with X hy hx
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have h : ((2:ℕ)^(i+1)*radius X ξ:ℕ) ≤ crop X ξ := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ (X:ℝ)^(1-ξ))).mpr
    push_cast
    have hr : (radius X ξ:ℝ) ≤ (X:ℝ)^(1-2*ξ) := Nat.floor_le (by positivity)
    exact (mul_le_mul hy hr (by positivity) (by positivity)).trans_eq (by
      rw [← Real.rpow_add hx',show ξ + (1 - 2*ξ) = 1-ξ by ring])
  exact_mod_cast h

theorem prime_short (hr : r/4 < 1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^(r/4)*8 < X := by
  filter_upwards [(growth (sub_pos.mpr hr)).eventually_gt_atTop 8,eventually_ge_atTop 1]
    with X hy hx
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  exact (mul_lt_mul_of_pos_left hy (by positivity : 0 < (X:ℝ)^(r/4))).trans_eq (by
    rw [← Real.rpow_add hx',add_sub_cancel,Real.rpow_one])

theorem log_short (hρ : 0 < ρ) (hc : 0 < C) (γ : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * log X + γ ≤ (X:ℝ)^ρ := by
  have h := (isLittleO_log_rpow_atTop hρ).bound (by positivity : 0 < 1/(2*C))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (growth hρ).eventually_ge_atTop (2*γ)] with X hh hy
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_natCast_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ (X:ℝ)^ρ)] at hh
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hh
  linarith only [hh,hy]

theorem major_short (r : ℝ) {m : ℕ} (hm : 2*r*m ≤ ρ) (hx : 1 ≤ X) :
    majorCap X r ^ m ≤ (X:ℝ)^ρ := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hr : (Selberg.cut X r:ℝ) ≤ (X:ℝ)^r := Nat.floor_le (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr 2) m).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hx'
  push_cast
  linarith only [hm]

theorem crop_small (hx : 1 ≤ X) (hr : 8*ρ ≤ ξ) :
    (crop X ξ:ℝ) * ((X:ℝ)^ρ)^8 ≤ X := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  refine (mul_le_mul_of_nonneg_right (crop_pow X ξ) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
  refine (Real.rpow_le_rpow_of_exponent_le hx' (z := 1) ?_).trans_eq (Real.rpow_one _)
  push_cast
  linarith only [hr]

theorem basic_bounds {W D : ℕ} {Y : ℝ} (hy : 20 ≤ Y)
    (hw : (W:ℝ) ≤ Y) (hyX : Y^8 ≤ X) (hd : (D:ℝ)*Y^8 ≤ X) :
    10*W ≤ X ∧ 8*D ≤ X := by
  have h1 : 1 ≤ Y := by linarith
  have h2 : Y^2 ≤ Y^8 := pow_le_pow_right₀ h1 (by decide)
  constructor
  · exact_mod_cast (show 10*(W:ℝ) ≤ X by
      apply le_trans _ (h2.trans hyX)
      rw [sq]
      exact mul_le_mul (by linarith) hw (by positivity) (by positivity))
  · exact_mod_cast (show 8*(D:ℝ) ≤ X by
      rw [mul_comm]
      apply le_trans _ hd
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hy,h2]) (by positivity))

def Estimates (κ s C η γ ξ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, D * (wheel X)^10000 ≤ X →
    (D : ℝ) ≤ (X : ℝ) ^ (1 - ξ) →
    ∃ V : ℤ → ℝ, RoughCol X (wheel X) s C V ∧
      O2 X (wheel X) D κ γ ε V ∧ O5 X (wheel X) η γ ε V

theorem reject (hκ : 0 < κ) (hc : 0 < C) (he : 0 < η) (hg : 0 < γ) (hξ : 0 < ξ)
    (hρ : 0 < ρ) (hρ' : 8*ρ ≤ ξ) (hρ'' : 8*ρ ≤ 1)
    (hr : 0 < r) (hrs : r/4 ≤ s) (hr' : r/4 < 1)
    (ho : Estimates κ s C η γ ξ) :
    ∃ n : ℕ, ∀ i : ℕ, 2*r*degree i ≤ ρ → ∀ j : ℕ,
      ∀ᶠ X : ℕ in atTop, ∀ U : Finset ℤ, ∀ hu : U.Nonempty,
        Labels X (wheel X) (radius X ξ) U →
        Choice hu i j n ((X:ℝ)^κ) ((X:ℝ)^ρ) → False := by
  obtain ⟨n,hn⟩ := gate (normCost_two hc hr hg) hg he
  refine ⟨n,fun i hi j => ?_⟩
  obtain ⟨H,δ,hH,hδ,barrier⟩ := hn j
  obtain ⟨ε,hε,hε1,accuracy⟩ := obtain_accuracy i j n hH hδ
  filter_upwards [ho ε hε,crop_wheel hξ,radius_crop hξ i,radius_crop hξ j,
    (growth hρ).eventually_ge_atTop 20,(growth hρ).eventually_ge_atTop (1/(ε/2)),
    wheel_small hρ,mass_bound hr,premium_small (degree i) (half_pos hε),prime_short hr',
    log_short hρ hc γ,eventually_ge_atTop 100] with
    X ho' hwc hri hrj hy he' hw' hm hp hshort hl hx U hu hU ch
  let W := wheel X
  let Y := (X:ℝ)^ρ
  let R := radius X ξ
  let D := crop X ξ
  let K := (X:ℝ)^κ
  let L := C * log X + γ
  have hx1 : 1 ≤ X := by omega
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx1
  have hy1 : 1 ≤ Y := le_trans (by norm_num) hy
  have hyX : Y^8 ≤ X := by
    unfold Y
    rw [← Real.rpow_mul_natCast (by positivity)]
    refine (Real.rpow_le_rpow_of_exponent_le hx' (z := 1) ?_).trans_eq (Real.rpow_one _)
    push_cast
    linarith only [hρ'']
  have hd := crop_small hx1 hρ'
  obtain ⟨hw10,hd8⟩ := basic_bounds hy hw' hyX hd
  obtain ⟨h,hh⟩ := id hu
  obtain ⟨ha,hb,hc',_⟩ := hU.1 h hh
  have hh' : |h| ≤ 2*X := abs_le.mpr ⟨by omega,hb.le⟩
  have hw : 0 < W := wheel_pos X
  obtain ⟨a,l,u,w⟩ := exists_window hx hw (by unfold W;omega) ha hb.le hc'
  have hi' := w.ne hw hw10
  have hε2 : 1/Y ≤ ε/2 := (div_le_iff₀ (by positivity : 0 < Y)).mpr
    ((div_le_iff₀' (by positivity : 0 < ε/2)).mp he')
  have hK : 1 ≤ K := Real.one_le_rpow hx' hκ.le
  have hL : 0 ≤ L := add_nonneg (mul_nonneg hc.le (log_natCast_nonneg _)) hg.le
  have hcap := major_short r hi hx1
  have hs := make_sieve (i := i) (R := (R:ℤ)) w hw hw10 hh' hy hw' hyX hε2 hm.1
    hcap (hp r) (hri.trans (by omega))
  obtain ⟨V,hv,h2,h5⟩ := ho' D hwc (crop_pow X ξ)
  have hd' := make_data (R := (R:ℤ)) (j := j) w hw hw10 hc hr hg hm.1
    (Real.rpow_le_rpow_of_exponent_le hx' hrs) hshort (zero_lt_one.trans_le hK)
    (hm.2 W hw) hv h2 h5 hrj hd8
  have thin (k : ℕ) (ht : 2^(k+1)*(R:ℤ) ≤ (D:ℤ)) :
      Thin (domain W h a l u) h (2^(k+1)*R) W (1/Y^4) := by
    apply w.thin hw hw10 hy hw' (by positivity)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (((2:ℤ)^(k+1)*(R:ℤ):ℤ):ℝ) ≤ D)
      (by positivity)).trans hd
  let A := (Family.level hu i).law
  let B := (Family.level hu j).law
  have q : Reflect.Budget hu i j n Y (1/Y^4) L (majorCap X r) K A.peak B.peak :=
    ⟨hy1,rfl,hK,ch.many,hs.cap,hcap,hL,hl,A.peak_pos.le,ch.coarse,Family.level_cap hu j,
      B.peak_pos.le,ch.fine⟩
  have hz : ∀ a ∈ U, a ≠ 0 := by
    intro x h
    have hv' := (hU.1 x h).1
    omega
  apply barrier hi' hu hh hz hU.2 A.le_peak B.le_peak hε.le hε1
    (by positivity) (zero_lt_one.trans_le hK) hL (thin i hri) (thin j hrj)
    hs hd' _ (accuracy q (hε2.trans (by linarith)))
  intro x y hx' hy' hxy
  obtain ⟨hxn,hxp⟩ := restrict_prime hx'
  obtain ⟨hyn,hyp⟩ := restrict_prime hy'
  exact (hU.1 _ hxy).2.2.2 ⟨x.toNat,y.toNat,hxp,hyp,by omega⟩

/-- The ordinary column on the primorial progressions implies the original
eventual bound. Selection precedes the choice of the sieve exponent, and
the second selection is uniform for every fixed approximation degree. -/
theorem transfer (h : Ordinary wheel) : Target := by
  obtain ⟨κ,s,C,η,γ,ξ,hκ,_,hs,hc,hη,hγ,hξ,hgap,ho⟩ := h
  let ρ := min (ξ/8) (min (1/8) ((1/9-(κ+2*ξ))/10))
  have hp : 0 < ρ := by
    have h0 := sub_pos.mpr hgap
    unfold ρ
    positivity
  have hp1 : 8*ρ ≤ ξ := by
    have h : ρ ≤ ξ/8 := min_le_left _ _
    linarith
  have hp2 : 8*ρ ≤ 1 := by
    have h : ρ ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hp3 : κ+2*ξ+10*ρ ≤ 1/9 := by
    have h : ρ ≤ (1/9-(κ+2*ξ))/10 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨N,hN⟩ := choose hp
  let r := min s (min 1 (ρ/(2*degree N)))
  have hd : 0 < degree N := by have := degree_ge N;omega
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r/4 ≤ s := by
    have h : r ≤ s := min_le_left _ _
    linarith
  have hr2 : r/4 < 1 := by
    have h : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr3 : ∀ i ≤ N, 2*r*degree i ≤ ρ := by
    intro i hi
    have h : r ≤ ρ / (2*degree N) := (min_le_right _ _).trans (min_le_right _ _)
    have hle : degree i ≤ degree N := by
      unfold degree
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have h' := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hle : (degree i:ℝ) ≤ degree N) hr.le
    linarith only [h',(le_div_iff₀ (by positivity)).mp h]
  obtain ⟨n,hn⟩ := reject hκ hc hη hγ hξ hp hp1 hp2 hr hr1 hr2 ho
  obtain ⟨J,hJ⟩ := hN n
  have hall : ∀ᶠ X : ℕ in atTop, ∀ i ∈ Iic N, ∀ j ∈ Iic J,
      ∀ U : Finset ℤ, ∀ hu : U.Nonempty, Labels X (wheel X) (radius X ξ) U →
      Choice hu i j n ((X:ℝ)^κ) ((X:ℝ)^ρ) → False :=
    (eventually_all_finset _).mpr fun i hi =>
      (eventually_all_finset _).mpr fun j _ => hn i (hr3 i (mem_Iic.mp hi)) j
  apply close_target
  rw [← eventually_atTop]
  filter_upwards [hall,hJ,wheel_small hp,(growth hp).eventually_ge_atTop 20,
    eventually_ge_atTop 1] with X hbad hv hw hy hx
  by_contra! hm
  obtain ⟨A,ha,hl,hsize⟩ := labels_many hx hξ (wheel_pos X) hw hy rfl hp3 hm
  obtain ⟨U,hu,hU,i,hi,j,hj,hc'⟩ := hv A ha hl.diam _ hsize
  exact hbad i (mem_Iic.mpr hi) j (mem_Iic.mpr hj) U hU (hl.sub hu) hc'

end
end AdjacentPair.Walk

end FileWalkClose

section FileWalkKlTable

namespace AdjacentPair.Projective
open Finset Conjectures.SieveParity.KloostermanGeneralWeilBound_aux
open scoped Classical
noncomputable section

namespace Kl

variable {q : ℕ} [NeZero q]

/-- Keep both variables until taking the unit part in the first coordinate. -/
def line (a b c x y : ZMod q) :=
  if x*y = c then ZMod.stdAddChar (a*x+b*y) else 0

def slice (q : ℕ) [NeZero q] (a b c : ℤ) (x : ZMod q) :=
  ∑ y : ZMod q, line a b c x y

def table (q : ℕ) (a b c : ℤ) :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∑ x : ZMod q, slice q a b c x

lemma table_sum (q : ℕ) [NeZero q] (a b c : ℤ) :
    table q a b c = ∑ x : ZMod q, slice q a b c x := by
  rw [table,dite_eq_right (NeZero.ne q)]

lemma line_char (a b c x y : ZMod q) :
    (q:ℂ) * line a b c x y =
      ∑ z : ZMod q, ZMod.stdAddChar (a*x+b*y+c*z-x*y*z) := by
  have he (z : ZMod q) : a*x+b*y+c*z-x*y*z = (a*x+b*y)+(c-x*y)*z := by ring
  simp_rw [he,AddChar.map_add_eq_mul]
  rw [← mul_sum,char_sum]
  unfold line
  by_cases h : x*y = c
  · rw [h,sub_self,ite_eq_left rfl,ite_eq_left rfl,mul_comm,AddChar.map_add_eq_mul]
  rw [ite_eq_right h,ite_eq_right (sub_ne_zero.mpr (Ne.symm h)),mul_zero,mul_zero]

lemma table_symm (q : ℕ) [NeZero q] (a b c : ℤ) :
    table q a b c = table q c b a := by
  rw [table_sum,table_sum]
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0)
  simp only [slice,mul_sum,line_char]
  rw [sum_comm (s := univ) (t := univ)]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  congr 1
  ring

lemma unit_slice (q : ℕ) [NeZero q] (a b c : ℤ) (u : (ZMod q)ˣ) :
    slice q a b c u = ZMod.stdAddChar ((a:ZMod q)*(u:ZMod q) +
      ((b*c:ℤ):ZMod q)*(↑u⁻¹:ZMod q)) := by
  have he (y : ZMod q) : (u:ZMod q)*y = c ↔ y = (↑u⁻¹:ZMod q)*(c:ZMod q) := by
    constructor
    · intro h
      rw [← h,← mul_assoc,Units.inv_mul,one_mul]
    · rintro rfl
      rw [← mul_assoc,Units.mul_inv,one_mul]
  unfold slice line
  simp only [he,sum_ite_eq',mem_univ,ite_true,Int.cast_mul]
  congr 1
  ring

lemma units_kl (q : ℕ) [NeZero q] (a b c : ℤ) :
    ∑ x ∈ range q with x.Coprime q, slice q a b c x = kl q a (b*c) := by
  rw [← unit_range,kl_units]
  exact sum_congr rfl fun u _ => unit_slice _ _ _ _ u

variable {d : ℕ} [NeZero d]

lemma factor_line (a b c : ℤ) (u : ℕ) (y : ZMod (q*d)) :
    line (q := q*d) a ((d*b:ℤ):ZMod (q*d)) ((d*c:ℤ):ZMod (q*d))
      ((d*u:ℕ):ZMod (q*d)) y =
    line (q := q) a b c u (ZMod.castHom (Nat.dvd_mul_right q d) (ZMod q) y) := by
  unfold line
  push_cast
  have he : (d:ZMod (q*d)) * u * y = d*c ↔
      (u:ZMod q) * ZMod.castHom (Nat.dvd_mul_right q d) (ZMod q) y = c := by
    rw [← sub_eq_zero, mul_assoc,← mul_sub,zmod_mul_modulus_eq_zero_iff,
      map_sub,map_mul,map_natCast,map_intCast,sub_eq_zero]
  simp only [he]
  split
  · rw [show (a:ZMod (q*d))*(d*u)+d*b*y = d*(a*u+b*y) by ring,
      stdAddChar_mul_modulus_cast,map_add,map_mul,map_mul,map_intCast,map_intCast,map_natCast]
  · rfl

lemma factor_slice (q d : ℕ) [NeZero q] [NeZero d] (a b c : ℤ) (u : ℕ) :
    slice (q*d) a (d*b) (d*c) (↑(d*u:ℕ)) = (d:ℂ) * slice q a b c u := by
  unfold slice
  simp_rw [factor_line]
  exact oddPrimePower_sum_reduction q d _

lemma slice_mod_zero (a b c : ℤ) (u : ℕ) (hc : ¬(d:ℤ) ∣ c) :
    slice (q*d) a b c (↑(d*u:ℕ)) = 0 := by
  unfold slice line
  apply sum_eq_zero
  intro y _
  apply ite_eq_right
  intro h
  have hh := congrArg (ZMod.castHom (Nat.dvd_mul_left d q) (ZMod d)) h
  rw [Nat.cast_mul,map_mul,map_mul,map_natCast,map_natCast,map_intCast,
    ZMod.natCast_self,zero_mul,zero_mul] at hh
  exact hc (ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.mp hh.symm)

lemma slice_char_zero (a b c : ℤ) (u : ℕ) (hb : ¬(d:ℤ) ∣ b) :
    slice (q*d) a b c (↑(d*u:ℕ)) = 0 := by
  let e := ZMod.stdAddChar ((b:ZMod (q*d))*(q:ZMod (q*d)))
  have he : e ≠ 1 := by
    intro h
    have hz : (b:ZMod (q*d))*(q:ZMod (q*d)) = 0 :=
      ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
    rw [← Int.cast_natCast q,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_mul,mul_comm (q:ℤ),mul_dvd_mul_iff_right (by exact_mod_cast NeZero.ne q : (q:ℤ) ≠ 0)] at hz
    exact hb hz
  let f := line (q := q*d) a b c (↑(d*u:ℕ))
  have hf (y : ZMod (q*d)) : f (y+q) = f y * e := by
    have hx : ((d*u:ℕ):ZMod (q*d)) * (y+q) = ((d*u:ℕ):ZMod (q*d)) * y := by
      rw [mul_add, Nat.cast_mul, show (d:ZMod (q*d))*u*q = ((q*d:ℕ):ZMod (q*d))*u by push_cast;ring,
        ZMod.natCast_self,zero_mul,add_zero]
    unfold f line e
    rw [hx,mul_add (b:ZMod (q*d)),← add_assoc,AddChar.map_add_eq_mul]
    split <;> simp
  have hm : (∑ y, f y) * e = ∑ y, f y := by
    rw [sum_mul]
    simp_rw [← hf]
    exact Equiv.sum_comp (Equiv.addRight (q:ZMod (q*d))) f
  change ∑ y, f y = 0
  by_contra h
  exact he ((mul_eq_left₀ h).mp hm)

lemma slice_at_divisor {q d : ℕ} [NeZero q] (hd : d ∈ q.divisors)
    (a b c : ℤ) (u : ℕ) [NeZero (q/d)] :
    slice q a b c (↑(d*u:ℕ)) =
      if (d:ℤ) ∣ c ∧ (d:ℤ) ∣ b then (d:ℂ) * slice (q/d) a (b/d) (c/d) u else 0 := by
  have h := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  generalize he : q/d = k at *
  subst q
  split
  · rename_i hh
    have hv := factor_slice k d a (b/d) (c/d) u
    rwa [Int.mul_ediv_cancel' hh.2,Int.mul_ediv_cancel' hh.1] at hv
  rename_i hn
  by_cases hc : (d:ℤ) ∣ c
  · exact slice_char_zero _ _ _ _ (fun h => hn ⟨hc,h⟩)
  · exact slice_mod_zero _ _ _ _ hc

lemma div_ne {q d : ℕ} (hd : d ∈ q.divisors) : NeZero (q/d) := by
  obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp hd
  exact ⟨by intro h; have hs := Nat.div_mul_cancel hd;rw [h,zero_mul] at hs;exact hq hs.symm⟩

open scoped ArithmeticFunction.Moebius

lemma units_table (q : ℕ) [NeZero q] (a b c : ℤ) :
    kl q a (b*c) =
      ∑ d ∈ q.divisors.filter (fun d : ℕ => (d:ℤ) ∣ c ∧ (d:ℤ) ∣ b),
        (μ d:ℂ)*d * table (q/d) a (b/d) (c/d) := by
  rw [← units_kl,sum_unit_expansion,sum_filter]
  apply sum_congr rfl
  intro d hd
  have : NeZero (q/d) := div_ne hd
  simp_rw [slice_at_divisor hd]
  by_cases h : (d:ℤ) ∣ c ∧ (d:ℤ) ∣ b
  · simp only [h,true_and,ite_true]
    rw [← mul_sum,← mul_assoc,table_sum,full_range]
  simp only [h,ite_false,sum_const_zero,mul_zero]

lemma table_units (q : ℕ) [NeZero q] (a b c : ℤ) :
    table q a b c =
      ∑ d ∈ q.divisors.filter (fun d : ℕ => (d:ℤ) ∣ c ∧ (d:ℤ) ∣ b),
        (d:ℂ) * kl (q/d) a (b/d * (c/d)) := by
  rw [table_sum,full_range,sum_layers,sum_filter]
  apply sum_congr rfl
  intro d hd
  have : NeZero (q/d) := div_ne hd
  simp_rw [slice_at_divisor hd]
  by_cases h : (d:ℤ) ∣ c ∧ (d:ℤ) ∣ b
  · simp only [h,true_and,ite_true]
    rw [← mul_sum,units_kl]
  simp only [h,ite_false,sum_const_zero]

end Kl

open scoped ArithmeticFunction.Moebius

/-- Signed Selberg interchange. The auxiliary complete sum is symmetric in
the first frequency and the target product. Extracting primitive points
on one side, and stratifying the other by their gcd, gives the two divisor
sums also for zero frequencies and noncoprime moduli. -/
theorem kl_switch (q : ℕ) (m n F : ℤ) :
    kl q m (n*F) =
      ∑ d ∈ q.divisors.filter (fun d : ℕ => (d:ℤ) ∣ F ∧ (d:ℤ) ∣ n),
        (μ d : ℂ) * d *
          ∑ e ∈ (q/d).divisors.filter (fun e : ℕ => (e:ℤ) ∣ m ∧ (e:ℤ) ∣ n/d),
            (e:ℂ)*kl (q/d/e) (F/d) (m/e * (n/d/e)) := by
  by_cases h : q = 0
  · simp [h,kl]
  have : NeZero q := ⟨h⟩
  rw [Kl.units_table]
  apply sum_congr rfl
  intro d hd
  have : NeZero (q/d) := Kl.div_ne (mem_filter.mp hd).1
  rw [Kl.table_symm,Kl.table_units]
  apply congrArg (fun z => (μ d:ℂ)*d*z)
  apply sum_congr rfl
  intro e _
  rw [mul_comm (m/e)]

/-- Exact cancellation of the two divisor weights with the modulus. -/
theorem kl_switch_normalized (q : ℕ) (m n F : ℤ) :
    kl q m (n*F) / (q:ℂ) =
      ∑ d ∈ q.divisors.filter (fun d : ℕ => (d:ℤ) ∣ F ∧ (d:ℤ) ∣ n),
        (μ d : ℂ) *
          ∑ e ∈ (q/d).divisors.filter (fun e : ℕ => (e:ℤ) ∣ m ∧ (e:ℤ) ∣ n/d),
            kl (q/d/e) (F/d) (m/e * (n/d/e)) / ((q/d/e:ℕ):ℂ) := by
  rw [kl_switch,sum_div]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum,sum_div,mul_sum]
  apply sum_congr rfl
  intro e he
  have hd' := (mem_filter.mp hd).1
  have he' := (mem_filter.mp he).1
  have hd0 := Nat.pos_of_mem_divisors hd'
  have he0 := Nat.pos_of_mem_divisors he'
  have hx : (q:ℂ) = (d:ℂ) * ((e:ℂ)*((q/d/e:ℕ):ℂ)) := by
    exact_mod_cast (show q = d * (e * (q/d/e)) by
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp he').1,
        Nat.mul_div_cancel' (Nat.mem_divisors.mp hd').1])
  rw [hx]
  have hd1 : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have he1 : (e:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he0.ne'
  have ht : ((q/d/e:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Kl.div_ne he').out
  field_simp

end
end AdjacentPair.Projective

end FileWalkKlTable

section FileWalkKlNorm

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {X q d e f m : ℕ} {n : ℤ}

def pack (X : ℕ) (g : ℕ → ℕ → ℂ) :=
  ∑ d ∈ Icc 1 X, ∑ e ∈ Icc 1 X, (μ d:ℂ) * g d e

lemma pack_sum {ι : Type*} {S : Finset ι} {g : ι → ℂ} {h : ℕ → ℕ → ι → ℂ}
    (hS : ∀ x ∈ S, g x = pack X (fun d e => h d e x)) :
    ∑ x ∈ S, g x = pack X (fun d e => ∑ x ∈ S, h d e x) := by
  rw [sum_congr rfl hS]
  simp only [pack,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma pack_left {a b : ℂ} {g : ℕ → ℕ → ℂ} (h : b = pack X g) :
    a * b = pack X (fun d e => a * g d e) := by
  rw [h,pack,pack]
  simp only [mul_sum]
  exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring

lemma nat_product {q d e : ℕ} (hd : 0 < d) :
    d*e ∣ q ↔ d ∣ q ∧ e ∣ q/d := by
  constructor
  · rintro ⟨v,rfl⟩
    rw [mul_assoc,Nat.mul_div_cancel_left _ hd]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  rintro ⟨h,h'⟩
  simpa only [Nat.mul_div_cancel' h] using Nat.mul_dvd_mul_left d h'

lemma int_product {n : ℤ} {d e : ℕ} (hd : 0 < d) :
    (↑(d*e:ℕ):ℤ) ∣ n ↔ (d:ℤ) ∣ n ∧ (e:ℤ) ∣ n/d := by
  rw [Nat.cast_mul]
  constructor
  · rintro ⟨v,rfl⟩
    rw [mul_assoc,Int.mul_ediv_cancel_left _ (by positivity : (d:ℤ) ≠ 0)]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  rintro ⟨h,h'⟩
  simpa only [Int.mul_ediv_cancel' h] using mul_dvd_mul_left (d:ℤ) h'

lemma restrict (hq : 0 < q) (hf : f ∈ Icc 1 X) (n : ℤ) :
    (q.divisors.filter (fun d : ℕ => (d:ℤ) ∣ f ∧ (d:ℤ) ∣ n)) =
      (Icc 1 X).filter (fun d => d ∣ q ∧ d ∣ f ∧ (d:ℤ) ∣ n) := by
  ext d
  simp only [mem_filter,Nat.mem_divisors,Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨⟨hd,_⟩,hf',hn⟩
    obtain ⟨hf₁,hf₂⟩ := mem_Icc.mp hf
    exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hq,(Nat.le_of_dvd hf₁ hf').trans hf₂⟩,hd,hf',hn⟩
  exact fun h => ⟨⟨h.2.1,hq.ne'⟩,h.2.2⟩

def revised (q f m : ℕ) (n : ℤ) (d e : ℕ) :=
  kl (q/d/e) ((f:ℤ)/d) ((m:ℤ)/e * (n/d/e)) / ((q/d/e:ℕ):ℂ)

lemma switch (hq : 0 < q) (hf : f ∈ Icc 1 X) (hm : m ∈ Icc 1 X) (n : ℤ) :
    kl q m (f * n) / (q:ℂ) = pack X (fun d e =>
      if d ∣ f ∧ e ∣ m ∧ (↑(d*e:ℕ):ℤ) ∣ n ∧ d*e ∣ q then revised q f m n d e else 0) := by
  rw [mul_comm (f:ℤ),kl_switch_normalized,restrict hq hf,pack,sum_filter]
  apply sum_congr rfl
  intro d hd
  have hd' := (mem_Icc.mp hd).1
  split
  · rename_i hg
    have hpos := Nat.div_pos (Nat.le_of_dvd hq hg.1) hd'
    rw [restrict hpos hm,sum_filter,mul_sum]
    apply sum_congr rfl
    intro e _
    congr 1
    apply if_congr _ rfl rfl
    rw [int_product hd',nat_product hd']
    tauto
  rename_i hg
  symm
  apply sum_eq_zero
  intro e _
  rw [ite_eq_right (by rw [int_product hd',nat_product hd'];tauto),mul_zero]

end
end AdjacentPair.Projective.Switch

end FileWalkKlNorm

section FileWalkKlLevel

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


structure Packet where
  X : ℕ
  P : ℝ
  V : ℝ
  J : ℝ
  M : ℝ
  L : Finset ℕ
  F : Finset ℕ
  I : Finset ℕ
  c : Duo → ℂ
  ω : ℕ → ℂ
  a : ℕ → ℂ
  w₁ : Duo → ℝ → ℂ
  w₂ : Duo → ℝ → ℂ
  ψ : Duo → ℝ → ℂ

namespace Packet
variable (p : Packet)

def pairs := (p.L ×ˢ p.L).filter fun z => z.1.Coprime z.2

def freq (z : Duo) := p.F.filter fun f => f.Coprime (z.1*z.2)

def jband (z : Duo) (i : ℤ) := (band (2*p.J)).filter fun j => det z.1 z.2 i j ≠ 0

def moduli := Icc 1 ⌊64*p.P⌋₊

def vary (z : Duo) (r : ℕ) := p.ψ z ((r:ℝ)*(z.1*z.2)/(p.P*p.V^2))

def base (z : Duo) (f m : ℕ) (n : ℤ) :=
  ∑ r ∈ p.moduli, kl (r*(z.1*z.2)) m (f*n) / ((r*(z.1*z.2):ℕ):ℂ) * p.vary z r

def raw (z : Duo) :=
  ∑ f ∈ p.freq z, p.ω f * ∑ m ∈ p.I, p.a m *
    ∑ i ∈ band (2*p.J), p.w₁ z (i/p.J) *
      ∑ j ∈ p.jband z i, p.w₂ z (j/p.J) * p.base z f m (det z.1 z.2 i j)

def original := ∑ z ∈ p.pairs, p.c z * p.raw z

def post (z : Duo) (d e f m : ℕ) (n : ℤ) :=
  ∑ r ∈ p.moduli with d*e ∣ r*(z.1*z.2),
    revised (r*(z.1*z.2)) f m n d e * p.vary z r

def cell (z : Duo) (d e f m : ℕ) :=
  ∑ i ∈ band (2*p.J), p.w₁ z (i/p.J) *
    ∑ j ∈ p.jband z i with (↑(d*e:ℕ):ℤ) ∣ det z.1 z.2 i j,
      p.w₂ z (j/p.J) * p.post z d e f m (det z.1 z.2 i j)

def entry (z : Duo) (d e : ℕ) :=
  ∑ f ∈ p.freq z with d ∣ f, p.ω f * ∑ m ∈ p.I with e ∣ m, p.a m * p.cell z d e f m

def block (d e : ℕ) := ∑ z ∈ p.pairs, p.c z * p.entry z d e

variable {p} {z : Duo} {d e f m : ℕ}

lemma base_eq (hz : 0 < z.1*z.2) (hf : f ∈ Icc 1 p.X) (hm : m ∈ Icc 1 p.X) (n : ℤ) :
    p.base z f m n = pack p.X (fun d e =>
      if d ∣ f ∧ e ∣ m ∧ (↑(d*e:ℕ):ℤ) ∣ n then p.post z d e f m n else 0) := by
  let W (d e r : ℕ) := if d ∣ f ∧ e ∣ m ∧ (↑(d*e:ℕ):ℤ) ∣ n ∧ d*e ∣ r*(z.1*z.2) then
    revised (r*(z.1*z.2)) f m n d e * p.vary z r else 0
  have hw (r : ℕ) (hr : r ∈ p.moduli) :
      kl (r*(z.1*z.2)) m (f*n) / ((r*(z.1*z.2):ℕ):ℂ) * p.vary z r =
        pack p.X (fun d e => W d e r) := by
    have hr' := (mem_Icc.mp hr).1
    rw [mul_comm]
    apply (pack_left (a := p.vary z r) (switch (Nat.mul_pos hr' hz) hf hm n)).trans
    apply congrArg (pack p.X)
    funext d e
    unfold W
    split <;> simp [mul_comm]
  apply (pack_sum (h := W) hw).trans
  apply congrArg (pack p.X)
  funext d e
  by_cases h : d ∣ f ∧ e ∣ m ∧ (↑(d*e:ℕ):ℤ) ∣ n
  · rw [ite_eq_left h,post,sum_filter]
    exact sum_congr rfl fun r _ => by unfold W;apply if_congr _ rfl rfl;tauto
  rw [ite_eq_right h]
  exact sum_eq_zero fun r _ => by unfold W;apply ite_eq_right;tauto

lemma raw_eq (hz : 0 < z.1*z.2) (hf : p.F ⊆ Icc 1 p.X) (hm : p.I ⊆ Icc 1 p.X) :
    p.raw z = pack p.X (p.entry z) := by
  unfold raw
  have hh (f : ℕ) (hf' : f ∈ p.freq z) (m : ℕ) (hm' : m ∈ p.I) :
      (∑ i ∈ band (2*p.J), p.w₁ z (i/p.J) *
        ∑ j ∈ p.jband z i, p.w₂ z (j/p.J) * p.base z f m (det z.1 z.2 i j)) =
      pack p.X (fun d e => if d ∣ f ∧ e ∣ m then p.cell z d e f m else 0) := by
    let W (d e : ℕ) (i j : ℤ) := p.w₁ z (i/p.J) * (p.w₂ z (j/p.J) *
      if d ∣ f ∧ e ∣ m ∧ (↑(d*e:ℕ):ℤ) ∣ det z.1 z.2 i j
      then p.post z d e f m (det z.1 z.2 i j) else 0)
    have hw (i : ℤ) (_hi : i ∈ band (2*p.J)) :
        p.w₁ z (i/p.J) * (∑ j ∈ p.jband z i, p.w₂ z (j/p.J) *
          p.base z f m (det z.1 z.2 i j)) =
        pack p.X (fun d e => ∑ j ∈ p.jband z i, W d e i j) := by
      rw [mul_sum]
      apply pack_sum
      exact fun j _ => pack_left (pack_left (base_eq hz (hf (mem_filter.mp hf').1) (hm hm') _))
    apply (pack_sum (h := fun d e i => ∑ j ∈ p.jband z i, W d e i j) hw).trans
    apply congrArg (pack p.X)
    funext d e
    split
    · rename_i hv
      unfold cell
      apply sum_congr rfl
      intro i _
      simp only [W,hv.1,hv.2,true_and,sum_filter,mul_sum,mul_ite,mul_zero]
    rename_i hv
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    have hno : ¬ (d ∣ f ∧ e ∣ m ∧ (↑(d*e:ℕ):ℤ) ∣ det z.1 z.2 i j) :=
      fun h => hv ⟨h.1,h.2.1⟩
    unfold W
    rw [ite_eq_right hno,mul_zero,mul_zero]
  let T (d e f m : ℕ) :=
    p.ω f * (p.a m * if d ∣ f ∧ e ∣ m then p.cell z d e f m else 0)
  apply (pack_sum (X := p.X) (S := p.freq z) (g := fun f => p.ω f * ∑ m ∈ p.I, p.a m *
    ∑ i ∈ band (2*p.J), p.w₁ z (i/p.J) *
      ∑ j ∈ p.jband z i, p.w₂ z (j/p.J) * p.base z f m (det z.1 z.2 i j))
    (h := fun d e f => ∑ m ∈ p.I, T d e f m) (fun f hf' => by
      rw [mul_sum]
      apply pack_sum
      exact fun m hm' => pack_left (pack_left (hh f hf' m hm')))).trans
  apply congrArg (pack p.X)
  funext d e
  rw [entry,sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases h : d ∣ f <;> simp [T,h,sum_filter,mul_sum]

lemma block_eq (p : Packet) (hz : ∀ z ∈ p.pairs, 0 < z.1*z.2)
    (hf : p.F ⊆ Icc 1 p.X) (hm : p.I ⊆ Icc 1 p.X) :
    p.original = pack p.X p.block := by
  unfold original block
  apply pack_sum
  exact fun z h => pack_left (raw_eq (hz _ h) hf hm)


end Packet

end
end AdjacentPair.Projective.Switch

end FileWalkKlLevel

section FileWalkKlStep

namespace AdjacentPair.Projective.Switch
open Finset Filter Long
open scoped Classical
noncomputable section


structure Step where
  d : ℕ
  e : ℕ
  a : ℕ
  b : ℕ

namespace Step
variable (g : Step)

def E := g.a*g.b
def D := g.d*(g.e/g.E)

def lower (z : Duo) : Duo := (z.1/g.a,z.2/g.b)
def lift (q : Duo) : Duo := (q.1*g.a,q.2*g.b)

structure Good (z : Duo) : Prop where
  dpos : 0 < g.d
  epos : 0 < g.e
  zpos : 0 < z.1*z.2
  coprime : z.1.Coprime z.2
  unit : g.d.Coprime (z.1*z.2)
  left : g.a = g.e.gcd z.1
  right : g.b = g.e.gcd z.2

lemma reduce_div {e a b : ℕ} (ha : 0 < a) (hb : a*b ∣ e) : e/(a*b) ∣ e/a := by
  have he := Nat.mul_div_cancel' hb
  exact ⟨b,Nat.eq_of_mul_eq_mul_left ha (by
    rw [Nat.mul_div_cancel' (dvd_of_mul_right_dvd hb),mul_comm _ b,← mul_assoc,he])⟩


namespace Good
variable {g} {z : Duo} (h : g.Good z)
include h

lemma apos : 0 < g.a := by rw [h.left];exact Nat.gcd_pos_of_pos_left _ h.epos
lemma bpos : 0 < g.b := by rw [h.right];exact Nat.gcd_pos_of_pos_left _ h.epos
lemma Epos : 0 < g.E := Nat.mul_pos h.apos h.bpos
lemma az : g.a ∣ z.1 := by rw [h.left];exact Nat.gcd_dvd_right _ _
lemma bz : g.b ∣ z.2 := by rw [h.right];exact Nat.gcd_dvd_right _ _
lemma ae : g.a ∣ g.e := by rw [h.left];exact Nat.gcd_dvd_left _ _
lemma be : g.b ∣ g.e := by rw [h.right];exact Nat.gcd_dvd_left _ _

lemma div : g.E ∣ g.e :=
  ((h.coprime.of_dvd_left h.az).of_dvd_right h.bz).mul_dvd_of_dvd_of_dvd h.ae h.be

lemma Dpos : 0 < g.D :=
  Nat.mul_pos h.dpos (Nat.div_pos (Nat.le_of_dvd h.epos h.div) h.Epos)

lemma expand : g.D*g.E = g.d*g.e := by
  rw [D,mul_assoc,Nat.div_mul_cancel h.div]

lemma identity : g.lift (g.lower z) = z :=
  Prod.ext (Nat.div_mul_cancel h.az) (Nat.div_mul_cancel h.bz)

lemma first : (g.lower z).1 * g.a = z.1 := Nat.div_mul_cancel h.az
lemma second : (g.lower z).2 * g.b = z.2 := Nat.div_mul_cancel h.bz

lemma level : (g.lower z).1 * (g.lower z).2 * g.E = z.1*z.2 := by
  rw [E,mul_mul_mul_comm,h.first,h.second]

lemma qdvd : (g.lower z).1 * (g.lower z).2 ∣ z.1*z.2 :=
  ⟨g.E,h.level.symm⟩

lemma qpos : 0 < (g.lower z).1 * (g.lower z).2 :=
  Nat.pos_of_dvd_of_pos h.qdvd h.zpos

lemma qunit : g.D.Coprime ((g.lower z).1 * (g.lower z).2) := by
  apply Nat.Coprime.mul_left (h.unit.of_dvd_right h.qdvd)
  apply Nat.Coprime.mul_right
  · have hh : (g.e/g.a).Coprime (z.1/g.a) := by
      rw [h.left]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h.epos)
    exact hh.of_dvd_left (reduce_div h.apos h.div)
  · have hh : (g.e/g.b).Coprime (z.2/g.b) := by
      rw [h.right]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h.epos)
    apply hh.of_dvd_left
    rw [E,mul_comm g.a]
    exact reduce_div h.bpos (by rw [mul_comm];exact h.div)

lemma test (r : ℕ) : g.d*g.e ∣ r*(z.1*z.2) ↔ g.D ∣ r := by
  rw [← h.expand,← h.level,← mul_assoc]
  constructor
  · intro hd
    exact h.qunit.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right h.Epos hd)
  intro hd
  exact mul_dvd_mul (dvd_mul_of_dvd_left hd _) (dvd_refl _)

lemma modulus (j : ℕ) :
    (g.D*j)*(z.1*z.2) = g.d*g.e*(j*((g.lower z).1*(g.lower z).2)) := by
  rw [← h.expand,← h.level]
  ring

lemma determinant (i j : ℤ) :
    det z.1 z.2 (g.a*i) (g.b*j) =
      g.E * det (g.lower z).1 (g.lower z).2 i j := by
  conv_lhs => rw [← h.first,← h.second]
  simp only [det,E,Nat.cast_mul]
  ring

lemma masks {i j : ℤ} (hd : (↑(g.d*g.e:ℕ):ℤ) ∣ det z.1 z.2 i j) :
    (g.a:ℤ) ∣ i ∧ (g.b:ℤ) ∣ j := by
  have ha : (g.a:ℤ) ∣ (↑(g.d*g.e:ℕ):ℤ) := by exact_mod_cast dvd_mul_of_dvd_right h.ae g.d
  have hb : (g.b:ℤ) ∣ (↑(g.d*g.e:ℕ):ℤ) := by exact_mod_cast dvd_mul_of_dvd_right h.be g.d
  have ha' : (g.a:ℤ) ∣ z.1 := by exact_mod_cast h.az
  have hb' : (g.b:ℤ) ∣ z.2 := by exact_mod_cast h.bz
  have hi : (g.a:ℤ) ∣ i*z.2 :=
    (dvd_sub_left (dvd_mul_of_dvd_right ha' j)).mp (ha.trans hd)
  have hj : (g.b:ℤ) ∣ j*z.1 :=
    (dvd_sub_right (dvd_mul_of_dvd_right hb' i)).mp (hb.trans hd)
  have hi' := Int.natAbs_dvd_natAbs.mpr hi
  have hj' := Int.natAbs_dvd_natAbs.mpr hj
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hi' hj'
  constructor
  · apply Int.natAbs_dvd_natAbs.mp
    simpa using (h.coprime.of_dvd_left h.az).dvd_of_dvd_mul_right hi'
  apply Int.natAbs_dvd_natAbs.mp
  simpa using (h.coprime.symm.of_dvd_left h.bz).dvd_of_dvd_mul_right hj'

lemma condition (i j : ℤ) :
    det z.1 z.2 (g.a*i) (g.b*j) ≠ 0 ∧
      (↑(g.d*g.e:ℕ):ℤ) ∣ det z.1 z.2 (g.a*i) (g.b*j) ↔
    det (g.lower z).1 (g.lower z).2 i j ≠ 0 ∧
      (g.D:ℤ) ∣ det (g.lower z).1 (g.lower z).2 i j := by
  have hE : (g.E:ℤ) ≠ 0 := by exact_mod_cast h.Epos.ne'
  rw [h.determinant,← h.expand,mul_comm g.D,Nat.cast_mul,mul_dvd_mul_iff_left hE]
  simp only [ne_eq,mul_eq_zero,hE,false_or]

end Good
end Step

end
end AdjacentPair.Projective.Switch

end FileWalkKlStep
