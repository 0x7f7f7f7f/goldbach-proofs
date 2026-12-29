import Mathlib

namespace TrkJ
open Finset
open scoped Classical
section

open Filter MeasureTheory

lemma split_mass {X : Type} [MeasurableSpace X] (a b c : Measure X)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c]
    (U : Set X) (hu : MeasurableSet U)
    (h : ∀ S : Set X, MeasurableSet S → a (S ∩ U) = b (S ∩ U))
    (S : Set X) (hs : MeasurableSet S) :
    |(a S).toReal - (c S).toReal| ≤ (a Uᶜ).toReal + (b Uᶜ).toReal +
      |(b S).toReal - (c S).toReal| := by
  have ha := measureReal_inter_add_sdiff (μ:=a) (s:=S) hu
  have hb := measureReal_inter_add_sdiff (μ:=b) (s:=S) hu
  have hsub : S \ U ⊆ Uᶜ := fun _ hm => hm.2
  have h1 := measureReal_mono (μ:=a) hsub
  have h2 := measureReal_mono (μ:=b) hsub
  simp only [measureReal_def,h S hs] at ha hb h1 h2
  have h3 := ENNReal.toReal_nonneg (a := a (S \ U))
  have h4 := ENNReal.toReal_nonneg (a := b (S \ U))
  exact (abs_sub_le _ (b S).toReal _).trans (add_le_add_left
    (abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩) _)

theorem size {δ κ : ℝ} (d : ℕ) (hd : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ β : ℝ in atTop, 1 < β ∧ β^(δ/8) ≤ (⌊β^(δ/4)⌋₊:ℝ) ∧
      ((Real.log β)^2)^(2*d) ≤ β^κ := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (show 0 < δ/8 by positivity)).eventually (eventually_ge_atTop 2),
    (isLittleO_log_rpow_rpow_atTop ((2*(2*d):ℕ):ℝ) hk).eventuallyLE] with β hh hu hl
  have hb : 0 < β := by linarith
  refine ⟨hh,?_,?_⟩
  · have ht := Nat.lt_floor_add_one (β^(δ/4))
    have he : β^(δ/4) = (β^(δ/8))^2 := by
      rw [← Real.rpow_mul_natCast hb.le]
      congr 1;push_cast;ring
    rw [he] at ht ⊢
    nlinarith
  · rw [←pow_mul]
    simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hb.le κ)] at hl
    exact le_trans (le_abs_self _) hl

lemma loss {β s δ κ r H N : ℝ}
    (hb : 1 ≤ β) (_hs : 1 < s) (_hd : 0 < δ) (hk : 0 < κ)
    (h₁ : κ ≤ δ/8) (h₂ : κ ≤ δ*(s-1)/8) (_h₃ : δ ≤ (s-1)/4)
    (hr : δ*s*(r+5/2) ≤ (s-1)/4) (ht : δ*(s+1/2) ≤ (s-1)/4)
    (hl : β^(δ/8) ≤ N) (hu : N ≤ β^(δ/4)) (hH : H ≤ β^κ) :
    N^(1-s)+β^(-δ/2)+β^(-s)+N*β^(1-s)+
      H*(β^(1-s+δ*s*(r+5/2))+β^(-δ*s/2)+β^(1-s+δ*(s+1/2)))+
      β^(-δ/2) ≤ 8*β^(-κ) := by
  have hp : 0 < β := by linarith
  have ha : N^(1-s) ≤ β^(-κ) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hl (by linarith : 1-s ≤ 0)).trans ?_
    rw [←Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  have hδ : β^(-δ/2) ≤ β^(-κ) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  have ha' : β^(-s) ≤ β^(-κ) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  have hn : N*β^(1-s) ≤ β^(-κ) := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ β^(1-s))).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  have hh' (x : ℝ) (hx : κ+x ≤ -κ) : H * β^x ≤ β^(-κ) := by
    refine (mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ β^x)).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hb hx
  rw [mul_add H,mul_add H]
  linarith only [ha,hδ,ha',hn,hh' (1-s+δ*s*(r+5/2)) (by linarith),
    hh' (-δ*s/2) (by nlinarith),hh' (1-s+δ*(s+1/2)) (by linarith)]


end
end TrkJ
open TrkJ Filter

theorem Conjectures.EdgePublic.TothDistinctTrackContactCost : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ m : ℕ, ∀ K : ℝ, 0 < K → ∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →

let s := (d:ℝ)/2
let δ := (s-1)/(4*s*((m:ℝ)+3))
let κ := δ*min 1 (s-1)/8
let H := (Real.log β)^2
let N := ⌊β^(δ/4)⌋₊
∀ (r : ℕ), r ≤ m →
let w := β^(-((r:ℝ)*s))
let loss := (N:ℝ)^(1-s)+β^(-δ/2)+β^(-s)+N*β^(1-s)+
 H^(2*d)*(β^(1-s+δ*s*((r:ℝ)+5/2))+β^(-δ*s/2)+β^(1-s+δ*(s+1/2)))
∀ (X : Type) [MeasurableSpace X] (a b c : MeasureTheory.Measure X)
 [MeasureTheory.IsFiniteMeasure a] [MeasureTheory.IsFiniteMeasure b] [MeasureTheory.IsFiniteMeasure c]
 (U : Set X), MeasurableSet U →
 (∀ S : Set X, MeasurableSet S → a (S ∩ U) = b (S ∩ U)) →
 (a Uᶜ).toReal + (b Uᶜ).toReal ≤ K*w*loss →
 (∀ S : Set X, MeasurableSet S → |(b S).toReal - (c S).toReal| ≤ K*w*β^(-δ/2)) →
 ∀ S : Set X, MeasurableSet S → |(a S).toReal - (c S).toReal| ≤ C*w*β^(-κ))) := by
  intro d hd m K hK
  let s := (d:ℝ)/2
  let δ := (s-1)/(4*s*((m:ℝ)+3))
  let κ := δ*min 1 (s-1)/8
  have hs : 1 < s := by
    have h : (3:ℝ) ≤ d := by exact_mod_cast hd
    unfold s;linarith
  have hs' : 0 < s-1 := by linarith
  have sp : 0 < s := by linarith
  have hδ : 0 < δ := by unfold δ;positivity
  have hk : 0 < κ := by unfold κ;positivity
  have h₁ : κ ≤ δ/8 := by
    unfold κ
    linarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (s-1)) hδ.le]
  have h₂ : κ ≤ δ*(s-1)/8 := by
    unfold κ
    linarith only [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (s-1)) hδ.le]
  have he : δ*(s*((m:ℝ)+3)) = (s-1)/4 := by
    unfold δ;field_simp
  have h₃ : δ ≤ (s-1)/4 := by
    rw [←he]
    exact le_mul_of_one_le_right hδ.le (by nlinarith [show 0 ≤ s*m by positivity])
  have ht : δ*(s+1/2) ≤ (s-1)/4 := by
    rw [←he]
    exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ s*m by positivity]) hδ.le
  obtain ⟨b,hb⟩ := eventually_atTop.1 (TrkJ.size d hδ hk)
  refine ⟨8*K,b,by positivity,(hb b le_rfl).1,?_⟩
  intro β hβ _s _δ _κ _H _N r hr w L X _ a b' c _ _ _ U hu h h1 h2 S hS
  obtain ⟨hb',hl,hH⟩ := hb β hβ
  have hp : 0 < β := by linarith
  have ha : δ*s*((r:ℝ)+5/2) ≤ (s-1)/4 := by
    rw [←he,←mul_assoc δ]
    have hrr : (r:ℝ) ≤ m := by exact_mod_cast hr
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hh : L + β^(-δ/2) ≤ 8*β^(-κ) :=
    TrkJ.loss hb'.le hs hδ hk h₁ h₂ h₃ ha ht hl (Nat.floor_le (by positivity)) hH
  have hw : 0 ≤ K*w := by unfold w;positivity
  refine (split_mass a b' c U hu h S hS).trans ((add_le_add h1 (h2 _ hS)).trans ?_)
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left hh hw).trans_eq (by ring)
