import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.LineMass

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Set Function MeasureTheory Filter
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype I] {T : Set V}

theorem sum_period_mass (F : I → Row A) (a b : I → ℝ) {s : ℝ}
    (hp : ∀ i, (F i).repeats s) (hs : 0 < s) (hlt : ∀ i, a i < b i)
    (C : ℤ) (h : ∀ x, ∑ i, (F i).load (a i) (b i) x = C) :
    ∑ i, ((F i).count s : ℝ) * (b i - a i) = s * C := by
  simp only [fun i => ((F i).period_mass (hp i) hs (hlt i)).symm]
  rw [← integral_finsetSum _ (fun i _ => (F i).load_integrable (a i) (b i) s)]
  simp only [← Int.cast_sum, h, setIntegral_const, Real.volume_real_Ico,
    sub_zero, max_eq_left hs.le, smul_eq_mul]

def Period (T : Set V) (a : V) := ∀ z, (z + a ∈ T ↔ z ∈ T)

lemma Period.sub_mem {a : V} (h : Period T a) (t : T) : t.val - a ∈ T :=
  (h _).mp (by rw [sub_add_cancel]; exact t.property)

def Period.slide {a : V} (h : Period T a) : T ≃ T where
  toFun t := ⟨t.val - a,h.sub_mem t⟩
  invFun t := ⟨t.val + a,(h _).mpr t.property⟩
  left_inv _ := Subtype.ext (sub_add_cancel _ _)
  right_inv _ := Subtype.ext (add_sub_cancel_right _ _)

lemma Period.neg {a : V} (h : Period T a) : Period T (-a) := by
  intro z
  rw [← sub_eq_add_neg]
  simpa using (h (z-a)).symm

lemma Period.add {a b : V} (h : Period T a) (k : Period T b) : Period T (a+b) := by
  intro z
  rw [← add_assoc, k, h]

lemma Period.center_eq {a : V} (h : Period T a) (z : V) :
    center T (z+a) = center T z := by
  rw [center, center, h]

lemma Period.of_center_eq {a : V} (h : ∀ z, center T (z+a) = center T z) : Period T a := by
  intro z
  rw [← center_ne, ← center_ne, h]

lemma local_two (ht : localSet T) (u v : Fin 2) (hu : u ≠ v) (C D : ℝ) :
    {p : T | |p.val u| ≤ C ∧ |p.val v| ≤ D}.Finite := by
  apply (ht (max C D)).subset
  rintro p ⟨h,k⟩
  have hw (j : Fin 2) : |p.val j| ≤ max C D := by
    by_cases hj : j = u
    · rw [hj]; exact h.trans (le_max_left _ _)
    have : j = v := by omega
    rw [this]; exact k.trans (le_max_right _ _)
  exact ⟨hw 0, hw 1⟩

def bandRow (ht : localSet T) {u v : Fin 2} (hu : u ≠ v)
    (x a b : ℝ) : Row T where
  site t := t.val v
  wt t := mark (x - t.val u ∈ Ico a b)
  small C := by
    apply (local_two ht u v hu (|x-a| + |x-b|) C).subset
    rintro p ⟨h,k⟩
    have e : x - p.val u ∈ Ico a b := by
      by_contra hn
      exact h (mark_no hn)
    have h₀ := abs_le.mp (le_refl |x-a|)
    have h₁ := abs_le.mp (le_refl |x-b|)
    exact ⟨abs_le.mpr ⟨by linarith [e.2],by linarith [e.1]⟩, k⟩

lemma band_repeats (ht : localSet T) {u v : Fin 2} (hu : u ≠ v)
    (x a b : ℝ) {d : V} (hd : Period T d) {s : ℝ} (h₀ : d u = 0) (h₁ : d v = s) :
    (bandRow ht hu x a b).repeats s := by
  refine ⟨hd.slide, fun p => ?_, fun p => ?_⟩
  · change (p.val - d) v = _
    simp [h₁,bandRow]
  change mark (x - (p.val - d) u ∈ Ico a b) = _
  simp [h₀,bandRow]

lemma single_slice (ht : localSet T) {u v : Fin 2} (hu : u ≠ v)
    (x y : ℝ) (R : I → Rect)
    (he : ∃! q : T × I, (R q.2).In (x - q.1.val u) (y - q.1.val v)) :
    ∑ i, (bandRow ht hu x (R i).l (R i).r).load (R i).b (R i).t y = 1 := by
  obtain ⟨⟨p,j⟩,hj,hq⟩ := he
  let g := fun (i : I) (t : T) => (R i).In (x - t.val u) (y - t.val v)
  suffices (∑ i, ∑ᶠ t, mark (g i t)) = 1 by
    simpa only [Row.load, bandRow, ← mark_and, g, Rect.In] using this
  rw [Finset.sum_eq_single j]
  · rw [finsum_eq_single _ p]
    · exact mark_yes hj
    intro t hne
    exact mark_no (fun e => hne (congrArg Prod.fst (hq (t,j) e)))
  · intro i _ hi
    have hz (t : T) : mark (g i t) = 0 :=
      mark_no fun e => hi (congrArg Prod.snd (hq (t,i) e))
    simp only [hz, finsum_zero]
  simp

theorem section_mass (ht : localSet T) {u v : Fin 2} (hu : u ≠ v)
    (R : I → Rect) (x : ℝ)
    (he : ∀ y, ∃! q : T × I, (R q.2).In (x - q.1.val u) (y - q.1.val v))
    {d : V} (hd : Period T d) {s : ℝ} (hs : 0 < s) (h₀ : d u = 0) (h₁ : d v = s) :
    ∑ i, ((bandRow ht hu x (R i).l (R i).r).count s : ℝ) * ((R i).t - (R i).b) = s := by
  simpa only [Int.cast_one,mul_one] using sum_period_mass
    (fun i => bandRow ht hu x (R i).l (R i).r) (fun i => (R i).b) (fun i => (R i).t)
    (fun _ => band_repeats ht hu x _ _ hd h₀ h₁) hs (fun i => (R i).bt)
    1 (fun y => single_slice ht hu x y R (he y))

def Rect.flip (A : Rect) : Rect :=
  ⟨A.b,A.t,A.l,A.r,A.bt,A.lr⟩

omit [Fintype I] in
lemma cross_cover {R : I → Rect} (h : exactCover T R) (y x : ℝ) :
    ∃! q : T × I, ((R q.2).flip).In (y - q.1.val 1) (x - q.1.val 0) := by
  simpa only [Rect.In, Rect.flip, onRect, and_comm] using h x y

end
end TilingPlane
