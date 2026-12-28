import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitScale
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntegrableOn

section FileOrbitAction

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

open MeasureTheory
abbrev Col := Fin 2 → ℝ
abbrev Space := Col × Col
abbrev Node := Matrix.SpecialLinearGroup (Fin 2) ℝ


def embed : Frame →* Node := SpecialLinearGroup.map (Int.castRingHom ℝ)

@[simp] lemma embed_apply (A : Frame) (i j : Fin 2) : embed A i j = (A i j : ℝ) := rfl

lemma embed_inj : Function.Injective embed := by
  intro a b h
  apply Subtype.ext
  ext i j
  have he : embed a i j = embed b i j := by rw [h]
  simpa using he

def act (A : Node) : Space → Space :=
  Prod.map (Matrix.toLin' A.val) (Matrix.toLin' A.val)

@[simp] lemma act_fst (A : Node) (x : Space) : (act A x).1 = A.val *ᵥ x.1 := rfl
@[simp] lemma act_snd (A : Node) (x : Space) : (act A x).2 = A.val *ᵥ x.2 := rfl

lemma act_mul (A B : Node) (x : Space) : act (A*B) x = act A (act B x) := by
  apply Prod.ext <;> simp only [act_fst, act_snd, SpecialLinearGroup.coe_mul, mulVec_mulVec]

@[simp] lemma act_one (x : Space) : act 1 x = x := by
  apply Prod.ext <;> simp

@[simp] lemma act_inv (A : Node) (x : Space) : act A⁻¹ (act A x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] lemma act_inv' (A : Node) (x : Space) : act A (act A⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma act_continuous (A : Node) : Continuous (act A) := by
  exact (Matrix.toLin' A.val).continuous_of_finiteDimensional.prodMap
    (Matrix.toLin' A.val).continuous_of_finiteDimensional

def actEquiv (A : Node) : Space ≃ᵐ Space where
  toFun := act A
  invFun := act A⁻¹
  left_inv := act_inv A
  right_inv := act_inv' A
  measurable_toFun := (act_continuous _).measurable
  measurable_invFun := (act_continuous _).measurable

lemma act_preserving (A : Node) : MeasurePreserving (act A) (volume : Measure Space) volume := by
  have he : MeasurePreserving (Matrix.toLin' A.val) (volume : Measure Col) volume := by
    refine ⟨(Matrix.toLin' A.val).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by simp : A.val.det ≠ 0)]
    simp
  exact he.prod he

lemma integral_act {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Node) (f : Space → E) : (∫ x, f (act A x)) = ∫ x, f x :=
  (act_preserving A).integral_comp' (f := actEquiv A) f

def area (x : Space) := x.1 0 * x.2 1 - x.1 1 * x.2 0

lemma area_act (A : Node) (x : Space) : area (act A x) = area x := by
  have h : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  simp only [area, act_fst, act_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (x.1 0 * x.2 1 - x.1 1 * x.2 0) * h

def integralCoords (a : Frame) : Fin 2 → Fin 2 → ℤ := fun i j => a i j

lemma integralCoords_injective : Function.Injective integralCoords := by
  intro a b h
  exact Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)

instance frameCountable : Countable Frame := integralCoords_injective.countable


def tiles (B : ℝ) : Set Frame := {A | ∀ i j, |(A i j : ℝ)| ≤ B}

lemma tiles_finite (B : ℝ) : (tiles B).Finite := by
  have ht : {v : Fin 2 → Fin 2 → ℤ | ∀ i j, v i j ∈ Set.Icc (-⌊B⌋) ⌊B⌋}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  apply (ht.preimage integralCoords_injective.injOn).subset
  intro A h i j
  have he := h i j
  have hle : |A i j| ≤ ⌊B⌋ := Int.le_floor.mpr (by simpa using he)
  exact abs_le.mp hle

def room (B : ℝ) (x : Space) :=
  ∀ i, |x.1 i| ≤ B ∧ |x.2 i| ≤ B

lemma room_mono {B C : ℝ} (h : B ≤ C) {x : Space} (hx : room B x) : room C x :=
  fun i => ⟨(hx i).1.trans h, (hx i).2.trans h⟩

lemma room_bound (x : Space) : ∃ B : ℝ, 1 ≤ B ∧ room B x := by
  refine ⟨1+|x.1 0|+|x.1 1|+|x.2 0|+|x.2 1|, ?_, ?_⟩
  · linarith [abs_nonneg (x.1 0), abs_nonneg (x.1 1), abs_nonneg (x.2 0), abs_nonneg (x.2 1)]
  · intro i
    fin_cases i <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      linarith [abs_nonneg (x.1 0), abs_nonneg (x.1 1), abs_nonneg (x.2 0), abs_nonneg (x.2 1)]

def limitNode (A : Node) := ∑ i, ∑ j, |A i j|

lemma limitNode_nn (A : Node) : 0 ≤ limitNode A := by unfold limitNode; positivity

lemma limitNode_le (A : Node) (i j : Fin 2) : |A i j| ≤ limitNode A := by
  exact le_trans (single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _) (mem_univ j))
    (single_le_sum (f := fun l => ∑ k, |A l k|) (fun _ _ => by positivity) (mem_univ i))

lemma room_act {B : ℝ} (hb : 0 ≤ B) {x : Space} (hx : room B x) (A : Node) :
    room (limitNode A * B) (act A x) := by
  have he (v : Col) (hv : ∀ i, |v i| ≤ B) (i) : |(A.val *ᵥ v) i| ≤ limitNode A * B := by
    change |∑ j, A i j * v j| ≤ _
    apply (abs_sum_le_sum_abs _ _).trans
    rw [limitNode, sum_mul]
    apply le_trans _ (single_le_sum (f := fun l => (∑ j, |A l j|)*B)
      (fun l _ => by positivity) (mem_univ i))
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
  exact fun i => ⟨he x.1 (fun j => (hx j).1) i, he x.2 (fun j => (hx j).2) i⟩

lemma intersect_tiles {B C : ℝ} (_hb : 0 ≤ B) (hc : 0 ≤ C)
    {x : Space} (hx : room B x) (hh : 1 ≤ area x) {A : Frame} (hy : room C (act (embed A) x)) :
    A ∈ tiles (2*B*C) := by
  let y := act (embed A) x
  have hs (i j) : |y.1 i*x.2 j - y.2 i*x.1 j| ≤ 2*B*C := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hy i).1 (hx j).2 (abs_nonneg _) hc
    have h2 := mul_le_mul (hy i).2 (hx j).1 (abs_nonneg _) hc
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))
  intro i j
  have he : |(A i j : ℝ) * area x| ≤ 2*B*C := by
    fin_cases j
    · convert hs i 1 using 2
      simp only [y, act_fst, act_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two, embed_apply,
        area, Fin.zero_eta]
      ring
    · rw [← abs_neg]
      convert hs i 0 using 2
      simp only [y, act_fst, act_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two, embed_apply,
        area, Fin.mk_one]
      ring
  rw [abs_mul, abs_of_nonneg (zero_le_one.trans hh)] at he
  exact (le_mul_of_one_le_right (abs_nonneg _) hh).trans he


end
end AdjacentPair.Projective

end FileOrbitAction

section FileOrbitSeed

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A measurable seed is bounded and supported in a fixed box above determinant one. -/
structure Seed (f : Space → E) : Prop where
  meas : Measurable f
  box : ∃ B : ℝ, 1 ≤ B ∧ ∀ x, f x ≠ 0 → 1 ≤ area x ∧ room B x ∧ ‖f x‖ ≤ B

/-- Local boundedness is enough on the other side of an unfolded integral. -/
structure Mild (f : Space → E) : Prop where
  meas : Measurable f
  box : ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, room B x → ‖f x‖ ≤ C

variable {f g : Space → E}

lemma Seed.mild (h : Seed f) : Mild f := by
  obtain ⟨C,hc,ht⟩ := h.box
  refine ⟨h.meas, fun B _ => ⟨C,zero_le_one.trans hc,fun x _ => ?_⟩⟩
  by_cases hx : f x = 0
  · rw [hx, norm_zero]; linarith
  exact (ht x hx).2.2

lemma Seed.comp (h : Seed f) (A : Node) : Seed (fun x => f (act A x)) := by
  obtain ⟨B,hb,ht⟩ := h.box
  refine ⟨h.meas.comp (act_continuous A).measurable,
    max B (limitNode A⁻¹ * B), le_max_of_le_left hb, fun x hx => ?_⟩
  obtain ⟨hh,hr,he⟩ := ht (act A x) hx
  rw [area_act] at hh
  have hr' := room_act (zero_le_one.trans hb) hr A⁻¹
  rw [act_inv] at hr'
  exact ⟨hh, room_mono (le_max_right _ _) hr', he.trans (le_max_left _ _)⟩

variable [BorelSpace E] [SecondCountableTopology E]

lemma Seed.integrable (h : Seed f) : Integrable f := by
  obtain ⟨B,hb,ht⟩ := h.box
  let u : Space := (fun _ => B, fun _ => B)
  have hbound (x : Space) : ‖f x‖ ≤ B := by
    by_cases hx : f x = 0
    · rw [hx, norm_zero]; linarith
    exact (ht x hx).2.2
  have hsup (x : Space) (hx : f x ≠ 0) : x ∈ Set.Icc (-u) u := by
    have h₁ := (ht x hx).2.1
    exact ⟨⟨fun i => (abs_le.mp (h₁ i).1).1, fun i => (abs_le.mp (h₁ i).2).1⟩,
      ⟨fun i => (abs_le.mp (h₁ i).1).2, fun i => (abs_le.mp (h₁ i).2).2⟩⟩
  have hi : IntegrableOn f (Set.Icc (-u) u) volume := by
    exact Measure.integrableOn_of_bounded isCompact_Icc.measure_lt_top.ne
      h.meas.aestronglyMeasurable (Eventually.of_forall hbound)
  exact hi.integrable_of_forall_notMem_eq_zero (fun x hx => Classical.byContradiction fun he => hx (hsup x he))

lemma Seed.add (h : Seed f) (k : Seed g) : Seed (f+g) := by
  obtain ⟨B,hb,ht⟩ := h.box
  obtain ⟨C,hc,hu⟩ := k.box
  refine ⟨h.meas.add k.meas, B+C, by linarith, fun x hx => ?_⟩
  have h₁ : ‖f x + g x‖ ≤ B+C := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · by_cases h' : f x = 0
      · rw [h', norm_zero]; linarith
      exact (ht x h').2.2
    · by_cases h' : g x = 0
      · rw [h', norm_zero]; linarith
      exact (hu x h').2.2
  by_cases hx' : f x = 0
  · have h' : g x ≠ 0 := by simpa [hx'] using hx
    exact ⟨(hu x h').1, room_mono (by linarith) (hu x h').2.1, h₁⟩
  exact ⟨(ht x hx').1, room_mono (by linarith) (ht x hx').2.1, h₁⟩


section Algebra
variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F]

omit [SecondCountableTopology E] [SecondCountableTopology F] in
lemma Seed.continuous_map (hf : Seed f) {k : E → F} (hk : Continuous k) (h0 : k 0 = 0)
    (hB : ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, ∀ y, ‖y‖ ≤ B → ‖k y‖ ≤ C) :
    Seed (fun x => k (f x)) := by
  obtain ⟨B,hb,ht⟩ := hf.box
  obtain ⟨C,hc⟩ := hB B hb
  refine ⟨hk.measurable.comp hf.meas, max B C, le_max_of_le_left hb, fun x hx => ?_⟩
  have he : f x ≠ 0 := fun h => hx (by rw [h,h0])
  obtain ⟨ha,hr,hn⟩ := ht x he
  exact ⟨ha,room_mono (le_max_left _ _) hr,(hc _ hn).trans (le_max_right _ _)⟩

omit [SecondCountableTopology E] in
lemma Seed.smul [NormedSpace ℂ E] (hf : Seed f) (c : ℂ) : Seed (c • f) :=
  hf.continuous_map (k := fun y => c • y) (continuous_const.smul continuous_id) (smul_zero c)
    (fun B _ => ⟨‖c‖ * B, fun y hy => by rw [norm_smul]; gcongr⟩)

omit [SecondCountableTopology E] in
lemma Seed.neg (hf : Seed f) : Seed (-f) :=
  hf.continuous_map (k := fun y => -y) continuous_neg neg_zero
    (fun B _ => ⟨B,fun y hy => by rwa [norm_neg]⟩)

lemma Seed.sub (hf : Seed f) (hg : Seed g) : Seed (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

omit [BorelSpace E] [SecondCountableTopology E] in
lemma Seed.zero : Seed (0 : Space → E) :=
  ⟨measurable_const,1,le_rfl, fun _ h => (h rfl).elim⟩

lemma seed_sum {α : Type*} (s : Finset α) {φ : α → Space → E}
    (hf : ∀ i ∈ s, Seed (φ i)) : Seed (∑ i ∈ s, φ i) := by
  induction s using Finset.induction_on with
  | empty => simp [Seed.zero]
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

end Algebra

section Products
variable {R : Type*} [NormedRing R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R] {a b : Space → R}

lemma Seed.mul_mild (ha : Seed a) (hb : Mild b) : Seed (a*b) := by
  obtain ⟨B,hB,ht⟩ := ha.box
  obtain ⟨C,hC,hu⟩ := hb.box B hB
  refine ⟨ha.meas.mul hb.meas, max B (B*C), le_max_of_le_left hB, fun x hx => ?_⟩
  have he : a x ≠ 0 := fun h => hx (by simp [h])
  obtain ⟨hd,hr,hn⟩ := ht x he
  refine ⟨hd, room_mono (le_max_left _ _) hr, ?_⟩
  rw [Pi.mul_apply]
  exact le_max_of_le_right ((norm_mul_le _ _).trans
    (mul_le_mul hn (hu x hr) (norm_nonneg _) (zero_le_one.trans hB)))

lemma Seed.mul (ha : Seed a) (hb : Seed b) : Seed (a*b) := ha.mul_mild hb.mild

end Products

lemma Seed.conj {φ : Space → ℂ} (h : Seed φ) : Seed (fun x => star (φ x)) :=
  h.continuous_map (k := fun y => star y) continuous_star (star_zero ℂ)
    (fun B _ => ⟨B,fun y hy => by rwa [norm_star]⟩)

lemma Seed.re {φ : Space → ℂ} (h : Seed φ) : Seed (fun x => (φ x).re) :=
  h.continuous_map Complex.continuous_re rfl
    (fun B _ => ⟨B,fun y hy => by rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm y).trans hy⟩)

omit [SecondCountableTopology E] in
lemma Seed.norm (hf : Seed f) : Seed (fun x => ‖f x‖) :=
  hf.continuous_map continuous_norm norm_zero
    (fun B _ => ⟨B,fun y hy => by rwa [Real.norm_of_nonneg (norm_nonneg _)]⟩)


/- Every fixed bounded region sees only finitely many changes of frame. -/
omit [BorelSpace E] [SecondCountableTopology E] in
lemma Seed.overlap (hf : Seed f) (B : ℝ) (hb : 0 ≤ B) :
    ∃ T : Finset Frame, ∀ x, room B x → ∀ A : Frame, f (act (embed A) x) ≠ 0 → A ∈ T := by
  obtain ⟨C,hc,ht⟩ := hf.box
  refine ⟨(tiles_finite (2*B*C)).toFinset, fun x hx A ha => ?_⟩
  obtain ⟨h₁,h₂,-⟩ := ht _ ha
  rw [area_act] at h₁
  exact (Set.Finite.mem_toFinset _).mpr (intersect_tiles hb (zero_le_one.trans hc) hx h₁ h₂)

def seen (f : Space → E) (x : Space) := {A : Frame | f (act (embed A) x) ≠ 0}

omit [BorelSpace E] [SecondCountableTopology E] in
lemma Seed.finite (hf : Seed f) (x : Space) : (seen f x).Finite := by
  obtain ⟨B,hb,hx⟩ := room_bound x
  obtain ⟨T,ht⟩ := hf.overlap B (zero_le_one.trans hb)
  exact T.finite_toSet.subset (ht x hx)

def visit (hf : Seed f) (x : Space) := (hf.finite x).toFinset

omit [BorelSpace E] [SecondCountableTopology E] in
@[simp] lemma mem_visit {A : Frame} {x : Space} (hf : Seed f) :
    A ∈ visit hf x ↔ f (act (embed A) x) ≠ 0 := Set.Finite.mem_toFinset _

def foldTerm (q : ℕ) (f : Space → E) (A : Frame) (x : Space) : E :=
  if (q:ℤ) ∣ A 1 0 then f (act (embed A) x) else 0

def fold (q : ℕ) (f : Space → E) (x : Space) := ∑' A : Frame, foldTerm q f A x

omit [BorelSpace E] [SecondCountableTopology E] in
lemma Seed.fold_summable (hf : Seed f) (q : ℕ) (x : Space) :
    Summable (fun A : Frame => foldTerm q f A x) := by
  apply summable_of_ne_finset_zero (s := visit hf x)
  intro A ha
  simp [foldTerm, not_ne_iff.mp (mt (mem_visit hf).mpr ha)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
lemma fold_finite (q : ℕ) (f : Space → E) (x : Space) {T : Finset Frame}
    (ht : ∀ A : Frame, f (act (embed A) x) ≠ 0 → A ∈ T) :
    fold q f x = ∑ A ∈ T, foldTerm q f A x := by
  apply tsum_eq_sum
  intro A ha
  simp [foldTerm, not_ne_iff.mp (mt (ht A) ha)]

omit [BorelSpace E] [SecondCountableTopology E] in
lemma Seed.fold_eq (hf : Seed f) (q : ℕ) (x : Space) :
    fold q f x = ∑ A ∈ visit hf x, foldTerm q f A x :=
  fold_finite q f x fun _ => (mem_visit hf).mpr

lemma Seed.fold_mild [CompleteSpace E] (hf : Seed f) (q : ℕ) : Mild (fold q f) := by
  constructor
  · apply Measurable.tsum (f := foldTerm q f)
    intro A
    unfold foldTerm
    by_cases h : (q:ℤ) ∣ A 1 0
    · simpa only [ite_eq_left h] using (hf.comp (embed A)).meas
    · simp only [ite_eq_right h]
      exact measurable_const
  intro B hb
  obtain ⟨T,ht⟩ := hf.overlap B (zero_le_one.trans hb)
  obtain ⟨C,hc,hu⟩ := hf.box
  have hc' := zero_le_one.trans hc
  refine ⟨∑ _ ∈ T, C, by positivity, fun x hx => ?_⟩
  rw [fold_finite q f x (ht x hx)]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro A _
  unfold foldTerm
  split
  · by_cases h : f (act (embed A) x) = 0
    · rwa [h, norm_zero]
    exact (hu _ h).2.2
  · rwa [norm_zero]


end
end AdjacentPair.Projective

end FileOrbitSeed

section FileOrbitFold

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

lemma full (f : Space → E) (x : Space) :
    fold 1 f x = ∑' A : Frame, f (act (embed A) x) := by
  simp [fold, foldTerm]

lemma fold_rebase (q : ℕ) (f : Space → E) (x : Space) (B : Frame) :
    fold q f (act (embed B) x) =
    ∑' A : Frame, if (q:ℤ) ∣ crossing A B then f (act (embed A) x) else 0 := by
  conv_rhs => rw [← Equiv.tsum_eq (Equiv.mulRight B)]
  rw [fold]
  apply tsum_congr
  intro A
  simp only [foldTerm, Equiv.coe_mulRight, map_mul, act_mul, crossing_eq, mul_inv_cancel_right]

lemma full_rebase (f : Space → E) (x : Space) (B : Frame) :
    fold 1 f (act (embed B) x) = fold 1 f x := by
  rw [fold_rebase, full]
  simp

lemma fold_inverse (q : ℕ) (f : Space → E) (x : Space) (A : Frame) :
    foldTerm q f A⁻¹ x = if (q:ℤ) ∣ A 1 0 then f (act (embed A)⁻¹ x) else 0 := by
  simp [foldTerm, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

section Ring
variable {K : Type*} [NormedCommRing K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [NormedSpace ℝ K] {f g : Space → K}

omit [SecondCountableTopology K] [NormedSpace ℝ K] [BorelSpace K] in
lemma Seed.term (hg : Seed g) (q : ℕ) (A : Frame) : Seed (foldTerm q g A) := by
  by_cases h : (q:ℤ) ∣ A 1 0
  · unfold foldTerm
    simp only [ite_eq_left h]
    exact hg.comp _
  · unfold foldTerm
    simp only [ite_eq_right h]
    exact Seed.zero

lemma Seed.expand (hf : Seed f) (hg : Seed g) (q : ℕ) :
    (∫ x, f x * fold q g x) = ∑' A : Frame, ∫ x, f x * foldTerm q g A x := by
  obtain ⟨B,hb,ht⟩ := hf.box
  obtain ⟨T,hu⟩ := hg.overlap B (zero_le_one.trans hb)
  have h (x) : f x * fold q g x = ∑ A ∈ T, f x * foldTerm q g A x := by
    by_cases he : f x = 0
    · simp [he]
    rw [fold_finite q g x (hu x (ht x he).2.1), mul_sum]
  simp_rw [h]
  rw [integral_finsetSum (f := fun A x => f x * foldTerm q g A x) T (fun A _ => (hf.mul (hg.term q A)).integrable)]
  symm
  apply tsum_eq_sum
  intro A hA
  have hz (x) : f x * foldTerm q g A x = 0 := by
    by_cases hx : f x = 0
    · simp [hx]
    have hz := not_ne_iff.mp (mt (hu x (ht x hx).2.1 A) hA)
    simp [foldTerm, hz]
  simp_rw [hz]
  simp

lemma fold_swap (hf : Seed f) (hg : Seed g) (q : ℕ) :
    (∫ x, f x * fold q g x) = ∫ x, g x * fold q f x := by
  rw [hf.expand hg q, hg.expand hf q, ← Equiv.tsum_eq (Equiv.inv Frame)]
  apply tsum_congr
  intro A
  change (∫ x, f x * foldTerm q g A⁻¹ x) = _
  rw [← integral_act (embed A) (fun x => f x * foldTerm q g A⁻¹ x)]
  simp only [fold_inverse, act_inv]
  unfold foldTerm
  by_cases h : (q:ℤ) ∣ A 1 0 <;> simp [h, mul_comm]

end Ring


section Average

def share (f : Space → ℝ) (x : Space) := |f x| / fold 1 (fun y => |f y|) x
variable {f : Space → ℝ}

lemma Seed.abs (hf : Seed f) : Seed (fun x => |f x|) := by
  simpa only [Real.norm_eq_abs] using hf.norm

lemma share_bound (hf : Seed f) (x : Space) : |f x| ≤ fold 1 (fun y => |f y|) x := by
  have ht := hf.abs.fold_summable 1 x
  simp only [foldTerm, Nat.cast_one, one_dvd, ite_true] at ht
  rw [full]
  simpa only [map_one, act_one] using ht.le_tsum 1 (fun A _ => abs_nonneg _)

lemma share_nn (hf : Seed f) (x : Space) : 0 ≤ share f x :=
  div_nonneg (abs_nonneg _) ((abs_nonneg _).trans (share_bound hf x))

lemma Seed.share (hf : Seed f) : Seed (Projective.share f) := by
  obtain ⟨B,hb,ht⟩ := hf.box
  refine ⟨(hf.abs.meas.div (hf.abs.fold_mild 1).meas), B,hb,fun x hx => ?_⟩
  have he : f x ≠ 0 := fun h => hx (by simp [Projective.share, h])
  obtain ⟨h₁,h₂,-⟩ := ht x he
  refine ⟨h₁,h₂,?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (share_nn hf x)]
  have h := share_bound hf x
  exact ((div_le_one ((abs_pos.mpr he).trans_le h)).mpr h).trans hb

lemma share_total (hf : Seed f) (x : Space) (hx : f x ≠ 0) :
    fold 1 (share f) x = 1 := by
  rw [full]
  simp only [share, full_rebase]
  rw [tsum_div_const, ← full (fun y => |f y|)]
  exact div_self (ne_of_gt ((abs_pos.mpr hx).trans_le (share_bound hf x)))

lemma Seed.orbit_nonneg (hf : Seed f) (h : ∀ x, 0 ≤ fold 1 f x) :
    0 ≤ ∫ x, f x := by
  have he : (fun x => f x * fold 1 (Projective.share f) x) = f := by
    ext x
    by_cases hx : f x = 0
    · simp [hx]
    simp [share_total hf x hx]
  have hs := fold_swap hf hf.share 1
  rw [he] at hs
  rw [hs]
  exact integral_nonneg fun x => mul_nonneg (share_nn hf x) (h x)
end Average


end
end AdjacentPair.Projective

end FileOrbitFold

section FileOrbitForm

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

abbrev Signal := Space → ℂ

def probe (w : ℕ → ℝ) (f : Signal) (x : Space) : ℂ :=
  ∑' A : Frame, w (A 1 0).natAbs • f (act (embed A) x)

def density (w : ℕ → ℝ) (f g : Signal) (x : Space) : ℝ :=
  (f x * star (probe w g x)).re

def form (w : ℕ → ℝ) (f g : Signal) := ∫ x, density w f g x

def tag (q m : ℕ) : ℝ := if q ∣ m then 1 else 0

variable {f g : Signal}

lemma tag_probe (q : ℕ) (f : Signal) : probe (tag q) f = fold q f := by
  ext x
  unfold probe fold
  apply tsum_congr
  intro A
  by_cases h : (q:ℤ) ∣ A 1 0
  · simp [tag, foldTerm, h, Int.natCast_dvd.mp h]
  · simp [tag, foldTerm, h, mt Int.natCast_dvd.mpr h]

lemma probe_finite (w : ℕ → ℝ) (f : Signal) (x : Space) {T : Finset Frame}
    (ht : ∀ A : Frame, f (act (embed A) x) ≠ 0 → A ∈ T) :
    probe w f x = ∑ A ∈ T, w (A 1 0).natAbs • f (act (embed A) x) := by
  apply tsum_eq_sum
  intro A ha
  simp [not_ne_iff.mp (mt (ht A) ha)]

lemma Seed.probe (hf : Seed f) (w : ℕ → ℝ) : Mild (Projective.probe w f) := by
  constructor
  · apply Measurable.tsum (f := fun A : Frame => fun x =>
      w (A 1 0).natAbs • f (act (embed A) x))
    exact fun A => (measurable_const (a := w (A 1 0).natAbs)).smul (hf.comp (embed A)).meas
  intro B hb
  obtain ⟨T,ht⟩ := hf.overlap B (zero_le_one.trans hb)
  obtain ⟨C,hc,hu⟩ := hf.box
  have hc' := zero_le_one.trans hc
  refine ⟨∑ A ∈ T, |w (A 1 0).natAbs| * C, by positivity, fun x hx => ?_⟩
  rw [probe_finite w f x (ht x hx)]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro A _
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  by_cases h : f (act (embed A) x) = 0
  · rwa [h, norm_zero]
  exact (hu _ h).2.2

lemma Mild.conj (h : Mild f) : Mild (fun x => star (f x)) := by
  refine ⟨continuous_star.measurable.comp h.meas, fun B hb => ?_⟩
  obtain ⟨C,hc,ht⟩ := h.box B hb
  exact ⟨C,hc,fun x hx => by rw [norm_star]; exact ht x hx⟩

lemma Seed.density (hf : Seed f) (hg : Seed g) (w : ℕ → ℝ) :
    Seed (Projective.density w f g) :=
  (hf.mul_mild (hg.probe w).conj).re

lemma probe_rebase (w : ℕ → ℝ) (f : Signal) (x : Space) (B : Frame) :
    probe w f (act (embed B) x) =
      ∑' A : Frame, w (crossing B A).natAbs • f (act (embed A) x) := by
  conv_rhs => rw [← Equiv.tsum_eq (Equiv.mulRight B)]
  apply tsum_congr
  intro A
  have he : crossing B (A*B) = -(A 1 0) := by
    rw [show crossing B (A*B) = -crossing (A*B) B by unfold crossing; ring,
      crossing_eq, mul_inv_cancel_right]
  simp only [Equiv.coe_mulRight, he, Int.natAbs_neg, map_mul, act_mul]


def values (f : Signal) (x : Space) (A : Frame) := f (act (embed A) x)

lemma probe_on (w : ℕ → ℝ) (f : Signal) (x : Space) (B : Frame) {T : Finset Frame}
    (ht : ∀ A : Frame, values f x A ≠ 0 → A ∈ T) :
    probe w f (act (embed B) x) =
      ∑ A ∈ T, w (crossing B A).natAbs • values f x A := by
  rw [probe_rebase]
  apply tsum_eq_sum
  intro A ha
  have he : f (act (embed A) x) = 0 := not_ne_iff.mp (mt (ht A) ha)
  rw [he, smul_zero]

lemma orbit_on (w : ℕ → ℝ) (f g : Signal) (x : Space) {T : Finset Frame}
    (hf : ∀ A, values f x A ≠ 0 → A ∈ T)
    (hg : ∀ A, values g x A ≠ 0 → A ∈ T) :
    fold 1 (density w f g) x =
      ∑ B ∈ T, ∑ A ∈ T, ((values f x B).re * w (crossing B A).natAbs * (values g x A).re +
        (values f x B).im * w (crossing B A).natAbs * (values g x A).im) := by
  rw [full, tsum_eq_sum (s := T)]
  · refine sum_congr rfl fun B _ => ?_
    rw [density, probe_on w g x B hg, star_sum, mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro A _
    simp [values, Complex.mul_re]
    ring
  · intro A ha
    have he : f (act (embed A) x) = 0 := not_ne_iff.mp (mt (hf A) ha)
    simp [density, he]


def actTable (T : Finset Frame) := detTable (fun A : ↥T => A.val)

def vectorRe (T : Finset Frame) (f : Signal) (x : Space) (A : ↥T) := (values f x A).re
def vectorIm (T : Finset Frame) (f : Signal) (x : Space) (A : ↥T) := (values f x A).im

def fromWeight (m : ι → ι → ℕ) (w : ℕ → ℝ) := Matrix.of fun i j => w (m i j)

lemma orbit_pair (w : ℕ → ℝ) (f g : Signal) (x : Space) {T : Finset Frame}
    (hf : ∀ A, values f x A ≠ 0 → A ∈ T)
    (hg : ∀ A, values g x A ≠ 0 → A ∈ T) :
    fold 1 (density w f g) x =
      pair (fromWeight (actTable T) w) (vectorRe T f x) (vectorRe T g x) +
      pair (fromWeight (actTable T) w) (vectorIm T f x) (vectorIm T g x) := by
  rw [orbit_on w f g x hf hg]
  simp only [pair, Fintype.sum_prod_type, coef, fromWeight, actTable, detTable, vectorRe,
    vectorIm, Matrix.of_apply, ← sum_add_distrib]
  rw [← Finset.sum_attach T]
  apply sum_congr rfl
  intro B _
  rw [← Finset.sum_attach T]
  rfl

lemma orbit_diag (f : Signal) (x : Space) {T : Finset Frame}
    (hf : ∀ A, values f x A ≠ 0 → A ∈ T) :
    fold 1 (fun y => ‖f y‖^2) x = (∑ i, (vectorRe T f x i)^2) + ∑ i, (vectorIm T f x i)^2 := by
  rw [full, tsum_eq_sum (s := T)]
  · rw [← sum_attach T, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, vectorRe, vectorIm, values, sq]
  · intro A ha
    have he : f (act (embed A) x) = 0 := not_ne_iff.mp (mt (hf A) ha)
    simp [he]

lemma form_nn (hf : Seed f) (w : ℕ → ℝ)
    (hw : ∀ T : Finset Frame, (fromWeight (actTable T) w).PosSemidef) :
    0 ≤ form w f f := by
  apply (hf.density hf w).orbit_nonneg
  intro x
  have hs (A : Frame) : values f x A ≠ 0 → A ∈ visit hf x := (mem_visit hf).mpr
  rw [orbit_pair w f f x hs hs]
  exact add_nonneg (pair_nonneg (hw _) _) (pair_nonneg (hw _) _)

lemma form_layer_nn (hf : Seed f) {D : ℕ} (hd : D ≠ 0) (s : ℕ) :
    0 ≤ form (component D s) f f :=
  form_nn hf _ fun T => (frame_pencil (fun A : ↥T => A.val)).psd hd s

lemma form_class_nn (hf : Seed f) {q : ℕ} (hq : q ≠ 0) : 0 ≤ form (tag q) f f :=
  form_nn hf _ fun T => (frame_pencil (fun A : ↥T => A.val)).coarse q hq

lemma density_swap (hf : Seed f) (hg : Seed g) (w : ℕ → ℝ) (x : Space) :
    fold 1 (density w f g) x = fold 1 (density w g f) x := by
  let T := visit hf x ∪ visit hg x
  have hs (A) (ha : values f x A ≠ 0) : A ∈ T := mem_union_left _ ((mem_visit hf).mpr ha)
  have ht (A) (ha : values g x A ≠ 0) : A ∈ T := mem_union_right _ ((mem_visit hg).mpr ha)
  rw [orbit_on w f g x hs ht, orbit_on w g f x ht hs, sum_comm]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  rw [show crossing B A = -crossing A B by unfold crossing; ring, Int.natAbs_neg]
  ring


lemma fold_sub {a b : Space → ℝ} (ha : Seed a) (hb : Seed b) (x : Space) :
    fold 1 (a-b) x = fold 1 a x - fold 1 b x := by
  rw [fold, fold, fold, ← (ha.fold_summable 1 x).tsum_sub (hb.fold_summable 1 x)]
  simp [foldTerm]

lemma Seed.orbit_le {a b : Space → ℝ} (ha : Seed a) (hb : Seed b)
    (h : ∀ x, fold 1 a x ≤ fold 1 b x) : (∫ x, a x) ≤ ∫ x, b x := by
  have ht := (hb.sub ha).orbit_nonneg (fun x => by
    rw [fold_sub hb ha x]
    exact sub_nonneg.mpr (h x))
  simp only [Pi.sub_apply] at ht
  rwa [integral_sub hb.integrable ha.integrable, sub_nonneg] at ht

lemma form_swap (hf : Seed f) (hg : Seed g) (w : ℕ → ℝ) : form w f g = form w g f :=
  le_antisymm ((hf.density hg w).orbit_le (hg.density hf w) (fun x => (density_swap hf hg w x).le))
    ((hg.density hf w).orbit_le (hf.density hg w) (fun x => (density_swap hg hf w x).le))

lemma form_add {a b : Signal} (ha : Seed a) (hb : Seed b) (hg : Seed g) (w : ℕ → ℝ) :
    form w (a+b) g = form w a g + form w b g := by
  have he (x) : density w (a+b) g x = density w a g x + density w b g x := by
    simp [density, add_mul]
  unfold form
  simp_rw [he]
  exact integral_add (ha.density hg w).integrable (hb.density hg w).integrable

lemma form_smul (t : ℝ) (w : ℕ → ℝ) (f g : Signal) :
    form w ((t:ℂ) • f) g = t * form w f g := by
  have he (x) : density w ((t:ℂ) • f) g x = t * density w f g x := by
    simp [density, mul_assoc]
  unfold form
  simp_rw [he]
  exact integral_const_mul _ _

lemma form_cauchy (hf : Seed f) (hg : Seed g) (w : ℕ → ℝ)
    (hw : ∀ a : Signal, Seed a → 0 ≤ form w a a) :
    form w f g ^ 2 ≤ form w f f * form w g g := by
  have h (t : ℝ) : 0 ≤ form w f f + 2*t*form w f g + t^2*form w g g := by
    have ht := hg.smul (t:ℂ)
    have h' := hw _ (hf.add ht)
    rw [form_add hf ht (hf.add ht), form_swap hf (hf.add ht), form_swap ht (hf.add ht),
      form_add hf ht hf, form_add hf ht ht, form_swap hf ht, form_smul, form_smul,
      form_swap hg hf, form_swap hg ht, form_smul] at h'
    linarith
  have hgg := hw g hg
  rcases hgg.eq_or_lt with he | hp
  · have hgf : form w f g = 0 := by
      by_contra hn
      have h₀ := h (-(form w f f+1)/(2*form w f g))
      rw [← he, mul_zero, add_zero,
        show 2 * (-(form w f f+1)/(2*form w f g)) * form w f g = -(form w f f+1)
          by field_simp] at h₀
      linarith
    simp [← he,hgf]
  have h₀ := h (-form w f g / form w g g)
  field_simp at h₀
  linarith


lemma probe_smul (g : Signal) (w : ℕ → ℝ) (b : ℝ) (x : Space) :
    probe (b • w) g x = b • probe w g x := by
  unfold probe
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Complex.real_smul, tsum_mul_left]

lemma form_factor (f g : Signal) (w : ℕ → ℝ) (b : ℝ) :
    form (b • w) f g = b * form w f g := by
  have he (x) : density (b • w) f g x = b * density w f g x := by
    simp [density, probe_smul, Complex.real_smul, mul_left_comm (f x)]
  unfold form
  simp_rw [he]
  exact integral_const_mul _ _

lemma probe_sum {α : Type*} (s : Finset α) (w : α → ℕ → ℝ) (hg : Seed g) (x : Space) :
    probe (∑ i ∈ s, w i) g x = ∑ i ∈ s, probe (w i) g x := by
  have ht (A : Frame) : g (act (embed A) x) ≠ 0 → A ∈ visit hg x := (mem_visit hg).mpr
  simp_rw [fun b => probe_finite b g x ht, Finset.sum_apply, Finset.sum_smul]
  rw [sum_comm]

lemma form_sum {α : Type*} (s : Finset α) (w : α → ℕ → ℝ) (hf : Seed f) (hg : Seed g) :
    form (∑ i ∈ s, w i) f g = ∑ i ∈ s, form (w i) f g := by
  have he (x) : density (∑ i ∈ s, w i) f g x = ∑ i ∈ s, density (w i) f g x := by
    simp only [density, probe_sum s w hg x, star_sum, mul_sum, Complex.re_sum]
  unfold form
  simp_rw [he]
  exact integral_finsetSum s fun i _ => (hf.density hg (w i)).integrable

lemma form_reconstruct {D n : ℕ} (hn : n ≠ 0) (hf : Seed f) (hg : Seed g) :
    form (tag (D*n)) f g = ∑ k ∈ n.divisors,
      rel (D*k) (n/k) * form (component D k) f g := by
  have he : tag (D*n) = ∑ k ∈ n.divisors, rel (D*k) (n/k) • component D k := by
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [hit, tag, mul_comm (component _ _ m)] using (reconstruct D m hn).symm
  rw [he, form_sum _ _ hf hg]
  simp only [form_factor]


end
end AdjacentPair.Projective

end FileOrbitForm

section FileOrbitLift

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory
variable {f : Signal} {A ε : ℝ} {X D : ℕ} {R : ℝ} {J : Finset ℕ}

def banded (hf : Seed f) (A : ℝ) :=
  0 ≤ A ∧ ∀ y : Space, ∃ x u, Chart (actTable (visit hf y)) A x u

def raw (f : Signal) := ∫ x, ‖f x‖^2

lemma Seed.squared (hf : Seed f) : Seed (fun x => ‖f x‖^2) := by
  simp_rw [sq]
  exact hf.norm.mul hf.norm

lemma raw_nn (f : Signal) : 0 ≤ raw f := integral_nonneg (fun _ => sq_nonneg _)

lemma lift_estimate (hf : Seed f) {w : ℕ → ℝ} {B : ℝ}
    (h : ∀ y : Space, ∀ a : ↥(visit hf y) → ℝ,
      pair (fromWeight (actTable (visit hf y)) w) a a ≤ B * ∑ i, (a i)^2) :
    form w f f ≤ B * raw f := by
  let t : Space → ℝ := fun x => B * ‖f x‖^2
  have ht : Seed t :=
    hf.squared.continuous_map (k := fun v => B*v) (continuous_const.mul continuous_id)
      (mul_zero _) (fun C _ => ⟨‖B‖*C,fun y hy => by rw [norm_mul]; gcongr⟩)
  have he : (∫ x, t x) = B * raw f := integral_const_mul _ _
  rw [← he]
  apply (hf.density hf w).orbit_le ht
  intro y
  have hv (a) : values f y a ≠ 0 → a ∈ visit hf y := (mem_visit hf).mpr
  have hs : fold 1 t y = B * fold 1 (fun x => ‖f x‖^2) y := by
    rw [full,full]
    exact tsum_mul_left
  rw [orbit_pair w f f y hv hv, hs, orbit_diag f y hv, mul_add]
  exact add_le_add (h y _) (h y _)

theorem Uniform.folded (h : Uniform X ε) (hf : Seed f) (hc : banded hf A)
    (hd : D ≠ 0) (ha : A ≤ X) (hr : 1 ≤ R) (hr' : R ≤ X)
    (hj : ∀ s ∈ J, R ≤ s ∧ (s:ℝ) ≤ 2*R ∧ D.Coprime s) :
    (∑ s ∈ J, form (component 1 (D*s)) f f) ≤ (X:ℝ)^ε * bandSize A D R * raw f := by
  rw [← form_sum J (fun s => component 1 (D*s)) hf hf]
  apply lift_estimate hf
  intro y a
  obtain ⟨x,u,hw⟩ := hc.2 y
  apply le_trans _ (h.absolute hw (frame_pencil _) hd ha hr hr' hj a)
  unfold pair coef fromWeight layers
  simp only [Matrix.of_apply, Finset.sum_apply, mul_sum, sum_mul]
  exact le_of_eq (sum_comm)

theorem Uniform.full (h : Uniform X ε) (hf : Seed f) (hc : banded hf A)
    (hd : D ≠ 0) (ha : A ≤ X) :
    form (tag D) f f ≤ (X:ℝ)^ε * (1+A/D) * raw f := by
  apply lift_estimate hf
  intro y a
  obtain ⟨x,u,hw⟩ := hc.2 y
  exact h.single hw (frame_pencil _) hd ha a


def horiz (y : Space) := y.1 0 / y.1 1
def tilt (y : Space) := y.2 1 / y.1 1

structure Strip (y : Space) : Prop where
  pos : 0 < y.1 1
  left : 0 ≤ horiz y
  right : horiz y < 1

lemma area_cross (A B : Frame) (y : Space) :
    (crossing A B:ℝ) * area y =
      (act (embed A) y).1 1 * (act (embed B) y).2 1 -
      (act (embed A) y).2 1 * (act (embed B) y).1 1 := by
  simp only [act_fst, act_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two, embed_apply,
    crossing, Int.cast_sub, Int.cast_mul, area]
  ring

lemma strip_faithful {y : Space} (hy : Strip y) {A : Frame}
    (hz : Strip (act (embed A) y)) (ha : A 1 0 = 0) : A = 1 := by
  have he := det_frame A
  rw [ha, mul_zero, sub_zero] at he
  have hp := hz.pos
  simp only [act_fst, Matrix.mulVec, dotProduct, Fin.sum_univ_two, embed_apply, ha, Int.cast_zero,
    zero_mul, zero_add] at hp
  have h₁ : 0 < (A 1 1:ℝ) := pos_of_mul_pos_left hp hy.pos.le
  have h₂ : A 1 1 = 1 := by
    have h : 0 < A 1 1 := by exact_mod_cast h₁
    exact (Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans he)).resolve_right (by omega)
  have h₀ : A 0 0 = 1 := by simpa [h₂] using he
  have heq : horiz (act (embed A) y) = horiz y + A 0 1 := by
    have hp' := hy.pos
    simp only [horiz, act_fst, Matrix.mulVec, dotProduct, Fin.sum_univ_two, embed_apply, h₀,
      ha, h₂, Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]
    field_simp
  have h₃ : A 0 1 = 0 := by
    have hl : (-1:ℝ) < A 0 1 := by linarith [hy.right, hz.left]
    have hr : (A 0 1:ℝ) < 1 := by linarith [hy.left, hz.right]
    have hl' : -1 < A 0 1 := by exact_mod_cast hl
    have hr' : A 0 1 < 1 := by exact_mod_cast hr
    omega
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀, h₂, h₃, ha]


lemma strip_unique {A B : Frame} {y : Space} (ha : Strip (act (embed A) y))
    (hb : Strip (act (embed B) y)) (h : crossing A B = 0) : A = B := by
  rw [crossing_eq] at h
  have he : Strip (act (embed (A*B⁻¹)) (act (embed B) y)) := by
    rwa [map_mul, map_inv, act_mul, act_inv]
  exact mul_inv_eq_one.mp (strip_faithful hb he h)

def height (r : ℝ) (y : Space) := y.1 1 / (r * Real.sqrt (area y))

def angular (b C : ℝ) (y : Space) := (tilt y - b)/C

structure Slice (f : Signal) (r b C : ℝ) : Prop where
  radius : 0 < r
  length : 0 < C
  loc : ∀ y, f y ≠ 0 → Strip y ∧
    (1 ≤ height r y ∧ height r y ≤ 1 + 1/4096) ∧ angular b C y ∈ Set.Icc 0 1

lemma height_cross {r C : ℝ} (hr : 0 < r) (hc : 0 < C) (b : ℝ)
    {A B : Frame} {y : Space} (ha : Strip (act (embed A) y))
    (hb : Strip (act (embed B) y)) (hy : 0 < area y) :
    ((crossing A B).natAbs:ℝ) =
      r^2*C * (height r (act (embed A) y) * height r (act (embed B) y)) *
      |angular b C (act (embed A) y) - angular b C (act (embed B) y)| := by
  have he : (crossing A B:ℝ) =
      r^2*C * (height r (act (embed A) y) * height r (act (embed B) y)) *
      (angular b C (act (embed B) y) - angular b C (act (embed A) y)) := by
    have hp := ha.pos
    have hq := hb.pos
    unfold height angular tilt
    rw [area_act, area_act]
    have ht := area_cross A B y
    field_simp
    rw [Real.sq_sqrt hy.le]
    linarith
  have hpos (M : Frame) (hM : Strip (act (embed M) y)) : 0 < height r (act (embed M) y) := by
    unfold height
    rw [area_act]
    exact div_pos hM.pos (by positivity)
  have hp := hpos A ha
  have hq := hpos B hb
  have hcast : ((crossing A B).natAbs:ℝ) = |(crossing A B:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hcast, he, abs_mul, abs_of_pos (by positivity :
    0 < r^2*C * (height r (act (embed A) y) * height r (act (embed B) y))), abs_sub_comm]

lemma Slice.banded {r b C : ℝ} (h : Slice f r b C) (hf : Seed f) :
    banded hf (r^2*C) := by
  have h₁ := h.radius
  have h₂ := h.length
  refine ⟨by positivity, fun y => ?_⟩
  let T := visit hf y
  have hn (a : ↥T) : f (act (embed a.val) y) ≠ 0 := (mem_visit hf).mp a.property
  have hv (a : ↥T) := h.loc _ (hn a)
  refine ⟨fun a => angular b C (act (embed a.val) y), fun a => height r (act (embed a.val) y),
    by positivity, fun a => (hv a).2.1, fun a => (hv a).2.2, ?_, ?_⟩
  · intro i j
    obtain ⟨B,_,ht⟩ := hf.box
    have hy := (ht _ (hn i)).1
    rw [area_act] at hy
    exact height_cross h₁ h₂ b (hv i).1 (hv j).1 (by linarith)
  · intro i j hij he
    exact hij (Subtype.ext (strip_unique (hv i).1 (hv j).1 (Int.natAbs_eq_zero.mp he)))


end
end AdjacentPair.Projective

end FileOrbitLift

section FileOrbitTrace

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


/-! Traces between two neighboring levels. The same representatives work
at every divisor of the base level. -/

variable {p q : ℕ}

def lower (q : ℕ) (A : Frame) := (q:ℤ) ∣ A 1 0

lemma lower_one (q : ℕ) : lower q 1 := by simp [lower]

lemma lower_inv (q : ℕ) (A : Frame) : lower q A⁻¹ ↔ lower q A := by
  simp [lower, SpecialLinearGroup.coe_inv, adjugate_fin_two]

lemma lower_mul {A B : Frame} (hA : lower q A) (hB : lower q B) : lower q (A*B) := by
  rw [lower, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hB _)

lemma lower_cancel {A B : Frame} (hB : lower q B) :
    lower q (A*B) ↔ lower q A := by
  refine ⟨fun h => ?_,fun h => lower_mul h hB⟩
  simpa using lower_mul h ((lower_inv _ _).mpr hB)

lemma lower_flip {A B : Frame} (hB : lower q B) :
    (q:ℤ) ∣ crossing A B ↔ lower q A := by
  rw [crossing_eq]
  exact lower_cancel ((lower_inv _ _).mpr hB)

lemma lower_coprime {A : Frame} (hpq : p.Coprime q) :
    lower (p*q) A ↔ lower p A ∧ lower q A := by
  simp only [lower, Int.natCast_dvd]
  exact ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
    fun h => hpq.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

lemma lower_mono {A : Frame} (h : lower q A) {r : ℕ} (hr : r ∣ q) : lower r A :=
  dvd_trans (Int.natCast_dvd_natCast.mpr hr) h

section Field
variable [Fact p.Prime]

def position (p : ℕ) [Fact p.Prime] (A : Frame) :=
  direction (A 1 1 : ZMod p) (A 1 0)

lemma col_ne_zero (A : Frame) (hc : (A 1 0 : ZMod p) = 0) : (A 1 1 : ZMod p) ≠ 0 :=
  fun hd => row_ne_zero A hd hc

lemma position_eq (A B : Frame) : position p A = position p B ↔ (p:ℤ) ∣ crossing A B := by
  rw [position, position, direction_eq (col_ne_zero A) (col_ne_zero B),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [crossing, Int.cast_sub, Int.cast_mul, sub_eq_zero]
  exact eq_comm

def Reps (p q : ℕ) [Fact p.Prime] (K : Option (ZMod p) → Frame) : Prop :=
  ∀ j, lower q (K j) ∧ position p (K j) = j

variable {K : Option (ZMod p) → Frame}

lemma Reps.lower_level (h : Reps p q K) {r : ℕ} (hr : r ∣ q) : Reps p r K :=
  fun j => ⟨lower_mono (h j).1 hr,(h j).2⟩

lemma Reps.cell (h : Reps p q K) (hpq : p.Coprime q) (A : Frame) (j) :
    ((↑(p*q:ℕ):ℤ) ∣ crossing A (K j)) ↔ lower q A ∧ position p A = j := by
  have hh : ((↑(p*q:ℕ):ℤ) ∣ crossing A (K j)) ↔
      (p:ℤ) ∣ crossing A (K j) ∧ (q:ℤ) ∣ crossing A (K j) := by
    rw [crossing_eq]
    exact lower_coprime hpq
  rw [hh, lower_flip (h j).1, ← position_eq, (h j).2, and_comm]

end Field

/-- Representatives (including the identity) with a convenient upper triangular
decomposition for the Hecke correspondence. -/
structure Bezout (p q : ℕ) where
  b : ℤ
  d : ℤ
  valid : (p:ℤ)*d - (q:ℤ)*b = 1

def bezout (hpq : p.Coprime q) : Bezout p q :=
  ⟨-Nat.gcdB p q, Nat.gcdA p q, by
    have h := Nat.gcd_eq_gcd_ab p q
    rw [hpq.gcd_eq_one, Nat.cast_one] at h
    linarith⟩

def finiteRep (a : Bezout p q) (j : ℤ) : Frame :=
  SpecialLinearGroup.mk !![1, j+a.b; (q:ℤ), q*j+p*a.d] (by
    rw [Matrix.det_fin_two]
    simp
    linarith [a.valid])

def reps (a : Bezout p q) : Option (ZMod p) → Frame
  | none => 1
  | some j => finiteRep a j.val

section Field
variable [Fact p.Prime]

lemma reps_ok (hpq : p.Coprime q) (a : Bezout p q) : Reps p q (reps a) := by
  intro j
  cases j with
  | none => simp [reps, lower_one, position, direction]
  | some j =>
    have h : (q:ZMod p) ≠ 0 := by
      rw [Ne, ← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]
      exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hpq)
    constructor
    · exact dvd_refl (q:ℤ)
    change direction (↑((q:ℤ)*(j.val:ℤ)+p*a.d) : ZMod p) (↑(q:ℤ)) = _
    simp [direction, h]
end Field


def pull (M : Node) (f : Signal) : Signal := fun x => f (act M x)

@[simp] lemma pull_one (f : Signal) : pull 1 f = f := by funext x; simp [pull]
lemma pull_mul (M N : Node) (f : Signal) : pull (M*N) f = pull N (pull M f) := by
  funext x
  exact congrArg f (act_mul M N x)

lemma fold_translate (q : ℕ) (f : Signal) (B : Frame) :
    fold q (pull (embed B)⁻¹ f) = fun x =>
      ∑' A : Frame, if lower q (B*A) then f (act (embed A) x) else 0 := by
  funext x
  rw [fold, ← Equiv.tsum_eq (Equiv.mulLeft B)]
  apply tsum_congr
  intro A
  simp only [Equiv.coe_mulLeft, foldTerm, pull, map_mul, act_mul, act_inv, lower]
  by_cases h : (q:ℤ) ∣ (B*A) 1 0 <;> simp only [h, ite_true, ite_false]

lemma fold_left (f : Signal) {B : Frame} (h : lower q B) : fold q (pull (embed B) f) = fold q f := by
  have ht := fold_translate q f B⁻¹
  rw [map_inv, inv_inv] at ht
  rw [ht]
  funext x
  apply tsum_congr
  intro A
  have he : lower q (B⁻¹ * A) ↔ lower q A :=
    ⟨fun t => by simpa using lower_mul h t, fun t => lower_mul ((lower_inv _ _).mpr h) t⟩
  simp only [he]
  by_cases h : (q:ℤ) ∣ A 1 0 <;> simp [foldTerm, lower, h]

lemma fold_right (f : Signal) {B : Frame} (h : lower q B) :
    pull (embed B) (fold q f) = fold q f := by
  funext x
  rw [pull, fold_rebase]
  apply tsum_congr
  intro A
  simp only [lower_flip h, foldTerm, lower]

variable {f g : Signal}

lemma fold_add (q : ℕ) (hf : Seed f) (hg : Seed g) : fold q (f+g) = fold q f + fold q g := by
  funext x
  rw [Pi.add_apply, fold, fold, fold, ← (hf.fold_summable q x).tsum_add (hg.fold_summable q x)]
  apply tsum_congr
  intro A
  unfold foldTerm
  split <;> simp

lemma fold_smul (q : ℕ) (c : ℂ) (f : Signal) : fold q (c • f) = c • fold q f := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, fold, fold, ← tsum_mul_left]
  apply tsum_congr
  intro A
  unfold foldTerm
  split <;> simp

lemma fold_sum {α : Type*} (q : ℕ) (s : Finset α) (F : α → Signal)
    (hf : ∀ i ∈ s, Seed (F i)) : fold q (∑ i ∈ s, F i) = ∑ i ∈ s, fold q (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    funext x
    simp [fold, foldTerm]
  | @insert a s ha ih =>
    have ht : ∀ i ∈ s, Seed (F i) := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, fold_add q (hf _ (mem_insert_self _ _)) (seed_sum s ht),
      ih ht]

def traceAt {α : Type*} [Fintype α] (K : α → Frame) (V : Signal) : Signal :=
  ∑ j, pull (embed (K j)) V

def oldAt {α : Type*} [Fintype α] (K : α → Frame) (f : Signal) : Signal :=
  ∑ j, pull (embed (K j))⁻¹ f

lemma Seed.oldAt {α : Type*} [Fintype α] (hf : Seed f) (K : α → Frame) :
    Seed (Projective.oldAt K f) :=
  seed_sum _ (fun _ _ => hf.comp _)


lemma coset_sum {α : Type*} [Fintype α] (hf : Seed f) (q : ℕ) (x : Space)
    (test : α → Frame → Prop) [∀ j, DecidablePred (test j)] (index : Frame → α)
    (he : ∀ j A, test j A ↔ lower q A ∧ index A = j) :
    (∑ j, ∑' A : Frame, if test j A then f (act (embed A) x) else 0) = fold q f x := by
  have h' (j : α) :
      (∑' A : Frame, if test j A then f (act (embed A) x) else 0) =
      ∑ A ∈ visit hf x, if test j A then f (act (embed A) x) else 0 := by
    apply tsum_eq_sum
    intro A ha
    simp [not_ne_iff.mp (mt (mem_visit hf).mpr ha)]
  simp_rw [h']
  rw [sum_comm, hf.fold_eq q x]
  apply sum_congr rfl
  intro A _
  simp_rw [he]
  by_cases h : lower q A
  · simp only [h, true_and, sum_ite_eq, mem_univ, ite_true]
    simp [foldTerm, show (q:ℤ) ∣ A 1 0 from h]
  simp [h, foldTerm, show ¬(q:ℤ) ∣ A 1 0 from h]

section Prime
variable [Fact p.Prime] {K : Option (ZMod p) → Frame}

lemma Reps.trace (h : Reps p q K) (hpq : p.Coprime q) (hf : Seed f) :
    traceAt K (fold (p*q) f) = fold q f := by
  funext x
  rw [traceAt, Finset.sum_apply]
  simp only [pull, fold_rebase]
  exact coset_sum hf q x (fun j A => (↑(p*q:ℕ):ℤ) ∣ crossing A (K j)) (position p)
    (fun j A => h.cell hpq A j)

lemma Reps.old (h : Reps p q K) (hpq : p.Coprime q) (hf : Seed f) :
    fold (p*q) (oldAt K f) = fold q f := by
  rw [oldAt, fold_sum _ _ (fun j => pull (embed (K j))⁻¹ f) (fun _ _ => hf.comp _)]
  funext x
  rw [Finset.sum_apply]
  simp only [fold_translate]
  apply coset_sum hf q x (fun j A => lower (p*q) (K j * A)) (fun A => position p A⁻¹)
  intro j A
  have hh := h.cell hpq A⁻¹ j
  rw [lower_inv] at hh
  rw [← hh, show crossing A⁻¹ (K j) = -(K j*A) 1 0 by
    rw [show crossing A⁻¹ (K j) = -crossing (K j) A⁻¹ by unfold crossing; ring,
      crossing_eq, inv_inv], dvd_neg]
  rfl

lemma Reps.fixed (h : Reps p q K) (f : Signal) :
    traceAt K (fold q f) = ((p:ℂ)+1) • fold q f := by
  have he (j) := fold_right f (h j).1
  simp only [traceAt, he, sum_const, card_univ, Fintype.card_option, ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one]

end Prime


section Linear
variable {α : Type*} [Fintype α] (K : α → Frame)

lemma traceAt_smul (z : ℂ) (f : Signal) : traceAt K (z • f) = z • traceAt K f := by
  funext x
  simp [traceAt, pull, Finset.sum_apply, mul_sum]

lemma traceAt_add (f g : Signal) : traceAt K (f+g) = traceAt K f + traceAt K g := by
  funext x
  simp [traceAt, pull, Finset.sum_apply, sum_add_distrib]

lemma traceAt_sub (f g : Signal) : traceAt K (f-g) = traceAt K f - traceAt K g := by
  funext x
  simp [traceAt, pull, Finset.sum_apply, sum_sub_distrib]

lemma traceAt_sum {β : Type*} (s : Finset β) (v : β → Signal) :
    traceAt K (∑ b ∈ s, v b) = ∑ b ∈ s, traceAt K (v b) := by
  funext x
  simp only [traceAt, pull, Finset.sum_apply]
  rw [sum_comm]

lemma pull_sum (M : Node) {β : Type*} (s : Finset β) (v : β → Signal) :
    pull M (∑ b ∈ s, v b) = ∑ b ∈ s, pull M (v b) := by
  funext x
  simp [pull, Finset.sum_apply]

lemma pull_smul (M : Node) (z : ℂ) (v : Signal) : pull M (z • v) = z • pull M v := rfl
lemma pull_sub (M : Node) (v w : Signal) : pull M (v-w) = pull M v - pull M w := rfl

lemma form_seed_sum {β : Type*} (w : ℕ → ℝ) (s : Finset β) (v : β → Signal)
    (hv : ∀ b ∈ s, Seed (v b)) (hg : Seed g) :
    form w (∑ b ∈ s, v b) g = ∑ b ∈ s, form w (v b) g := by
  induction s using Finset.induction_on with
  | empty => simp [form, density]
  | @insert a s ha ih =>
    have ht : ∀ i ∈ s, Seed (v i) := fun i hi => hv i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, form_add (hv _ (mem_insert_self _ _)) (seed_sum s ht) hg,
      ih ht]

lemma tag_form (q : ℕ) (f g : Signal) : form (tag q) f g =
    ∫ x, (f x * star (fold q g x)).re := by simp [form, density, tag_probe]

lemma old_adj [Fact p.Prime] {K : Option (ZMod p) → Frame}
    (h : Reps p q K) (hpq : p.Coprime q) (hf : Seed f) (hg : Seed g) :
    form (tag (p*q)) (oldAt K f) g = form (tag q) f g := by
  rw [oldAt, form_seed_sum _ _ _ (fun _ _ => show Seed (pull _ f) from hf.comp _) hg]
  have he (i) : form (tag (p*q)) (pull (embed (K i))⁻¹ f) g =
      ∫ x, (f x * star (pull (embed (K i)) (fold (p*q) g) x)).re := by
    rw [tag_form, ← integral_act (embed (K i)) (fun x =>
      (pull (embed (K i))⁻¹ f x * star (fold (p*q) g x)).re)]
    simp only [pull, act_inv]
  simp_rw [he]
  have hi (i) : MeasureTheory.Integrable (fun x => (f x * star (pull (embed (K i)) (fold (p*q) g) x)).re) := by
    have hu : Mild (pull (embed (K i)) (fold (p*q) g)) := by
      have hm := hg.fold_mild (p*q)
      refine ⟨hm.meas.comp (act_continuous _).measurable, fun B hb => ?_⟩
      let M := embed (K i)
      obtain ⟨C,hc,ht⟩ := hm.box (max 1 (limitNode M * B)) (le_max_left _ _)
      exact ⟨C,hc,fun x hx => ht _ (room_mono (le_max_right _ _)
        (room_act (zero_le_one.trans hb) hx M))⟩
    exact (hf.mul_mild hu.conj).re.integrable
  rw [← MeasureTheory.integral_finsetSum univ (fun i _ => hi i), tag_form, ← h.trace hpq hg]
  simp only [traceAt, Finset.sum_apply, star_sum, mul_sum, Complex.re_sum]

end Linear


end
end AdjacentPair.Projective

end FileOrbitTrace

section FileOrbitMark

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


/-- Integral entries prior to normalization to determinant one. -/
structure Mark (A : Node) (k : ℕ) (a b c d : ℤ) : Prop where
  pos : k ≠ 0
  aa : Real.sqrt k * A 0 0 = a
  ab : Real.sqrt k * A 0 1 = b
  ac : Real.sqrt k * A 1 0 = c
  ad : Real.sqrt k * A 1 1 = d

variable {A B : Node} {k l : ℕ} {a b c d e f g h : ℤ}

lemma Mark.det (M : Mark A k a b c d) : a*d-b*c = k := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa only [Matrix.det_fin_two] using A.det_coe
  have he : (a:ℝ) * d - b*c = k := by
    rw [← M.aa, ← M.ab, ← M.ac, ← M.ad]
    linear_combination Real.sqrt k ^ 2 * hd + Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ))
  exact_mod_cast he

lemma Mark.unique (M : Mark A k a b c d) (N : Mark B k a b c d) : A = B := by
  have hk := M.pos
  have ht : 0 < Real.sqrt k := by positivity
  apply Subtype.ext
  ext i j
  apply mul_left_cancel₀ ht.ne'
  fin_cases i <;> fin_cases j <;>
    simp [M.aa,M.ab,M.ac,M.ad,N.aa,N.ab,N.ac,N.ad]

lemma Mark.inv (M : Mark A k a b c d) : Mark A⁻¹ k d (-b) (-c) a := by
  refine ⟨M.pos,?_,?_,?_,?_⟩ <;>
    simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,M.aa,M.ab,M.ac,M.ad]

lemma Mark.mul (M : Mark A k a b c d) (N : Mark B l e f g h) :
    Mark (A*B) (k*l) (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  refine ⟨mul_ne_zero M.pos N.pos,?_,?_,?_,?_⟩ <;>
    simp only [Nat.cast_mul, Real.sqrt_mul (by positivity : 0 ≤ (k:ℝ)),
      SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Int.cast_add, Int.cast_mul, ← M.aa, ← M.ab, ← M.ac, ← M.ad, ← N.aa, ← N.ab,
      ← N.ac, ← N.ad] <;> ring

lemma mark_embed (U : Frame) : Mark (embed U) 1 (U 0 0) (U 0 1) (U 1 0) (U 1 1) := by
  constructor <;> simp

lemma Mark.reduce (M : Mark A (k*k) (k*a) (k*b) (k*c) (k*d)) :
    Mark A 1 a b c d := by
  have hk := (mul_ne_zero_iff.mp M.pos).1
  have he : Real.sqrt ((↑(k*k:ℕ)):ℝ) = k := by
    rw [Nat.cast_mul, ← sq, Real.sqrt_sq (by positivity)]
  have hl : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  refine ⟨one_ne_zero,?_,?_,?_,?_⟩
  · simpa [he,hl] using M.aa
  · simpa [he,hl] using M.ab
  · simpa [he,hl] using M.ac
  · simpa [he,hl] using M.ad


def frameOf (a b c d : ℤ) (h : a*d-b*c=1) : Frame :=
  SpecialLinearGroup.mk !![a,b;c,d] (by simpa [Matrix.det_fin_two] using h)

lemma Mark.integral (M : Mark A 1 a b c d) {q : ℕ} (hc : (q:ℤ) ∣ c) :
    ∃ U : Frame, lower q U ∧ A = embed U := by
  let U := frameOf a b c d (by simpa using M.det)
  exact ⟨U,hc,M.unique (mark_embed U)⟩

lemma mark_exists (hk : k ≠ 0) (hd : a*d-b*c=k) : ∃ A, Mark A k a b c d := by
  have hp : 0 < Real.sqrt k := by positivity
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(a:ℝ)/Real.sqrt k, (b:ℝ)/Real.sqrt k; (c:ℝ)/Real.sqrt k, (d:ℝ)/Real.sqrt k]
  have hv : V.det = 1 := by
    have he : (a:ℝ)*d-b*c=k := by exact_mod_cast hd
    simp [V, Matrix.det_fin_two]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    linarith
  refine ⟨SpecialLinearGroup.mk V hv,hk,?_,?_,?_,?_⟩ <;> simp [V, mul_div_cancel₀ _ hp.ne']

def Pivot (D S : ℕ) (W : Node) := ∃ a b c d : ℤ, Mark W D (D*a) b (S*c) (D*d)

variable {D E S T : ℕ} {W V : Node}

lemma pivot_exists (hd : D ≠ 0) (h : D.Coprime T) : ∃ W, Pivot D (D*T) W := by
  let z := bezout h
  have he : ((D:ℤ)*1)*(D*z.d) - z.b*((D*T:ℕ)*1) = D := by
    push_cast
    linear_combination (D:ℤ)*z.valid
  obtain ⟨W,hw⟩ := mark_exists hd he
  exact ⟨W,1,z.b,1,z.d,hw⟩

lemma Pivot.inv (h : Pivot D S W) : Pivot D S W⁻¹ := by
  obtain ⟨a,b,c,d,M⟩ := h
  exact ⟨d,-b,-c,a,by simpa only [mul_neg] using M.inv⟩

lemma Pivot.weaken (h : Pivot D S W) (ht : T ∣ S) : Pivot D T W := by
  obtain ⟨a,b,c,d,M⟩ := h
  obtain ⟨t,rfl⟩ := ht
  exact ⟨a,b,t*c,d,by simpa only [Nat.cast_mul, mul_assoc] using M⟩


lemma Pivot.mul (h : Pivot D S W) (h' : Pivot E S V) (he : D*E ∣ S) :
    Pivot (D*E) S (W*V) := by
  obtain ⟨a,b,c,d,M⟩ := h
  obtain ⟨e,f,g,i,N⟩ := h'
  obtain ⟨t,rfl⟩ := he
  refine ⟨a*e+b*t*g, D*a*f+b*E*i, E*c*e+D*d*g, t*c*f+d*i, ?_⟩
  convert M.mul N using 1 <;> push_cast <;> ring

lemma Pivot.double (h : Pivot D S W) (h' : Pivot D S V) (hd : D ∣ S) :
    ∃ U : Frame, lower S U ∧ W*V = embed U := by
  obtain ⟨a,b,c,d,M⟩ := h
  obtain ⟨e,f,g,i,N⟩ := h'
  obtain ⟨t,rfl⟩ := hd
  have H : Mark (W*V) (D*D)
      (D*(D*a*e+b*t*g)) (D*(a*f+b*i)) (D*((↑(D*t:ℕ):ℤ)*(c*e+d*g))) (D*(t*c*f+D*d*i)) := by
    convert M.mul N using 1 <;> push_cast <;> ring
  exact H.reduce.integral (dvd_mul_right _ _)

lemma pivot_one {U : Frame} (h : lower S U) : Pivot 1 S (embed U) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨U 0 0,U 0 1,c,U 1 1,by simpa [hc] using mark_embed U⟩

lemma pivot_id (S : ℕ) : Pivot 1 S 1 := by simpa using pivot_one (lower_one S)

lemma Pivot.integer (h : Pivot 1 S W) : ∃ U : Frame, lower S U ∧ W = embed U := by
  obtain ⟨a,b,c,d,M⟩ := h
  exact M.integral (dvd_mul_right _ _)

lemma Pivot.normalize (h : Pivot D S W) (hd : D ∣ S) {U : Frame} (hu : lower S U) :
    ∃ V : Frame, lower S V ∧ W * embed U * W⁻¹ = embed V := by
  have hw : Pivot D S (W * embed U) := by
    simpa only [mul_one] using h.mul (pivot_one hu) (by simpa using hd)
  exact hw.double h.inv hd

lemma Pivot.transport (h : Pivot D S W) (h' : Pivot D S V) (hd : D ∣ S) :
    ∃ U : Frame, lower S U ∧ W = embed U * V := by
  obtain ⟨U,hU,he⟩ := h.double h'.inv hd
  exact ⟨U,hU,by rw [← he, inv_mul_cancel_right]⟩

lemma Pivot.pull_eq (h : Pivot D S W) (h' : Pivot D S V) (hd : D ∣ S) (φ : Signal) :
    pull W (fold S φ) = pull V (fold S φ) := by
  obtain ⟨U,hU,he⟩ := h.transport h' hd
  rw [he, pull_mul, fold_right φ hU]


abbrev GroupAt (S : ℕ) := {U : Frame // lower S U}

lemma fold_group (q : ℕ) (φ : Signal) (x : Space) :
    fold q φ x = ∑' U : GroupAt q, φ (act (embed U.val) x) := by
  have ht := tsum_subtype {U : Frame | lower q U} (fun U => φ (act (embed U) x))
  refine Eq.trans ?_ ht.symm
  apply tsum_congr
  intro A
  by_cases h : lower q A
  · rw [Set.indicator_of_mem (show A ∈ {U : Frame | lower q U} from h)]
    exact ite_eq_left h
  rw [Set.indicator_of_notMem (show A ∉ {U : Frame | lower q U} from h)]
  exact ite_eq_right h

lemma Pivot.permute (h : Pivot D S W) (hd : D ∣ S) :
    ∃ e : GroupAt S ≃ GroupAt S, ∀ U, W * embed U.val = embed (e U).val * W := by
  have ht (U : GroupAt S) :
      ∃ V : GroupAt S, W * embed U.val * W⁻¹ = embed V.val := by
    obtain ⟨V,hv,he⟩ := h.normalize hd U.property
    exact ⟨⟨V,hv⟩,he⟩
  choose e he using ht
  have hk (U) : W * embed U.val = embed (e U).val * W := by
    rw [← he, inv_mul_cancel_right]
  refine ⟨Equiv.ofBijective e ⟨?_,?_⟩,hk⟩
  · intro U V h'
    have hx := hk U
    rw [h', ← hk V] at hx
    exact Subtype.ext (embed_inj (mul_left_cancel hx))
  · intro V
    obtain ⟨U,hu,he'⟩ := h.inv.normalize hd V.property
    refine ⟨⟨U,hu⟩, Subtype.ext (embed_inj ?_)⟩
    rw [← he]
    change W * embed U * W⁻¹ = embed V.val
    rw [← he']
    group

lemma Pivot.fold_eq (h : Pivot D S W) (hd : D ∣ S) (φ : Signal) :
    fold S (pull W φ) = pull W (fold S φ) := by
  obtain ⟨e,he⟩ := h.permute hd
  funext x
  change fold S (pull W φ) x = fold S φ (act W x)
  rw [fold_group, fold_group]
  conv_rhs => rw [← Equiv.tsum_eq e]
  apply tsum_congr
  intro U
  simp only [pull, ← act_mul, he]

lemma Pivot.adjoint (h : Pivot D S W) (hd : D ∣ S) (φ ψ : Signal) :
    form (tag S) (pull W φ) ψ = form (tag S) φ (pull W ψ) := by
  rw [tag_form, tag_form, ← integral_act W⁻¹ (fun x => (pull W φ x * star (fold S ψ x)).re),
    h.fold_eq hd, ← h.inv.pull_eq h hd]
  simp [pull]

lemma Pivot.isometry (h : Pivot D S W) (hd : D ∣ S) (φ ψ : Signal) :
    form (tag S) (pull W φ) (pull W ψ) = form (tag S) φ ψ := by
  rw [tag_form, tag_form, h.fold_eq hd]
  exact integral_act W (fun x => (φ x * star (fold S ψ x)).re)


end
end AdjacentPair.Projective

end FileOrbitMark

section FileOrbitHecke

namespace AdjacentPair.Projective

open Finset Filter
open Matrix hiding mul_inv_rev
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


def move (t : ℝ) : Node :=
  SpecialLinearGroup.mk !![1,t;0,1] (by simp [Matrix.det_fin_two])

lemma move_add (t s : ℝ) : move (t+s) = move t * move s := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [move, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp] lemma move_zero : move 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [move]

@[simp] lemma move_inv (t : ℝ) : (move t)⁻¹ = move (-t) := by
  apply inv_eq_of_mul_eq_one_right
  simp [← move_add]

def shift (j : ℤ) : Frame := frameOf 1 j 0 1 (by simp)

lemma shift_eq (j : ℤ) : embed (shift j) = move j := by
  apply Subtype.ext
  ext i k
  fin_cases i <;> fin_cases k <;> simp [embed_apply, shift, frameOf, move]

lemma move_mark (j : ℤ) : Mark (move j) 1 1 j 0 1 := by
  rw [← shift_eq]
  exact mark_embed (shift j)

@[simp] lemma move_lower (q : ℕ) (j : ℤ) : lower q (shift j) := by
  change (q:ℤ) ∣ 0
  exact dvd_zero _

lemma pivot_move (q : ℕ) (j : ℤ) : Pivot 1 q (move j) := by
  rw [← shift_eq]
  exact pivot_one (move_lower q j)

variable {p q r : ℕ}

def stretch (p : ℕ) [NeZero p] : Node :=
  (mark_exists (NeZero.ne p) (a := p) (b := 0) (c := 0) (d := 1) (by ring)).choose

lemma stretch_mark (p : ℕ) [NeZero p] : Mark (stretch p) p p 0 0 1 :=
  (mark_exists (NeZero.ne p) (a := p) (b := 0) (c := 0) (d := 1) (by ring)).choose_spec

def triangular (p : ℕ) [NeZero p] : Option (ZMod p) → Node
  | none => stretch p
  | some j => (stretch p)⁻¹ * move j.val

lemma triangular_mark (p : ℕ) [NeZero p] (j : ZMod p) :
    Mark (triangular p (some j)) p 1 j.val 0 p := by
  simpa [triangular] using (stretch_mark p).inv.mul (move_mark j.val)


lemma Pivot.factor [NeZero p] {W : Node} (h : Pivot p (p*q) W) :
    ∃ U : Frame, lower q U ∧ W = embed U * stretch p := by
  obtain ⟨a,b,c,d,M⟩ := h
  have H : Mark (W * (stretch p)⁻¹) (p*p) (p*a) (p*b) (p*((q:ℤ)*c)) (p*((p:ℤ)*d)) := by
    convert M.mul (stretch_mark p).inv using 1 <;> push_cast <;> ring
  obtain ⟨U,hu,he⟩ := H.reduce.integral (dvd_mul_right _ _)
  exact ⟨U,hu,by rw [← he, inv_mul_cancel_right]⟩

lemma reps_decompose [NeZero p] (a : Bezout p q) (j : Option (ZMod p)) :
    ∃ U : Frame, lower q U ∧ stretch p * embed (reps a j) = embed U * triangular p j := by
  cases j with
  | none => exact ⟨1,lower_one _,by simp [reps, triangular]⟩
  | some j =>
    let U := frameOf p a.b q a.d (by linarith [a.valid])
    refine ⟨U,dvd_refl _,?_⟩
    have ht : Mark (embed U) 1 p a.b q a.d := mark_embed U
    have hu : Mark (embed (reps a (some j))) 1 1 (j.val+a.b) q (q*j.val+p*a.d) :=
      mark_embed (reps a (some j))
    apply ((stretch_mark p).mul hu).unique
    convert ht.mul (triangular_mark p j) using 1 <;> ring

lemma Pivot.decompose [NeZero p] {W : Node} (h : Pivot p (p*q) W)
    (a : Bezout p q) (j : Option (ZMod p)) :
    ∃ U : Frame, lower q U ∧ W * embed (reps a j) = embed U * triangular p j := by
  obtain ⟨U,hu,he⟩ := h.factor
  obtain ⟨V,hv,hv'⟩ := reps_decompose a j
  exact ⟨U*V,lower_mul hu hv,by rw [he, mul_assoc, hv',map_mul,mul_assoc]⟩

def hecke (p : ℕ) [NeZero p] (f : Signal) : Signal :=
  ∑ j, pull (triangular p j)⁻¹ f

variable {f g : Signal} {W : Node}

lemma Seed.pull (hf : Seed f) (A : Node) : Seed (Projective.pull A f) := hf.comp _

lemma Seed.hecke (hf : Seed f) (p : ℕ) [NeZero p] : Seed (Projective.hecke p f) :=
  seed_sum _ (fun _ _ => hf.comp _)

lemma Pivot.old_eq [NeZero p] (h : Pivot p (p*q) W) (hr : r ∣ q)
    (a : Bezout p q) (hf : Seed f) :
    fold r (pull W⁻¹ (oldAt (reps a) f)) = fold r (hecke p f) := by
  rw [oldAt, pull_sum, hecke,
    fold_sum _ _ (fun j => pull W⁻¹ (pull (embed (reps a j))⁻¹ f)) (fun _ _ => (hf.comp _).comp _),
    fold_sum _ _ (fun j => pull (triangular p j)⁻¹ f) (fun _ _ => hf.comp _)]
  apply sum_congr rfl
  intro j _
  obtain ⟨U,hu,he⟩ := h.decompose a j
  rw [← pull_mul, ← mul_inv_rev, he, mul_inv_rev, pull_mul, ← map_inv,
    fold_left _ ((lower_inv _ _).mpr (lower_mono hu hr))]


lemma form_right {F G : Signal} (he : fold q F = fold q G) (f : Signal) :
    form (tag q) f F = form (tag q) f G := by
  rw [tag_form, tag_form, he]

lemma form_left (hf : Seed f) (hg : Seed g) {v : Signal} (hv : Seed v)
    (he : fold q f = fold q g) : form (tag q) f v = form (tag q) g v := by
  rw [form_swap hf hv, form_right he, form_swap hg hv]

section Prime
variable [Fact p.Prime]

lemma Pivot.hecke_trace (h : Pivot p (p*q) W) (hpq : p.Coprime q) (hr : r ∣ q)
    (a : Bezout p q) (hf : Seed f) :
    traceAt (reps a) (pull W (fold r f)) = fold r (hecke p f) := by
  have hk := (reps_ok hpq a).lower_level hr
  have hs := h.weaken (Nat.mul_dvd_mul_left _ hr)
  have hp := hpq.of_dvd_right hr
  have hd := dvd_mul_right p r
  rw [← hk.old hp hf, hs.pull_eq hs.inv hd, ← hs.inv.fold_eq hd,
    hk.trace hp ((hf.oldAt _).pull _), h.old_eq hr a hf]

lemma Pivot.hecke_form (h : Pivot p (p*q) W) (hpq : p.Coprime q)
    (a : Bezout p q) (hf : Seed f) (hg : Seed g) :
    form (tag q) g (hecke p f) =
      form (tag (p*q)) (oldAt (reps a) g) (pull W⁻¹ (oldAt (reps a) f)) := by
  rw [old_adj (reps_ok hpq a) hpq hg ((hf.oldAt _).pull _),
    form_right (h.old_eq (dvd_refl q) a hf)]

lemma hecke_adj (hpq : p.Coprime q) (hf : Seed f) (hg : Seed g) :
    form (tag q) g (hecke p f) = form (tag q) (hecke p g) f := by
  obtain ⟨W,hw⟩ := pivot_exists (Fact.out : p.Prime).ne_zero hpq
  let a := bezout hpq
  rw [hw.hecke_form hpq a hf hg, form_swap (hg.hecke p) hf, hw.hecke_form hpq a hg hf,
    ← hw.inv.adjoint (dvd_mul_right _ _), form_swap ((hg.oldAt _).pull _) (hf.oldAt _)]

end Prime

end
end AdjacentPair.Projective

end FileOrbitHecke
