import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.MatrixGap
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Periodic
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PrimitiveMat
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.AdjoinGrowth
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PathCounts

noncomputable section
open scoped Classical
namespace ACG

variable {A : Type} [Fintype A]

private theorem word_cover {I : Type} [Fintype I] (n : ℕ)
    (P : List A → Prop) (Q : I → List A → Prop) (h : ∀ w, P w → ∃ i, Q i w) :
    Nat.card {w : List A // w.length = n ∧ P w} ≤
      ∑ i, Nat.card {w : List A // w.length = n ∧ Q i w} := by
  let X := {w : List A // w.length = n ∧ P w}
  let Y := fun i => {w : List A // w.length = n ∧ Q i w}
  have : ∀ i, Finite (Y i) := fun i => finite_words_where n (Q i)
  choose pick hpick using fun w : X => h w.val w.property.2
  let f : X → Sigma Y := fun w => ⟨pick w, w.val, w.property.1, hpick w⟩
  have hinj : Function.Injective f := by
    intro v w he
    exact Subtype.ext (congrArg (fun z : Sigma Y => z.2.val) he)
  exact (Nat.card_le_card_of_injective f hinj).trans_eq Nat.card_sigma

variable [DecidableEq A]

private theorem miss_le_sum (N : A → A → Prop) (S : Finset A) (n : ℕ) :
    missN N S n ≤ ∑ x : ↥S, numN N (Finset.univ.erase x.val) n := by
  refine word_cover n (fun w => ¬ S ⊆ w.toFinset ∧ normal N w)
    (fun (x : ↥S) w => only (Finset.univ.erase x.val) w ∧ normal N w) ?_
  rintro w ⟨hmiss, hw⟩
  obtain ⟨x, hx, hnot⟩ := Finset.not_subset.1 hmiss
  refine ⟨⟨x, hx⟩, ?_, hw⟩
  intro y hy
  exact Finset.mem_erase.2 ⟨fun he => hnot ((show y = x from he) ▸ hy), Finset.mem_univ y⟩

theorem closed_gap (N : A → A → Prop) (S : Finset A) (n : ℕ) :
    coreC N S n ≤ numC N S n ∧ numC N S n ≤ coreC N S n + missN N S n := by
  constructor
  · let X := {w : List A // w.length = n ∧ w.toFinset = S ∧ closed N w}
    let Y := {w : List A // w.length = n ∧ only S w ∧ closed N w}
    have : Finite Y := finite_words_where n (fun w => only S w ∧ closed N w)
    let f : X → Y := fun w =>
      ⟨w.val, w.property.1, le_of_eq w.property.2.1, w.property.2.2⟩
    exact Nat.card_le_card_of_injective f fun _ _ h =>
      Subtype.ext (congrArg (fun w : Y => w.val) h)
  · let Q : Bool → List A → Prop
      | true, w => w.toFinset = S ∧ closed N w
      | false, w => ¬ S ⊆ w.toFinset ∧ normal N w
    have h : ∀ w, only S w ∧ closed N w → ∃ b, Q b w := by
      rintro w ⟨hs, hw⟩
      by_cases hm : S ⊆ w.toFinset
      · exact ⟨true, Finset.Subset.antisymm hs hm, hw⟩
      · exact ⟨false, hm, by simpa only [List.rotate_zero] using hw 0⟩
    have hb := word_cover n _ Q h
    rw [Fintype.sum_bool] at hb
    exact hb

private theorem gap_count_bound {N : A → A → Prop} {J : Finset A} {C t : ℝ}
    (ht : 0 < t) (hC : 0 < C)
    (hb : ∀ (n : ℕ) i j, (matN N J ^ n) i j ≤ C * t ^ n) :
    ExpBound t (numN N J) := by
  let B := (J.card : ℝ) * ((J.card : ℝ) * C)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B / t + 1, by positivity, ?_⟩
  intro n
  cases n with
  | zero =>
    rw [numN_zero, Nat.cast_one, pow_zero, mul_one]
    exact le_add_of_nonneg_left (div_nonneg hB ht.le)
  | succ n =>
    rw [numN_eq]
    calc
      _ ≤ ∑ _i : ↥J, ∑ _j : ↥J, C * t ^ n :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb n i j
      _ = B * t ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, B]
        ring
      _ = B / t * t ^ (n + 1) := by rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ ht.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (pow_pos ht _).le

theorem miss_small {N : A → A → Prop} {S : Finset A} (hg : GrowthData N S)
    {R : ℝ} (hR : 0 < R) {u : ↥S → ℝ} (hu : ∀ i, 0 < u i)
    (he : (matN N S).mulVec u = R • u) : Tiny R (missN N S) := by
  refine tiny_sum hR (fun x : ↥S => numN N (Finset.univ.erase x.val)) ?_ (miss_le_sum N S)
  intro x
  obtain ⟨t, ht, htR, C, hC, hb⟩ :=
    erase_bound (mat_nonneg N S) (mat_primitive hg) hR hu he x.property
  obtain ⟨s, hts, hsR⟩ := exists_between htR
  refine ⟨s, ht.trans hts, hsR, adjoin_growth hg.1 hg.2.2.1
    (Finset.erase_subset_erase x.val (Finset.subset_univ S)) ?_ ht hts
    (gap_count_bound ht hC hb)⟩
  intro y hy hn hys
  exact hn (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hy).1, hys⟩)

end ACG
