import Conjectures.SampleCompression.QuadraticBound.MenuSeed
import Mathlib.Data.Nat.Choose.Basic

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Sauer

open Finset SampleCompression.Compactness SampleCompression.Menu
open SampleCompression.Reduction SampleCompression.Reduction.Iteration
open scoped Classical

def binCount (n k : ℕ) : ℕ := ∑ i ∈ range k, n.choose i

theorem pascal (n k : ℕ) :
    binCount (n + 1) (k + 1) = binCount n (k + 1) + binCount n k := by
  unfold binCount
  rw [sum_range_succ', sum_range_succ' (Nat.choose n)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, sum_add_distrib]
  ac_rfl

theorem binCount_zero (k : ℕ) : binCount 0 (k + 1) = 1 := by
  simp [binCount, sum_range_succ', Nat.choose_zero_succ]

variable {X : Type} {F : Finset (X → Bool)} {P T : Finset X} {x : X}

def Padded (F : Finset (X → Bool)) (P : Finset X) : Prop :=
  ∀ f ∈ F, ∀ y ∉ P, f y = false

def clear (x : X) (f : X → Bool) (y : X) := if y = x then false else f y

def slice (F : Finset (X → Bool)) (x : X) (b : Bool) : Finset (X → Bool) :=
  (F.filter fun f => f x = b).image (clear x)

theorem mem_slice {b : Bool} {g : X → Bool} :
    g ∈ slice F x b ↔ ∃ f ∈ F, f x = b ∧ clear x f = g := by
  simp only [slice, mem_image, mem_filter, and_assoc]

theorem card_slice (F : Finset (X → Bool)) (x : X) (b : Bool) :
    (slice F x b).card = (F.filter fun f => f x = b).card := by
  apply card_image_iff.mpr
  intro f hf g hg he
  funext y
  by_cases h : y = x
  · subst y
    exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
  · simpa only [clear, ite_eq_right h] using congrFun he y

theorem split_card (F : Finset (X → Bool)) (x : X) :
    (slice F x false ∪ slice F x true).card +
      (slice F x false ∩ slice F x true).card = F.card := by
  rw [card_union_add_card_inter, card_slice, card_slice]
  simpa using card_filter_add_card_filter_not (s := F) (fun f => f x = false)

theorem Padded.slice_union (pad : Padded F (insert x P)) :
    Padded (slice F x false ∪ slice F x true) P := by
  have aux {g : X → Bool} {b : Bool} (hg : g ∈ slice F x b) :
      ∀ y ∉ P, g y = false := by
    obtain ⟨f, hf, _, rfl⟩ := mem_slice.mp hg
    intro y hy
    by_cases he : y = x
    · simp [clear, he]
    · exact (ite_eq_right he).trans (pad f hf y (by simp [he, hy]))
  intro g hg
  exact (mem_union.mp hg).elim aux aux

theorem Padded.contains (pad : Padded F P) (hs : Shattered (↑F : Set (X → Bool)) T) :
    T ⊆ P := by
  obtain ⟨f, hf, yes⟩ := hs (fun _ => true)
  intro y hy
  by_contra outside
  have h := (pad f hf y outside).symm.trans (yes y hy)
  contradiction

theorem shatter_union (hx : x ∉ P) (pad : Padded F (insert x P))
    (hs : Shattered (↑(slice F x false ∪ slice F x true) : Set (X → Bool)) T) :
    Shattered (↑F : Set (X → Bool)) T := by
  have sub := pad.slice_union.contains hs
  intro lab
  obtain ⟨g, hg, agree⟩ := hs lab
  have rep : ∃ f ∈ F, clear x f = g := by
    rcases mem_union.mp hg with h | h
    · obtain ⟨f, hf, _, eq⟩ := mem_slice.mp h
      exact ⟨f, hf, eq⟩
    · obtain ⟨f, hf, _, eq⟩ := mem_slice.mp h
      exact ⟨f, hf, eq⟩
  obtain ⟨f, hf, rfl⟩ := rep
  refine ⟨f, hf, ?_⟩
  intro y hy
  have hne : y ≠ x := fun eq => hx (eq ▸ sub hy)
  simpa [clear, hne] using agree y hy

theorem shatter_inter (hx : x ∉ P) (pad : Padded F (insert x P))
    (hs : Shattered (↑(slice F x false ∩ slice F x true) : Set (X → Bool)) T) :
    x ∉ T ∧ Shattered (↑F : Set (X → Bool)) (insert x T) := by
  have hs' : Shattered (↑(slice F x false ∪ slice F x true) : Set (X → Bool)) T := by
    intro lab
    obtain ⟨g, hg, eq⟩ := hs lab
    exact ⟨g, mem_union.mpr (Or.inl (mem_inter.mp hg).1), eq⟩
  have notin : x ∉ T := fun h => hx (pad.slice_union.contains hs' h)
  refine ⟨notin, ?_⟩
  intro lab
  obtain ⟨g, hg, agree⟩ := hs lab
  have mem : g ∈ slice F x (lab x) := by
    cases lab x
    · exact (mem_inter.mp hg).1
    · exact (mem_inter.mp hg).2
  obtain ⟨f, hf, bit, rfl⟩ := mem_slice.mp mem
  refine ⟨f, hf, ?_⟩
  intro y hy
  rcases mem_insert.mp hy with rfl | h
  · exact bit
  · have hne : y ≠ x := fun eq => notin (eq ▸ h)
    simpa [clear, hne] using agree y h

theorem empty_if_no_shatter
    (h : ∀ T, Shattered (↑F : Set (X → Bool)) T → T.card < 0) : F = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f hf
  exact Nat.not_lt_zero _ (h ∅ (fun _ => ⟨f, hf, by simp⟩))

theorem count_strict (F : Finset (X → Bool)) (P : Finset X) (k : ℕ)
    (pad : Padded F P)
    (dim : ∀ T, Shattered (↑F : Set (X → Bool)) T → T.card < k) :
    F.card ≤ binCount P.card k := by
  induction P using Finset.induction_on generalizing F k with
  | empty =>
    cases k with
    | zero => simp [empty_if_no_shatter dim]
    | succ k =>
      rw [card_empty, binCount_zero]
      apply card_le_one.mpr
      intro f hf g hg
      funext x
      exact (pad f hf x (by simp)).trans (pad g hg x (by simp)).symm
  | @insert x P hx ih =>
    cases k with
    | zero => simp [empty_if_no_shatter dim]
    | succ k =>
      have pu := pad.slice_union
      have pi : Padded (slice F x false ∩ slice F x true) P := by
        intro g hg
        exact pu g (mem_union.mpr (Or.inl (mem_inter.mp hg).1))
      have u := ih _ (k + 1) pu (fun _ hs => dim _ (shatter_union hx pad hs))
      have i := ih _ k pi (by
        intro T hs
        obtain ⟨notin, full⟩ := shatter_inter hx pad hs
        have h := dim _ full
        rw [card_insert_of_notMem notin] at h
        exact Nat.lt_of_succ_lt_succ h)
      rw [← split_card F x, card_insert_of_notMem hx, pascal]
      exact Nat.add_le_add u i

theorem trace_count (pad : Padded F P) {d : ℕ}
    (hv : VCAtMost (↑F : Set (X → Bool)) d) :
    F.card ≤ ∑ j ∈ range (d + 1), P.card.choose j :=
  count_strict F P (d + 1) pad fun T hs => Nat.lt_succ_of_le (hv T hs)

theorem weighted (n d : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t ^ d * (binCount n (d + 1) : ℝ) ≤ (1 + t) ^ n := by
  induction n generalizing d with
  | zero =>
    rw [binCount_zero, Nat.cast_one, mul_one, pow_zero]
    exact pow_le_one₀ ht ht'
  | succ n ih =>
    cases d with
    | zero =>
      have h := one_le_pow₀ (show 1 ≤ 1 + t by linarith only [ht]) (n := n + 1)
      simpa [binCount] using h
    | succ d =>
      rw [pascal, Nat.cast_add, mul_add, pow_succ (1 + t)]
      have hu := ih (d + 1)
      have hi := mul_le_mul_of_nonneg_left (ih d) ht
      rw [pow_succ t] at hu ⊢
      linarith only [hu, hi]

theorem log_count {d n m : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (hc : m ≤ binCount n (d + 1)) :
    Real.log m ≤ (d : ℝ) * (1 + Real.log (1 + (n : ℝ) / d)) := by
  have hp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn := Nat.cast_nonneg (α := ℝ) n
  let t := (d : ℝ) / (d + (n : ℝ))
  have ht : 0 < t := div_pos hp (by positivity)
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < (d : ℝ) + n)).mpr
    (le_add_of_nonneg_right hn)
  have hb : t ^ d * (m : ℝ) ≤ (1 + t) ^ n :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (pow_nonneg ht.le d)).trans
      (weighted n d ht.le ht')
  have hlog := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) hm'.ne', Real.log_pow, Real.log_pow] at hlog
  have hcost : (n : ℝ) * t ≤ d := by
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (d : ℝ)]
  have hln := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity)) hn
  have hinv : 1 + (n : ℝ) / d = t⁻¹ := by
    unfold t
    rw [inv_div, add_div, div_self hp.ne']
  rw [hinv, Real.log_inv]
  linarith only [hln, hlog, hcost]

variable {H : Set (X → Bool)} {S : Sample X} {d : ℕ}

def traces (H : Set (X → Bool)) [Fintype ↥H] (U : Finset ↥S) :
    Finset (↥S → Bool) := univ.image (MenuSeed.trace U : ↥H → _)

variable [Fintype ↥H]

theorem traces_padded (U : Finset ↥S) : Padded (traces H U) U := by
  intro g hg y hy
  obtain ⟨h, _, rfl⟩ := mem_image.mp hg
  simp [MenuSeed.trace, MenuSeed.truncate, hy]

theorem record_vc (U : Finset ↥S) (hv : VCAtMost H d) :
    VCAtMost (↑(traces H U) : Set (↥S → Bool)) d := by
  intro A hs
  have sub := (traces_padded U).contains hs
  have realize : ∀ lab : ↥S → Bool, ∃ h ∈ H, ∀ x ∈ A, h x.val.1 = lab x := by
    intro lab
    obtain ⟨g, hg, agree⟩ := hs lab
    obtain ⟨h, _, rfl⟩ := mem_image.mp hg
    refine ⟨h.val, h.property, ?_⟩
    intro x hx
    simpa only [MenuSeed.trace, MenuSeed.truncate, ite_eq_left (sub hx)] using agree x hx
  let point : ↥S → X := fun x => x.val.1
  have inj : Set.InjOn point (↑A : Set ↥S) := by
    intro x hx y hy he
    by_contra diff
    obtain ⟨h, _, agree⟩ := realize (fun z => if z = x then true else false)
    have neq := (agree x hx).symm.trans ((congrArg h he).trans (agree y hy))
    simp [Ne.symm diff] at neq
  have hs' : Shattered H (A.image point) := by
    intro lab
    obtain ⟨h, hh, agree⟩ := realize (lab ∘ point)
    refine ⟨h, hh, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact agree y hy
  have bound := hv _ hs'
  rw [card_image_iff.mpr inj] at bound
  exact bound

theorem record_trace_count (U : Finset ↥S) (hv : VCAtMost H d) :
    (traces H U).card ≤ ∑ j ∈ range (d + 1), U.card.choose j :=
  trace_count (traces_padded U) (record_vc U hv)

open SampleCompression.Potential

section Entropy

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y]

omit [Fintype Y] [DecidableEq Y] in
theorem entropy_nonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : mass p = 1) :
    0 ≤ entropy p := by
  unfold entropy
  apply sum_nonneg
  intro i hi
  have upper : p i ≤ 1 := (single_le_sum (f := p) (fun j _ => hp j) hi).trans ht.le
  exact mul_nonneg (hp i) (neg_nonneg.mpr (Real.log_nonpos (hp i) upper))

omit [Fintype Y] in
theorem image_pos (q : Law I) (f : I → Y) : 0 < (univ.image f).card := by
  have total : ∑ i, q.prob i ≠ 0 := q.total.trans_ne one_ne_zero
  obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero total
  exact card_pos.mpr ⟨f i, mem_image.mpr ⟨i, hi, rfl⟩⟩

theorem entropy_observation (q : Law I) (f : I → Y) :
    entropy (push q.prob f) ≤ Real.log (univ.image f).card := by
  let A := univ.image f
  let p := push q.prob f
  let k : ℝ := A.card
  have hk : 0 < k := Nat.cast_pos.mpr (image_pos q f)
  have hn (y : Y) : 0 ≤ p y := Prices.push_nonneg q.nonneg f y
  have off (y : Y) (hy : y ∉ A) : p y = 0 := by
    have ne (i : I) : f i ≠ y := fun eq => hy (mem_image.mpr ⟨i, mem_univ i, eq⟩)
    simp [p, push, mass, cut, ne]
  have total : ∑ y ∈ A, p y = 1 := by
    have ht : ∑ y, p y = 1 := (mass_push q.prob f).trans q.total
    exact (sum_subset (subset_univ A) (fun y _ => off y)).trans ht
  have upper (y : Y) :
      p y * (-Real.log (p y)) ≤ p y * Real.log k + k⁻¹ - p y := by
    have pos : 0 < k⁻¹ := inv_pos.mpr hk
    have h := Prices.term_ge (hn y) pos.le (fun _ => pos)
    rw [Real.log_inv] at h
    linarith only [h]
  change (∑ y, p y * (-Real.log (p y))) ≤ Real.log k
  calc
    _ = ∑ y ∈ A, p y * (-Real.log (p y)) := by
      symm
      apply sum_subset (subset_univ A)
      intro y _ hy
      rw [off y hy, zero_mul]
    _ ≤ ∑ y ∈ A, (p y * Real.log k + k⁻¹ - p y) := sum_le_sum (fun y _ => upper y)
    _ = Real.log k := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, total, sum_const, nsmul_eq_mul]
      change 1 * Real.log k + k * k⁻¹ - 1 = Real.log k
      rw [mul_inv_cancel₀ hk.ne']
      ring

end Entropy

theorem record_entropy (U : Finset ↥S) (Q : Law ↥H)
    (hd : 1 ≤ d) (hv : VCAtMost H d) :
    entropy (MenuSeed.marginal U Q) ≤
      (d : ℝ) * (1 + Real.log (1 + (U.card : ℝ) / d)) := by
  have hp : 0 < (traces H U).card := image_pos Q (MenuSeed.trace U)
  have hc : (traces H U).card ≤ binCount U.card (d + 1) := record_trace_count U hv
  exact (entropy_observation Q (MenuSeed.trace U)).trans (log_count hd hp hc)

theorem sauerEntropy (H : Set (X → Bool)) [Fintype ↥H] (S : Sample X)
    {d : ℕ} (hd : 1 ≤ d) (hv : VCAtMost H d) :
    SauerEntropy (MenuSeed.model H S) d := by
  intro U Q
  have hzero : 0 ≤ entropy (MenuSeed.marginal (∅ : Finset ↥S) Q) :=
    entropy_nonneg (Prices.push_nonneg Q.nonneg _)
      ((mass_push _ _).trans Q.total)
  rw [Model.condH, empty_union]
  exact (sub_le_self _ hzero).trans (record_entropy U Q hd hv)

theorem sauerInput : MenuSeed.SauerInput := by
  intro X H _ S d hd hv
  exact sauerEntropy H S hd hv

theorem finite_seed {G C d₀ : ℕ} (hG : 1 ≤ G) (short : MenuSeed.ShortInput C G d₀)
    (step : MenuSeed.TerminalInput G) : ∃ A : ℕ, 1 ≤ A ∧ FiniteSeedBound A :=
  MenuSeed.finite_seed_of_inputs sauerInput hG short step

theorem quadratic {G C d₀ : ℕ} (hG : 1 ≤ G) (short : MenuSeed.ShortInput C G d₀)
    (step : MenuSeed.TerminalInput G) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ),
      H.Nonempty → 1 ≤ d → VCAtMost H d →
      ∃ k b, k + b ≤ B * d ^ 2 ∧ Compressible H k b := by
  obtain ⟨A, ha, seeds⟩ := finite_seed hG short step
  exact ⟨35 * A, by omega, fun X H d hh hd hv => quadratic_of_seeds seeds X H d hh hd hv⟩

end SampleCompression.Sauer
end
