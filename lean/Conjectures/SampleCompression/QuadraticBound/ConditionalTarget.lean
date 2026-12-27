import Conjectures.SampleCompression.QuadraticBound.Sauer
import Conjectures.SampleCompression.QuadraticBound.TargetAudit

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Conditional

open SampleCompression.Compactness SampleCompression.Menu
open SampleCompression.Reduction SampleCompression.Reduction.Iteration
open SampleCompression.Potential SampleCompression.MenuSeed

noncomputable section
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} {S : Sample X}

def mean [Fintype ↥H] (q : Law ↥H) (x : X) : ℝ :=
  ∑ h, if h.val x = true then q.prob h else 0

theorem drift_eq [Fintype ↥H] (p q : Law ↥H) (x : ↥S) :
    |(model H S).error p x - (model H S).error q x| =
      |mean p x.val.1 - mean q x.val.1| := by
  change |error p x - error q x| = _
  cases hx : x.val.2 with
  | false =>
    have eq (r : Law ↥H) : error r x = mean r x.val.1 := by
      apply Finset.sum_congr rfl
      intro h _
      cases h.val x.val.1 <;> simp [hx]
    rw [eq, eq]
  | true =>
    have eq (r : Law ↥H) : error r x + mean r x.val.1 = 1 := by
      unfold error mean
      rw [← Finset.sum_add_distrib]
      refine Eq.trans ?_ r.total
      apply Finset.sum_congr rfl
      intro h _
      cases h.val x.val.1 <;> simp [hx]
    have sub : error p x - error q x = -(mean p x.val.1 - mean q x.val.1) := by
      linarith only [eq p, eq q]
    rw [sub, abs_neg]

def ShorteningEstimate : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C d₀ : ℕ,
    ∀ (X : Type) [Finite X] (H : Set (X → Bool)) [Fintype ↥H] (d : ℕ),
      d₀ ≤ d → 1 ≤ d → H.Nonempty → VCAtMost H d →
      ∀ S : Sample X, Realizable H S → S.Nonempty →
      ∀ R : ℝ, 1 ≤ R → R ≤ K * Real.log (Real.exp 1 * d) →
      ∀ (P U : Finset ↥S) (q : Law ↥H),
        Disjoint P U → (U.card : ℝ) ≤ K * (d : ℝ) ^ 2 * R →
        (model H S).condH q P U ≤ d * R →
        ∃ (V : Finset ↥S) (p : Law ↥H),
          V.card ≤ shortSize C d R ∧
          (∀ h, 0 < p.prob h → 0 < q.prob h) ∧
          marginal P p = marginal P q ∧
          (∀ x : ↥S, |mean p x.val.1 - mean q x.val.1| ≤ 1 / logD d ^ 2) ∧
          (model H S).condH q P U - penalty C d R ≤ (model H S).condH p P V

theorem short_input (short : ShorteningEstimate) {G : ℕ} (hg : 1 ≤ G) :
    ∃ C d₀, ShortInput C G d₀ := by
  have hb : 1 ≤ base G := le_trans (by norm_num) (base_bounds hg).1
  have hk : 1 ≤ 4 * base G ^ 3 := one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ hb)
  obtain ⟨C, d₀, small⟩ := short _ hk
  refine ⟨C, d₀, ?_⟩
  intro X _ H _ d hlarge hd hh hv S hr hn R hl hu n hn' P U q dis size cap
  obtain ⟨V, p, bound, _, same, drift, high⟩ :=
    small X H d hlarge hd hh hv S hr hn R hl hu P U q dis
      ((Nat.cast_le.mpr size).trans hn') cap
  exact ⟨V, p, bound, same, fun x => (drift_eq p q x).le.trans (drift x), high⟩

def TerminalEstimate : Prop :=
  ∃ (A c : ℝ) (D₀ : ℕ), 0 < c ∧
    ∀ (X : Type) [Finite X] (H : Set (X → Bool)) [Fintype ↥H],
      H.Nonempty → ∀ rank : (X → Bool) → ℕ, Set.InjOn rank H →
      ∀ S : Sample X, Realizable H S → S.Nonempty →
      ∀ D : ℕ, D₀ ≤ D →
        RowAlternative H S rank ⌈A * D * Real.log D ^ 2⌉₊ ⌈A * D * Real.log D⌉₊
          (1 / (D : ℝ)) (c * Real.log D)

theorem terminal_input (terminal : TerminalEstimate) : ∃ G, 1 ≤ G ∧ TerminalInput G := by
  obtain ⟨A, c, D₀, hc, step⟩ := terminal
  let G := 1 + D₀ + ⌈A⌉₊ + ⌈1 / c⌉₊
  have hg : 1 ≤ G := by unfold G; omega
  have hA : A ≤ (G : ℝ) :=
    (Nat.le_ceil A).trans (Nat.cast_le.mpr (by unfold G; omega))
  have hG : 0 < (G : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hg
  have hgain : 1 / (G : ℝ) ≤ c :=
    (one_div_le hG hc).mpr
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold G; omega)))
  refine ⟨G, hg, ?_⟩
  intro X _ H _ hh
  letI : Fintype (X → Bool) := Fintype.ofFinite _
  let rank : (X → Bool) → ℕ := fun h => (Fintype.equivFin (X → Bool) h).val
  have hi : Set.InjOn rank H := by
    intro f _ g _ h
    exact (Fintype.equivFin _).injective (Fin.ext h)
  refine ⟨rank, hi, ?_⟩
  intro S hr hn D hD P q acc
  have hd : 1 ≤ (D : ℝ) := by exact_mod_cast hg.trans hD
  have hlog := Real.log_nonneg hd
  have cost := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) D)
  have small : ⌈A * D * Real.log D ^ 2⌉₊ ≤ menuSize G D :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right cost (sq_nonneg _))
  have test : ⌈A * D * Real.log D⌉₊ ≤ testSize G D :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right cost hlog)
  have bonus : Real.log D / G ≤ c * Real.log D := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right hgain hlog
  have h₀ : D₀ ≤ D := (by unfold G; omega : D₀ ≤ G).trans hD
  rcases step X H hh rank hi S hr hn D h₀ P q acc with
      ⟨V, bound, ok⟩ | ⟨V, K, bound, keep, move, gain⟩
  · exact Or.inl ⟨V, bound.trans small, ok⟩
  · exact Or.inr ⟨V, K, bound.trans test, keep, move, bonus.trans gain⟩

theorem from_estimates (short : ShorteningEstimate)
    (terminal : TerminalEstimate) : SampleCompression.Pinned.quadratic6541 := by
  obtain ⟨G, hg, last⟩ := terminal_input terminal
  obtain ⟨C, d₀, shorten⟩ := short_input short hg
  exact SampleCompression.TargetAudit.from_finite_seed
    (SampleCompression.Sauer.finite_seed hg shorten last)

example : True := by
  fail_if_success have : SampleCompression.Pinned.quadratic6541 := @from_estimates
  fail_if_success have : ShorteningEstimate → TerminalEstimate →
      SampleCompression.Pinned.tcs6541 := @from_estimates
  trivial

end
end SampleCompression.Conditional
