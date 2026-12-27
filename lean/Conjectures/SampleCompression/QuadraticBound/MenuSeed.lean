import Conjectures.SampleCompression.QuadraticBound.Decoder
import Conjectures.SampleCompression.QuadraticBound.Iteration
import Conjectures.SampleCompression.QuadraticBound.Prices

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.MenuSeed

open SampleCompression.Compactness SampleCompression.Menu
open SampleCompression.Reduction SampleCompression.Reduction.Iteration
open SampleCompression.Potential Finset

noncomputable section
open scoped Classical

variable {I Y Z : Type} {X : Type} {H : Set (X → Bool)} {S : Sample X}

section Entropy

variable [Fintype I] [Fintype Y] [DecidableEq Y] [DecidableEq Z]

theorem push_comp (p : I → ℝ) (f : I → Y) (g : Y → Z) :
    push (push p f) g = push p (g ∘ f) := by
  funext z
  simpa [push, cut, mass, mul_ite] using
    push_sum p f (fun y => if g y = z then 1 else 0)

omit [Fintype Y] [DecidableEq Y] in

theorem entropy_push [Fintype Z] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (g : I → Z) :
    entropy (push p g) ≤ entropy p := by
  rw [entropy, push_sum, entropy]
  apply sum_le_sum
  intro i _
  rcases (hp i).eq_or_lt with he | hpos
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left
      (neg_le_neg (Real.log_le_log hpos (Prices.fiber_bound hp g i))) hpos.le

end Entropy

section ConcreteModel

variable [Fintype ↥H]

def truncate (P : Finset ↥S) (z : ↥S → Bool) (x : ↥S) : Bool :=
  if x ∈ P then z x else false

def trace (P : Finset ↥S) (h : ↥H) : ↥S → Bool :=
  truncate P (fun x => h.val x.val.1)

omit [Fintype ↥H] in
theorem trace_comp {P T : Finset ↥S} (incl : P ⊆ T) :
    truncate P ∘ (trace T : ↥H → _) = trace P := by
  funext h x
  by_cases hx : x ∈ P
  · simp [trace, truncate, hx, incl hx]
  · simp [trace, truncate, hx]

def marginal (P : Finset ↥S) (q : Law ↥H) : (↥S → Bool) → ℝ :=
  push q.prob (trace P)

theorem marginal_restrict {P T : Finset ↥S} (incl : P ⊆ T) (q : Law ↥H) :
    push (marginal T q) (truncate P) = marginal P q := by
  unfold marginal
  rw [push_comp, trace_comp incl]

def error (q : Law ↥H) (x : ↥S) : ℝ :=
  ∑ h, if h.val x.val.1 = x.val.2 then 0 else q.prob h

def model (H : Set (X → Bool)) [Fintype ↥H] (S : Sample X) :
    Model ↥S (Law ↥H) ((↥S → Bool) → ℝ) where
  marginal := marginal
  entropy := entropy
  error := error
  restrict := by
    intro P T q p incl same
    rw [← marginal_restrict incl q, ← marginal_restrict incl p, same]
  mono := by
    intro q P T incl
    rw [← marginal_restrict incl q]
    exact entropy_push (Prices.push_nonneg q.nonneg _) _

def point (h : ↥H) : Law ↥H where
  prob g := if g = h then 1 else 0
  nonneg g := by split <;> simp
  total := by simp

theorem initial_law (hr : Realizable H S) : ∃ q, (model H S).Accurate q 0 := by
  obtain ⟨h, hh, agree⟩ := hr
  refine ⟨point ⟨h, hh⟩, ?_⟩
  intro x
  change error (point (⟨h, hh⟩ : ↥H)) x ≤ 0
  apply le_of_eq
  apply sum_eq_zero
  intro g _
  by_cases he : g = (⟨h, hh⟩ : ↥H)
  · subst g
    simp [agree x.val x.property]
  · simp [point, he]

end ConcreteModel

section Supported

def positions (T : Finset ↥S) : Finset X := T.image fun x => x.val.1

theorem positions_sub (T : Finset ↥S) : ∀ x ∈ positions T, ∃ y, (x, y) ∈ S := by
  intro x hx
  obtain ⟨z, _, rfl⟩ := mem_image.mp hx
  exact ⟨z.val.2, z.property⟩

variable [Finite X] [Fintype ↥H]

def OnMenu (H : Set (X → Bool)) [Fintype ↥H] (rank : (X → Bool) → ℕ)
    (T : Finset ↥S) : Prop :=
  ∃ p : Law ↥H, (model H S).Accurate p (1 / 4) ∧
    ∀ h, 0 < p.prob h → h.val ∈ firstRows H rank (positions T)

theorem menu_accurate {rank : (X → Bool) → ℕ} {T : Finset ↥S}
    (ok : OnMenu H rank T) : Accurate (firstRows H rank (positions T)) S := by
  obtain ⟨p, acc, supp⟩ := ok
  let M := firstRows H rank (positions T)
  let w : (X → Bool) → ℝ := fun f => if hf : f ∈ H then p.prob ⟨f, hf⟩ else 0
  have sub : M ⊆ H.toFinite.toFinset := by
    intro f hf
    exact H.toFinite.mem_toFinset.mpr (mem_firstRows.mp hf).1
  have rewrite_sum (g : (X → Bool) → ℝ) :
      ∑ f ∈ M, w f * g f = ∑ h : ↥H, p.prob h * g h.val := by
    calc
      _ = ∑ f ∈ H.toFinite.toFinset, w f * g f := by
        apply sum_subset sub
        intro f hf outside
        have hf' := H.toFinite.mem_toFinset.mp hf
        have zero : p.prob ⟨f,hf'⟩ = 0 :=
          le_antisymm (le_of_not_gt fun h => outside (supp ⟨f,hf'⟩ h)) (p.nonneg _)
        simp [w, hf', zero]
      _ = _ := by
        rw [sum_subtype _ (F := inferInstanceAs (Fintype ↥H)) (p := fun f => f ∈ H) (fun _ => H.toFinite.mem_toFinset)]
        simp [w]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro f _
    unfold w
    split
    · exact p.nonneg _
    · exact le_rfl
  · simpa [M, p.total] using rewrite_sum (fun _ => 1)
  · intro x hx
    have err : error p (⟨x, hx⟩ : ↥S) ≤ 1 / 4 := acc ⟨x, hx⟩
    have balance :
        (∑ h : ↥H, p.prob h * (if h.val x.1 = x.2 then 1 else 0)) +
          error p (⟨x, hx⟩ : ↥S) = 1 := by
      unfold error
      rw [← sum_add_distrib]
      apply Eq.trans _ p.total
      apply sum_congr rfl
      intro h _
      by_cases he : h.val x.1 = x.2 <;> simp [he]
    rw [← rewrite_sum (fun f => if f x.1 = x.2 then 1 else 0)] at balance
    simp only [mul_ite, mul_one, mul_zero, M] at balance
    linarith only [balance, err]

end Supported

section Mixture

variable [Fintype I]

def output (q : Law I) (K : Kernel I I) : Law I where
  prob g := ∑ h, q.prob h * (K h).prob g
  nonneg g := sum_nonneg fun h _ => mul_nonneg (q.nonneg h) ((K h).nonneg g)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, (K _).total, mul_one, q.total]

theorem output_mean (q : Law I) (K : Kernel I I) (w : I → ℝ) :
    ∑ g, (output q K).prob g * w g =
      ∑ h, q.prob h * ∑ g, (K h).prob g * w g := by
  simp only [output, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem positive_output {q : Law I} {K : Kernel I I} {h g : I}
    (hq : 0 < q.prob h) (hg : 0 < (K h).prob g) : 0 < (output q K).prob g :=
  mass_pos (p := fun i => q.prob i * (K i).prob g)
    (fun i => mul_nonneg (q.nonneg i) ((K i).nonneg _)) (i := h) (mul_pos hq hg)

variable [DecidableEq Y]

def Retains (q : Law I) (K : Kernel I I) (f : I → Y) : Prop :=
  ∀ h g, 0 < q.prob h → 0 < (K h).prob g → f g = f h

theorem Retains.same {q : Law I} {K : Kernel I I} {f : I → Y} (hr : Retains q K f) :
    push (output q K).prob f = push q.prob f := by
  funext y
  let w : I → ℝ := fun g => if f g = y then 1 else 0
  have mean : ∀ h, 0 < q.prob h → ∑ g, (K h).prob g * w g = w h := by
    intro h hp
    calc
      _ = ∑ g, (K h).prob g * w h := by
        apply sum_congr rfl
        intro g _
        rcases ((K h).nonneg g).eq_or_lt with hz | hg
        · simp [← hz]
        · simp [w, hr h g hp hg]
      _ = _ := by rw [← sum_mul, (K h).total, one_mul]
  have eq : ∑ g, (output q K).prob g * w g = ∑ h, q.prob h * w h := by
    rw [output_mean]
    apply sum_congr rfl
    intro h _
    rcases (q.nonneg h).eq_or_lt with hz | hp
    · simp [← hz]
    · rw [mean h hp]
  simpa [push, mass, cut, w, mul_ite] using eq

end Mixture

section Information

variable [Fintype I] [Fintype Y] [DecidableEq Y] [DecidableEq Z]

omit [Fintype I] [DecidableEq Y] in

theorem one_cell {p r : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (ht : mass p = 1)
    (hr : ∀ y, 0 ≤ r y) (f : Y → Z) (z : Z) (hz : 0 < push r f z)
    (supp : ∀ y, 0 < p y → 0 < r y ∧ f y = z) :
    entropy p + (-Real.log (push r f z)) ≤ ∑ y, p y * (-Real.log (r y)) := by
  let ref := normLaw (cut r f z)
  have nonneg (y) : 0 ≤ ref y := div_nonneg (cut_nonneg hr f z y) hz.le
  have ht' : mass ref = 1 := (normalized _ (cut_nonneg hr f z) hz).total
  have href (y) (hy : 0 < p y) : ref y = r y / push r f z := by
    simp [ref, normLaw, cut, (supp y hy).2, push]
  have pos (y) (hy : 0 < p y) : 0 < ref y := by
    rw [href y hy]
    exact div_pos (supp y hy).1 hz
  have lower := Prices.kl_lower hp nonneg pos
  rw [ht, ht', sub_self] at lower
  have eq :
      kl p ref = (∑ y, p y * (-Real.log (r y))) - entropy p +
        (∑ y, p y) * Real.log (push r f z) := by
    rw [entropy, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases (hp y).eq_or_lt with he | hy
    · simp [← he]
    · rw [href y hy, Real.log_div (supp y hy).1.ne' hz.ne']
      ring
  unfold mass at ht
  rw [eq, ht] at lower
  linarith only [lower]

theorem conditional_gain [Fintype Z] (q : Law I) (K : Kernel I I)
    (f : I → Y) (g : Y → Z) (hr : Retains q K (g ∘ f)) :
    (∑ h, q.prob h * entropy (push (K h).prob f)) ≤
      entropy (push (output q K).prob f) -
        entropy (push (output q K).prob (g ∘ f)) := by
  let r := push (output q K).prob f
  have old : push r g = push q.prob (g ∘ f) := (push_comp _ _ _).trans hr.same
  rw [le_sub_iff_add_le, hr.same]
  unfold entropy
  rw [push_sum q.prob, ← sum_add_distrib, push_sum (output q K).prob, output_mean]
  apply sum_le_sum
  intro h _
  rcases (q.nonneg h).eq_or_lt with he | hp
  · simp [← he]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  let p := push (K h).prob f
  have ht : mass p = 1 := (mass_push _ _).trans (K h).total
  have supp (y) (hy : 0 < p y) : 0 < r y ∧ g y = (g ∘ f) h := by
    obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hy.ne'
    change cut (K h).prob f y i ≠ 0 at hi
    have hfy : f i = y := by
      by_contra ne
      exact hi (by simp [cut, ne])
    subst y
    have pos : 0 < (K h).prob i :=
      lt_of_le_of_ne ((K h).nonneg i) (Ne.symm (by simpa [cut] using hi))
    exact ⟨push_pos (output q K).nonneg f (positive_output hp pos), hr h i hp pos⟩
  have hz : 0 < push r g ((g ∘ f) h) := by
    rw [old]
    exact push_pos q.nonneg _ hp
  have cell := one_cell (Prices.push_nonneg (K h).nonneg f) ht
    (Prices.push_nonneg (output q K).nonneg f) g ((g ∘ f) h) hz supp
  rw [old, push_sum] at cell
  exact cell

end Information

section TerminalStep

variable [Fintype ↥H]

def movement (q : Law ↥H) (K : Kernel ↥H ↥H) (x : ↥S) : ℝ :=
  ∑ h, q.prob h * ∑ g, if g.val x.val.1 = h.val x.val.1 then 0 else (K h).prob g

theorem error_move (q : Law ↥H) (K : Kernel ↥H ↥H) (x : ↥S) :
    error (output q K) x ≤ error q x + movement q K x := by
  let bad : ↥H → ℝ := fun h => if h.val x.val.1 = x.val.2 then 0 else 1
  have eq (p : Law ↥H) : error p x = ∑ h, p.prob h * bad h := by
    simp [error, bad, mul_ite]
  rw [eq, output_mean, eq, movement, ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (q.nonneg h)
  have total : bad h = ∑ g, (K h).prob g * bad h := by
    rw [← sum_mul, (K h).total, one_mul]
  rw [total, ← sum_add_distrib]
  apply sum_le_sum
  intro g _
  by_cases he : g.val x.val.1 = h.val x.val.1
  · simp [bad, he]
  · rw [ite_eq_right he]
    by_cases ha : h.val x.val.1 = x.val.2 <;>
      by_cases hb : g.val x.val.1 = x.val.2 <;>
        simp [bad, ha, hb, (K h).nonneg g]

theorem trace_gain (q : Law ↥H) (K : Kernel ↥H ↥H) (P V : Finset ↥S)
    (keep : Retains q K (trace P)) :
    (∑ h, q.prob h * entropy (marginal V (K h))) ≤
      (model H S).condH (output q K) P V := by
  have full := conditional_gain q K (trace (P ∪ V)) (truncate P)
    (by rw [trace_comp subset_union_left]; exact keep)
  rw [trace_comp subset_union_left] at full
  refine le_trans ?_ full
  apply sum_le_sum
  intro h _
  exact mul_le_mul_of_nonneg_left
    ((model H S).mono (K h) (subset_union_right : V ⊆ P ∪ V)) (q.nonneg h)

def RowAlternative [Finite X] (H : Set (X → Bool)) [Fintype ↥H] (S : Sample X)
    (rank : (X → Bool) → ℕ) (extra test : ℕ) (drift gain : ℝ) : Prop :=
  ∀ (P : Finset ↥S) (q : Law ↥H), (model H S).Accurate q (1 / 32) →
    (∃ V : Finset ↥S, V.card ≤ extra ∧ OnMenu H rank (P ∪ V)) ∨
    (∃ (V : Finset ↥S) (K : Kernel ↥H ↥H), V.card ≤ test ∧
      Retains q K (trace P) ∧ (∀ x : ↥S, movement q K x ≤ drift) ∧
      gain ≤ ∑ h, q.prob h * entropy (marginal V (K h)))

theorem RowAlternative.last [Finite X] {rank : (X → Bool) → ℕ}
    {extra test : ℕ} {drift gain : ℝ}
    (step : RowAlternative H S rank extra test drift gain) :
    LastStep (model H S) (OnMenu H rank) extra test drift gain := by
  intro P q acc
  rcases step P q acc with ⟨V, size, ok⟩ | ⟨V, K, size, keep, move, high⟩
  · exact Or.inl ⟨P ∪ V, subset_union_left,
      (card_union_le _ _).trans (Nat.add_le_add_left size _), ok⟩
  · exact Or.inr ⟨V, output q K, size, keep.same,
      fun x => (error_move q K x).trans (add_le_add_right (move x) _),
      high.trans (trace_gain q K P V keep)⟩

end TerminalStep

section Seed

variable [Finite X] [Fintype ↥H]

def Inputs (H : Set (X → Bool)) [Fintype ↥H] (rank : (X → Bool) → ℕ)
    (C G d : ℕ) : Prop :=
  ∀ S : Sample X, Realizable H S → S.Nonempty →
    SauerEntropy (model H S) d ∧
    Shortening (model H S) (4 * base G ^ 3) C d ∧
    ∀ D : ℕ, G ≤ D → RowAlternative H S rank (menuSize G D) (testSize G D)
      (1 / (D : ℝ)) (Real.log D / G)

theorem hasSeeds {rank : (X → Bool) → ℕ} {C G d : ℕ}
    (inj : Set.InjOn rank H) (inputs : Inputs H rank C G d)
    (hG : 1 ≤ G) (hkd : multiplier G ≤ d) (hL : 256 * base G ≤ logD d) :
    HasSeeds H (menuCoefficient C G * d ^ 2) := by
  refine ⟨rank, inj, ?_⟩
  intro S hr hn
  obtain ⟨q, hq⟩ := initial_law hr
  obtain ⟨sauer, short, alt⟩ := inputs S hr hn
  have step : Iteration.Alternative (model H S) (OnMenu H rank) G :=
    fun D hD => (alt D hD).last
  obtain ⟨T, bound, law⟩ := quadratic_menu hq sauer short step hG hkd hL
  exact ⟨positions T, positions_sub T, card_image_le.trans bound, menu_accurate law⟩

end Seed

def SauerInput : Prop :=
  ∀ (X : Type) (H : Set (X → Bool)) [Fintype ↥H] (S : Sample X) {d : ℕ},
    1 ≤ d → VCAtMost H d → SauerEntropy (model H S) d

def ShortInput (C G d₀ : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (H : Set (X → Bool)) [Fintype ↥H] (d : ℕ),
    d₀ ≤ d → 1 ≤ d → H.Nonempty → VCAtMost H d →
    ∀ S : Sample X, Realizable H S → S.Nonempty →
      Shortening (model H S) (4 * base G ^ 3) C d

def TerminalInput (G : ℕ) : Prop :=
  ∀ (X : Type) [Finite X] (H : Set (X → Bool)) [Fintype ↥H], H.Nonempty →
    ∃ rank : (X → Bool) → ℕ, Set.InjOn rank H ∧
      ∀ S : Sample X, Realizable H S → S.Nonempty → ∀ D : ℕ, G ≤ D →
        RowAlternative H S rank (menuSize G D) (testSize G D)
          (1 / (D : ℝ)) (Real.log D / G)

theorem uniform_size (G d₀ : ℕ) :
    ∃ B : ℕ, ∀ d : ℕ, 1 ≤ d → d ≤ B * d ∧ d₀ ≤ B * d ∧
      multiplier G ≤ B * d ∧ 256 * base G ≤ logD (B * d) := by
  let B := 1 + d₀ + multiplier G + ⌈Real.exp (256 * base G)⌉₊
  refine ⟨B, ?_⟩
  intro d hd
  have hb : 1 ≤ B := by unfold B; omega
  have hBd := Nat.le_mul_of_pos_right B hd
  have hdB := Nat.le_mul_of_pos_left d hb
  refine ⟨hdB, ?_, ?_, ?_⟩
  · exact Nat.le_trans (by unfold B; omega : d₀ ≤ B) hBd
  · exact Nat.le_trans (by unfold B; omega : multiplier G ≤ B) hBd
  · have hsize : ⌈Real.exp (256 * base G)⌉₊ ≤ B * d :=
      Nat.le_trans (by unfold B; omega : ⌈Real.exp (256 * base G)⌉₊ ≤ B) hBd
    have hle : Real.exp (256 * base G) ≤ ((B * d : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hsize)
    have hexp : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    unfold logD
    have hr := Real.log_le_log (Real.exp_pos _)
      (hle.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hexp))
    rw [Real.log_exp] at hr
    exact hr

theorem finite_seed_of_inputs (sauer : SauerInput) {G C d₀ : ℕ} (hG : 1 ≤ G)
    (short : ShortInput C G d₀) (step : TerminalInput G) :
    ∃ A : ℕ, 1 ≤ A ∧ FiniteSeedBound A := by
  obtain ⟨B, scale_up⟩ := uniform_size G d₀
  refine ⟨menuCoefficient C G * B ^ 2 + 1, Nat.succ_pos _, ?_⟩
  intro X _ H d hh hd hv
  letI : Fintype ↥H := Fintype.ofFinite _
  obtain ⟨rank, inj, alt⟩ := step X H hh
  obtain ⟨larger, threshold, hkd, hL⟩ := scale_up d hd
  have hd' := hd.trans larger
  have hv' : VCAtMost H (B * d) := fun T ht => (hv T ht).trans larger
  have inputs : Inputs H rank C G (B * d) := fun S hr hn =>
    ⟨sauer X H S hd' hv', short X H _ threshold hd' hh hv' S hr hn, alt S hr hn⟩
  obtain ⟨r, hr, seeds⟩ := hasSeeds inj inputs hG hkd hL
  refine ⟨r, hr, ?_⟩
  intro S real hn
  obtain ⟨P, sub, size, ok⟩ := seeds S real hn
  refine ⟨P, sub, size.trans ?_, ok⟩
  rw [Nat.mul_pow, ← Nat.mul_assoc, Nat.mul_comm (d ^ 2)]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end
end SampleCompression.MenuSeed
