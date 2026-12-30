import Conjectures.Bsd.PortErStripZeroFree.L018
import Conjectures.Bsd.PortErStripZeroFree.L044
import Conjectures.Bsd.PortErStripZeroFree.L050
import Conjectures.Bsd.PortErStripZeroFree.L052
import Conjectures.Bsd.PortErStripZeroFree.L055
import Conjectures.Bsd.PortErStripZeroFree.L056
import Conjectures.Bsd.PortErStripZeroFree.L057

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CostComplexityMeasures/ComplexityCalculus/LimitingComplexity.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Topology
open Matrix (fromBlocks blockDiagonal)

def least (P : ℝ → Prop) : ℝ := sInf (exp '' {x | P x})

section
variable {P P' : ℝ → Prop} {x c : ℝ}

lemma least_nonneg : 0 ≤ least P := Real.sInf_nonneg (by simp [Real.exp_nonneg])

lemma least_le (h : ∀ δ > 0, P (x + δ)) : least P ≤ exp x := by
  refine ge_of_tendsto (x := 𝓝[>] x) (Real.continuous_exp.continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact csInf_le ⟨0, by simp [lowerBounds, Real.exp_nonneg]⟩ ⟨y, by simpa using h _ (sub_pos.2 hy), rfl⟩

lemma le_least (h0 : ∃ x, P x) (h : ∀ x, P x → c ≤ exp x) : c ≤ least P :=
  le_csInf (Set.Nonempty.image _ h0) (by simpa)

lemma least_mono (h0 : ∃ x, P x) (h : ∀ x, P x → ∀ δ > 0, P' (x + δ)) : least P' ≤ least P :=
  le_least h0 fun x hx => least_le (h x hx)

end

variable {K A s ι κ μ ν : Type} [Field K] [CharZero K] [Ring A] {Φ : Coeffs K A} [Fintype s]
  [DecidableEq s] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {v : AbsoluteValue K ℝ}
  {ε δ x y ρ : ℝ} {b j : ℕ} {m : Matrix ι κ (Lam A s)}

lemma MLe.congr {Q : Base} {X : ℕ → Type} {Y : Type} [∀ n, Fintype (X n)] [Fintype Y] {τ ρ' : ℝ}
    {m m' : ∀ n, Matrix ι κ (Op K (X n) Y)} (h : ∀ᶠ n in Q.U, m n = m' n) :
    MLe Q v τ ρ ρ' x m ↔ MLe Q v τ ρ ρ' x m' := by
  constructor <;>
    exact fun a => HasComplexityLe.weaken a (fun δ hδ => by simp [hδ.le]) (h.mono fun _ h => by rw [h]) le_rfl

namespace Coeffs

lemma bounded_zero (Φ : Coeffs K A) : Φ.Bounded (zero K) := fun a => ⟨0, fun b hb => .of_forall
  fun n i j => le_trans (by by_cases h : Φ.val a n i j = 0 <;> simp [h, zero_apply])
    (Real.one_le_exp (by positivity))⟩

lemma le_any (h : ∀ i k g, Φ.Tiny v ε (1 * g.2.toAdd + y) ((m i k).coeff g)) (hδ : 0 < δ) :
    MLe (Φ.base ε) v 0 0 0 (y + δ) fun n => m.map (Φ.rep b n) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact HasComplexityLe.zero fun _ => Matrix.ext fun i => isEmptyElim i.1.1
  obtain ⟨E, hE⟩ := Φ.exists_support m
  exact (HasComplexityLe.any E y hδ (T := fun n => flat (m.map (Φ.rep b n))) (fun _ _ _ => hE _ _ _ _ _ _) fun δ hδ =>
    (eventually_hasCoefficientBound_entry h hδ).mono fun _ h _ _ => h _ _ _ _ _).le (by simp) fun _ => rfl

lemma le_local (h : ∀ i k, m i k ∈ Φ.intLoc s v ε) (hε : 0 < ε) (hδ : 0 < δ) :
    MLe (Φ.base ε) v 0 ρ ρ (ρ * log (Nat.card (Gam s)) + δ) fun n => m.map (Φ.rep b n) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact HasComplexityLe.zero fun _ => Matrix.ext fun i => isEmptyElim i.1.1
  have := Fintype.ofFinite (Gam s)
  obtain ⟨E, hE⟩ := Φ.exists_support m
  refine (HasComplexityLe.trivial (T := fun n => flat (m.map (Φ.rep b n))) (fun _ => Gam s)
    (fun n γ i k => Φ.entry (m i.1 k.1) n (fun γ' => γ = γ' ∧ ∀ t, i.2.2 t = (γ.1 (k.2.2 t, ⊥)).1)
      i.2.1 k.2.1) (fun _ γ i k => ∀ t, i t = (γ.1 (⊥, k t)).2) E 0 hδ (fun n i k => ?_)
    (fun _ _ _ _ => hE _ _ _ _ _ _) fun δ hδ => (eventually_hasCoefficientBound_entry (m := m) (θ := 1) (y := fun _ => 0)
      (fun i k => by simpa using tiny_of_int hε (intLoc_le (h i k))) hδ).mono
      fun _ h _ _ _ => h _ _ _ _ _).le (by simp) fun _ => rfl
  simp only [flat, rep, entry, Matrix.of_apply, Matrix.map_apply, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨a, c, e⟩ := local_of_intLoc (h _ _) g (Finsupp.mem_support_iff.1 hg)
  rw [Finset.sum_eq_single_of_mem g.1 (by simp) fun γ _ h => by simp [h], ← ite_and]
  congr 1; simp [Takes, e, loc, forall_and, and_comm]

lemma rep_shift (Φ : Coeffs K A) (b : ℕ) (m : Matrix ι κ (Lam A s)) (e : ι → ℝ) : ∀ᶠ n in Φ.U, ∀ i k,
    Φ.rep b n (shift A s (e i) * m i k) = (single (e i) 1 : Pol K) • Φ.rep b n (m i k) := by
  refine eventually_all.2 fun i => eventually_all.2 fun k => ?_
  filter_upwards [Φ.rep_mul b (shift A s (e i)) (m i k), Φ.rep_term (s := s) b] with n h h'
  rw [h, shift, h'.2]; simp

end Coeffs

namespace Sizes
variable (z : Sizes)

def bits (i j : ℕ) : ℕ := 4 ^ (i - j) * z.q i

lemma talk (c : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop, z.ρ i * c < δ :=
  (z.tendsto.mul_const c).eventually_lt_const (by simpa)

variable (Φ j v ε m x) in
def Within : Prop :=
  ∀ᶠ i in atTop, MLe (Φ.base ε) v 1 (z.ρ i) 0 x fun n => m.map (Φ.rep (z.bits i j) n)

variable (Φ s j v ε) in
def cost : MatFun (Lam A s) := fun _ _ _ _ m => least fun x => z.Within Φ v ε x j m

variable {z}

lemma Within.mono (h : z.Within Φ v ε x j m) (hx : x ≤ y) : z.Within Φ v ε y j m :=
  Eventually.mono h fun _ h => h.le hx fun _ => rfl

lemma exists_within (hv : Φ.Bounded v) (hε : 0 < ε) : ∃ x, z.Within Φ v ε x j m := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, ∀ i k, ∀ g ∈ (m i k).coeff.support,
      Φ.Tiny v ε (1 * g.2.toAdd + y) ((m i k).coeff g) := by
    refine (eventually_all.2 fun i => eventually_all.2 fun k =>
      (Finset.eventually_all _).2 fun g _ => ?_).exists (f := atTop)
    obtain ⟨r, h⟩ := hv ((m i k).coeff g)
    exact (eventually_ge_atTop (ε * r - g.2.toAdd)).mono fun y hy => (h.tiny hε).mono (by linarith)
  refine ⟨y + 1 + log (card (Option κ)), .of_forall fun i => ?_⟩
  refine ((Φ.le_any (m := m) (y := y) (fun i k g => ?_) one_pos).mul (m' := fun _ => 1) ?_
    (joins_left _) (by simp)).le le_rfl (by simp)
  · by_cases h : (m i k).coeff g = 0
    exacts [h ▸ .zero, hy i k g (by simpa)]
  refine HasComplexityLe.le ((HasComplexityLe.one (fun n => Option κ × Φ.Ix n × Reg s (z.bits i j)) fun _ => Reg s (z.bits i j)).pull
    fun n => ⟨⊤, ⊤, .map some id, id, .map some id, id, Matrix.ext fun a c => ?_⟩) (fun n => ?_) fun _ => rfl
  · by_cases h : a.1.1 = c.1.1 <;> simp [pull, flat, Matrix.one_apply, Prod.ext_iff, h]
  · rw [Fintype.card_prod (Option κ), Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    linarith

lemma within_shift (e : ℝ) (h : z.Within Φ v ε x j m) : z.Within Φ v ε (x - e) j (shift A s e • m) :=
  Eventually.mono h fun i h => (HasComplexityLe.smul h e v.map_one).weaken (fun δ hδ => .of_forall fun _ => by linarith)
    ((Φ.rep_shift (z.bits i j) m fun _ => e).mono fun n h => Matrix.ext fun _ _ => by simp [flat, h]) le_rfl

lemma cost_auxFunctional_shift (hv : Φ.Bounded v) (hε : 0 < ε) (e : ℝ) (m : Matrix ι κ (Lam A s)) :
    exp e * z.cost s Φ v ε j (shift A s e • m) ≤ z.cost s Φ v ε j m :=
  le_least (exists_within hv hε) fun x h => by
    rw [← le_div_iff₀' (by positivity), ← Real.exp_sub]
    exact least_le fun δ hδ => (within_shift e h).mono (by linarith)

lemma complexity_fromBlocks_le_add (hv : Φ.Bounded v) (hε : 0 < ε) (m : Matrix ι κ (Lam A s)) (m' : Matrix μ ν (Lam A s)) :
    z.cost s Φ v ε j (fromBlocks m 0 0 m') ≤ z.cost s Φ v ε j m + z.cost s Φ v ε j m' := by
  rw [← sub_le_iff_le_add]
  refine le_least (exists_within hv hε) fun x h => sub_le_comm.1 <|
    le_least (exists_within hv hε) fun y h' => ?_
  rw [sub_le_iff_le_add', ← Real.exp_log (x := exp x + exp y) (by positivity)]
  refine least_le fun δ hδ => ?_
  filter_upwards [h, h', z.talk (log 2) hδ] with i h h' t
  refine ((h.part (Sum.getLeft? (β := μ)) (Sum.getLeft? (β := ν))).add (h'.part Sum.getRight? Sum.getRight?)
    one_pos (by linarith [z.ρ_pos i])).le (by simpa using t.le) fun n => Matrix.ext ?_
  rintro (a | a) (c | c) <;> simp

lemma one_add_complexity_le_fromBlocks_one (hv : Φ.Bounded v) (hε : 0 < ε) (h0 : 0 < z.cost s Φ v ε j m) :
    1 + z.cost s Φ v ε j m ≤ z.cost s Φ v ε j (fromBlocks (1 : Matrix Unit Unit (Lam A s)) 0 0 m) := by
  generalize ec : z.cost s Φ v ε j m = c at h0
  have low {w} (h : ∀ δ > 0, z.Within Φ v ε (w + δ) j m) : log c ≤ w :=
    (Real.log_le_iff_le_exp h0).2 (ec ▸ least_le h)
  rcases isEmpty_or_nonempty ι with _ | _
  · linarith [low (w := log c - 1) fun _ _ => .of_forall fun _ =>
      HasComplexityLe.zero fun _ => Matrix.ext fun i => isEmptyElim i.1.1]
  obtain ⟨y, hy⟩ := z.exists_within (j := j) (m := m) hv hε
  refine le_least (exists_within hv hε) fun x h => ?_
  have key (k r : ℕ) (hr : 0 < r) (hk : r ≤ k) : c ^ r * k.choose r ≤ exp x ^ k := by
    have c0 := Nat.choose_pos hk
    have := low (w := (k * x - log (k.choose r)) / r) fun δ hδ => by
      filter_upwards [h, hy, z.talk (δ := r * δ) (log (k.choose r)) (by positivity)] with i h hy t
      refine MLe.unit ((MLe.congr ((Φ.rep_term (s := s) (z.bits i j)).mono fun n h => ?_)).1 h) hy hr hk ?_
      · refine Matrix.ext ?_; rintro (a | a) (c | c) <;> simp [h.1]
      · rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith
    rw [le_div_iff₀ (by positivity)] at this
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp; linarith
  by_contra! hx
  have t := (tendsto_self_mul_const_pow_of_lt_one (r := exp x / (c + 1)) (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))).add (tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := 1 / (c + 1)) (by positivity) ((div_lt_one (by positivity)).2 (by linarith)))
  obtain ⟨k, hk⟩ := (t.eventually_lt_const (u := 1) (by simp)).exists
  rw [div_pow, div_pow, ← mul_div_assoc, ← add_div, div_lt_one (by positivity), add_pow,
    Finset.sum_range_succ'] at hk
  have := Finset.sum_le_sum (s := .range k) fun r hr => key k (r + 1) (by simp) (Finset.mem_range.1 hr)
  simp at hk this; linarith

theorem isComplexityMeasure_limit (hv : Φ.Bounded v) (hε : 0 < ε) :
    IsComplexityMeasure (Φ.int s v ε) (Φ.intLoc s v ε) (z.cost s Φ v ε j) where
  nonneg _ := least_nonneg
  one := (least_le (x := 0) fun δ hδ => .of_forall fun i =>
    (MLe.congr ((Φ.rep_term (s := s) (z.bits i j)).mono fun n h => Matrix.ext (by simp [h.1]))).1
      (((OLe.one _ (Φ.base ε) v 1 _ 0 _).single () ()).le (by linarith) fun _ => rfl)).trans (by simp)
  left f m hf := least_mono (exists_within hv hε) fun x h δ hδ => Eventually.mono h fun i h =>
    (MLe.congr (Φ.rep_matrix _ f m)).1 <| ((Φ.le_any (m := f) (y := 0)
      (fun i k => by simpa using Φ.tiny_of_int hε (hf i k)) hδ).mul h (joins_left _) (by simp)).le
      (by linarith) fun _ => rfl
  right m a ha := least_mono (exists_within hv hε) fun x h δ hδ => by
    filter_upwards [h, z.talk (log (Nat.card (Gam s))) (half_pos hδ)] with i h t
    exact (MLe.congr (Φ.rep_matrix _ m a)).1 <| (h.mul (Φ.le_local ha hε (half_pos hδ)) (joins_right _)
      (by simp)).le (by linarith) fun _ => rfl
  tri a x b := least_mono (exists_within hv hε) fun x h δ hδ => by
    filter_upwards [h.mono (le_add_of_nonneg_right hδ.le)] with i h
    simp only [Matrix.fromBlocks_map, Matrix.map_zero, Coeffs.rep_zero] at h ⊢
    exact h.tri
  add := complexity_fromBlocks_le_add hv hε
  unit _ := one_add_complexity_le_fromBlocks_one hv hε
  smul e m := by
    have a := z.cost_auxFunctional_shift (j := j) hv hε e m
    have b := z.cost_auxFunctional_shift (j := j) hv hε (-e) (shift A s e • m)
    rw [smul_smul, show shift A s (-e) * shift A s e = 1 by simp [shift, term]; rfl, one_smul] at b
    exact le_antisymm (by rwa [Real.exp_neg, le_inv_mul_iff₀ (by positivity)]) b
  copies r hr a c := congrArg least <| funext fun x => propext <| eventually_congr <| .of_forall fun i => by
    simp only [Matrix.fromBlocks_map, Matrix.map_zero, Coeffs.rep_zero, Matrix.blockDiagonal_map]
    refine .trans (MLe.congr ((Φ.rep_shift (z.bits i j) a fun _ => log r).mono fun n h => ?_)) (MLe.copies hr)
    congr 2; exact funext fun _ => Matrix.ext h

theorem product {P : Type} [Fintype P] {V : P → AbsoluteValue K ℝ} (h : Φ.Covers V) (hε : 0 < ε) :
    card P * z.cost s Φ (zero K) 1 j m ≤ ∑ p, z.cost s Φ (V p) ε j m := by
  have := h.nonempty
  obtain ⟨O, hO, hΦ⟩ := h.integral
  obtain ⟨E, hE⟩ := Φ.exists_support m
  refine le_of_forall_pos_le_add fun η hη => ?_
  have (p : P) : ∃ x, z.Within Φ (V p) ε x j m ∧ exp x < z.cost s Φ (V p) ε j m + η / card P := by
    by_contra! hn
    exact (le_least (exists_within (h.bounded p) hε) hn).not_gt (lt_add_of_pos_right _ (by positivity))
  choose x h1 h2 using this
  have key : z.cost s Φ (zero K) 1 j m ≤ exp (∑ p, (card P : ℝ)⁻¹ • x p) := by
    refine least_le fun δ hδ => Within.mono ?_ (le_add_of_nonneg_right hδ.le)
    filter_upwards [eventually_all.2 h1] with i h1
    refine HasComplexityLe.product hO h1 (fun n => ?_) ?_ (fun _ _ _ => hE _ _ _ _ _ _) rfl rfl
    · rw [Finset.sum_add_distrib, mul_add (card P : ℝ)]; simp [← Finset.mul_sum, -Finset.sum_const]
      simp [mul_add]
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun c =>
      (m a c).coeff.support.eventually_all.2 fun g _ => Φ.ev (hΦ ((m a c).coeff g))] with n h a c e
    simp only [flat, Coeffs.rep, Matrix.of_apply, Matrix.map_apply, Coeffs.coeff_entry]
    exact sum_mem fun g hg => by split_ifs; exacts [h _ _ g hg _ _, zero_mem _]
  have := key.trans (convexOn_exp.map_sum_le (by simp) (by simp) (by simp))
  rw [← Finset.smul_sum, smul_eq_mul, le_inv_mul_iff₀ (by positivity)] at this
  refine this.trans ((Finset.sum_le_sum fun p _ => (h2 p).le).trans ?_)
  simp [Finset.sum_add_distrib, mul_div_cancel₀]

theorem compare (hε : 0 < ε) (b : ι → ℝ)
    (h : ∀ i k, m i k ∈ AddSubgroup.closure {x | ∃ a γ e, Φ.Small v a (b i) ∧ x = term a γ e}) :
    z.cost s Φ v ε j m ≤ z.cost s Φ (zero K) 1 j (.of fun i k => shift A s (-(ε * b i)) * m i k) := by
  refine least_mono (exists_within Φ.bounded_zero one_pos) fun x hx δ hδ => Eventually.mono hx fun i hx => ?_
  obtain ⟨E, hE⟩ := Φ.exists_support (.of fun i k => shift A s (-(ε * b i)) * m i k)
  have t (i k) : ∀ g, Φ.Tiny v ε (ε * b i) ((m i k).coeff g) := by
    refine AddSubgroup.closure_induction ?_ (fun _ => .zero) (fun _ _ _ _ h h' g => (h g).add (h' g))
      (fun _ _ h g => (h g).neg) (h i k)
    rintro _ ⟨a, γ, e, h, rfl⟩ g
    by_cases e : g = (γ, .ofAdd e) <;> simp [term, e, h.tiny hε, Coeffs.Tiny.zero]
  have h1 := HasComplexityLe.product (P := Unit) (O := ⊤) (Q' := Φ.base ε) (V := fun _ => zero K)
    (fun a _ h => by simp [zero_apply h]) (fun _ => hx) (fun n => (by simp : ∀ y : ℝ,
      ∑ _ : Unit, y ≤ card Unit * y) _) (.of_forall fun _ _ _ _ => trivial)
    (fun _ _ _ => hE _ _ _ _ _ _) rfl rfl
  refine (h1.compare (v := v) (T₁ := fun n => .of fun a c => single (ε * b a.1.1) 1 *
    flat ((Matrix.of fun i k => shift A s (-(ε * b i)) * m i k).map (Φ.rep (z.bits i j) n)) a c)
    hδ (ε * b ·) (fun _ => Prod.fst)
    (fun _ _ _ => rfl) (fun _ _ _ => hE _ _ _ _ _ _) fun δ hδ =>
    (Φ.eventually_hasCoefficientBound_entry (m := .of fun i k => shift A s (-(ε * b i)) * m i k) (θ := 0) (y := (ε * b ·))
      (fun i k g => by simpa [shift, term] using t i k _) hδ).mono fun _ h _ _ => h _ _ _ _ _).weaken
    (fun δ hδ => .of_forall fun _ => by linarith)
    ((Φ.rep_shift (z.bits i j) m fun i => -(ε * b i)).mono fun n h => Matrix.ext fun _ _ => ?_) le_rfl
  simp [flat, h, ← mul_assoc, ← AddMonoidAlgebra.one_def]

end Sizes
end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/ComplexityCalculus/MergingBound.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Matrix (blockDiagonal)

variable {K A s : Type} [Field K] [CharZero K] [Ring A] (Φ : Coeffs K A) [Fintype s] [DecidableEq s]

lemma exists_gate_perm₂ (g : Equiv.Perm (s ⊕ s)) :
    ∃ γ : Gam s, ∀ x, Sum.elim (γ.1 x).1 (γ.1 x).2 = Sum.elim x.1 x.2 ∘ g := by
  induction g using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, fun _ => rfl⟩
  | swap_mul g a b _ ih =>
    obtain ⟨γ, h⟩ := ih
    suffices ∃ γ : Gam s, ∀ x, Sum.elim (γ.1 x).1 (γ.1 x).2 = Sum.elim x.1 x.2 ∘ Equiv.swap a b from
      let ⟨γ', h'⟩ := this
      ⟨γ * γ', fun x => (h _).trans (by rw [h']; rfl)⟩
    let e (a b : s) : Equiv.Perm (s → Bool) := (Equiv.swap a b).arrowCongr 1
    have cross (a b : s) : ∃ γ : Gam s, ∀ x, Sum.elim (γ.1 x).1 (γ.1 x).2 =
        Sum.elim x.1 x.2 ∘ Equiv.swap (.inl a) (.inr b) := by
      refine ⟨loc (e a b) 1 * swap {b} * loc (e a b) 1, fun x => funext ?_⟩
      rintro (c | c) <;> simp [loc, swap, swapPerm, e, Equiv.arrowCongr, Equiv.swap_apply_def] <;> grind
    rcases a with a | a <;> rcases b with b | b
    · refine ⟨loc (e a b) 1, fun x => funext ?_⟩
      rintro (c | c) <;> simp [loc, e, Equiv.swap_apply_def] <;> grind
    · exact cross a b
    · rw [Equiv.swap_comm]; exact cross b a
    · refine ⟨loc 1 (e a b), fun x => funext ?_⟩
      rintro (c | c) <;> simp [loc, e, Equiv.swap_apply_def] <;> grind

lemma Coeffs.le_merge {J : Type} [Fintype J] [DecidableEq J] (Z : Finset s) (a : J → ℝ) {b M : ℕ}
    (hM : b * Z.card = M) {ρ x : ℝ} :
    (MLe (Φ.base 1) (zero K) 1 ρ 0 x fun n => (blockDiagonal fun i => mergeRow A Z (a i)).map (Φ.rep b n)) ↔
      MLe (Φ.base 1) (zero K) 1 ρ 0 x fun _ =>
        blockDiagonal fun i => row (a i) (intCastMatrix₃ K (swapArray (Fin M → Bool))) := by
  obtain ⟨f⟩ : Nonempty (Fin M ≃ Fin b × Z) := Fintype.card_eq.1 (by simp [hM])
  let e : Reg s b ≃ (Fin M → Bool) × (Fin b → {i // i ∉ Z} → Bool) :=
    ⟨fun x => (fun k => x (f k).1 (f k).2, fun t i => x t i),
      fun y t i => if h : i ∈ Z then y.1 (f.symm (t, ⟨i, h⟩)) else y.2 t ⟨i, h⟩,
      fun x => by simp, fun y => Prod.ext (by simp) (funext₂ fun t i => by simp [i.2])⟩
  obtain ⟨L, h1, h2, h3⟩ := exists_lift (X := fun n => Φ.Ix n × Reg s b) (Φ.base 1) (zero K)
    (fun n => (Equiv.prodComm _ _).trans ((e.prodCongr (.refl _)).trans (Equiv.prodAssoc _ _ _))) e
  have eq_ite_iff' (p : Prop) [Decidable p] (a b c : Bool) :
      a = (if p then b else c) ↔ (p → a = b) ∧ (¬p → a = c) := by split_ifs with h <;> simp [h]
  rw [← h3]
  refine MLe.congr ((Φ.rep_term (s := s) b).mono fun n h => ?_)
  have : L n (intCastMatrix₃ K (swapArray _)) = Φ.gate b n (swap Z) := Matrix.ext fun i j => by
    simp only [h2, Coeffs.gate, swapArray, Matrix.map_apply, Matrix.of_apply, Int.cast_ite, Int.cast_one,
      Int.cast_zero, ← ite_and]
    congr 1
    simp [e, Takes, swap, swapPerm, Function.Involutive.toPerm, funext_iff, f.forall_congr_left,
      eq_ite_iff', forall_and]
    tauto
  simp only [Matrix.blockDiagonal_map, Coeffs.rep_zero, map_zero]
  refine congrArg _ (funext fun i => Matrix.ext fun _ c => ?_)
  cases c <;> simp [mergeRow, row, h.1, h.2, h1, this]

namespace Sizes
variable (z : Sizes)

theorem same {A' s' J : Type} [Ring A'] (Φ' : Coeffs K A') [Fintype s'] [DecidableEq s'] [Fintype J]
    [DecidableEq J] {j j' : ℕ} {Z : Finset s} {Z' : Finset s'} (a : J → ℝ) (hU : Φ.U = Φ'.U)
    (hN : Φ.N = Φ'.N) (h : Z.card * 4 ^ j' = Z'.card * 4 ^ j) :
    z.cost s Φ (zero K) 1 j (blockDiagonal fun i => mergeRow A Z (a i)) =
      z.cost s' Φ' (zero K) 1 j' (blockDiagonal fun i => mergeRow A' Z' (a i)) := by
  refine congrArg least <| funext fun x => propext <| eventually_congr ?_
  filter_upwards [eventually_ge_atTop (j + j')] with i hi
  rw [Φ'.le_merge Z' a rfl, Φ.le_merge Z a (M := z.bits i j' * Z'.card),
    show Φ.base 1 = Φ'.base 1 by simp [Coeffs.base, hU, hN]]
  rw [bits, bits, show i - j = i - j - j' + j' by omega, show i - j' = i - j - j' + j by omega]
  linear_combination 4 ^ (i - j - j') * z.q i * h

theorem complexity_mergeRow_le (j : ℕ) (a : ℝ) :
    z.cost Unit Φ (zero K) 1 j (mergeRow A {()} a) ≤ exp (1 / 2 ^ j * exp (1 - 2 ^ j * a)) := by
  refine least_le fun δ hδ => ?_
  filter_upwards [eventually_ge_atTop j, z.talk 2 hδ] with i hi t
  have t1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by simp)
  have t2 : (1 : ℝ) / 2 ^ j ≤ 1 := div_le_self zero_le_one t1
  have h := z.upper i _ t1
  rw [show 2 ^ j * z.ρ i = z.ρ i / (1 / 2 ^ j) by field_simp] at h
  have h := (h.le (Φ.base 1) (zero K) ⟨by positivity, t2⟩ (z.bits i j)).merge (by positivity) t2
    (z.ρ_pos i).le a
  refine MLe.le (((Φ.le_merge {()} (fun _ : Unit => a) (mul_one _)).2
    (h.pull ⊤ ⊤ Prod.fst Prod.fst (by simp [Matrix.blockDiagonal_apply]))).pull ⊤ ⊤ (·, ()) (·, ())
    (by simp)) (add_le_add (le_of_eq ?_) (by linarith)) fun _ => rfl
  obtain ⟨k, rfl⟩ := exists_add_of_le hi
  have := z.q_pos (j + k)
  congr 2
  simp only [bits, add_tsub_cancel_left, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
  field_simp

theorem exists_one_lt_complexity : ∃ (L n : ℕ) (γ : Fin n → Gam (Fin L)),
    1 < z.cost (Fin L) Φ (zero K) 1 0 (.of fun (_ : Unit) i => term 1 (γ i) 0) := by
  obtain ⟨L, δ, hδ, h⟩ := z.lower
  choose γ hγ using exists_gate_perm₂ (s := Fin L)
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Equiv.Perm (Fin L ⊕ Fin L))
  refine ⟨L, n, γ ∘ f.symm, (Real.one_lt_exp_iff.2 hδ).trans_le <|
    le_least (exists_within Φ.bounded_zero one_pos) fun x hx => Real.exp_le_exp.2 (not_lt.1 fun lt => ?_)⟩
  obtain ⟨i, h, hx⟩ := (h.and hx).exists
  let e : Reg (Fin L) (z.bits i 0) ≃ (Fin L → Fin (z.bits i 0) → Bool) := Equiv.piComm _
  obtain ⟨F, -, h2, h3⟩ := exists_lift (X := fun n => Φ.Ix n × Reg (Fin L) (z.bits i 0)) (Φ.base 1) (zero K)
    (fun n => (Equiv.prodComm _ _).trans (e.prodCongr (.refl _))) (e.trans (Equiv.prodPUnit _).symm)
  have key := (h3 (.of fun (_ : Unit) k => .of fun a c =>
    intCastMatrix₃ K (mergeArray _ L) a ((f.symm k, c.1), c.2))).1 ((MLe.congr
      ((Φ.rep_term (s := Fin L) (z.bits i 0)).mono fun n h => Matrix.ext fun _ k => Matrix.ext fun a c => ?_)).1 hx)
  · suffices Rough (z.ρ i) 0 (2 * L * (4 ^ i * z.q i * log 2) + δ) (mergeArray (Fin (z.bits i 0) → Bool) L)
      from h this
    refine HasComplexityLe.rough (K := K) (Q := Φ.base 1) Φ.U.neBot (HasComplexityLe.le (HasComplexityLe.pull key fun _ =>
      ⟨⊤, ⊤, .map f id, id, ((), ·), id, Matrix.ext fun _ _ => by simp [pull, flat]⟩) (fun _ => ?_) fun _ => rfl)
    simp [bits]; linarith
  have (x y : State (Fin L)) : x = y ↔ Sum.elim x.1 x.2 = Sum.elim y.1 y.2 := by
    simp [Prod.ext_iff, funext_iff]
  simp only [Matrix.map_apply, Matrix.of_apply, h.2, h2, ← AddMonoidAlgebra.one_def, one_smul, Coeffs.gate,
    mergeArray, Int.cast_ite, Int.cast_one, Int.cast_zero, ← ite_and]
  congr 1
  have sw (x y : Reg (Fin L) (z.bits i 0)) u t : Sum.elim (e x) (e y) u t = Sum.elim (x t) (y t) u := by
    cases u <;> rfl
  simp only [Takes, this, Function.comp_apply, hγ]
  simp [funext_iff, sw, -Sum.forall]
  tauto

end Sizes
end GaussianFoundations.Cost
end
end

-- CostComplexityMeasures/Main.lean
section
namespace GaussianFoundations.Cost
open Real (exp)

variable (K : Type) [Field K] [CharZero K]

noncomputable def Sizes.complexityMeasureFamilyOfSizes (z : Sizes) : ComplexityMeasureFamily K where
  cost Φ s _ _ j v ε := z.cost s Φ v ε j
  isComplexityMeasure₂Cost _ _ _ _ _ _ _ := z.isComplexityMeasure_limit
  product _ _ _ _ _ _ _ _ _ _ _ _ _ _ := z.product
  compare _ _ _ _ _ _ _ _ _ _ _ _ b _ hε _ := z.compare hε b
  same Φ Φ' _ _ _ _ _ _ _ _ _ _ _ _ _ a hU hN h := (z.same Φ Φ' a hU hN h).le
  lower := z.exists_one_lt_complexity
  upper := by
    refine ⟨exp (exp 1) * exp 1, fun Φ j a ha => (z.complexity_mergeRow_le Φ j a).trans ?_⟩
    have key (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ exp 1) : exp y ≤ 1 + exp (exp 1) * y := by
      have e : exp y * exp (-y) = 1 := by simp [← Real.exp_add]
      nlinarith [Real.add_one_le_exp (-y), Real.exp_pos y, Real.exp_le_exp.2 h1]
    refine (key _ (by positivity) ?_).trans (by rw [sub_eq_add_neg, Real.exp_add]; apply le_of_eq; ring)
    exact (mul_le_of_le_one_left (by positivity) (div_le_self zero_le_one (one_le_pow₀ (by simp)))).trans
      (by simpa)

theorem nonempty_complexityMeasureFamily (h : Seed.Claim) : Nonempty (ComplexityMeasureFamily K) :=
  (exists_sizes (MonotoneAdditiveFunctionalsPrice.swapArrayLowerBound_of_claim h) MonotoneAdditiveFunctionalsPrice.freeMerging batches_holds).map (Sizes.complexityMeasureFamilyOfSizes K)

end GaussianFoundations.Cost
end

-- PlanarCrossing/RibbonCutting/Main.lean
section
open Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division Circ Framed

def Framed.elt (F : Framed) (a i j : ℕ) : ℕ := fld (F.h ^ 4) (F.half a i) (j + 1)

section

variable {Ω : Type} [Ctx Ω] {D i : ℕ} {S : ℕ → Poly D} {P : Ω → Pick S} {a b c d : Ω → ℕ}
variable (hP : IsPar (fun p : Pick S => p.F.h) (fun p : Pick S => p.F.n) P) (ha : Easy a)
include hP ha

lemma easy_elt_comp (hb : Easy b) : Easy fun ω => (P ω).F.elt (a ω) i (b ω) := by
  unfold elt; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma forall_part {R : Ω → ℕ → Prop} (H : Test fun x : Ω × ℕ => R x.1 ((P x.1).F.elt (a x.1) i x.2)) :
    Test fun ω => ∀ y, y ∈ (P ω).F.part (a ω) i → R ω y := by
  simp only [part, forall_decode]; unfold elt at H
  (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply short_Q | apply test_code | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply short_Q | apply test_code | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma exists_part {R : Ω → ℕ → Prop} (H : Test fun x : Ω × ℕ => R x.1 ((P x.1).F.elt (a x.1) i x.2)) :
    Test fun ω => ∃ y, y ∈ (P ω).F.part (a ω) i ∧ R ω y :=
  (forall_part (R := fun ω y => ¬ R ω y) hP ha H.not).not.congr (by simp)

lemma sum_part {f : Ω → ℕ → ℕ} (H : Easy fun x : Ω × ℕ => f x.1 ((P x.1).F.elt (a x.1) i x.2)) :
    Easy fun ω => ∑ y ∈ (P ω).F.part (a ω) i, f ω y := by
  simp only [part, sum_decode]; unfold elt at H
  (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply short_Q | apply test_code | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply short_Q | apply test_code | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma test_shows (hb : Easy b) : Test fun ω => (P ω).F.Shows ((P ω).F.part (a ω) 0) (b ω) := by
  unfold Shows; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply exists_part | apply easy_elt_comp | apply short_len | apply easy_port | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply exists_part | apply easy_elt_comp | apply short_len | apply easy_port | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma test_nodup : Test fun ω => (allPorts ((P ω).F.setup.net ((P ω).F.part (a ω) 0).val)).Nodup := by
  simp only [nodup_iff]
  have p1 := hP.weaken Proj.id.fst
  have p2 := p1.weaken Proj.id.fst
  have p3 := p2.weaken Proj.id.fst
  have p4 := p3.weaken Proj.id.fst
  have y := easy_elt_comp (i := 0) p1 ha.up Short.idx.easy
  have z := easy_elt_comp (i := 0) p3 ha.up.up.up Short.idx.easy
  refine forall_part hP ha ?_
  refine Test.forall_lt (short_len p1 y) ?_
  refine forall_part p2 ha.up.up ?_
  refine Test.forall_lt (short_len p3 z) ?_
  refine Test.imp ?_ ?_
  · exact Test.eq (easy_port p4 y.up.up.up Short.idx.easy.up.up) (easy_port p4 z.up Short.idx.easy)
  exact Test.and (Test.eq y.up.up.up z.up) (Test.eq Short.idx.easy.up.up Short.idx.easy)

lemma easy_mass (hb : Easy b) (hc : Easy c) : Easy fun ω => mass (2 ^ (P ω).F.par.k) (2 ^ (P ω).F.par.a)
    ((P ω).F.part (a ω) 0) (P ω).F.par.own (P ω).F.par.nb (b ω) (c ω) := by
  unfold mass; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply sum_part | apply easy_elt_comp | apply easy_par_own | apply easy_neighbour | apply short_k | apply short_a | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply sum_part | apply easy_elt_comp | apply easy_par_own | apply easy_neighbour | apply short_k | apply short_a | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_pull (hb : Easy b) (hc : Easy c) (hd : Easy d) : Easy fun ω => pull (2 ^ (P ω).F.par.a)
    ((P ω).F.part (a ω) 0) (P ω).F.par.own (P ω).F.par.nb (b ω) (c ω) (d ω) := by
  unfold pull; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply sum_part | apply easy_elt_comp | apply easy_par_own | apply easy_neighbour | apply short_a | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply sum_part | apply easy_elt_comp | apply easy_par_own | apply easy_neighbour | apply short_a | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma test_choice (hb : Easy b) (hc : Easy c) (hd : Easy d) : Test fun ω => Choice (2 ^ (P ω).F.par.k)
    (2 ^ (P ω).F.par.a) ((P ω).F.part (a ω) 0) (P ω).F.par.own (P ω).F.par.nb (b ω) (c ω) (d ω) := by
  unfold Choice; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_mass | apply easy_pull | apply easy_par_own | apply short_k | apply short_a | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_mass | apply easy_pull | apply easy_par_own | apply short_k | apply short_a | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

set_option maxHeartbeats 1000000 in
lemma test_step : Test fun ω => ∀ y ∈ (P ω).F.part (a ω) 0, ∀ t < (P ω).F.par.s,
    Step (2 ^ (P ω).F.par.k) (2 ^ (P ω).F.par.a) ((P ω).F.part (a ω) 0) (P ω).F.par.own (P ω).F.par.nb t y := by
  simp only [step_iff]
  have p1 := hP.weaken Proj.id.fst
  have p2 := p1.weaken Proj.id.fst
  have p3 := p2.weaken Proj.id.fst
  have p4 := p3.weaken Proj.id.fst
  have p5 := p4.weaken Proj.id.fst
  have p6 := p5.weaken Proj.id.fst
  have x := easy_elt_comp (i := 0) p1 ha.up Short.idx.easy
  have y := easy_elt_comp (i := 0) p3 ha.up.up.up Short.idx.easy
  have z := easy_elt_comp (i := 0) p5 ha.up.up.up.up.up Short.idx.easy
  have ht := easy_par_own p2 x.up Short.idx.easy
  have hm := Easy.pow (.const 2) (short_a p2)
  have hc := Easy.ite (d := inferInstance) (Test.lt Short.idx.easy (.const 3))
    (easy_neighbour p4 y.up Short.idx.easy Short.idx.easy.up.up) ht.up.up
  have hd := Easy.ite (d := inferInstance) (Test.lt Short.idx.easy (.const 3))
    (easy_neighbour p6 z.up Short.idx.easy Short.idx.easy.up.up.up.up) ht.up.up.up.up
  refine forall_part hP ha ?_
  refine Test.forall_lt (short_s p1) ?_
  refine Test.and ?_ ?_
  · exact Test.eq (ht.div hm) (easy_mass p2 ha.up.up Short.idx.easy (ht.mod hm))
  refine exists_part p2 ha.up.up ?_
  refine Test.exists_lt (.const 4) ?_
  refine Test.and ?_ (Test.and ?_ ?_)
  · exact test_choice p4 ha.up.up.up.up Short.idx.easy.up.up x.up.up.up hc
  · exact Test.eq ((easy_par_own p4 x.up.up.up (Short.idx.easy.up.up.add (.const 1))).mod hm.up.up) (hc.mod hm.up.up)
  refine forall_part p4 ha.up.up.up.up ?_
  refine Test.forall_lt (.const 4) ?_
  exact Test.imp (test_choice p6 ha.up.up.up.up.up.up Short.idx.easy.up.up.up.up x.up.up.up.up.up hd) (Test.le hd hc.up.up)

set_option maxHeartbeats 1000000 in
lemma test_sound : Test fun ω => (P ω).F.setup.Sound ((P ω).F.part (a ω) 0) := by
  simp only [sound_iff]
  (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply test_step | apply test_nodup | apply forall_part | apply exists_part | apply sum_part | apply easy_elt_comp | apply easy_par_own | apply easy_vert | apply easy_idx | apply easy_size | apply easy_kind | apply easy_place | apply easy_fld | apply short_s | apply short_a | apply short_h | apply short_Q | apply short_heightParameter | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply test_step | apply test_nodup | apply forall_part | apply exists_part | apply sum_part | apply easy_elt_comp | apply easy_par_own | apply easy_vert | apply easy_idx | apply easy_size | apply easy_kind | apply easy_place | apply easy_fld | apply short_s | apply short_a | apply short_h | apply short_Q | apply short_heightParameter | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

set_option maxHeartbeats 1000000 in
lemma test_valid : Test fun ω => (P ω).F.Valid (a ω) := by
  simp only [Valid, loose_iff]
  have p1 := hP.weaken Proj.id.fst
  have p2 := p1.weaken Proj.id.fst
  have u := (short_h hP).pow 4
  have v := (Short.const 3).mul (short_Q hP)
  have y := easy_elt_comp (i := 0) p1 ha.up Short.idx.easy
  have c := easy_elt_comp (i := 1) p1 ha.up Short.idx.easy
  have z := easy_port p2 y.up Short.idx.easy
  refine Test.and ?_ (Test.and ?_ (Test.and (test_sound hP ha) (Test.and ?_ ?_)))
  · exact Test.lt ha (Easy.pow (.const 2) ((u.mul (v.add (.const 1))).mul (.const 2)))
  · refine Test.forall_lt (.const 2) ?_
    exact test_code u.up v.up (easy_half p1 ha.up Short.idx.easy)
  · refine forall_part hP ha ?_
    exact Test.and (test_shows p1 ha.up c)
      (test_shows p1 ha.up ((c.add (.const 1)).sub ((Easy.const 2).mul (c.mod (.const 2))))).not
  refine forall_part hP ha ?_
  refine Test.forall_lt (short_len p1 y) ?_
  refine Test.imp ?_ ?_
  · exact (test_shows p2 ha.up.up ((z.add (.const 1)).sub ((Easy.const 2).mul (z.mod (.const 2))))).not
  refine exists_part p2 ha.up.up ?_
  exact Test.eq (easy_elt_comp (i := 1) (p2.weaken Proj.id.fst) ha.up.up.up Short.idx.easy) z.up

lemma easy_plus (hb : Easy b) : Easy fun ω => ((P ω).F.count (a ω) (b ω)).toNat :=
  hP.table (fun p i j => (p.F.count i j).toNat) 1 (fun p i j => by rw [pow_one]; exact (toNat_le (count_le i j)).1)
    (fun p i j h => by have := count_ne (F := p.F) (i := i) (j := j) (by omega); rw [pow_one]; omega) ha hb

lemma easy_minus (hb : Easy b) : Easy fun ω => (-(P ω).F.count (a ω) (b ω)).toNat :=
  hP.table (fun p i j => (-p.F.count i j).toNat) 1 (fun p i j => by rw [pow_one]; exact (toNat_le (count_le i j)).2)
    (fun p i j h => by have := count_ne (F := p.F) (i := i) (j := j) (by omega); rw [pow_one]; omega) ha hb

lemma easy_start (s : ℤ) (hs : |s| = 1) : Easy fun ω => (s * (P ω).F.P.start (a ω)).toNat := by
  refine hP.table (fun p i j => if i = 0 then (s * p.F.P.start j).toNat else 0) 1 (fun p i j => ?_) (fun p i j h => ?_)
    (.const 0) ha <;> rw [pow_one]
  · split_ifs
    · exact (toNat_le (by simpa [hs] using p.F.fits.start_le j)).1
    · simp
  · obtain ⟨rfl, h⟩ := ite_ne_right_iff.1 h
    exact ⟨by positivity, le_of_not_ge fun c => h (by simp [p.F.fits.start_zero j c])⟩

end

lemma fits_seq {D : ℕ} (S : ℕ → Poly D) : ∀ᶠ K in atTop, ∀ (p : Pick S) (V : ℕ), 3 * p.F.par.Q ≤ V → p.F.h ^ 3 ≤ V →
    p.F.system.Fits p.F.h p.F.n K V := by
  have E := eventually_fast (fun p : Pick S => p.F.h) (fun p : Pick S => p.F.n) Pick.two_le
  filter_upwards [eventually_ge_atTop (D + 5),
    E (fun p a _ _ => (p.F.system.valid a).toNat) fun Ω _ P a b c hP ha hb _ => by simp only [system]; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply test_valid | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply test_valid | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done)))),
    E (fun p a _ _ => p.F.system.key a) fun Ω _ P a b c hP ha hb _ => easy_elt_comp hP ha (.const 0),
    E (fun p a _ _ => p.F.item.deg a) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done)))),
    E (fun p a j _ => p.F.item.word a j) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done)))),
    E (fun p a j _ => (p.F.item.side a j).toNat) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply easy_half | apply short_h | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done)))),
    E (fun p a j _ => p.F.item.plus a j) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply sum_part | apply easy_plus | apply easy_idx | apply easy_elt_comp | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply sum_part | apply easy_plus | apply easy_idx | apply easy_elt_comp | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done)))),
    E (fun p a j _ => p.F.item.minus a j) fun Ω _ P a b c hP ha hb _ => by
      simp only [item]; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply sum_part | apply easy_minus | apply easy_idx | apply easy_elt_comp | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply sum_part | apply easy_minus | apply easy_idx | apply easy_elt_comp | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done)))),
    E (fun p a _ _ => p.F.node.deg a) fun Ω _ P a b c hP ha hb _ => ((short_h hP).pow 3).easy,
    E (fun p a j _ => p.F.node.word a j) fun Ω _ P a b c hP ha hb _ => by simp only [node]; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_quad | apply short_h | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_quad | apply short_h | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done)))),
    E (fun p a j _ => (p.F.node.side a j).toNat) fun Ω _ P a b c hP ha hb _ => .const 0,
    E (fun p a j _ => p.F.node.plus a j) fun Ω _ P a b c hP ha hb _ => by simpa [node] using easy_start hP hb 1 rfl,
    E (fun p a j _ => p.F.node.minus a j) fun Ω _ P a b c hP ha hb _ => by simpa [node] using easy_start hP hb (-1) rfl]
    with K hK v k i1 i2 i3 i4 i5 n1 n2 n3 n4 n5 p V hQ hV
  obtain ⟨h1, h2⟩ := p.large.sq_le
  have h8 : 8 ≤ p.F.h := by have := p.large.k_le; omega
  refine ⟨v p, k p, ⟨i1 p, i2 p, i3 p, i4 p, i5 p, fun a h => ?_, fun a _ j _ => ?_, fun a h j _ => ?_⟩,
    ⟨n1 p, n2 p, n3 p, n4 p, n5 p, fun _ _ => hV, fun u _ j (hj : j < p.F.h ^ 3) => ?_, fun u _ j _ => ?_⟩, fun a h => ?_⟩
  · exact (p.large.deg_le (by simpa [system] using h)).trans hQ
  · exact (Nat.div_le_self _ _).trans_lt (fld_lt ..)
  · have h : p.F.Valid a := by simpa [system] using h
    exact ⟨p.large.sum_lt h fun _ => (toNat_le (count_le ..)).1, p.large.sum_lt h fun _ => (toNat_le (count_le ..)).2⟩
  · have a : 2 ^ p.F.h ≤ 2 ^ (p.F.h * 3) := Nat.pow_le_pow_right two_pos (by omega)
    have b : p.F.h < 2 ^ p.F.h := Nat.lt_two_pow_self
    have c : p.F.h ^ 3 ≤ 2 ^ (p.F.h * 3) := by rw [pow_mul]; gcongr
    have := Nat.mod_lt u p.F.h.two_pow_pos
    have := (u.testBit j).toNat_le
    refine (pair_lt (m := p.F.h * 3 * 2) (pair_lt ?_ ?_) (pair_lt ?_ ?_)).trans_le (Nat.pow_le_pow_right two_pos ?_) <;> omega
  · have a := toNat_le (p.F.fits.start_le j)
    have b : 2 ^ p.F.h < 2 ^ p.F.h ^ 2 := Nat.pow_lt_pow_right one_lt_two (by omega)
    exact ⟨a.1.trans_lt b, a.2.trans_lt b⟩
  · have h : p.F.Valid a := by simpa [system] using h
    refine ⟨h.1.trans_le (Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right (by omega) hK))), fld_lt ..⟩
    rw [show p.F.h ^ (D + 5) = p.F.h ^ 4 * (p.F.h ^ D * p.F.h) by ring, mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith [p.Q_le, Nat.one_le_pow D _ p.F.h_pos])

theorem fits (D : ℕ) : ∃ K, ∀ (p : Poly D) (V : ℕ), 3 * p.F.par.Q ≤ V → p.F.h ^ 3 ≤ V →
    p.F.system.Fits p.F.h p.F.n K V := by
  by_contra! h
  choose S V a b c using h
  obtain ⟨K, hK⟩ := (fits_seq S).exists
  exact c K (hK ⟨K⟩ _ (a K) (b K))

theorem narrow (hS : SurfaceClaim) (hP : PiecesClaim) : NarrowClaim := by
  intro C
  obtain ⟨A, hA⟩ : ∃ A, A = 69 * (C + 1) + 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := fits (A + 1 + C)
  have grow (m c : ℕ) : ∀ᶠ t : ℕ in atTop, c * t ^ m ≤ 2 ^ t := by
    filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) m one_lt_two).const_mul_left c).bound one_pos] with t h
    simp at h; exact_mod_cast h
  have lim := tendsto_pow_atTop_atTop_of_one_lt (show 1 < 16 by norm_num)
  refine ⟨A + 1, K, ?_⟩
  filter_upwards [eventually_ge_atTop 1, grow 1 (276 * (C + 1) + 140), lim.eventually (grow (A + C + 2) 3),
    lim.eventually_ge_atTop (2 ^ 138)] with t t1 t2 t3 t4 h n w P e n1 n2 hw hF hV
  rw [← e] at t3 t4
  have pos : 1 ≤ h := by omega
  have le {i j} (c : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right pos c
  let F : Framed := ⟨P, h, w, n, 4 * t * (C + 1), hF, n2, pos⟩
  have H : F.Large := by
    constructor <;> dsimp only [F]
    · nlinarith
    · have : h * w ≤ h ^ (A + C + 2) := (Nat.mul_le_mul_left _ hw).trans_eq (by ring)
      have := le (show 3 ≤ A + C + 2 by omega)
      unfold numLegs; linarith
  have eg : 2 ^ F.k = h ^ (C + 1) := by simp only [F, e, pow_mul]; rfl
  have hQ : h * F.par.Q ≤ h ^ A := calc
    h * 2 ^ (69 * (F.k + 2)) = h * ((2 ^ F.k) ^ 69 * 2 ^ 138) := by rw [← pow_mul, ← pow_add]; congr 2; omega
    _ ≤ h * ((2 ^ F.k) ^ 69 * h) := by gcongr
    _ = h ^ (69 * (C + 1) + 2) := by rw [eg]; ring
    _ ≤ _ := le (by omega)
  have h3 := le (show 3 ≤ A by omega)
  have h8 : h ^ A * 8 ≤ h ^ (A + 1) := Nat.mul_le_mul_left _ (by omega)
  have hQ' := (Nat.le_mul_of_pos_left _ pos).trans hQ
  refine ⟨F.system, hK ⟨F, H, (Nat.pow_le_pow_right two_pos t1).trans n1, hw, hQ'.trans (le (by omega))⟩ _
    (show 3 * F.par.Q ≤ _ by omega) (le (by omega)), fun x => ⟨H.small hS hP (V := h ^ A) ?_ ?_ x, H.value_eq hS hP x⟩⟩
  · rw [eg, show h ^ (C + 1) * h ^ A = h ^ (A + 1 + C) by ring]; exact hV
  · change 2 * (2 * h ^ A + h * F.par.Q + h ^ 3) ≤ _; omega

end GaussianFoundations.Seed.Narrow
end
end

-- Cube/Centre/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
end GaussianFoundations.Cube.Space
section
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.Space
open Filter Topology GaussianFoundations.Cost CubeVolumes Space.Lat Model Layer MeasureTheory
open scoped symmDiff

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {v : P → AbsoluteValue K ℝ} {C D : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] {G : Volumes s Φ v C D}

instance : Module (Op A s) (Univ (Lam A s)) := .compHom (R := Lam A s) _ (θ (A := A) (s := s))

instance : Unbounded (𝒩₂ : Filter (ℕ × ℕ)) :=
  ⟨Prod.fst, fun t h => show ∀ᶠ k : ℕ in 𝒩, ∀ᶠ _ : ℕ in 𝒩, k ∈ t from Eventually.mono (𝒩_le h) fun _ h => .of_forall fun _ => h⟩

namespace GaussianFoundations.Cube.Space.Centre
end GaussianFoundations.Cube.Space.Centre
section
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.Space GaussianFoundations.Cube.Space.Centre
variable (c : Centre G) (i : ℕ × ℕ)

def GaussianFoundations.Cube.Space.Centre.layer : Layer (Op A s) (Univ (Lam A s)) where
  M := ⟨((c.M.1 i.2).on (base G).spot).toAddSubmonoid, fun r _ => c.θ_mem i.2 r⟩
  N := ⟨((tw (eps i.1) (c.M.1 i.2)).on (base G).spot).toAddSubmonoid, by
    rintro r _ ⟨x, h, rfl⟩
    exact ⟨_, c.θ_mem i.2 r h, show shift A s (eps i.1) • θ r • x = θ r • shift A s (eps i.1) • x by rw [smul_smul, smul_smul, shift_comm _ (θ r)]⟩⟩
  le _ h := tw_le (c.M.1 i.2) (eps_pos _).le _ h

theorem GaussianFoundations.Cube.Space.Centre.lift_top : (c.layer i).lift ⊤ = sum (fun _ : ι => c.M.1 i.2) (base G).spot := by ext; rw [mem_lift_top, mem_box]; rfl
theorem GaussianFoundations.Cube.Space.Centre.lift_bot : (c.layer i).lift ⊥ = sum (fun _ : ι => tw (eps i.1) (c.M.1 i.2)) (base G).spot := by ext; rw [mem_lift_bot, mem_box]; rfl

theorem GaussianFoundations.Cube.Space.Centre.lift_map' (f : Matrix ι κ (Op A s)) (X) : (c.layer i).lift (.map (Cube.act f) X) =
    ((c.layer i).lift X).map (act (f.map θ)) ⊔ sum (fun _ => tw (eps i.1) (c.M.1 i.2)) (base G).spot := by rw [lift_map, lift_bot]; rfl

theorem GaussianFoundations.Cube.Space.Centre.lift_comap' (f : Matrix ι κ (Op A s)) (X) : (c.layer i).lift (.comap (Cube.act f) X) =
    sum (fun _ => c.M.1 i.2) (base G).spot ⊓ ((c.layer i).lift X).comap (act (f.map θ)) := by rw [lift_comap, lift_top]; rfl

theorem GaussianFoundations.Cube.Space.Centre.app_eq (f : Mat κ ι) : f.app = Cube.act (M := (c.layer i).W) (ofMat (Op A s) f) := AddMonoidHom.ext (by simp)

def GaussianFoundations.Cube.Space.Centre.lin : Lin where
  M := (c.layer i).W
  IsSub X := ((base G).spot.order s).IsLat ((c.layer i).lift X)
  top {ι} _ := by have := Fintype.ofFinite ι; rw [lift_top]; exact isLat _ _
  inf {ι} _ _ _ h h' := by have := Fintype.ofFinite ι; rw [Layer.lift_inf]; exact h.inf h'
  map {ι κ} _ _ f _ h := by have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; rw [app_eq, lift_map']; exact h.push (isLat _ _) _
  comap {ι κ} _ _ f _ h := by
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ; rw [app_eq, lift_comap']; exact (isLat _ _).pull h (Spot.clear _ (θ_local _))

instance : Module (Op A s) (c.lin i).M := inferInstanceAs (Module _ (c.layer i).W)

instance : Acts (Op A s) (c.lin i) where
  graph r := by
    let f : Matrix Unit (Unit ⊕ Unit) (Op A s) := .of fun _ => Sum.elim (fun _ => r) fun _ => -1
    have h : ((base G).spot.order s).IsLat ((c.layer i).lift (.comap (Cube.act f) ⊥)) := by
      rw [lift_comap', lift_bot]; exact (isLat _ _).pull (isLat _ _) (Spot.clear _ (θ_local _))
    exact ⟨⟨.comap (Cube.act f) ⊥, h⟩, fun x => by simp [f, funext_iff, Cube.act_apply, add_neg_eq_zero]⟩

def GaussianFoundations.Cube.Space.Centre.size (X : AddSubgroup (ι → (c.layer i).W)) : ℝ :=
  (base G).measure.vol ((c.layer i).lift X) - (base G).measure.vol (sum (fun _ : ι => tw (eps i.1) (c.M.1 i.2)) (base G).spot)

theorem GaussianFoundations.Cube.Space.Centre.size_exact (f : Mat κ ι) (X : AddSubgroup (κ → (c.layer i).W)) (h : ((base G).spot.order s).IsLat ((c.layer i).lift X)) :
    c.size i (X ⊓ .comap f.app ⊥) + c.size i (X.map f.app) = c.size i X := by
  unfold size
  rw [app_eq, lift_map', Layer.lift_inf, lift_comap', ← inf_assoc, ← lift_top, ← Layer.lift_inf, inf_top_eq, lift_bot]
  have l := isLat (fun _ : ι => tw (eps i.1) (c.M.1 i.2)) (base G).spot
  linarith [(base G).measure.vol_exact h l _ (h.pull l (Spot.clear _ (θ_local (ofMat (Op A s) f)))).thick]

theorem GaussianFoundations.Cube.Space.Centre.size_top : c.size i (⊤ : AddSubgroup (Unit → _)) = eps i.1 := by rw [size, lift_top, vol_one, vol_one]; simp

def GaussianFoundations.Cube.Space.Centre.prerank : Prerank (c.lin i) where
  rank {ι} _ X := letI := Fintype.ofFinite ι; c.size i X.group / eps i.1
  top := (div_eq_one_iff_eq (eps_pos _).ne').2 (by rw [Subsingleton.elim (Fintype.ofFinite Unit) PUnit.fintype]; exact c.size_top i)
  exact {ι κ} _ _ f X := by
    let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
    rw [← add_div]; exact congrArg (· / _) (c.size_exact i f X.group X.isSub)
  mono {ι} _ X Y h := by
    let _ := Fintype.ofFinite ι
    exact div_le_div_of_nonneg_right (sub_le_sub_right (Measure.vol_mono _ X.isSub Y.isSub (Layer.lift_mono h)) _) (eps_pos _).le

theorem GaussianFoundations.Cube.Space.Centre.rank_eq (X : (c.lin i).Sub ι) : (c.prerank i).rank X = c.size i X.group / eps i.1 := by
  exact congrArg (fun F : Fintype ι => (letI := F; c.size i X.group) / eps i.1) (Subsingleton.elim (Fintype.ofFinite ι) _)

theorem GaussianFoundations.Cube.Space.Centre.lift_top_layer (X : κ → Lat G) : (c.layer i).lift ((c.layer i).down (sum X (base G).spot)) =
    sum (fun k => X k ⊓ c.M.1 i.2 ⊔ tw (eps i.1) (c.M.1 i.2)) (base G).spot := by
  rw [lift_down, lift_top, lift_bot, ← box_inf, ← box_sup]; rfl

def GaussianFoundations.Cube.Space.Centre.top (X : Lat G) : (c.lin i).Sub Unit :=
  ⟨(c.layer i).down (sum (fun _ => X) (base G).spot), show ((base G).spot.order s).IsLat _ from c.lift_top_layer i (fun _ : Unit => X) ▸ isLat _ _⟩

theorem GaussianFoundations.Cube.Space.Centre.mem_top {X : Lat G} {x : Unit → (c.lin i).M} : x ∈ c.top i X ↔ ∃ y : (c.layer i).M, y.1 ∈ X.on (base G).spot ∧ (c.layer i).q y = x () :=
  ⟨fun ⟨y, h, e⟩ => ⟨y (), mem_box.1 h (), congrFun e ()⟩, fun ⟨y, h, e⟩ => ⟨fun _ => y, mem_box.2 fun _ => h, funext fun _ => e⟩⟩

theorem GaussianFoundations.Cube.Space.Centre.rank_top (X : Lat G) : (c.prerank i).rank (c.top i X) = (ex (tw (-eps i.1) X) (c.M.1 i.2) - ex X (c.M.1 i.2)) / eps i.1 := by
  rw [rank_eq, ← ex_tw_right]; congr 1
  refine (show c.size i ((c.layer i).down (sum (fun _ : Unit => X) (base G).spot)) = _ from ?_)
  rw [size, lift_top_layer, vol_one, vol_one, ← ex]; simp [ex_eq, inf_assoc, tw_le _ (eps_pos i.1).le]

theorem GaussianFoundations.Cube.Space.Centre.rank_image (f : Matrix ι κ (Op A s)) (X : κ → c.J) : (c.prerank i).rank (image f (const fun k => c.top i ((X k).1.1 i.2))) =
    c.approx none (f.map (AddMonoidAlgebra.single (-1))) X i.1 i.2 / eps i.1 := by
  have e : (const fun k => c.top i ((X k).1.1 i.2)).group = (c.layer i).down (sum (fun k => (X k).1.1 i.2) (base G).spot) := by
    ext x; rw [Lin.Sub.mem_group, mem_const]; simp only [mem_top, Classical.skolem]
    exact ⟨fun ⟨y, h⟩ => ⟨y, mem_box.2 fun k => (h k).1, funext fun k => (h k).2⟩, fun ⟨y, h, e⟩ => ⟨y, fun k => ⟨mem_box.1 h k, congrFun e k⟩⟩⟩
  have l := c.lift_map' i f ⊥
  rw [AddSubgroup.map_bot, lift_bot, lift_bot] at l
  rw [rank_eq]; congr 1
  refine (congrArg (fun Y : AddSubgroup (κ → (c.layer i).W) => c.size i (Y.map (Cube.act f))) e).trans ?_
  have m k : (X k).1.1 i.2 ⊓ c.M.1 i.2 = (X k).1.1 i.2 := inf_eq_left.2 ((X k).2 i.2)
  rw [size, lift_map', lift_top_layer]; simp only [m]
  rw [show sum (fun k => (X k).1.1 i.2 ⊔ tw (eps i.1) (c.M.1 i.2)) _ = sum (fun k => (X k).1.1 i.2) _ ⊔ sum (fun _ => tw (eps i.1) (c.M.1 i.2)) _ from box_sup ..,
    AddSubgroup.map_sup, sup_assoc, ← l, ← GaussianFoundations.Cube.Space.Model.len, approx, map_single, place, len_eq _ (θ_local f), len_eq _ ((θ_local f).shift _)]
  congr 2; ext x; simp only [mem_kept, mem_tw, act_smul, mul_neg_one, Pi.smul_apply]

theorem GaussianFoundations.Cube.Space.Centre.top_sup {X Y : Lat G} (h : X ≤ c.M.1 i.2) (h' : Y ≤ c.M.1 i.2) : c.top i (X ⊔ Y) = c.top i X ⊔ c.top i Y := by
  have m {X Y : Lat G} (h : X ≤ Y) : c.top i X ≤ c.top i Y := fun _ hx => (c.mem_top i).2 (((c.mem_top i).1 hx).imp fun _ g => ⟨h _ g.1, g.2⟩)
  refine le_antisymm (fun x hx => ?_) (sup_le (m le_sup_left) (m le_sup_right))
  obtain ⟨y, hy, e⟩ := (c.mem_top i).1 hx; obtain ⟨a, ha, b, hb, g⟩ := AddSubgroup.mem_sup.1 hy
  exact Lin.Sub.mem_sup.2 ⟨fun _ => (c.layer i).q ⟨a, h _ ha⟩, (c.mem_top i).2 ⟨⟨a, h _ ha⟩, ha, rfl⟩,
    fun _ => (c.layer i).q ⟨b, h' _ hb⟩, (c.mem_top i).2 ⟨⟨b, h' _ hb⟩, hb, rfl⟩,
    funext fun _ => ((c.layer i).q.map_add _ _).symm.trans ((congrArg _ (Subtype.ext g)).trans e)⟩

end

theorem GaussianFoundations.Cube.Volumes.fibre (G : Volumes s Φ v C D) (hc : Φ.Covers v) (hD : 0 < D) : Nonempty (Fibre s Φ v C D) := by
  obtain ⟨Q, M, hQ, mid, hM, eq⟩ := exists_cube G fun Z => by
    obtain rfl | h := eq_or_ne Z ∅
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun e h =>
        (latticeVolume_merge_nonneg _ _).antisymm ((volume_mono₂ (merge_anti _ h)).trans vl_merge_empty.le))
    · exact tendsto_of_integrable (fun _ _ h => volume_mono₂ (merge_anti _ h)) (latticeVolume_merge_nonneg Z)
        (Integrable.of_integral_ne_zero (by simp [latticeVolume_merge, G.euclid, hD.ne', h]))
  let c : Centre G := ⟨M, hM, hc⟩
  obtain ⟨L, _, _, _, _, lim, h1, h2, h3, h4, h5⟩ := exists_limit (R := Op A s) 𝒩₂ c.lin c.prerank
  let W : View (L.Sub Unit) M :=
    { top X := lim fun i => c.top i (X.1 i.2)
      top_inf X := congrArg lim <| funext fun i => Lin.Sub.ext fun x => by
        simp only [Centre.mem_top]; exact exists_congr fun y => and_congr_left' (and_iff_left y.2)
      top_sup h h' := (congrArg lim (funext fun i => c.top_sup i (h i.2) (h' i.2))).trans (h2 _ _)
      one := by simp
      tendsto X := by
        have t := tendsto_ultra (U := 𝒩) (f := fun k => (ex (tw (-eps k) X) M - ex X M) / eps k) 0 1 <| .of_forall fun k => by
          have l := le_tw X (neg_nonpos.2 (eps_pos k).le)
          refine ⟨div_nonneg (sub_nonneg.2 (ex_mono l le_rfl)) (eps_pos k).le, (div_le_one (eps_pos k)).2 ?_⟩
          linarith [ex_triangle (tw (-eps k) X) X M, ex_swap X (tw (-eps k) X), ex_of_le l, volume_twist₂ (-eps k) X]
        rw [tendsto_nhds_unique (h3 _) ((tendsto_twice (fun k => ((tendsto_ex (tw (-eps k) X) M).sub (tendsto_ex X M)).div_const (eps k)) t).congr
          fun i => (c.rank_top i (X.1 i.2)).symm)]
        simpa using tendsto_slope (convex_ex X M) (by simpa using t) }
  obtain ⟨y, hy, mean, opp, norm, pair, tail⟩ := W.cube Q (fun Z a => G.vol (mergeRow A Z a)) hD hQ G.euclid mid
  have ρ : c.ρ = @fun ι κ (_ : Fintype ι) (_ : Fintype κ) (f : Matrix ι κ (Op A s)) (X : κ → c.J) => rk (image f (const fun k => W.top (X k).1)) := by
    funext ι κ _ _ f X
    exact tendsto_nhds_unique (c.tendsto_approx ..) ((h5 f fun k i => c.top i ((X k).1.1 i.2)).congr fun i => c.rank_image i f X)
  refine ⟨{ L, y, mean, norm, pair, opposite := opp, J := c.J, c := fun X => W.top X.1, lengths := ρ ▸ c.lengths
            tail := fun Z Z' a h ha => ?_, equivariant := fun a g Z Z' h t => ?_, top_mem := ⟨⟨M, le_rfl⟩, ?_⟩
            step_mem := fun Z t => ⟨⟨tw t (Q Z) ⊓ M, inf_le_right⟩, (W.top_inf _).trans (hy Z t).symm⟩ }⟩
  · obtain ⟨x, e⟩ := Finset.card_eq_one.1 h
    exact (tail Z Z' a).trans (e ▸ G.tail x a ha)
  · rw [hy, hy]; refine h4 _ _ _ fun i x hx => ?_
    obtain ⟨z, hz, e⟩ := (c.mem_top i).1 hx
    refine (c.mem_top i).2 ⟨(MonoidAlgebra.single g a : Op A s) • z, ?_, by rw [map_smul, e]; rfl⟩
    change θ (MonoidAlgebra.single g a : Op A s) • z.1 ∈ _
    rw [θ_single]; exact ((eq g Z Z' i.2 h).tw t).smul_mem (small_zero a (by simp)) hz
  · refine (congrArg lim (funext fun i => top_le_iff.1 fun x _ => ?_)).trans h1
    obtain ⟨z, e⟩ := (c.layer i).q_surjective x
    exact (c.mem_top i).2 ⟨z (), (z ()).2, congrFun e ()⟩

end
end
end

-- Motives/Reductions/Liouville.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (locDist placesOver window PrimePlace)
open Integers.Symmetry (locLoss)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {H K η c : ℝ} {f g : L.Place → ℝ → ℝ}
  (D : PrimeDivisors L Nat.Primes)

def HasTotalLengthLeCost (H : ℝ) (f : L.Place → ℝ → ℝ) : Prop :=
  ∃ δ : L.Place → ℝ, Integrable δ ∧ 0 ≤ᵐ[volume] δ ∧ ∫ v, δ v ≤ H ∧ ∀ᵐ v, RegularPlace v → ∀ a > 0, a * f v a ≤ δ v

theorem integrable_div_ord {δ : L.Place → ℝ} (i : Integrable δ) (p) : Integrable (fun v => δ v / D.ord p v) (placesOver D p) := by
  rw [placesOver, integrable_withDensity_iff (measurable_order _).ennreal_ofReal (by simp)]
  refine (i.indicator (measurable_order (D.div p) (measurableSet_singleton 0).compl)).congr (.of_forall fun v => ?_)
  by_cases z : order (D.div p) v = 0 <;> simp [PrimeDivisors.ord, z, order_nonneg]

theorem sum_integral_div_ord_le {δ : L.Place → ℝ} (i : Integrable δ) (z : 0 ≤ᵐ[volume] δ) (S : Finset Nat.Primes) :
    ∑ p ∈ S, ∫ v, δ v / D.ord p v ∂placesOver D p ≤ ∫ v, δ v := by
  have j (p) : Integrable fun v => D.ord p v * (δ v / D.ord p v) := by
    simpa [order_nonneg, mul_comm] using (integrable_withDensity_iff (measurable_order _).ennreal_ofReal (by simp)).1 (integrable_div_ord D i p)
  simp only [Integers.integral_placesOver]
  rw [← integral_finsetSum _ fun p _ => j p]
  refine integral_mono_ae (integrable_finsetSum _ fun p _ => j p) i ?_
  filter_upwards [z, ae_all_iff.2 fun p => ae_hasOrder (D.div_nonneg p)] with v z o
  by_cases! e : ∃ p ∈ S, D.ord p v ≠ 0
  · obtain ⟨p, m, n⟩ := e
    rw [Finset.sum_eq_single_of_mem p m fun q _ k => ?_, mul_div_cancel₀ _ n]
    exact mul_eq_zero_of_left ((o q).unique (LiesOver.other ⟨(o p).2.lt_of_ne' n, o p⟩ k)) _
  · rwa [Finset.sum_eq_zero fun p m => by simp [e p m]]

namespace HasTotalLengthLeCost

theorem mono_ae (h : HasTotalLengthLeCost H f) (l : H ≤ K) (k : ∀ᵐ v, RegularPlace v → ∀ a > 0, g v a ≤ f v a) : HasTotalLengthLeCost K g :=
  let ⟨δ, i, z, b, h⟩ := h
  ⟨δ, i, z, b.trans l, by filter_upwards [h, k] with v h k r a p using (mul_le_mul_of_nonneg_left (k r a p) p.le).trans (h r a p)⟩

theorem mono (h : HasTotalLengthLeCost H f) (l : H ≤ K) (k : ∀ v, RegularPlace v → ∀ a > 0, g v a ≤ f v a) : HasTotalLengthLeCost K g := h.mono_ae l (.of_forall k)
theorem le (h : HasTotalLengthLeCost H f) (l : H ≤ K) : HasTotalLengthLeCost K f := h.mono l (by simp)
protected theorem zero : HasTotalLengthLeCost (L := L) 0 fun _ _ => 0 := ⟨0, by simp [EventuallyLE.rfl]⟩

protected theorem add : HasTotalLengthLeCost H f → HasTotalLengthLeCost K g → HasTotalLengthLeCost (H + K) fun v a => f v a + g v a := fun ⟨δ, i, z, b, h⟩ ⟨δ', i', z', b', h'⟩ =>
  ⟨δ + δ', i.add i', by filter_upwards [z, z'] with v using add_nonneg, integral_add' i i' ▸ add_le_add b b',
    by filter_upwards [h, h'] with v h h' r a p using mul_add a .. ▸ add_le_add (h r a p) (h' r a p)⟩

theorem const_mul (h : HasTotalLengthLeCost H f) (p : 0 ≤ c) : HasTotalLengthLeCost (c * H) fun v a => c * f v a :=
  let ⟨δ, i, z, b, h⟩ := h
  ⟨_, i.const_mul c, z.mono fun _ => mul_nonneg p, by rw [integral_const_mul]; gcongr,
    h.mono fun v h r a q => mul_left_comm c .. ▸ mul_le_mul_of_nonneg_left (h r a q) p⟩

protected theorem sum {α : Type*} {s : Finset α} {H : α → ℝ} {f : α → L.Place → ℝ → ℝ} (h : ∀ i ∈ s, HasTotalLengthLeCost (H i) (f i)) :
    HasTotalLengthLeCost (∑ i ∈ s, H i) fun v a => ∑ i ∈ s, f i v a := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem nonneg : HasTotalLengthLeCost H f → 0 ≤ H := fun ⟨_, _, z, b, _⟩ => (integral_nonneg_of_ae z).trans b

theorem exists_loss (h : HasTotalLengthLeCost H f) : ∃ δ : Nat.Primes → L.Place → ℝ, (∀ p, Integrable (δ p) (placesOver D p)) ∧ (∀ p, 0 ≤ᵐ[placesOver D p] δ p) ∧
    (∀ S, ∑ p ∈ S, ∫ v, δ p v ∂placesOver D p ≤ H) ∧ ∀ p, ∀ᵐ v ∂placesOver D p, ∀ Δ > 0, Δ * f v (Δ * D.ord p v) ≤ δ p v := by
  obtain ⟨δ, i, z, b, h⟩ := h
  refine ⟨_, integrable_div_ord D i, fun p => (Integers.placesOver_ac D p).ae_le (z.mono fun v z => div_nonneg z (order_nonneg ..)),
    fun S => (sum_integral_div_ord_le D i z S).trans b, fun p => ?_⟩
  filter_upwards [(Integers.placesOver_ac D p).ae_le h, ae_liesOver D p] with v h o Δ q
  rw [le_div_iff₀ o.pos, mul_right_comm]; exact h o.regular _ (mul_pos q o.pos)

variable (h : HasTotalLengthLeCost H f) {S : Finset Nat.Primes} {Δ : Nat.Primes → ℝ}
include h

theorem sum_integral_le (q : ∀ p ∈ S, 0 ≤ Δ p) : ∑ p ∈ S, Δ p * ∫ v, f v (Δ p * D.ord p v) ∂placesOver D p ≤ H := by
  obtain ⟨δ, i, z, b, h⟩ := h.exists_loss D
  refine (Finset.sum_le_sum fun p m => ?_).trans (b S)
  obtain e | q := (q p m).eq_or_lt
  · simpa [← e] using integral_nonneg_of_ae (z p)
  rw [← integral_const_mul]
  by_cases j : Integrable (fun v => Δ p * f v (Δ p * D.ord p v)) (placesOver D p)
  exacts [integral_mono_ae j (i p) ((h p).mono fun v h => h _ q), integral_undef j ▸ integral_nonneg_of_ae (z p)]

theorem integral_le (p) {Δ : ℝ} (q : 0 < Δ) : ∫ v, f v (Δ * D.ord p v) ∂placesOver D p ≤ H / Δ :=
  (le_div_iff₀' q).2 (by simpa using h.sum_integral_le D (S := {p}) (Δ := fun _ => Δ) fun _ _ => q.le)

theorem exists_bound : ∃ c : Nat.Primes → ℝ, 0 ≤ c ∧ (∀ S, ∑ p ∈ S, c p ≤ H) ∧
    ∀ p, ∀ Δ ≥ 0, ∀ η ≥ 0, Δ * η * (placesOver D p).real {v | ∃ Δ' ≥ Δ, η < f v (Δ' * D.ord p v)} ≤ c p := by
  obtain ⟨δ, i, z, b, h⟩ := h.exists_loss D
  refine ⟨_, fun p => integral_nonneg_of_ae (z p), b, fun p Δ q η e => ?_⟩
  obtain rfl | q := q.eq_or_lt
  · simpa using integral_nonneg_of_ae (z p)
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (by simp) (measure_mono_ae ?_)) (by positivity))
    (mul_meas_ge_le_integral_of_nonneg (z p) (i p) (Δ * η))
  filter_upwards [h p] with v h ⟨Δ', l, k⟩
  exact (mul_le_mul l k.le e (q.le.trans l)).trans (h _ (q.trans_le l))

theorem sum_measure_le (e : 0 < η) (q : ∀ p ∈ S, 0 ≤ Δ p) :
    ∑ p ∈ S, Δ p * (placesOver D p).real {v | ∃ Δ' ≥ Δ p, η < f v (Δ' * D.ord p v)} ≤ H / η := by
  obtain ⟨c, -, b, h⟩ := h.exists_bound D
  rw [le_div_iff₀ e, Finset.sum_mul]
  exact (Finset.sum_le_sum fun p m => mul_right_comm _ η _ ▸ h p _ (q p m) η e.le).trans (b S)

theorem measure_le (e : 0 < η) (p) {Δ : ℝ} (q : 0 < Δ) : (placesOver D p).real {v | ∃ Δ' ≥ Δ, η < f v (Δ' * D.ord p v)} ≤ H / η / Δ :=
  (le_div_iff₀' q).2 (by simpa using h.sum_measure_le D e (S := {p}) (Δ := fun _ => Δ) fun _ _ => q.le)

end HasTotalLengthLeCost

variable [Locals L] {F G : L.Sheaf ι} {X Y : L.Sub ι} {v : L.Place} {a : ℝ}

theorem cost_lengthBound_imAt_sub_imAt (l : F ≤ G) (s : sat G ≤ sat F) : HasTotalLengthLeCost (height F - height G) fun v a => rk (imAt v a G) - rk (imAt v a F) := by
  have c : sheafCorank G = sheafCorank F := by rw [sheafCorank, s.antisymm (sat.mono l), sheafCorank]
  have e : ∀ᵐ v : L.Place, ∀ a, lenTo G v a - lenTo F v a ≤ locLen F v - locLen G v := by
    filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v i j a
    rw [lenTo, lenTo, locLen, locLen, ← integral_sub i j, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
    simpa [c] using setIntegral_mono_set (s := Ioc 0 a) (i.sub j) (.of_forall fun b => by simpa [c] using tail_anti l v b) (.of_forall Ioc_subset_Ioi_self)
  refine ⟨_, (integrable_locLen F).sub (integrable_locLen G), e.mono fun v h => by simpa using h 0, ?_,
    e.mono fun v h r a p => by simpa [mul_sub, r.rk_imAt p] using h a⟩
  rw [integral_sub' (integrable_locLen F) (integrable_locLen G), integral_locLen, integral_locLen]; linarith [hiddenLength_anti l s]

theorem cost_lengthBound_sat_sub_imAt (F : L.Sheaf ι) : HasTotalLengthLeCost (height F - ht (sat F)) fun v a => rk (sat F) - rk (imAt v a F) := by
  simpa using cost_lengthBound_imAt_sub_imAt (le_sheaf_sat F) (by simp)

theorem cost_lengthBound_excess_imAt (s : sat F ≤ sat G) : HasTotalLengthLeCost (len F G) fun v a => exc (imAt v a F) (imAt v a G) := by
  simpa [exc, len] using cost_lengthBound_imAt_sub_imAt (le_sup_right (a := F) (b := G)) (by simpa)

theorem cost_lengthBound_map (f : Mat ι κ) (x : Bdl X) : HasTotalLengthLeCost (ht X - ht (X ⊓ ker f) - ht (X.map f)) fun v a => rk (X.map f) - rk ((redAt v a X).map f) := by
  simpa [x, height_map_sheaf] using cost_lengthBound_sat_sub_imAt ((sheaf X).map f)

theorem cost_lengthBound_sup (x : Bdl X) (y : Bdl Y) :
    HasTotalLengthLeCost (ht X + ht Y - ht (X ⊓ Y) - ht (X ⊔ Y)) fun v a => rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y) := by
  simpa [x, y, height_sheaf_sup] using cost_lengthBound_sat_sub_imAt (sheaf X ⊔ sheaf Y)

theorem rk_redAt_inf_sub (X Y : L.Sub ι) : rk (redAt v a X ⊓ redAt v a Y) - rk (X ⊓ Y) = rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y) := by
  simp only [rk_inf_eq_dist, rk_sup_eq_dist, Spec.rk_eq]; ring

theorem cost_lengthBound_inf (x : Bdl X) (y : Bdl Y) :
    HasTotalLengthLeCost (ht X + ht Y - ht (X ⊓ Y) - ht (X ⊔ Y)) fun v a => rk (redAt v a X ⊓ redAt v a Y) - rk (X ⊓ Y) := by
  simpa only [rk_redAt_inf_sub] using cost_lengthBound_sup x y

theorem RegularPlace.locLoss_eq (r : RegularPlace v) (p : 0 < a) (X Y : L.Sub ι) : locLoss v a X Y = 2 * (rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y)) := by
  simp only [locLoss, r.locDist_eq p, rk_sup_eq_dist, Spec.rk_eq]; ring

theorem cost_lengthBound_locDist (x : Bdl X) (y : Bdl Y) : HasTotalLengthLeCost (2 * (ht X + ht Y)) fun v a => dist X Y - locDist v a X Y :=
  ((cost_lengthBound_sup x y).const_mul zero_le_two).mono (by linarith [ht_nonneg (Bdl.inf x y), ht_nonneg (Bdl.sup x y)]) fun _ r _ p => (r.locLoss_eq p X Y).le

theorem dist_sup_redAt (Z Z') (X Y : L.Sub ι) : dist (Z ⊔ Z') (redAt v a (X ⊔ Y)) ≤
    dist Z (redAt v a X) + dist Z' (redAt v a Y) + (rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y)) :=
  (dist_triangle ..).trans (add_le_add (dist_sup_sup ..) (by rw [dist_of_le (Lax.sup_le ..), Spec.rk_eq]))

theorem dist_inf_redAt (Z Z') (X Y : L.Sub ι) : dist (Z ⊓ Z') (redAt v a (X ⊓ Y)) ≤
    dist Z (redAt v a X) + dist Z' (redAt v a Y) + (rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y)) :=
  (dist_triangle ..).trans (add_le_add (dist_inf_inf ..) (by rw [dist_comm, dist_of_le (Lax.inf_le ..), Spec.rk_eq, rk_redAt_inf_sub]))

structure Tracks (H : ℝ) (X : L.Sub ι) (Z : ∀ (v : L.Place) a, (Loc v a).Sub ι) : Prop where
  bdl : Bdl X
  sharp : HasTotalLengthLeCost (H - ht X) fun v a => dist (Z v a) (redAt v a X)

namespace Tracks
variable {Z Z' : ∀ (v : L.Place) a, (Loc v a).Sub ι}

theorem hasTotalLengthLeCost_dist_of_tracks (h : Tracks H X Z) : HasTotalLengthLeCost H fun v a => dist (Z v a) (redAt v a X) := h.2.le (sub_le_self _ (ht_nonneg h.1))
theorem le (h : Tracks H X Z) (l : H ≤ K) : Tracks K X Z := ⟨h.1, h.2.le (by simpa)⟩
theorem leaf (x : Bdl X) : Tracks (ht X) X fun v a => redAt v a X := ⟨x, by simpa using HasTotalLengthLeCost.zero⟩

theorem sheaf (F : L.Sheaf ι) : Tracks (height F) (sat F) fun v a => imAt v a F :=
  ⟨by simp, (cost_lengthBound_sat_sub_imAt F).mono le_rfl fun v _ a _ => by rw [dist_of_le (imAt_le_redAt (v := v) (a := a) (F := F) le_rfl), Spec.rk_eq]⟩

theorem sup (h : Tracks H X Z) (k : Tracks K Y Z') : Tracks (H + K) (X ⊔ Y) fun v a => Z v a ⊔ Z' v a :=
  ⟨Bdl.sup h.1 k.1, ((h.2.add k.2).add (cost_lengthBound_sup h.1 k.1)).mono (by linarith [ht_nonneg (Bdl.inf h.1 k.1)]) fun _ _ _ _ => dist_sup_redAt ..⟩

theorem inf (h : Tracks H X Z) (k : Tracks K Y Z') : Tracks (H + K) (X ⊓ Y) fun v a => Z v a ⊓ Z' v a :=
  ⟨Bdl.inf h.1 k.1, ((h.2.add k.2).add (cost_lengthBound_sup h.1 k.1)).mono (by linarith [ht_nonneg (Bdl.sup h.1 k.1)]) fun _ _ _ _ => dist_inf_redAt ..⟩

theorem map (h : Tracks H X Z) (f : Mat ι κ) : Tracks H (X.map f) fun v a => (Z v a).map f :=
  ⟨Bdl.map h.1, (h.2.add (cost_lengthBound_map f h.1)).mono (by linarith [ht_nonneg (Bdl.inf h.1 (Bdl.comap (f := f) Bdl.bot))]) fun v _ a _ =>
    (dist_triangle ..).trans (add_le_add (dist_map_le ..) (by rw [dist_of_le (Lax.map_le ..), Spec.rk_eq]))⟩

theorem prod {Y : L.Sub κ} {Z'} (h : Tracks H X Z) (k : Tracks K Y Z') : Tracks (H + K) (X.prod Y) fun v a => (Z v a).prod (Z' v a) :=
  ⟨Bdl.prod h.1 k.1, (h.2.add k.2).mono (by linarith [ht_prod h.1 k.1]) (by simp)⟩

theorem comap (h : Tracks H X Z) (f : Mat κ ι) : Tracks H (X.comap f) fun v a => (Z v a).comap f := by
  have n : Neutral (Lin.Sub.map f ⊤ : L.Sub ι) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have e := height_comap f (Sheaf.Core.sheaf X); have x := h.1
  rw [← sheaf_comap f x, height_sheaf (Bdl.comap x), height_sheaf x] at e
  refine ⟨Bdl.comap x, (h.2.add (cost_lengthBound_sat_sub_imAt (.map f ⊤ ⊔ Sheaf.Core.sheaf X))).mono (by linarith [ht_nonneg (isBundle_sat (.map f ⊤ ⊔ Sheaf.Core.sheaf X))])
    fun v _ a _ => (dist_triangle ..).trans (add_le_add (dist_comap_le ..) ?_)⟩
  rw [dist_comm, dist_of_le (Lax.comap_le ..)]; simp [rk_comap, exc, x]

variable {α : Type*} {s : Finset α} {H : α → ℝ} {X : α → L.Sub ι} {Z : α → ∀ (v : L.Place) a, (Loc v a).Sub ι} (h : ∀ i ∈ s, Tracks (H i) (X i) (Z i))
include h

theorem finsetSup : Tracks (∑ i ∈ s, H i) (s.sup X) fun v a => s.sup (Z · v a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using leaf (Bdl.bot (L := L) (ι := ι))
  | cons i s _ ih => simpa only [Finset.sum_cons, Finset.sup_cons] using (h i (by simp)).sup (ih fun j m => h j (by simp [m]))

theorem finsetInf : Tracks (∑ i ∈ s, H i) (s.inf X) fun v a => s.inf (Z · v a) := by
  induction s using Finset.cons_induction with
  | empty => simpa [ht_top] using leaf (Bdl.top (L := L) (ι := ι))
  | cons i s _ ih => simpa only [Finset.sum_cons, Finset.inf_cons] using (h i (by simp)).inf (ih fun j m => h j (by simp [m]))

end Tracks
end GaussianFoundations.Motives
end
end

-- Motives/Reductions/TypicalPlaces.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (locDist placesOver window PrimePlace most likely primesIn SubspaceFamilyCondition)
open Integers.Symmetry (locLoss depth)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {H η c : ℝ} {f g : L.Place → ℝ → ℝ}
  (D : PrimeDivisors L Nat.Primes)

def GaussianFoundations.Motives.Typical (f : L.Place → ℝ → ℝ) : Prop := ∀ ε > 0, ∃ H, HasTotalLengthLeCost H fun v a => f v a - ε

theorem GaussianFoundations.Motives.HasTotalLengthLeCost.typical (h : HasTotalLengthLeCost H f) : Typical f := fun _ p => ⟨H, h.mono le_rfl fun _ _ _ _ => sub_le_self _ p.le⟩

namespace GaussianFoundations.Motives.Typical
end GaussianFoundations.Motives.Typical
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Typical

theorem GaussianFoundations.Motives.Typical.of_approx (h : ∀ ε > 0, ∃ g, Typical g ∧ ∀ v, RegularPlace v → ∀ a > 0, f v a ≤ g v a + ε) : Typical f := fun _ p =>
  let ⟨_, t, l⟩ := h _ (half_pos p); (t _ (half_pos p)).imp fun _ c => c.mono le_rfl fun v r a p => by linarith [l v r a p]

theorem GaussianFoundations.Motives.Typical.mono (h : Typical f) (l : ∀ v, RegularPlace v → ∀ a > 0, g v a ≤ f v a) : Typical g :=
  of_approx fun _ e => ⟨f, h, fun v r a p => by linarith [l v r a p]⟩

protected theorem GaussianFoundations.Motives.Typical.add (h : Typical f) (k : Typical g) : Typical fun v a => f v a + g v a := fun _ p =>
  let ⟨_, h⟩ := h _ (half_pos p); let ⟨_, k⟩ := k _ (half_pos p); ⟨_, (h.add k).mono le_rfl fun _ _ _ _ => by linarith⟩

theorem GaussianFoundations.Motives.Typical.const_mul (h : Typical f) (q : 0 ≤ c) : Typical fun v a => c * f v a := by
  obtain rfl | q := q.eq_or_lt
  · simpa using HasTotalLengthLeCost.zero.typical
  exact fun ε p => let ⟨_, h⟩ := h _ (div_pos p q); ⟨_, (h.const_mul q.le).mono le_rfl (by simp [mul_sub, mul_div_cancel₀ _ q.ne'])⟩

protected theorem GaussianFoundations.Motives.Typical.sum {α : Type*} {s : Finset α} {f : α → L.Place → ℝ → ℝ} (h : ∀ i ∈ s, Typical (f i)) : Typical fun v a => ∑ i ∈ s, f i v a := by
  induction s using Finset.cons_induction with
  | empty => exact HasTotalLengthLeCost.zero.typical
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j m => h j (by simp [m]))

variable (h : Typical f) (e : 0 < η)
include h e

theorem GaussianFoundations.Motives.Typical.exists_summable : ∃ c : Nat.Primes → ℝ, 0 ≤ c ∧ Summable c ∧
    ∀ p, ∀ Δ > 0, placesOver D p {v | ∃ Δ' ≥ Δ, η < f v (Δ' * D.ord p v)} ≤ .ofReal (c p / Δ) := by
  have e' := half_pos e
  obtain ⟨H, h⟩ := h _ e'
  obtain ⟨c, z, b, h⟩ := h.exists_bound D
  refine ⟨_, fun p => div_nonneg (z p) e'.le, (summable_of_sum_le z b).div_const (η / 2), fun p Δ q => ?_⟩
  rw [← ofReal_measureReal, div_div, mul_comm]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).2 (by simpa only [lt_sub_iff_add_lt, add_halves] using h p Δ q.le _ e'.le))

theorem GaussianFoundations.Motives.Typical.eventually_measure_le {ε : ℝ} (q : 0 < ε) : ∀ᶠ Δ in atTop, ∀ p, placesOver D p {v | ∃ Δ' ≥ Δ, η < f v (Δ' * D.ord p v)} ≤ .ofReal ε := by
  obtain ⟨c, z, s, h⟩ := h.exists_summable D e
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((∑' p, c p) / ε)] with Δ k l p
  exact (h p Δ k).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀' k).2 ((s.le_tsum p fun _ _ => z _).trans ((div_le_iff₀ q).1 l))))

theorem GaussianFoundations.Motives.Typical.likely {Δ : ℝ} (q : 0 < Δ) : ∀ᶠ x in likely D, ∀ Δ' ≥ Δ, f x.2 (Δ' * D.ord x.1 x.2) ≤ η := by
  obtain ⟨c, -, s, h⟩ := h.exists_summable D e
  exact Integers.likely_iff.2 (tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal (s.tendsto_cofinite_zero.div_const Δ))
    fun p => le_trans (by simp) (h p Δ q))

theorem GaussianFoundations.Motives.Typical.most {t : ℝ} (q : 0 < t) : ∀ᶠ x in most D, ∀ a ≥ t * depth D x, f x.2 a ≤ η := by
  obtain ⟨c, z, s, h⟩ := h.exists_summable D e
  suffices ∀ᶠ x in Integers.most D, ∀ Δ ≥ t * (Real.log x.1 / x.1), f x.2 (Δ * D.ord x.1 x.2) ≤ η by
    filter_upwards [this, Integers.most_le_likely Integers.likely_order_pos] with x h (p : 0 < D.ord x.1 x.2) a l
    simpa [p.ne'] using h (a / D.ord x.1 x.2) ((le_div_iff₀ p).2 (by rwa [mul_assoc]))
  refine Integers.most_iff.1 fun ℓ => ?_
  have : Tendsto (fun P => ∑ p ∈ primesIn ℓ P, c p / t) atTop (𝓝 0) := fun U u =>
    let ⟨S, h⟩ := (s.div_const t).vanishing u
    (Integers.eventually_primesIn S.eventually_cofinite_notMem ℓ).mono fun _ m => h _ (Finset.disjoint_left.2 m)
  refine tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal this) fun P => ?_
  rw [Integers.window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => div_nonneg (z p) q.le]
  refine Finset.sum_le_sum fun p _ => ?_
  have w := Integers.weight_pos p
  refine (mul_le_mul_right (le_trans (by simp) (h p _ (mul_pos q w))) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul w.le, ← div_div, mul_div_cancel₀ _ w.ne']

end

variable [Locals L] {X Y : L.Sub ι}

theorem GaussianFoundations.Motives.typical_locDist (X Y : L.Sub ι) : Typical fun v a => dist X Y - locDist v a X Y := .of_approx fun ε p => by
  obtain ⟨A, x, d⟩ := Degrees.dense.exists_dist_lt X (ε := ε / 4) (by positivity)
  obtain ⟨B, y, d'⟩ := Degrees.dense.exists_dist_lt Y (ε := ε / 4) (by positivity)
  exact ⟨_, (cost_lengthBound_locDist x y).typical, fun v _ a _ => by linarith [Integers.locDist_le_add v a A B X Y, dist_triangle4 X A B Y, dist_comm X A, dist_comm Y B]⟩

theorem GaussianFoundations.Motives.typical_sup (X Y : L.Sub ι) : Typical fun v a => rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y) :=
  (typical_locDist X Y).mono fun v r a p => by
    change _ ≤ locLoss v a X Y; linarith [r.locLoss_eq p X Y, Integers.Symmetry.locLoss_nonneg v a X Y]

theorem GaussianFoundations.Motives.rk_map_sub_eq (v a) (f : Mat ι κ) (X : L.Sub ι) :
    rk (X.map f) - rk ((redAt v a X).map f) = rk (X ⊔ ker f) - rk (redAt v a X ⊔ redAt v a (ker f)) := by
  rw [← rk_redAt_inf_sub, redAt_comap f Neutral.bot, Lax.map_bot]; linarith [rk_exact f X, rk_exact f (redAt v a X), (redAt v a).rk_eq X]

def GaussianFoundations.Motives.Follows (X : L.Sub ι) (Z : ∀ (v : L.Place) a, (Loc v a).Sub ι) : Prop := Typical fun v a => dist (Z v a) (redAt v a X)

namespace GaussianFoundations.Motives.Follows
end GaussianFoundations.Motives.Follows
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Follows
variable {Z Z' : ∀ (v : L.Place) a, (Loc v a).Sub ι}

theorem GaussianFoundations.Motives.Tracks.follows (h : Tracks H X Z) : Follows X Z := h.hasTotalLengthLeCost_dist_of_tracks.typical
theorem GaussianFoundations.Motives.Follows.leaf (X : L.Sub ι) : Follows X fun v a => redAt v a X := by simpa [Follows] using HasTotalLengthLeCost.zero.typical

theorem GaussianFoundations.Motives.Follows.sup (h : Follows X Z) (k : Follows Y Z') : Follows (X ⊔ Y) fun v a => Z v a ⊔ Z' v a :=
  ((h.add k).add (typical_sup X Y)).mono fun _ _ _ _ => dist_sup_redAt ..

theorem GaussianFoundations.Motives.Follows.inf (h : Follows X Z) (k : Follows Y Z') : Follows (X ⊓ Y) fun v a => Z v a ⊓ Z' v a :=
  ((h.add k).add (typical_sup X Y)).mono fun _ _ _ _ => dist_inf_redAt ..

theorem GaussianFoundations.Motives.Follows.map (h : Follows X Z) (f : Mat ι κ) : Follows (X.map f) fun v a => (Z v a).map f :=
  (h.add (typical_sup X (ker f))).mono fun _ _ _ _ =>
    (dist_triangle ..).trans (add_le_add (dist_map_le ..) (by rw [dist_of_le (Lax.map_le ..), Spec.rk_eq, rk_map_sub_eq]))

theorem GaussianFoundations.Motives.Follows.prod {Y : L.Sub κ} {Z'} (h : Follows X Z) (k : Follows Y Z') : Follows (X.prod Y) fun v a => (Z v a).prod (Z' v a) := (h.add k).mono (by simp)

variable {α : Type*} {s : Finset α} {X : α → L.Sub ι} {Z : α → ∀ (v : L.Place) a, (Loc v a).Sub ι} (h : ∀ i ∈ s, Follows (X i) (Z i))
include h

theorem GaussianFoundations.Motives.Follows.finsetSup : Follows (s.sup X) fun v a => s.sup (Z · v a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using leaf (⊥ : L.Sub ι)
  | cons i s _ ih => simpa only [Finset.sup_cons] using (h i (by simp)).sup (ih fun j m => h j (by simp [m]))

theorem GaussianFoundations.Motives.Follows.finsetInf : Follows (s.inf X) fun v a => s.inf (Z · v a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using leaf (⊤ : L.Sub ι)
  | cons i s _ ih => simpa only [Finset.inf_cons] using (h i (by simp)).inf (ih fun j m => h j (by simp [m]))

end

theorem GaussianFoundations.Motives.tendsto_sup_low {Z : Flow} {A B : Z → L.Sub ι} (a : UniformContinuous A) (b : UniformContinuous B) (ca : SubspaceFamilyCondition A) (cb : SubspaceFamilyCondition B)
    (θ : Integers.Classes D Z) {h : ℝ} (p : 0 < h) (z) : Tendsto (fun x => let u := z * (θ.cls x)⁻¹
      rk (A u ⊔ B u) - rk (redAt x.2 (h * depth D x) (A u) ⊔ redAt x.2 (h * depth D x) (B u))) (most D) (𝓝 0) := by
  have u : UniformContinuous fun z => (A z).prod (B z) := by
    rw [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero] at a b ⊢; simpa using a.add b
  have c : SubspaceFamilyCondition fun z => (A z).prod (B z) := fun ε e => by
    obtain ⟨C, h⟩ := ca _ (half_pos e); obtain ⟨C', h'⟩ := cb _ (half_pos e)
    refine ⟨C + C', fun z => ?_⟩
    obtain ⟨X, x, d, l⟩ := h z; obtain ⟨Y, y, d', l'⟩ := h' z
    exact ⟨_, Bdl.prod x y, by rw [dist_prod]; linarith, by linarith [ht_prod x y]⟩
  refine (zero_div (2 : ℝ) ▸ (Integers.Symmetry.tendsto_loss_low D (K := Lin.Sub.ker (Mat.fst + Mat.snd : Mat (ι ⊕ ι) ι)) u c p (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) θ z).div_const 2).congr' ?_
  filter_upwards [Integers.most_le_likely (Integers.likely_of_ae (Q := fun x => LiesOver D x.1 x.2) (.of_forall (ae_liesOver D))),
    Integers.Symmetry.most_depth_pos D] with x (o : LiesOver D x.1 x.2) q
  rw [o.regular.locLoss_eq (mul_pos p q), ← rk_map_sub_eq]; simp [← Lin.Sub.sup_eq_map]

end
end
end

-- Motives/Ramps/Limit.lean
section
noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology

theorem unit_pos (a : ℝ) : 0 < unit a := by unfold unit; split_ifs <;> simp [*]
theorem unit_eq {a : ℝ} (h : 0 < a) : unit a = a := by simp [unit, h]
theorem measurable_unit : Measurable unit := .ite measurableSet_Ioi measurable_id measurable_const

theorem exists_limit {f : ℝ → ℝ} (h : ∀ ε > 0, ∃ c, ∀ᶠ N in atTop, |f N - c| < ε) : ∃ c, Tendsto f atTop (𝓝 c) :=
  cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff'.2 fun ε p => by
    obtain ⟨c, h⟩ := h _ (half_pos p)
    exact (eventually_atTop.1 h).imp fun M h N l => by have := h M le_rfl; have := h N l; rw [Real.dist_eq]; grind

theorem exists_limit_of_approx {f e : ℝ → ℝ} {g : ℝ → ℝ → ℝ} (h : ∀ R > 0, ∃ c, Tendsto (g R) atTop (𝓝 c))
    (l : ∀ R, ∀ N > 0, |g R N - f N| ≤ e R) (t : Tendsto e atTop (𝓝 0)) : ∃ c, Tendsto f atTop (𝓝 c) := exists_limit fun ε p => by
  obtain ⟨R, q, s⟩ := ((eventually_gt_atTop 0).and (t.eventually_lt_const (half_pos p))).exists
  refine (h R q).imp fun c k => ?_
  filter_upwards [k (Metric.ball_mem_nhds c (half_pos p)), eventually_gt_atTop 0] with N (k : |g R N - c| < _) n
  refine lt_of_le_of_lt (abs_sub_le (f N) (g R N) c) ?_
  rw [abs_sub_comm (f N)]
  exact (add_lt_add ((l R N n).trans_lt s) k).trans_eq (add_halves ε)

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (y z : Flag α) {R : ℝ}

abbrev clip (R : ℝ) : Flag α := (y.comp _ (.min R)).comp _ (.max (-R))

theorem lawSupportedIn_clip₂ (p : 0 < R) : (clip y R).LawSupportedIn (Icc (-R) R) := by
  rw [clip, comp_comp]; exact lawSupportedIn_comp _ _ measurableSet_Icc fun x => by grind

theorem tendsto_dist_clip : Tendsto (fun R => dist (clip y R) y) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 (converges_cut y).tendsto

theorem l2Dist_truncation_le (p : 0 < R) : d2 (clip y R) y ≤ √(y.sqTail (R ^ 2)) := Real.le_sqrt_of_sq_le <| by
  rw [clip, comp_comp, d2_comp_sq]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_sqTail ..) (.of_forall fun x => ?_)
  simp only [max_def, min_def]; split_ifs <;> nlinarith

theorem dist_truncation_le₃ : dist (clip y R) (clip z R) ≤ dist y z := by
  simp only [clip, comp_comp, dist_def]
  rw [integral_joint_comp _ _ _ _ _]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((memLp_sub y z).integrable one_le_two).abs (.of_forall fun x => by dsimp; grind)

theorem d2_sq_eq_excess : IntegrableOn (fun c => excess y z c + excess z y c) (Ioi 0) ∧ d2 y z ^ 2 = 2 * ∫ c in Ioi 0, (excess y z c + excess z y c) := by
  simpa only [excess, integral_swap y z, d2_sq_eq_integral, neg_sub] using integral_sq_eq (by fun_prop) (memLp_sub y z)

end

variable {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) (a : ℝ) (y y' z : L.SubspaceFlag)

theorem tendsto_rampDist₁ : Tendsto (fun N => dist (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)) atTop (𝓝 (rampDist₁ v a y z)) := by
  unfold rampDist₁
  exact tendsto_nhds_limUnder <| exists_limit_of_approx
    (fun R p => ⟨_, (isLattice_ramp_of_lawSupportedIn v (unit_pos a) p (lawSupportedIn_clip₂ y p)).tendsto_dist (isLattice_ramp_of_lawSupportedIn v (unit_pos a) p (lawSupportedIn_clip₂ z p))⟩)
    (fun R N _ => (dist_dist_dist_le ..).trans (add_le_add (dist_ramp_ramp_le ..) (dist_ramp_ramp_le ..)))
    (by simpa using (tendsto_dist_clip y).add (tendsto_dist_clip z))

def rampExcess (c : ℝ) : ℝ := (rampDist₁ v a (y.shift (-c)) z + y.mean - z.mean - c) / 2

theorem tendsto_rampExcess (c) : Tendsto (fun N => excess (rampFlag v N (unit a) y) (rampFlag v N (unit a) z) c) atTop (𝓝 (rampExcess v a y z c)) :=
  (((((tendsto_rampDist₁ v a _ z).add_const _).sub_const _).sub_const c).div_const 2).congr' <|
    (eventually_gt_atTop 0).mono fun N p => by simp [excess_eq, mean_ramp_eq_mean p (unit_pos a)]

theorem tendsto_rampDist : Tendsto (fun N => d2 (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)) atTop (𝓝 (rampDist v a y z)) := by
  have := tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun N => (d2_sq_eq_excess (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)).1.1)
    (.of_forall fun N => .of_forall fun c => (abs_of_nonneg (add_nonneg (by simp) (by simp))).trans_le (add_le_add (excess_ramp_ramp_le ..) (excess_ramp_ramp_le ..)))
    (d2_sq_eq_excess y z).1 (.of_forall fun c => (tendsto_rampExcess v a y z c).add (tendsto_rampExcess v a z y c))
  unfold rampDist
  exact tendsto_nhds_limUnder ⟨_, (this.const_mul 2).sqrt.congr fun N => by rw [← (d2_sq_eq_excess ..).2, Real.sqrt_sq (by simp)]⟩

variable {v a z} in
theorem IsLattice.exists_pair {B b : ℝ} {u : ∀ N, (Loc v N).SubspaceFlag} (h : IsLattice a B u) (p : 0 ≤ b) (s : z.LawSupportedIn (Icc (-b) b)) :
    ∃ c, Tendsto (fun N => pair (u N) (hat v N z)) atTop (𝓝 c) := exists_limit fun ε e => by
  have t := ((tendsto_id.const_div_atTop (16 * a * B ^ 2)).const_mul (4 * b)).eventually_lt_const ((mul_zero _).trans_lt (half_pos e))
  obtain ⟨M, k, l⟩ := (t.and (eventually_ge_atTop (2 * a * B))).exists
  exact ⟨_, (t.and (eventually_ge_atTop _)).mono fun N n => (h.abs_pair_sub n.2 l p s).trans_lt (by have := n.1; dsimp at k this; linarith)⟩

theorem d2_mid_base (N) : d2 (mid (rampFlag v N a y) (rampFlag v N a y')) (base v N a) ≤ (‖y‖ + ‖y'‖) / 2 := by
  simpa using d2_mid_mid_le (rampFlag v N a y) (rampFlag v N a y') (base v N a) (base v N a)

theorem tendsto_midRampPairing :
    Tendsto (fun N => pair (mid (rampFlag v N (unit a) y) (rampFlag v N (unit a) y')) (hat v N z)) atTop (𝓝 (midRampPairing v a y y' z)) := by
  unfold midRampPairing
  refine tendsto_nhds_limUnder <| exists_limit_of_approx
    (e := fun R => (d2 (clip y R) y + d2 (clip y' R) y') / 2 * ‖clip z R‖ + (‖y‖ + ‖y'‖) / 2 * d2 (clip z R) z)
    (fun R p => (isLattice_mid v (unit_pos a) p le_rfl (lawSupportedIn_clip₂ y p) (lawSupportedIn_clip₂ y' p)).exists_pair p.le (lawSupportedIn_clip₂ z p))
    (fun R N p => ?_) (by simpa using (((Tendsto.add (converges_cut y) (converges_cut y')).div_const 2).mul
      (converges_cut z).norm).add (Tendsto.const_mul ((‖y‖ + ‖y'‖) / 2) (converges_cut z)))
  refine (abs_sub_le _ (pair (mid (rampFlag v N (unit a) y) (rampFlag v N (unit a) y')) (hat v N (clip z R))) _).trans (add_le_add ?_ ?_)
  · grw [Flag.abs_pair_sub_le, norm_hat, d2_mid_mid_le, d2_ramp_ramp_le, d2_ramp_ramp_le] <;> simp
  · grw [abs_pair_hat_sub p (unit_pos a), d2_mid_base]; simp

theorem tendsto_rampPairing : Tendsto (fun N => pair (rampFlag v N (unit a) y) (hat v N z)) atTop (𝓝 (response v a y z)) := by
  unfold response; exact tendsto_nhds_limUnder ⟨_, by simpa only [mid_self] using tendsto_midRampPairing v a y y z⟩

variable {a y y' z} {B b N : ℝ}

theorem le_ramp_iff_forall_le_sup {A : (Loc v N).Sub Unit} {t} : A ≤ rampFlag v N a y t ↔ ∀ τ, A ≤ redAt v N (y τ) ⊔ base v N a (t - τ) := by
  rw [rampFlag, add_comm]; exact ⟨fun h τ => h.trans (add_le_sup (hat v N y) _ (by simp)), fun h => le_glb fun τ => h τ⟩

theorem redAt_inf_base_le_ramp (t τ) : redAt v N (y τ) ⊓ base v N a (t - τ) ≤ rampFlag v N a y t := by
  rw [rampFlag, add_comm]; exact inf_le_add (hat v N y) _ (by simp)

theorem response_ind_eq_lenIn_ramp (q : 0 < a) (p : 0 < B) (h : y.LawSupportedIn (Icc (-B) B)) (X) : response v a y (ind X) = lenIn B (rampFlag v (2 * a * B) a y 0) X :=
  tendsto_nhds_unique (by simpa [unit_eq q] using tendsto_rampPairing v a y (ind X)) ((isLattice_ramp_of_lawSupportedIn v q p h).tendsto_meanOn X)

theorem midRampPairing_ind_eq (q : 0 < a) (p : 0 < b) (l : 3 * b ≤ B) (h : y.LawSupportedIn (Icc (-b) b)) (k : y'.LawSupportedIn (Icc (-b) b)) (X) :
    midRampPairing v a y y' (ind X) = lenIn B (mid (rampFlag v (2 * a * B) a y) (rampFlag v (2 * a * B) a y') 0) X :=
  tendsto_nhds_unique (by simpa [unit_eq q] using tendsto_midRampPairing v a y y' (ind X)) ((isLattice_mid v q p l h k).tendsto_meanOn X)

theorem rampDist₁_eq (q : 0 < a) (p : 0 < B) (h : y.LawSupportedIn (Icc (-B) B)) (k : z.LawSupportedIn (Icc (-B) B)) :
    rampDist₁ v a y z = 2 * B * dist (rampFlag v (2 * a * B) a y 0) (rampFlag v (2 * a * B) a z 0) := by
  have s := tendsto_rampDist₁ v a y z
  have t := (isLattice_ramp_of_lawSupportedIn v q p h).tendsto_dist (isLattice_ramp_of_lawSupportedIn v q p k)
  rw [unit_eq q] at s
  exact tendsto_nhds_unique s t

theorem abs_sub_midRampPairing (q : 0 < a) (p : 0 < b) (h : y.LawSupportedIn (Icc (-b) b)) (k : y'.LawSupportedIn (Icc (-b) b)) (s : z.LawSupportedIn (Icc (-b) b))
    (l : 6 * a * b ≤ N) : |pair (mid (rampFlag v N a y) (rampFlag v N a y')) (hat v N z) - midRampPairing v a y y' z| ≤ 576 * a * b ^ 3 / N := by
  have t := tendsto_midRampPairing v a y y' z
  rw [unit_eq q] at t
  exact (le_of_tendsto_of_tendsto (t.const_sub _).abs (((tendsto_id.const_div_atTop _).const_add _).const_mul _) <|
    (eventually_ge_atTop _).mono fun M m => (isLattice_mid v q p le_rfl h k).abs_pair_sub (N := N) (by linarith) m p.le s).trans_eq (by ring)

end GaussianFoundations.Motives.RampLaws
end
end

-- PlanarCrossing/Main.lean
section
namespace GaussianFoundations.Seed

theorem claim : Claim :=
  Round.claim_of
    (Round.roundClaim treesClaim (Cut.cutClaim labelledPlaneGraphStatement_holds Division.divisionClaim Draw.contract) Draw.draw)
    (Circ.machineClaim Draw.draw) sortClaim packClaim universalClaim (Narrow.narrow surfaceClaim Division.piecesClaim)

end GaussianFoundations.Seed
end

