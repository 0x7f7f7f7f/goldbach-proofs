import Conjectures.Bsd.PortErStripZeroFree.L105
import Conjectures.Bsd.PortErStripZeroFree.L107

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Values/Invariance/Formula.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Alike
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Marks (Term Kind midTerm shares)
variable {I α : Type*} {Q : I → Prop} {E : Term I}

def All (Q : I → Prop) : Term I → Prop
  | .leaf i => Q i
  | .sup s t | .inf s t => All Q s ∧ All Q t

theorem All.eval_eq [Lattice α] {x y : I → α} (h : All Q E) (k : ∀ i, Q i → x i = y i) : E.eval x = E.eval y := by
  induction E with
  | leaf i => exact k i h
  | sup s t a b | inf s t a b => simp only [Term.eval, a h.1, b h.2]

theorem All.sum_le {f : I → ℝ} {c : ℝ} (h : All (f · ≤ c) E) : E.sum f ≤ E.size * c := by
  induction E with
  | leaf i => simpa [All] using h
  | sup s t a b | inf s t a b => simp only [Term.sum, Term.size]; linarith [a h.1, b h.2]

theorem All.imp {Q' : I → Prop} (h : All Q E) (k : ∀ i, Q i → Q' i) : All Q' E := by
  induction E with
  | leaf i => exact k i h
  | sup s t a b | inf s t a b => exact ⟨a h.1, b h.2⟩

theorem nearly_all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Q : I → Ω → Prop} {e : ℝ} (h : ∀ i, Nearly μ e (Q i))
    (E : Term I) : Nearly μ (E.size * e) fun x => All (Q · x) E := by
  induction E with
  | leaf i => exact (h i).le (by simp)
  | sup s t a b | inf s t a b => exact (a.and b).le (add_mul ..).ge

@[simp] def inputs (a b c d : ℕ → α) : Kind × ℕ → α
  | (.lower, k) => a k
  | (.upper, k) => b k
  | (.test, k) => c k
  | (.twist, k) => d k

def part (N τ : ℝ) : ℝ := min 1 (max 0 ((τ + N) / (2 * N)))

theorem part_mem (N τ : ℝ) {h : ℝ} (p : 0 ≤ h) : part N τ * h ∈ Icc 0 h :=
  ⟨by unfold part; positivity, mul_le_of_le_one_left p (min_le_left ..)⟩

def IsGrid (N : ℝ) (τ : ℕ → ℝ) : Prop := ∀ k : ℕ, τ k ∈ Icc (-2 * N - (N ^ 3)⁻¹ + k * (N ^ 3)⁻¹) (-2 * N + k * (N ^ 3)⁻¹)

def pairs (N : ℕ) : Finset (ℕ × ℕ) := .range (N ^ 5) ×ˢ .range (N ^ 5)

theorem card_pairs (N : ℕ) : ((pairs N).card : ℝ) = N ^ 10 := by simp [pairs, ← pow_add]

def total (N : ℕ) (a : ℕ × ℕ → ℝ) : ℝ := ((N : ℝ) ^ 3)⁻¹ ^ 2 * ∑ i ∈ pairs N, a i

def combine (N : ℕ) (a : ℕ × ℕ → ℝ) : ℝ := (total N a - 2 * N * (8 * N - 3 * ((N : ℝ) ^ 3)⁻¹)) / 2

structure Sizes (M : ℝ) (N : ℕ) : Prop where
  one_le : 1 ≤ M
  le : 288 * M ^ 4 ≤ N

namespace Sizes
variable {M : ℝ} {N : ℕ} (s : Sizes M N)
include s

theorem pos : 0 < M := one_pos.trans_le s.one_le
theorem mul_le : 288 * M ≤ N := by linarith [s.le, le_self_pow₀ s.one_le four_ne_zero]
theorem big : (288 : ℝ) ≤ N := by linarith [s.mul_le, s.one_le]
theorem le' : M ≤ N := by linarith [s.mul_le, s.one_le]
theorem pos' : (0 : ℝ) < N := s.pos.trans_le s.le'
theorem gap (m n : ℕ) (l : m < n := by norm_num) : 288 * (N : ℝ) ^ m ≤ N ^ n := by
  grw [s.big, ← pow_succ']; exact pow_le_pow_right₀ (s.one_le.trans s.le') l

theorem total_sub {a b : ℕ × ℕ → ℝ} (h : ∀ i ∈ pairs N, |a i - b i| ≤ ((N : ℝ) ^ 11)⁻¹) : |total N a - total N b| ≤ M⁻¹ := by
  have := s.pos; have := s.pos'
  grw [total, total, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_sq, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ _ h, nsmul_eq_mul,
    card_pairs, s.le']
  field_simp; linarith [s.gap 0 6]

theorem all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {Q : ℕ × ℕ → Ω → Prop}
    (h : ∀ i ∈ pairs N, Nearly μ ((N : ℝ) ^ 11)⁻¹ (Q i)) : Nearly μ M⁻¹ fun x => ∀ i ∈ pairs N, Q i x :=
  (Nearly.all _ h).le (by have := s.pos; have := s.pos'; grw [card_pairs, s.le']; field_simp; rfl)

theorem size_le {i} (m : i ∈ pairs N) : (midTerm i).size ≤ N ^ 11 :=
  (Marks.size_midTerm (Finset.mem_range.1 (Finset.mem_product.1 m).1)).trans (by push_cast; linarith [s.gap 10 11, s.gap 0 10])

variable {L : Lin} [World L] {τ : ℕ → ℝ} {x y z : L.SubspaceFlag} (g : IsGrid N τ) (sy : y.LawSupportedIn (Icc (-M) M)) (my : y.mean = 0)
  (sz : z.LawSupportedIn (Icc (-M) M)) (mz : z.mean = 0)
include g sy my sz mz

theorem read_pair : |pair y z + 4 * N ^ 2 - total N fun i => rk (y (τ i.1) ⊓ z (τ i.2))| ≤ M⁻¹ := by
  have := s.pos; have := s.pos'
  have l : Icc (-M) M ⊆ Icc (-2 * N) (-2 * N + (N ^ 5 : ℕ) * ((N : ℝ) ^ 3)⁻¹) :=
    Icc_subset_Icc (by linarith [s.le']) (by push_cast; field_simp; nlinarith [s.le', s.big])
  have k := (Marks.rounds_of_mem g y).pair (by simp) (Marks.rounds_of_mem g z) (by positivity) (by positivity) (by positivity) (sy.mono l) (sz.mono l) my mz
  have : 4 * ((N : ℝ) ^ 3)⁻¹ ^ 2 + 8 * N * ((N : ℝ) ^ 3)⁻¹ ≤ M⁻¹ := by grw [s.le']; field_simp; linarith [s.gap 0 5, s.gap 4 5]
  rw [abs_le, total, pairs]; constructor <;> linarith [k.1, k.2, inv_pos.2 s.pos]

variable [Sheaves L] [Places L]

theorem read_mid (sx : x.LawSupportedIn (Icc (-M) M)) (mx : x.mean = 0) (v : L.Place) {a b : ℝ} (p : 0 < a) (e : b = 2 * N * a) :
    |midRampPairing v a y z x - combine N fun i => rk ((midTerm i).eval (inputs (fun k => redAt v b (y (τ k))) (fun k => redAt v b (z (τ k)))
      (fun k => redAt v b (x (τ k))) fun k => twistAt v b (part N (τ k) * b)))| ≤ 2 * M⁻¹ := by
  have := s.pos; have := s.pos'; have q : 0 < b := by rw [e]; positivity
  have one := (RampLaws.abs_sub_midRampPairing (v := v) (N := b) p s.pos sy sz sx (by rw [e]; field_simp; linarith [s.mul_le])).trans (c := M⁻¹)
    (by rw [e]; field_simp; linarith [s.le])
  rw [mid, pair_smul_left _ _ (by norm_num), RampLaws.rampFlag, RampLaws.rampFlag, add_comm (RampLaws.base ..), add_comm (RampLaws.base ..)] at one
  have hat {y : L.SubspaceFlag} (k : y.LawSupportedIn (Icc (-M) M)) := (k.map (redMap v b)).mono (Icc_subset_Icc (neg_le_neg s.le') s.le')
  have two := (Marks.pair_mid_le (n := N ^ 5) (δ := ((N : ℝ) ^ 3)⁻¹) (N := N) (x := inputs (fun k => redAt v b (y (τ k))) (fun k => redAt v b (z (τ k)))
      (fun k => redAt v b (x (τ k))) fun k => twistAt v b (part N (τ k) * b))
    (f := fun | .lower => RampLaws.hat v b y | .upper => RampLaws.hat v b z | .test => RampLaws.hat v b x | .twist => RampLaws.base v b a)
    (by simp) (by positivity) (by field_simp; linarith [s.gap 0 4]) (by push_cast; field_simp; linarith [s.big])
    (by rintro (_ | _ | _ | _); exacts [hat sy, hat sz, hat sx, by convert RampLaws.lawSupportedIn_base q p using 3 <;> rw [e] <;> field_simp])
    (by rintro (_ | _ | _ | _) <;> simp [(isSpec_redMap _ _).mean, mx, my, mz, RampLaws.mean_base q p]) (by
      rintro (_ | _ | _ | _)
      iterate 3 exact Marks.rounds_of_mem g _
      convert Marks.rounds_of_mem g (RampLaws.base v b a) using 2 with k
      rw [RampLaws.base_apply q p, ← twistAt_clamp q, inputs, part, min_mul_of_nonneg _ _ q.le, max_mul_of_nonneg _ _ q.le, one_mul, zero_mul]
      congr 3; rw [e]; field_simp)).trans (c := M⁻¹) (by grw [s.le']; field_simp; linarith [s.big])
  rw [combine, total, pairs]; rw [abs_le] at one two ⊢; constructor <;> linarith [inv_pos.2 s.pos]

end Sizes

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h P : ℝ} {z : Z}

theorem same {x : I → L.Sub Unit} {U : ∀ ω, I → A.Red h z ω} (a : A.Allows h (Z.pos z) P) (m : All (fun i => A.Matches h z P (x i) (U · i)) E)
    (n : E.size ≤ A.R) : Nearly (window D 1 P) (6 * E.size ^ 2 * A.ε) fun ω => |shares (A.K h z) x E - rk (E.eval (U ω))| ≤ 12 * E.size ^ 2 * A.ε := by
  have this (i) : ∃ X V, A.Matches h z P X V ∧ (A.Matches h z P (x i) (U · i) → x i = X ∧ ∀ ω, U ω i = V ω) := by
    by_cases k : A.Matches h z P (x i) (U · i)
    exacts [⟨_, _, k, by simp⟩, ⟨_, _, a.average z 0, (absurd · k)⟩]
  choose X V k e using this
  refine (Stage.Matches.same a k E n).imp fun ω l => ?_
  rwa [shares, m.eval_eq (y := (X · ⊔ A.K h z)) fun i q => by rw [(e i q).1], m.eval_eq fun i q => (e i q).2 ω]

end GaussianFoundations.SlidingFunctions.Cells.Alike
end
end

-- SlidingFunctions/Values/Crossing/Defect.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Crossing
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window)
open Marks (MeanLE Term)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h a ξ d P : ℝ} {n : ℕ} {z : Z}
  {v : L.Place} {X y : L.Sub Unit}

variable (D) in
def defect (Y : Z → L.SubspaceFlag) (θ : PrimePlace L → Z) (μ : Measure (PrimePlace L)) (h t ξ : ℝ) : ℝ :=
  ∫ z in unitBand Z ξ, ∫ ω, flagDist ω.2 (D.thick h (Z.pos z - t) ω) (Y z) (Y (z * θ ω)) ∂μ

variable (A) in
structure Grid (n : ℕ) where
  (τ r : ℕ → ℝ)
  X : ℕ → L.Sub Unit
  big : (100 : ℝ) ≤ n
  small : A.ε ≤ ((n : ℝ) ^ 2)⁻¹
  mem (k : ℕ) : τ k ∈ Icc (-A.b - 2 * A.b / n + k * (2 * A.b / n)) (-A.b + k * (2 * A.b / n))
  level (k) : A.Level (τ k) (r k) (X k)

theorem exists_grid (l : A.HasLevels) (big : (100 : ℝ) ≤ n) (small : A.ε ≤ ((n : ℝ) ^ 2)⁻¹) : Nonempty (Grid A n) :=
  have : (0 : ℝ) < n := by linarith
  let ⟨τ, r, X, a, b⟩ := l.grid (δ := 2 * A.b / n) (by grw [small, ← A.one_le_b]; field_simp; linarith) (-A.b)
  ⟨τ, r, X, big, small, a, b⟩

theorem flagDist_le (A : Stage D Z) (v a z z') : flagDist v a (A.Y z) (A.Y z') ≤ 2 * A.b :=
  (flagDist_le_dist ..).trans <| (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const (2 * A.b)) (by
    filter_upwards [ae_fst _ _ (A.cellLawSupportedInIcc z), ae_snd _ _ (A.cellLawSupportedInIcc z')] with x a b; grind)).trans (by simp)

variable (A) in
def surplus (h : ℝ) (z : Z) (X y : L.Sub Unit) : ℝ := share (A.K h z) (X ⊔ y) - rk y

theorem exc_sup_eq_mul_surplus (p : 0 < h) (l : h ≤ A.R) (o : On A.S y) : exc X (y ⊔ A.K h z) = h * A.μ * surplus A h z X y := by
  have := A.μ_pos
  rw [surplus, ← A.share_on (z := z) p l o]; simp only [share, exc, sup_assoc, A.rk_K p.le l, sub_sub_cancel]; field_simp; ring

def both : Term Bool := .sup (.leaf true) (.leaf false)

@[simp] theorem size_both : both.size = 2 := one_add_one_eq_two

theorem shares_both (N : L.Sub Unit) : Marks.shares N (cond · X y) both = share N (X ⊔ y) := by
  simp only [shares_eq, both, Term.eval, cond, ← sup_sup_distrib_right, share_sup_self]

theorem surplus_le {U} (a : A.Allows h (Z.pos z) P) (m : A.Maps h z P X U) (τ) :
    Nearly (window D 1 P) (6 * A.ε) fun ω => surplus A h z X (A.Y z τ) ≤ exc (U ω) (A.red h z ω (A.Y z τ)) + 24 * A.ε :=
  (Maps.le_rk (x := (cond · X (A.Y z τ))) (U := (cond · U (A.red h z · (A.Y z τ)))) a (Bool.rec (a.average z τ).1 m) both (by simp; linarith [A.big])).mono
    (by norm_num) fun ω k => by rw [shares_both, size_both] at k; simp only [both, Term.eval, cond] at k; rw [surplus, exc, Spec.rk_eq]; linarith

theorem le_surplus {U} (a : A.Allows h (Z.pos z) P) (m : A.Matches h z P X U) (τ) :
    Nearly (window D 1 P) (24 * A.ε) fun ω => exc (U ω) (A.red h z ω (A.Y z τ)) ≤ surplus A h z X (A.Y z τ) + 48 * A.ε :=
  (Matches.same (x := (cond · X (A.Y z τ))) (U := (cond · U (A.red h z · (A.Y z τ)))) a (Bool.rec (a.average z τ) m) both (by simp; linarith [A.big])).mono
    (by norm_num) fun ω k => by rw [shares_both, size_both] at k; simp only [both, Term.eval, cond] at k; rw [surplus, exc, Spec.rk_eq]; linarith [(abs_le.1 k).1]

namespace Grid
variable (G : Grid A n)
include G

theorem pos : (0 : ℝ) < n := by linarith [G.big]

theorem flagDist_near (r : RegularPlace v) (p : 0 < a) (z z') : |flagDist v a (A.Y z) (A.Y z') -
    4 * (A.b / n) * ∑ i ∈ .range n, exc (redAt v a (A.Y z (G.τ i))) (redAt v a (A.Y z' (G.τ i)))| ≤ 8 * (A.b / n) := by
  have := G.pos; have := A.b_pos
  have s (z) : (RampLaws.hat v a (A.Y z)).LawSupportedIn (Icc (-A.b) (-A.b + n * (2 * A.b / n))) := by convert (A.cellLawSupportedInIcc z).map _ using 2; field_simp; ring
  have := Marks.Rounds.dist (by simp) (Marks.rounds_of_mem G.mem _) (Marks.rounds_of_mem G.mem _) (by positivity) (s z) (s z') (by simp [A.mean_Y])
  simp only [← r.flagDist_eq p, Flag.map_apply, redMap_apply] at this
  have e (s : ℝ) : 4 * (A.b / n) * s = 2 * (2 * A.b / n * s) := by ring
  rw [e]; exact this.trans_eq (by ring)

theorem mean_surplus {F : ℕ → ℝ} {Ξ : ℕ → L.Sub Unit} (low : ∀ i, A.Low (F i) (G.τ i) (Ξ i)) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R⁻¹ ≤ exp ξ)
    (k : ∃ᶠ P in atTop, defect D A.Y A.C.frob (window D 1 P) h A.t ξ ≤ d) :
    MeanLE (onBand Z ξ) (d / 3 + 5 * (A.b / n)) fun z => A.b / n * ∑ i ∈ .range n, surplus A h z (Ξ i) (A.Y z (G.τ i)) := by
  obtain ⟨P, k, far, beyond⟩ := (k.and_eventually ((tendsto_exp_atTop.eventually_ge_atTop (A.R ^ 20)).and
    ((Finset.range n).eventually_all.2 fun i _ => eventually_ge_atTop (F i - ξ)))).exists
  have a : A.Allows h ξ P := ⟨m, f, far⟩
  have pn := G.pos; have := A.b_pos; have := A.C.measurable_frob; have := A.ε_pos
  have few : n * A.ε ≤ 1 / 100 := by grw [G.small]; field_simp; exact G.big
  have unit : n * (24 * A.ε) ≤ 1 := by linarith
  let g z := ∫ ω, flagDist ω.2 (D.thick h (Z.pos z - A.t) ω) (A.Y z) (A.Y (z * A.C.frob ω)) ∂window D 1 P
  have bg : BddReal fun x : Z × PrimePlace L => flagDist x.2.2 (D.thick h (Z.pos x.1 - A.t) x.2) (A.Y x.1) (A.Y (x.1 * A.C.frob x.2)) :=
    (A.bddFlags_Y.comp measurable_fst).flagDist (A.bddFlags_Y.comp (measurable_fst.mul (A.C.measurable_frob.comp measurable_snd))) (measurable_snd.comp measurable_snd)
      (measurable_thick_comp (D := D) (measurable_const (a := h)) ((Z.measurable_pos.comp measurable_fst).sub_const A.t) measurable_snd)
  have bg' : BddReal g := BddReal.integral (f := fun z ω => flagDist ω.2 (D.thick h (Z.pos z - A.t) ω) (A.Y z) (A.Y (z * A.C.frob ω))) bg
  have g₀ (z) : 0 ≤ g z := integral_nonneg fun _ => flagDist_nonneg ..
  suffices s : Nearly (onBand Z ξ) (n * (2 * A.ε)) fun z => A.b / n * ∑ i ∈ .range n, surplus A h z (Ξ i) (A.Y z (G.τ i)) ≤ g z / 3 + 3 * (A.b / n) by
    obtain ⟨S, m, l, s⟩ := s.exists_set
    refine (((((MeanLE.of (f := g) bg'.integrable).le k).div zero_le_three).add (.const _ (3 * (A.b / n)))).add
      (.of ((integrable_const A.b).indicator m))).mono ?_ (.of_forall fun z => ?_)
    · grw [integral_indicator_const _ m, smul_eq_mul, l, G.small, probReal_univ]; field_simp; linarith
    by_cases e : z ∈ S
    · grw [Finset.sum_le_card_nsmul _ (fun i => surplus A h z (Ξ i) (A.Y z (G.τ i))) 1 fun _ _ => (sub_le_self _ (rk_nonneg _)).trans (share_le_one ..)]
      have := g₀ z; simp [e, pn.ne']; positivity
    · simpa [e] using s z e
  refine (Nearly.all _ fun i m => (low i).maps a (sub_le_iff_le_add'.1 (beyond i m))).mono_ae (by simp) (a.ae.mono fun z a m => ?_)
  set x := A.b / n * ∑ i ∈ .range n, surplus A h z (Ξ i) (A.Y z (G.τ i))
  obtain l | l := le_total x (3 * (A.b / n))
  · linarith [g₀ z]
  have s := (Nearly.all _ fun i k => surplus_le a (m i k 1 (one_mem _)) (G.τ i)).mono_ae (η := 1 / 10) (by simp; linarith)
    (Q := fun ω => 4 * (x - 3 * (A.b / n)) - flagDist ω.2 (D.thick h (Z.pos z - A.t) ω) (A.Y z) (A.Y (z * A.C.frob ω)) ≤ 0) (Marks.ae_lies.mono fun ω o k => by
      replace k := Finset.sum_le_sum k
      simp only [one_smul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at k
      have e := (abs_le.1 (G.flagDist_near o.regular (Marks.thick_pos o a.pos (Z.pos z - A.t)) (z * A.C.frob ω) z)).1
      rw [flagDist_comm]; linear_combination e + 4 * (A.b / n) * (k + unit))
  replace s := s.integral_le le_rfl (by linarith) fun _ => sub_le_self _ (flagDist_nonneg ..)
  rw [integral_sub (integrable_const _) (bg.comp (measurable_prodMk_left (x := z))).integrable, integral_const, smul_eq_mul] at s
  nlinarith only [s, l, (abs_le.1 (A.weight a.far')).1, A.small, show g z = _ from rfl]

theorem thin (f : A.R ^ 20 ≤ exp ξ) (far : A.R ^ 20 ≤ exp P) : defect D A.Y A.C.frob (window D 1 P) A.R⁻¹ A.t ξ ≤ 100 * (A.b / n) := by
  have pn := G.pos; have := A.b_pos; have pε := A.ε_pos; have := A.R_pos
  have small : A.R⁻¹ ≤ A.R / 2 := by linarith [A.inv_le, A.small, A.big]
  have a : A.Allows A.R⁻¹ ξ P := ⟨⟨le_rfl, small⟩, by linarith [A.le_pow 20], far⟩
  have s := Nearly.all (.range n) fun i _ => ((G.level i).matches a).and <| ((G.level i).under (ξ := ξ) le_rfl
    (by grw [← f]; field_simp; exact one_le_pow₀ A.one_le_R) (one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans f))).le (η := A.ε) (by nlinarith [A.small])
  refine (Nearly.integral_le (c := 68 * (A.b / n)) (B := 4 * A.b) (s.mono_ae le_rfl ?_) (by positivity) (by positivity) fun z => ?_).trans ?_
  · filter_upwards [a.ae, ae_restrict_mem (band_measurableSet Z ξ)] with z a mem k
    have free := A.mem_free (ξ := Z.pos z) (by grw [← mem.1, ← f, ← A.le_pow 20])
    have s := Nearly.all _ fun i m => (le_surplus a ((k i m).1 free 1 (one_mem _)) (G.τ i)).imp (Q := fun ω =>
      exc (A.red A.R⁻¹ z ω (A.Y (z * A.C.frob ω) (G.τ i))) (A.red _ z ω (A.Y z (G.τ i))) ≤ 50 * A.ε) fun ω e => by
        have u := (excess_triangle₄ _ _ (A.K A.R⁻¹ z ⊔ A.Y z (G.τ i))).trans (add_le_add (k i m).2 (excess_sup_right_le ..))
        rw [sup_comm, exc_sup_eq_mul_surplus a.pos a.le (A.on_Y ..), excess_of_ge₂ (A.K_le_K' a.pos.le le_rfl a.le z), A.rk_K a.pos.le a.le, A.rk_K' a.pos.le a.le] at u
        have : surplus A A.R⁻¹ z (G.X i) (A.Y z (G.τ i)) ≤ 2 * A.ε :=
          le_of_mul_le_mul_left (by linear_combination u + A.R⁻¹ * A.μ_le + 2 * A.ε * A.R⁻¹ * A.μ'_le) (mul_pos a.pos A.μ_pos)
        simp only [one_smul] at e; linarith
    refine (Nearly.integral_le (c := 10 * (A.b / n)) (s.mono_ae le_rfl (Marks.ae_lies.mono fun ω o k => ?_)) (by positivity) (by positivity)
      fun _ => flagDist_le ..).trans ?_
    · have e := (abs_le.1 (G.flagDist_near o.regular (Marks.thick_pos o a.pos (Z.pos z - A.t)) (z * A.C.frob ω) z)).2
      grw [flagDist_comm, sub_le_iff_le_add.1 e, Finset.sum_le_card_nsmul _ _ _ k, Finset.card_range, nsmul_eq_mul, G.small]; field_simp; linarith [G.big]
    · grw [A.window_le a.far', Finset.card_range, G.small]; field_simp; norm_num
  · refine (integral_mono_of_nonneg (.of_forall fun _ => flagDist_nonneg ..) (integrable_const _) (.of_forall fun _ => flagDist_le ..)).trans ?_
    grw [integral_const, smul_eq_mul, A.window_le a.far']; linarith
  · grw [probReal_univ, Finset.card_range, G.small]; field_simp; norm_num

end GaussianFoundations.SlidingFunctions.Cells.Crossing.Grid
end
end

-- SlidingFunctions/Levels/BlindWideInvariance.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology Matrix MeasureTheory Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ℓ J : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : Tower D Z}
  {R : Digits L ℓ} {M : Coefs ℓ}

theorem pairs_mid {v : L.Place} (r : RegularPlace v) (a : ℝ) : Pairs (rampDist v a) (midRampPairing v a) where
  le_d2 := rampDist_le_l2Dist v a
  zero := by simp
  smul y y' z _ := midRampPairing_smul_right v a y y' z
  aut := midRampPairing_aut v a
  le_add := le_midRampPairing_add v a
  four _ _ _ _ _ _ := le_of_abs_le (midResponse_four_point ..)
  apart b b' c e e' f _ _ := by simp [r.midRampPairing_add_add a b.on b'.on c.on e.on e'.on f.on, c.mean, f.mean]

variable (T) in
theorem ae_frobenius {p : Nat.Primes} (g : M.Good p) : ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ M.act (T.galois (T.θ (p, v))) = M.act σ :=
  (T.isFrobenius p).mono fun v ⟨σ, f, m⟩ => ⟨σ, f, by rw [← mul_inv_cancel_left σ (T.galois _), map_mul, g.unramified _ m, mul_one]⟩

variable (M) in
theorem eventually_good : ∀ᶠ J : ℕ in atTop, ∀ p : Nat.Primes, log J ≤ log p → M.Good p := by
  filter_upwards [eventually_forall_ge_atTop.2 M.unramified, eventually_gt_atTop ℓ] with J h l p k
  have : J ≤ p := Nat.cast_le.1 ((log_le_log_iff (Nat.cast_pos.2 (by omega)) (Integers.prime_pos p)).1 k)
  exact ⟨p.2, by omega, h p this p.2⟩

theorem exp_le_pow (k : ℕ) : exp (k / 2) ≤ ℓ ^ k := by
  rw [div_eq_mul_inv, exp_nat_mul]; gcongr
  exact le_trans ((le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9])) (mod_cast hℓ.out.two_le)

namespace Wide
variable (W : Wide T R M)

def Bad (C : ℕ) (ξ β : ℝ) : Prop := InMean (weights D) β fun ω η => 0 ≤ η ∧ (M.Small M.f (T.galois (T.θ ω)) (ω.1 ^ C) ∨ W.φ (log ω.1 - ξ) ≤ η)

abbrev test (e : Fin M.s → ℤ_[ℓ]) : Aut L := R.gate (BlindLevelPairingComparison.test W.j W.n e)

variable {W} in
theorem Fits.sqrt_le (h : W.Fits J) : √(W.n - W.j : ℕ) ≤ J := by
  grw [Nat.sub_le, h.level, h.pow_le 9, sqrt_le_left J.cast_nonneg]; nlinarith [h.one_le]

variable (T R M)

variable {M} in
theorem exists_no_bad (I : M.Integral) : ∃ C, ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ ξ ≥ log J ^ 2, W.Bad C ξ 0 := by
  obtain ⟨C, small⟩ := I.trace
  refine ⟨C, (eventually_good M).mono fun J good W h ξ far => ⟨0, integrable_zero .., by simp, ae_weights.2 fun p => ?_⟩⟩
  by_cases e : W.φ (log p - ξ) = 0
  · simp [e]
  have g := good p (by nlinarith [neg_le_of_abs_le (h.support e), h.large])
  filter_upwards [ae_frobenius T g] with v ⟨σ, f, e⟩
  exact ⟨le_rfl, .inl (by unfold Coefs.Small Coefs.int Coefs.form; rw [e]; exact small p σ g f)⟩

variable [Averaging L]

theorem test_fixes (C K : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, 0 ≤ ε J ∧ ∀ W : Wide T R M, W.Fits J → ∀ (t z) (a : ℤ) (β), Z.pos z ≤ K * log J ^ 2 →
    |(a : ℝ)| ≤ exp (K * log J ^ 2) → W.Bad C (Z.pos z) β →
      d2 (W.test (a • M.act (T.galois z) *ᵥ M.f) • W.avg t z) (W.avg t z) ≤ ε J + 2 * √(W.m * (M.t + 1) : ℕ) * β := by
  let ε (J : ℕ) := 2 * √(log J ^ 10 + 6) * ((M.t + 1) * exp (-log J ^ 2)) ^ (3⁻¹ : ℝ)
  have := tiny_exp_sq
  refine ⟨fun J => log J * (8 * log J + 4) * ε J, by simp only [ε]; (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [eventually_log_ge (2 * (K + C * (K + 1)) + 5)] with J big
  refine ⟨by positivity, fun W h t z a β hz ha ⟨η, int, mean, bad⟩ => ?_⟩
  have large := h.large
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ, 2 * log J ^ 2 ≤ k ∧ k < 2 * log J ^ 2 + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have sq : log J ≤ log J ^ 2 := by nlinarith
  have gap : W.m + k + 1 + log J + 2 * ((K + C * (K + 1)) * log J ^ 2) < W.j := by
    linarith [h.gap, mul_le_mul_of_nonneg_right big (sq_nonneg (log J))]
  have room : W.m + k + 1 + M.slack ≤ W.j := by rify; linarith [h.slack, show 0 ≤ (K + C * (K + 1)) * log J ^ 2 by positivity]
  have m := h.marked
  have φ : Confined fun ζ : Z => W.φ (Z.pos ζ) := ⟨⟨(LipschitzWith.of_dist_le' h.lipschitz).continuous.measurable.comp Z.measurable_pos, _,
    fun _ => (abs_of_nonneg (h.mem _).1).trans_le (h.mem _).2⟩, _, fun _ => h.support⟩
  grw [← T.avg_aut m, T.d2_avg_le (m.aut _) m, ← mean, ← T.total_le (f := fun ζ => W.φ (Z.pos ζ)) (ξ := log J)
    (fun _ => (abs_of_nonneg (h.mem _).1).trans_le (h.mem _).2) (by positivity) (fun _ => h.support) z]
  rw [Frobenius.total, Frobenius.total, ← integral_mul_const, ← integral_const_mul,
    ← integral_add ((T.integrable_total φ z).mul_const _) (int.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..) (((T.integrable_total φ z).mul_const _).add (int.const_mul _)) ?_
  filter_upwards [bad] with ω ⟨η0, bad⟩
  have φ0 := (h.mem (log ω.1 - Z.pos z)).1
  simp only [mark, aut_smul, T.pos_θ_mul_inv, d2_smul _ _ φ0]
  obtain small | bad := bad
  swap
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    grw [d2_triangle _ 0, d2_comm 0, d2_zero, d2_zero, norm_aut, flag, R.norm_flag (h.reads _), bad]; linarith
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  by_cases e : W.φ (log ω.1 - Z.pos z) = 0
  · simp [e]
  refine mul_le_mul_of_nonneg_left ((d2_test_wide M (k := k) (Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) k1)) (by linarith [h.le]) h.le fun i =>
    ⟨a * M.int M.f i (T.galois (T.θ ω)), ?_, ?_⟩).trans ?_) φ0
  · rw [dotProduct_smul, Int.cast_mul, ← (small i).1, dotProduct_mulVec, Coefs.form, vecMul_vecMul, ← map_mul, ← map_mul]; simp [Coefs.form]
  · obtain ⟨g, e'⟩ := exists_add_of_le (le_self_add.trans room)
    have : log ω.1 ≤ (K + 1) * log J ^ 2 := by linarith [le_of_abs_le (h.support e)]
    rw [e', pow_add _ _ g]; refine mul_lt_mul_of_pos_left ?_ (mod_cast NeZero.pos _)
    grw [Int.cast_mul, abs_mul, ha, (small i).2, ← exp_le_pow g, ← exp_log (Integers.prime_pos ω.1), this, ← exp_nat_mul, ← exp_add, exp_lt_exp]
    rw [e'] at gap; push_cast at gap; linarith
  · simp only [ε]; gcongr
    · exact h.entropy
    · grw [← exp_le_pow k, ← exp_neg, exp_le_exp]; linarith

variable [Values T]

theorem pair_le (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ β ≥ 0, W.Bad C (log J ^ 2) β → ∀ t z, log J ^ 2 ≤ Z.pos z →
    pair (W.avg t z) W.low ≤ ε J + 2 * M.s * √(M.t + 1) * W.n * β := by
  obtain ⟨ε, hε, fix⟩ := test_fixes T R M C 1
  obtain ⟨α, hα, alike⟩ := pair_alike T R M
  refine ⟨fun J => M.s * (ε J * J + α J) + α J, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [fix, alike] with J ⟨ε0, fix⟩ alike W h β β0 bad t z far
  have low := (Z.pos_real (log J ^ 2)).ge
  replace fix := fix W h t (Z.real (log J ^ 2)) 1 β (by simp [Z.pos_real]) (by simp [sq_nonneg]) (by rwa [Z.pos_real])
  simp only [galois_real, map_one, one_mulVec, one_smul] at fix
  obtain ⟨g, basis⟩ := exists_basis M
  have := (pairs_pair.low_le R (j := W.j) (n := W.n) g (W.avg t (Z.real (log J ^ 2))) (W.avg t (Z.real (log J ^ 2)))).trans
    (Finset.sum_le_card_nsmul _ _ (ε J * J + α J + 2 * √(M.t + 1) * W.n * β) fun b _ => ?_)
  · have k := alike W h t _ h.low_tests z _ 1 far low
    simp only [add_self_div_two, Finset.card_fin, nsmul_eq_mul, gal_low] at this k; linarith
  obtain ⟨σ, e⟩ := basis b
  have k := alike W h t _ (h.tests_gate_smul_short g b) _ _ σ low low
  have := pairs_pair.short_le (j := W.j) (h.inner t (Z.real (log J ^ 2))) (h.inner t (Z.real (log J ^ 2))) d2_aut
    (M.act.toMonoidHom.toHomUnits σ * g) b isUnit_one
  rw [show (M.act.toMonoidHom.toHomUnits σ * g).1.col b = M.f from e] at this
  simp only [add_self_div_two, one_smul, map_mul, mul_smul, ← gal_eq] at this ⊢
  have size : 2 * √(W.m * (M.t + 1) : ℕ) * β * √(W.n - W.j : ℕ) ≤ 2 * √(M.t + 1) * W.n * β := by
    grw [Nat.sub_le, show W.m ≤ W.n by linarith [h.ample, h.le]]; push_cast
    rw [sqrt_mul (by positivity)]; linear_combination 2 * √(M.t + 1) * β * mul_self_sqrt W.n.cast_nonneg
  grw [fix] at this
  linarith [mul_le_mul_of_nonneg_left h.sqrt_le ε0]

variable {M} (I : M.Integral)
include I

theorem pair_wideAverage_low_le : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t z, log J ^ 2 ≤ Z.pos z → pair (W.avg t z) W.low ≤ ε J := by
  obtain ⟨C, good⟩ := exists_no_bad T R I
  obtain ⟨ε, hε, k⟩ := pair_le T R M C
  exact ⟨ε, hε, by filter_upwards [good, k] with J good k W h using by simpa using k W h 0 le_rfl (good W h _ le_rfl)⟩

theorem test_fixes_pair : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ h ∈ Ioc (0 : ℝ) J, ∀ p : Nat.Primes,
    log p ∈ Icc (log J ^ 2) (2 * log J ^ 2) → InMean (placesOver D p) (ε J) fun v η => ∃ c : ℤ_[ℓ], IsUnit c ∧
      let δ (z) := rampDist v (D.thick h (log J ^ 2 - t) (p, v)) (W.test (c • M.f) • W.avg t z) (W.avg t z)
      δ (Z.real (log J ^ 2)) + δ (Z.real (log J ^ 2) * T.θ (p, v)) ≤ η := by
  obtain ⟨C, none⟩ := exists_no_bad T R I
  obtain ⟨d, poly⟩ := I.poly
  obtain ⟨ε, hε, fix⟩ := test_fixes T R M C (2 * d + 1)
  obtain ⟨δ, hδ, thin⟩ := agrees_tiny T R M
  refine ⟨fun J => 2 * (d * δ J) + (d + 1) * ε J, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [fix, thin, none, eventually_good M] with J ⟨ε0, fix⟩ thin none good W h t b ⟨b0, b1⟩ p ⟨p1, p2⟩
  have P := Integers.log_prime_pos p
  have g := good p (by nlinarith [h.large])
  obtain ⟨Q, deg, coeff, unit, kills⟩ := poly p g
  refine (InMean.sum d (thin W h t (log J ^ 2 + log p) (by linarith) p g)).affine 2 ((d + 1) * ε J) two_pos.le (by simp) ?_
  filter_upwards [ae_frobenius T g, ae_ord_pos D p] with v ⟨σ, fr, act⟩ o _ ⟨η, e, near⟩
  subst e
  refine ⟨Q.coeff 0, not_not.1 (by rwa [PadicInt.not_isUnit_iff, PadicInt.norm_int_lt_one_iff_dvd]), ?_⟩
  have pos (k : ℕ) : Z.pos (Z.real (log J ^ 2) * T.θ (p, v) ^ k) = log J ^ 2 + k * log p := by simp [Z.pos_mul, Z.pos_real, T.pos_θ]
  let e (k) := Q.coeff k • M.act σ ^ k *ᵥ M.f
  replace fix (k) (l : k ≤ d) := fix W h t (Z.real (log J ^ 2) * T.θ (p, v) ^ k) (Q.coeff k) 0 (by grw [pos, l, p2]; push_cast; linarith)
    (calc _ ≤ (p : ℝ) ^ d := mod_cast coeff k
      _ ≤ _ := by grw [← exp_log (Integers.prime_pos p), p2, ← exp_nat_mul, exp_le_exp]; push_cast; linarith)
    (none W h _ (by rw [pos]; exact le_add_of_nonneg_right (by positivity)))
  simp only [map_mul, galois_real, one_mul, map_pow, act, mul_zero, add_zero] at fix
  replace near (k) := near k (Z.real (log J ^ 2) * T.θ (p, v)) (by simpa using pos 1) (D.thick b (log J ^ 2 - t) (p, v))
    (by unfold PrimeDivisors.thick; positivity) (by
      refine mul_le_mul_of_nonneg_right ?_ o.le
      grw [show log J ^ 2 - t ≤ -log J ^ 2 + (log J ^ 2 + log p - t) by linarith, b1, exp_add]; linarith)
  simp only [mul_assoc, ← pow_succ'] at near
  have kill : ∑ k ∈ .range (d + 1), e k = 0 := by
    simpa only [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le deg), sum_mulVec, smul_mulVec, zero_mulVec] using congrArg (· *ᵥ M.f) (kills σ fr)
  rw [show (Q.coeff 0 : ℤ_[ℓ]) • M.f = e 0 by simp only [e, pow_zero, one_mulVec, Int.cast_smul_eq_zsmul]]
  generalize D.thick b (log J ^ 2 - t) (p, v) = a, Z.real (log J ^ 2) = z, T.θ (p, v) = θ at *
  have down : rampDist v a (W.test (e 0) • W.avg t (z * θ ^ 0)) (W.avg t (z * θ ^ 0)) ≤ ε J := (rampDist_le_l2Dist ..).trans (fix 0 d.zero_le)
  rw [pow_zero, mul_one] at down
  dsimp only
  set Y := W.avg t (z * θ)
  have up : rampDist v a (W.test (e 0) • Y) Y ≤ ∑ k ∈ .range d, (ε J + 2 * η k) := by
    rw [Finset.sum_range_succ'] at kill
    rw [eq_neg_of_add_eq_zero_right kill, test, AddChar.map_neg_eq_inv, map_inv, ← rampDist_aut v a (R.gate _), smul_inv_smul, rampDist_comm]
    refine (Finset.le_sum_of_subadditive (fun e => rampDist v a (W.test e • Y) Y) (by simp [test]) (fun e e' => ?_) _ _).trans
      (Finset.sum_le_sum fun k l => ?_)
    · rw [test, AddChar.map_add_eq_mul, map_mul, mul_smul, add_comm]
      exact (rampDist_triangle v a _ (W.test e • Y) _).trans (by simp [test])
    have n := near k
    have := (rampDist_le_l2Dist v a ..).trans (fix (k + 1) (Finset.mem_range.1 l))
    set τ := W.test (e (k + 1)); set X := W.avg t (z * θ ^ (k + 1))
    linarith [rampDist_triangle v a (τ • Y) (τ • X) Y, rampDist_triangle v a (τ • X) X Y, rampDist_aut v a τ Y X, rampDist_comm v a X Y]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at up
  linarith

theorem eventually_wide_midMean_low_le : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ h ∈ Icc (J : ℝ)⁻¹ J, ∀ z, log J ^ 2 ≤ Z.pos z →
    ∀ P ≥ log J ^ 2, W.midMean t h P W.low z ≤ ε J := by
  obtain ⟨ε, hε, fix⟩ := test_fixes_pair T R I
  obtain ⟨α, hα, alike⟩ := mid_alike T R M
  refine ⟨fun J => M.s * (4 * |J * ε J| + α J) + α J, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [fix, alike] with J fix alike W h t b hb z far P hP
  have low := (Z.pos_real (log J ^ 2)).ge
  have one := h.one_le
  obtain ⟨g, basis⟩ := exists_basis M
  have i (y) := h.integrable_mid t b (log J ^ 2) y (Z.real (log J ^ 2))
  grw [← W.gal_low 1, alike W h t _ h.low_tests b hb z _ 1 far low P hP _ le_rfl, add_le_add_iff_right]
  refine (integral_mono_ae (i _) (integrable_finsetSum _ fun _ _ => (i _).sub' (i _))
    (ae_window fun p => (ae_liesOver D p).mono fun v r => (pairs_mid r.regular _).low_le R g _ _)).trans ?_
  rw [integral_finsetSum _ fun _ _ => (i _).sub' (i _)]
  refine (Finset.sum_le_card_nsmul _ _ (4 * |J * ε J| + α J) fun k _ => ?_).trans (by rw [Finset.card_fin, nsmul_eq_mul])
  obtain ⟨σ, e⟩ := basis k
  have move := alike W h t _ (h.tests_gate_smul_short g k) b hb _ _ σ low low _ le_rfl _ le_rfl
  have := Boxes.integral_window_le (ε := |J * ε J|) ((i (full R M.s W.j W.n)).sub' (i (W.gal σ • R.gate (linear 1 W.n g) • short R M.s W.j W.n k)))
    fun p m => ?_
  · grw [integral_sub (i _) (i _), window_mass] at this
    rw [integral_sub (i _) (i _)]; unfold midMean at move; linarith
  obtain ⟨p1, p2⟩ := Integers.mem_primesIn.1 m
  refine (fix W h t b ⟨lt_of_lt_of_le (by positivity) hb.1, hb.2⟩ p ⟨p1, by nlinarith [h.large]⟩).affine J 0 J.cast_nonneg
    (by simpa [-abs_mul] using le_abs_self (J * ε J)) ?_
  filter_upwards [ae_liesOver D p] with v r η ⟨c, u, near⟩
  have := (pairs_mid r.regular (D.thick b (log J ^ 2 - t) (p, v))).short_le (j := W.j) (h.inner t (Z.real (log J ^ 2)))
    (h.inner t (Z.real (log J ^ 2) * T.θ (p, v))) (rampDist_aut _ _) (M.act.toMonoidHom.toHomUnits σ * g) k u
  rw [show (M.act.toMonoidHom.toHomUnits σ * g).1.col k = M.f from e, map_mul, map_mul, mul_smul] at this
  have η0 : 0 ≤ η := (add_nonneg (by simp) (by simp)).trans near
  rw [Z.pos_real]
  refine this.trans ?_
  dsimp only at near
  grw [near, h.sqrt_le]; nlinarith

theorem wide_response_avg_low_le : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → 2 * log p ≤ ξ →
    InMean (placesOver D p) (ε J) fun v η => ∀ z, Z.pos z = ξ ∨ Z.pos z = ξ + log p → ∀ a ≥ exp (ξ - t) / J * D.ord p v,
      response v a (W.avg t z) W.low ≤ η := by
  refine (exists_tiny (P := fun J ε => ∀ W : Wide T R M, W.Fits J → ∀ t, ∀ ξ ≥ log J ^ 2, ∀ p : Nat.Primes, M.Good p → 2 * log p ≤ ξ →
    InMean (placesOver D p) ε fun v η => ∀ z, Z.pos z = ξ ∨ Z.pos z = ξ + log p → ∀ a ≥ exp (ξ - t) / J * D.ord p v,
      response v a (W.avg t z) W.low ≤ η) fun A => ?_).imp fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  obtain ⟨C, thin⟩ := agrees T R M (A + 2)
  obtain ⟨ε, hε, flat⟩ := pair_wideAverage_low_le T R I
  have small : Tiny fun J => 2 * (ε J + 2 * √(√(ε J)) * J + √(ε J) * J ^ 2 * J ^ (C + 1)) := by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done))
  filter_upwards [thin, flat, small A, eventually_cast_ge 2] with J thin flat small two W h t ξ far p g l
  have P : 2⁻¹ ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast p.2.two_le))
  have mean := T.avg_unmarked (p := p) (Δ := exp (ξ - t) / J ^ (C + 1)) h.marked t (Z.real ξ) (R.neutral_q _) h.pair_mark
    (fun v => by_contra fun e => by
      have := neg_le_of_abs_le (h.isMarking.support e)
      rw [T.pos_θ_mul_inv, Z.pos_real] at this; nlinarith [h.large]) (by positivity) (flat W h t _ (by rwa [Z.pos_real]))
  have n0 := W.low.norm_nonneg
  grw [Z.pos_real, div_div_cancel₀ (exp_ne_zero _), h.norm_avg, h.low_tests.norm] at mean
  have same {z z'} (e : Z.pos z = Z.pos z') (v a) : response v a (W.avg t z) W.low = response v a (W.avg t z') W.low := by
    rw [← rampPairing_aut v a (W.gal (T.galois (z / z'))) (W.avg t z'), ← h.avg_mul (by simp [e]), gal_low, div_mul_cancel]
  obtain ⟨η, int, le, near⟩ := thin W h t ξ far p g 1
  have i : Integrable (fun v => response v (exp (ξ - t) / J ^ (C + 1) * D.ord p v) (W.avg t (Z.real ξ)) W.low) (placesOver D p) :=
    ((BddFlags.const (W.avg t (Z.real ξ))).response (.const W.low) measurable_id
      ((measurable_ord_comp (D := D) (measurable_const (a := p)) measurable_id).const_mul (exp (ξ - t) / J ^ (C + 1)))).integrable
  refine ⟨_, i.fun_add (int.mul_const J), ?_, ?_⟩
  · grw [integral_add i (int.mul_const _), mean, integral_mul_const, le,
      show ((J : ℝ) ^ (A + 2))⁻¹ * J ≤ ((J : ℝ) ^ A)⁻¹ / 2 by rw [pow_add]; field_simp; exact two]
    linarith [le_of_abs_le small]
  filter_upwards [near, ae_ord_pos D p] with v near o z e a la
  replace near := near _ (Z.pos_real ξ) (exp (ξ - t) / J ^ (C + 1) * D.ord p v) (by positivity)
    (mul_le_mul_of_nonneg_right (by dsimp only; grw [← P, pow_succ]; field_simp; exact two) o.le)
  refine (rampPairing_anti v (a := exp (ξ - t) / J ^ (C + 1) * D.ord p v) _ _ (by positivity)
    (le_trans (by gcongr; exact le_self_pow₀ h.one_le (by simp)) la)).trans ?_
  have η0 := (rampDist_nonneg ..).trans near
  obtain e | e := e
  · rw [same (e.trans (Z.pos_real ξ).symm)]; exact le_add_of_nonneg_right (by positivity)
  · rw [same (z' := Z.real ξ * T.θ (p, v) ^ 1) (by simp [e, Z.pos_mul, Z.pos_real, T.pos_θ])]
    linarith [neg_le_of_abs_le ((abs_rampPairing_sub_left ..).trans (mul_le_mul near h.low_tests.norm n0 η0))]

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison.Wide
end
end

-- SlidingFunctions/Levels/NarrowAverages.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology MeasureTheory Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ℓ J N n j k : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)
  {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} {A A' : Style M Z} {B : ℝ}

theorem weights_real_biUnion (I : Finset ℝ) (f : ℝ → ℝ) {a ε : ℝ} {E : Set (PrimePlace L)} (p : 0 ≤ ε) (h : ∀ ξ ∈ I, window D a (f ξ) E ≤ .ofReal ε)
    (s : ∀ ω ∈ E, ∃ ξ ∈ I, log ω.1 ∈ Ico (f ξ) (f ξ + a)) : weights D E ≤ .ofReal (I.card * ε) := by
  grw [show E ⊆ ⋃ ξ ∈ I, E ∩ {ω | log ω.1 ∈ Ico (f ξ) (f ξ + a)} from fun ω m => let ⟨_, a, b⟩ := s ω m; mem_biUnion a ⟨m, b⟩,
    measure_biUnion_finset_le, ← nsmul_eq_mul, ENNReal.ofReal_nsmul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ξ m => le_of_eq_of_le ?_ (h ξ m)
  rw [window_eq_restrict, Measure.restrict_apply' (measurableSet_prime fun p => log p ∈ Ico _ _)]

theorem load_le (h : A.Fits B n) (z) : T.load A z ≤ 4 * B ^ 2 := by
  obtain ⟨I, card, few⟩ := h.few
  have p := h.nonneg
  have w := weights_real_biUnion (D := D) I (· + Z.pos z) (a := 1) (E := {ω | A.strength (T.θ ω * z⁻¹) ≠ 0}) zero_le_four
    (fun _ _ => (measure_mono (subset_univ _)).trans (by simpa using window_one_le D _)) fun ω m => (few _ m).imp fun ξ ⟨a, b, c⟩ => by
      rw [T.pos_θ_mul_inv] at b c; exact ⟨a, by linarith, by linarith⟩
  rw [Tower.load, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω | A.strength (T.θ ω * z⁻¹) ≠ 0}) (by simp)]
  refine le_of_abs_le ((norm_setIntegral_le_of_norm_le_const (f := fun ω => A.strength (T.θ ω * z⁻¹)) (w.trans_lt ENNReal.ofReal_lt_top)
    fun _ _ => (abs_of_nonneg (A.nonneg _)).trans_le (h.le _)).trans ?_)
  grw [Measure.real, ENNReal.toReal_le_of_le_ofReal (by positivity) w, card]; linarith

theorem marked (A : Style M Z) (p : 0 < N) (l : N + M.slack ≤ n) : Marked (A.marks c N n T.galois) :=
  let ⟨_, _, h⟩ := A.exists_isMarking c p l T.galois.2; h.marked

omit [Sheaves L] [Places L] in
theorem exists_tiny_slip_le : ∃ ε, Tiny ε ∧ ∀ᶠ J : ℕ in atTop, ∀ k : ℕ, log J ^ 3 ≤ k → markDigitError c k ≤ ε J := by
  have := tiny_exp_sq
  refine ⟨fun J => c.C * (2 * exp (-log J ^ 2)) ^ (3⁻¹ : ℝ), by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), (eventually_log_ge 2).mono fun J h k l => ?_⟩
  have := c.C_pos
  dsimp only [markDigitError]; gcongr
  grw [← exp_le_pow k, ← exp_neg, exp_le_exp]; nlinarith [sq_nonneg (log J)]

variable (R) in
theorem exists_wide (l : Large M J) (h : Serves J n) (gap : N + 2 * √n ≤ j) (le : j ≤ n) {κ : ℝ} (m : κ ∈ Icc 0 (log J)) {S : Set ℝ} (ne : S.Nonempty)
    (near : ∀ x ∈ S, |x| ≤ (n : ℝ) ^ (1 / 20 : ℝ)) : ∃ (k : ℕ) (φ : ℝ → ℝ), (⟨n, N + k, j, φ⟩ : Wide T R M).Fits J ∧ log J ^ 3 ≤ k ∧
      (∀ x ∈ S, φ x = κ) ∧ (∀ x, φ x ≤ κ) ∧ ∀ x, φ x ≠ 0 → ∃ y ∈ S, |x - y| < 1 := by
  obtain ⟨p, q⟩ := m
  let φ x := κ * max (1 - Metric.infDist x S) 0
  have top (x) : φ x ≤ κ := mul_le_of_le_one_right p (by simp [Metric.infDist_nonneg])
  have supp (x) (e : φ x ≠ 0) : ∃ y ∈ S, |x - y| < 1 := (Metric.infDist_lt_iff ne).1 (by simpa using right_ne_zero_of_mul e)
  refine ⟨⌈log J ^ 3⌉₊, φ, ⟨l, h.upper, ?_, le, fun x => ⟨by positivity, (top x).trans q⟩, fun x y => ?_, fun {x} e => ?_⟩, Nat.le_ceil _,
    fun x m => by simp [φ, Metric.infDist_zero_of_mem m], top, supp⟩
  · push_cast; linarith [h.gap, Nat.ceil_lt_add_one (show 0 ≤ log J ^ 3 by positivity)]
  · dsimp only [φ]
    grw [← mul_sub, abs_mul, abs_max_sub_max_le_abs, abs_of_nonneg p, q, sub_sub_sub_cancel_left, abs_sub_comm]
    gcongr _ * ?_; simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt S).dist_le_mul x y
  · obtain ⟨y, m, d⟩ := supp x e
    linarith [near y m, h.near, abs_sub_abs_le_abs_sub x y]

variable (R) in
theorem exists_full (l : Large M J) (h : Serves J n) (gap : N + 2 * √n ≤ j) (le : j ≤ n) (p : 0 < N) (b : B ≤ log J) :
    ∃ (k : ℕ) (φ : ℝ → ℝ), (⟨n, N + k, j, φ⟩ : Wide T R M).Fits J ∧ log J ^ 3 ≤ k ∧
      ∀ A : Style M Z, A.Fits B n → ∀ ζ, A.strength ζ / √N ≤ φ (Z.pos ζ) := by
  obtain ⟨k, φ, f, a, e, -⟩ := exists_wide T R l h gap le (κ := log J) ⟨by positivity, le_rfl⟩ (S := {x | |x| ≤ (n : ℝ) ^ (1 / 20 : ℝ)})
    ⟨0, by simp [rpow_nonneg]⟩ fun _ => id
  refine ⟨k, φ, f, a, fun A h ζ => ?_⟩
  by_cases z : A.strength ζ = 0
  · simpa [z] using (f.mem _).1
  · rw [e _ (h.near z)]; exact (div_le_self (A.nonneg ζ) (by simpa)).trans ((h.le ζ).trans b)

variable [Averaging L]

theorem centred_narrow (A : Style M Z) (p : 0 < N) (l : N + M.slack ≤ n) (t z) :
    Centred (R.site '' (block 0 M.s 0 n ∪ range .inr)) (T.narrow c N n A t z) :=
  ⟨T.on_avg (marked T c A p l) t z fun _ => (c.on _ (dependsOn_arg _)).smul (isLat_class _) _, by simp [T.mean_avg (marked T c A p l)]⟩

variable (M) in
theorem le_wide (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ J in atTop, ∀ N > 0, ∀ (n j k : ℕ) (φ), let W : Wide T R M := ⟨n, N + k, j, φ⟩
    W.Fits J → log J ^ 3 ≤ k → ∀ d Φ, Pairs d Φ → ∀ A A' : Style M Z, A.Fits B n → A'.Fits B n → (∀ ζ, A.strength ζ / √N ≤ φ (Z.pos ζ)) →
      (∀ ζ, A'.strength ζ / √N ≤ φ (Z.pos ζ)) → ∀ t z z',
        Φ (T.narrow c N n A t z) (T.narrow c N n A' t z') (R.low M.s j n) ≤ Φ (W.avg t z) (W.avg t z') W.low + ε J := by
  obtain ⟨ε, hε, small⟩ := exists_tiny_slip_le c
  refine ⟨fun J => 4 * B ^ 2 * ε J * J, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), small.mono ?_⟩
  intro J small N p n j k φ W h big d Φ P A A' f f' s s' t z z'
  have l : N + k + M.slack ≤ n := h.ample.trans h.le
  have l' : N + M.slack ≤ n := by omega
  have ε0 := (markDigitError_nonneg c k).trans (small k big)
  have out : R.site '' block 1 M.s 0 n ⊆ (R.site '' (block 0 M.s 0 n ∪ range .inr))ᶜ :=
    (R.disjoint_sites (disjoint_left.2 (by rintro (⟨_, _, _⟩ | _) <;> simp +contextual))).subset_compl_right
  have wide (z) := (h.inner t z).mono out
  have fix (A : Style M Z) (f : A.Fits B n) (s : ∀ ζ, A.strength ζ / √N ≤ φ (Z.pos ζ)) (z) :
      d2 (R.gate (mix ℓ M.s n) • (T.narrow c N n A t z + W.avg t z)) (T.narrow c N n A t z + W.avg t z) ≤ 4 * B ^ 2 * ε J := by
    have a := marked T c A p l'
    have m := a.add h.marked
    have := A.narrow.confined
    have := markDigitError_nonneg c k
    rw [← T.avg_add_apart a h.marked t z (fun _ => (c.on _ (dependsOn_arg _)).smul (isLat_class _) _)
      fun _ τ => On.mono ((R.on_flag (h.reads _) (dependsOn_wide M)).smul (isLat_class _) _ τ) out, ← T.avg_aut m]
    grw [T.d2_avg_le (m.aut _) m, ← small k big, ← load_le T f z]
    exact (T.total_mono ((m.aut _).d2 m) (A.narrow.confined.mul (.const (markDigitError c k))) (fun ζ => d2_mix_mark M _ c _ p l (A.finitary_shift ζ) (A.nonneg ζ) (s ζ)) z).trans_eq
      (T.total_mul_const ..)
  dsimp only; grw [← h.low_tests.norm]
  exact P.le_wide (centred_narrow T c A p l' t z) (centred_narrow T c A' p l' t z') (wide z) (wide z') ⟨centred_q R (by simp), R.neutral_q _⟩
    ⟨centred_q R (subset_union_of_subset_left (by simpa only [support_ones, Finset.coe_subset] using! block_mono j.zero_le le_rfl) _), R.neutral_q _⟩
    ⟨(centred_q R (by simpa using block_mono j.zero_le le_rfl)).mono out, R.neutral_q _⟩ (low_add_mix R) (fix A f s z) (fix A' f' s' z')

variable [Values T]

theorem eventually_pair_narrow_low_le (I : T.MostlyIntegral M) (B : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ N > (0 : ℕ), ∀ j : ℕ, N + 2 * √n ≤ j → j ≤ n →
    ∀ A : Style M Z, A.Fits B n → ∀ t z, High n (Z.pos z) → pair (T.narrow c N n A t z) (R.low M.s j n) ≤ 1 + ε * n / √N := by
  obtain ⟨C, most⟩ := I
  obtain ⟨α, hα, wide⟩ := Wide.pair_le T R M C
  obtain ⟨β, hβ, mix⟩ := le_wide T c M B
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (2 * M.s * √(M.t + 1) * ((B + 1) * B))
  obtain ⟨P, rare⟩ := eventually_atTop.1 ((most 3).eventually_le_const (ENNReal.ofReal_pos.2 δ0))
  filter_upwards [eventually_serves (wide.and <| mix.and <| (eventually_large M).and <| (eventually_log_ge B).and <| (eventually_log_ge P).and
    ((hα.add hβ).eventually_le one_pos))] with n ⟨J, _, s, wide, mix, large, hB, hP, one⟩ N N0 j gap le A f t z high
  have B0 := f.nonneg
  have near : ∀ x ∈ insert 0 (Z.pos '' {ζ | A.strength ζ ≠ 0}), |x| ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
    forall_mem_insert.2 ⟨by simp [rpow_nonneg], forall_mem_image.2 fun _ => f.near⟩
  obtain ⟨k, φ, h, big, e, top, supp⟩ := exists_wide T R large s gap le (κ := B / √N) ⟨by positivity, (div_le_self B0 (by simpa)).trans hB⟩
    (insert_nonempty ..) near
  have cover (ζ) : A.strength ζ / √N ≤ φ (Z.pos ζ) := by
    by_cases z : A.strength ζ = 0
    · simpa [z] using (h.mem _).1
    · grw [e _ (.inr ⟨ζ, z, rfl⟩), f.le]
  replace mix := mix N N0 n j k φ h big _ _ pairs_pair A A f f cover cover t z z
  replace wide := wide _ h ((B + 1) * δ * (B / √N)) (by positivity) ?_ t z (s.far high)
  · have := mul_le_mul_of_nonneg_right small.le (show 0 ≤ n / √N by positivity)
    simp only [add_self_div_two] at mix
    simp only [div_eq_mul_inv] at *; linarith
  obtain ⟨I, card, few⟩ := f.few
  let E := {ω : PrimePlace L | ¬M.Small M.f (T.galois (T.θ ω)) (ω.1 ^ C) ∧ φ (log ω.1 - log J ^ 2) ≠ 0}
  have w := weights_real_biUnion (D := D) (insert 0 I) (fun ξ => max (ξ + log J ^ 2 - 1) P) (E := E) δ0.le
    (fun _ _ => (measure_mono fun _ => And.left).trans (rare _ (le_max_right ..))) fun ω m => by
      obtain ⟨y, a, b⟩ := supp _ m.2
      obtain ⟨ξ, a, c, d⟩ : ∃ ξ ∈ insert 0 I, y ∈ Ico ξ (ξ + 1) := by
        obtain rfl | ⟨ζ, a, rfl⟩ := a; exacts [by simp, (few ζ a).imp fun _ => .imp_left Finset.mem_insert_of_mem]
      have := neg_le_of_abs_le (h.support m.2)
      rw [abs_lt] at b
      exact ⟨ξ, a, max_le (by linarith) (by nlinarith [s.large]), by linarith [le_max_left (ξ + log J ^ 2 - 1) P]⟩
  rw [← measure_toMeasurable] at w
  have ms := measurableSet_toMeasurable (weights D) E
  refine ⟨(toMeasurable (weights D) E).indicator fun _ => B / √N,
    (integrableOn_const (ne_top_of_le_ne_top ENNReal.ofReal_ne_top w)).integrable_indicator ms, ?_, .of_forall fun ω => ?_⟩
  · grw [integral_indicator_const _ ms, smul_eq_mul, Measure.real, ENNReal.toReal_le_of_le_ofReal (by positivity) w, Finset.card_insert_le,
      Nat.cast_succ, card]
  have pos := indicator_nonneg (s := toMeasurable (weights D) E) (f := fun _ => B / √N) (fun _ _ => by positivity) ω
  refine ⟨pos, or_iff_not_imp_left.2 fun bad => ?_⟩
  by_cases z : φ (log ω.1 - log J ^ 2) = 0
  · exact z.trans_le pos
  · rw [indicator_of_mem (subset_toMeasurable _ E ⟨bad, z⟩)]; exact top _

variable (I : M.Integral)
include I

theorem pair_narrowAverage_low_le (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ n : ℕ in atTop, ∀ N > (0 : ℕ), ∀ j : ℕ, N + 2 * √n ≤ j → j ≤ n → ∀ A : Style M Z, A.Fits B n →
    ∀ t z, High n (Z.pos z) → pair (T.narrow c N n A t z) (R.low M.s j n) ≤ ε n := by
  obtain ⟨α, hα, wide⟩ := Wide.pair_wideAverage_low_le T R I
  obtain ⟨β, hβ, mix⟩ := le_wide T c M B
  obtain ⟨ε, hε, h⟩ := at_level (hα.add hβ) (wide.and <| mix.and <| (eventually_large M).and (eventually_log_ge B))
  refine ⟨ε, hε, h.mono fun n ⟨_, J, s, small, wide, mix, large, hB⟩ N p j gap le A f t z high => ?_⟩
  obtain ⟨k, φ, h, big, cover⟩ := exists_full T R large s gap le p hB
  linarith [mix N p n j k φ h big _ _ pairs_pair A A f f (cover A f) (cover A f) t z z, wide _ h t z (s.far high)]

omit [Averaging L] [Values T] I in
theorem eventually_pow_le (C : ℕ) : ∀ᶠ J in atTop, ∀ n, Serves J n → 0 < (n : ℝ) ^ C ∧ (n : ℝ) ^ C ≤ J :=
  (eventually_log_pow_le 1 (9 * C)).mono fun J h n s =>
    have := s.large; ⟨pow_pos (lt_of_lt_of_le (by positivity) s.lower) _, by grw [s.upper, ← pow_mul]; simpa using h⟩

theorem narrow_mul_theta_low_le (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ n : ℕ in atTop, ∀ N > (0 : ℕ), ∀ j : ℕ, N + 2 * √n ≤ j → j ≤ n →
    ∀ h ∈ Icc ((n : ℝ) ^ C)⁻¹ (n ^ C), ∀ t z P, High n (Z.pos z) → High n P → InMean (window D 1 P) (ε n) fun ω η =>
      ∀ A A' : Style M Z, A.Fits B n → A'.Fits B n →
        midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.narrow c N n A t z) (T.narrow c N n A' t (z * T.θ ω)) (R.low M.s j n) ≤ η := by
  obtain ⟨α, hα, wide⟩ := Wide.eventually_wide_midMean_low_le T R I
  obtain ⟨β, hβ, mix⟩ := le_wide T c M B
  obtain ⟨ε, hε, h⟩ := at_level (ε := fun J => α J + 4 * |β J|) (by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)))
    (wide.and <| mix.and <| (eventually_large M).and <| (eventually_log_ge B).and (eventually_pow_le C))
  refine ⟨ε, hε, h.mono fun n ⟨_, J, s, small, wide, mix, large, hB, pow⟩ N p j gap le b hb t z P high hP => ?_⟩
  obtain ⟨k, φ, h, big, cover⟩ := exists_full T R large s gap le p hB
  obtain ⟨pos, pow⟩ := pow n s
  have i := h.integrable_mid t b P (low R 1 M.s j n) z
  refine ⟨_, i.fun_add (integrable_const |β J|), ?_, ae_window fun q => (ae_liesOver D q).mono fun v r A A' f f' =>
    (mix N p n j k φ h big _ _ (pairs_mid r.regular _) A A' f f' (cover A f) (cover A' f') t _ _).trans (add_le_add le_rfl (le_abs_self _))⟩
  grw [integral_add i (integrable_const _), integral_const, smul_eq_mul, window_mass, ← small, add_le_add_iff_right]
  exact wide _ h t b (Icc_subset_Icc (by gcongr) pow hb) z (s.far high) P (s.far hP)

theorem midRampPairing_narrow_low_le (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ n : ℕ in atTop, ∀ N > (0 : ℕ), ∀ j : ℕ, N + 2 * √n ≤ j → j ≤ n →
    ∀ (t ξ) (p : Nat.Primes), M.Good p → High n ξ → 2 * log p ≤ ξ → InMean (placesOver D p) (ε n) fun v η =>
      ∀ a ≥ exp (ξ - t) / n ^ C * D.ord p v, ∀ A A' : Style M Z, A.Fits B n → A'.Fits B n → ∀ z, Z.pos z = ξ ∨ Z.pos z = ξ + log p →
        midRampPairing v a (T.narrow c N n A t z) (T.narrow c N n A' t z) (R.low M.s j n) ≤ η := by
  obtain ⟨α, hα, wide⟩ := Wide.wide_response_avg_low_le T R I
  obtain ⟨β, hβ, mix⟩ := le_wide T c M B
  obtain ⟨ε, hε, h⟩ := at_level (hα.add hβ) (wide.and <| mix.and <| (eventually_large M).and <| (eventually_log_ge B).and (eventually_pow_le C))
  refine ⟨ε, hε, h.mono fun n ⟨_, J, s, small, wide, mix, large, hB, pow⟩ N p j gap le t ξ q g high l => ?_⟩
  obtain ⟨k, φ, h, big, cover⟩ := exists_full T R large s gap le p hB
  obtain ⟨pos, pow⟩ := pow n s
  refine (wide _ h t ξ (s.far high) q g l).affine 1 (β J) zero_le_one (by simpa) ?_
  filter_upwards [ae_liesOver D q, ae_ord_pos D q] with v r o η wide a la A A' f f' z e
  grw [mix N p n j k φ h big _ _ (pairs_mid r.regular _) A A' f f' (cover A f) (cover A' f'), midRampPairing_self,
    wide z e a (le_trans (by gcongr) la), one_mul]

end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
end
end

-- SlidingFunctions/Levels/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology MeasureTheory Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {ℓ N n j k : ℕ} [hℓ : Fact ℓ.Prime] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) {R : Digits L ℓ} (c : Lead R) {M : Coefs ℓ} {A A' : Style M Z} {B κ : ℝ}

namespace BlindLevelPairingComparison

variable (M) in
theorem eventually_room : ∀ᶠ j : ℕ in atTop, ∀ N, 10 * N ≤ j → N + M.slack ≤ j ∧ ∀ n ≤ 2 * j, N + 2 * √n ≤ j := by
  filter_upwards [M.eventually_slack, eventually_cast_ge 32] with j h big N l
  refine ⟨h N l, fun n k => ?_⟩
  rify at l k
  linarith [show √n ≤ j / 4 from (sqrt_le_left (by positivity)).2 (by nlinarith)]

section
variable (A) (p : 0 < N) (l : N + M.slack ≤ j)
include p l

theorem norm_le_load (t z) : ‖T.narrow c N j A t z‖ ≤ T.load A z :=
  (T.norm_avg_le (marked T c A p l) t z).trans (T.total_mono (marked T c A p l).norm A.narrow.confined (A.norm_marks_le c _ _ _) z)

omit [Averaging L] in
theorem pair_marks (le : j ≤ n) (ζ) : 0 ≤ pair (A.marks c N n T.galois ζ) (R.low M.s j n) := by
  rw [Style.marks, pair_smul_left _ _ (A.nonneg ζ), Digits.low, ← R.flag_digits]
  exact mul_nonneg (A.nonneg ζ) (c.pair_mark_nonneg (M.ample p l _ _) le (A.finitary_shift ζ) (.digits _)
    ((dependsOn_digits _).mono (Finset.disjoint_coe.2 (disjoint_block (by simp))).subset_compl_right))

theorem pair_narrow (le : j ≤ n) (t z) : 0 ≤ pair (T.narrow c N n A t z) (R.low M.s j n) :=
  (T.total_nonneg (pair_marks T c A p l le) z).trans (T.le_pair_avg (marked T c A p (l.trans le)) t z (R.neutral_q _))

end

omit [Sheaves L] [Places L] [Averaging L] hℓ in
theorem on_low (s) (κ : ℝ) : (κ • R.low s j n).In (On (R.site '' (block 0 s 0 j ∪ range .inr))ᶜ ·) :=
  ((centred_q R subset_rfl).mono (R.disjoint_sites (disjoint_left.2 (by
    rintro (⟨_, _, _⟩ | _) <;> simp +contextual))).subset_compl_right).on.smul (isLat_class _) _

theorem d2_narrow_low (p : 0 < N) (l : N + k + M.slack ≤ j) (le : j ≤ n) (t) {z} (load : T.load A z ≤ κ) :
    d2 (T.narrow c N n A t z + κ • R.low M.s j n) (T.narrow c N j A t z + κ • R.low M.s j n) ≤
      √(2 * κ * pair (T.narrow c N n A t z) (R.low M.s j n)) + κ * markDigitError c k := by
  have l' : N + M.slack ≤ j := by omega
  have a := marked T c A p l'
  have b := marked T c A p (l'.trans le)
  have s := A.narrow.confined
  have r := s.marked (.const (R.low M.s j n))
  have up := T.d2_avg_add_le (R := R.low M.s j n) b s t z A.nonneg (R.neutral_q _) (pair_marks T c A p l' le)
  have down := (T.d2_avg_le (b.add r) (a.add r) t z).trans (T.total_mono ((b.add r).d2 (a.add r)) (s.mul (.const (markDigitError c k)))
    (fun ζ => d2_mark_low M _ c _ p l le (A.finitary_shift ζ) (A.nonneg ζ)) z)
  rw [T.avg_add_apart a r t z (fun _ => (c.on _ (dependsOn_arg _)).smul (isLat_class _) _) fun _ => on_low _ _,
    T.avg_const (y := R.low M.s j n) s A.nonneg (R.neutral_q _), T.total_mul_const] at down
  have e (y : L.SubspaceFlag) := Boxes.add_smul_add_smul y (R.low M.s j n) (T.total_nonneg A.nonneg z) (sub_nonneg.2 (show T.total A.strength z ≤ κ from load))
  rw [add_sub_cancel] at e
  have := pair_narrow T c A p l' le t z
  have := markDigitError_nonneg c k
  rw [← e, ← e]
  exact (d2_add_le ..).trans ((d2_triangle ..).trans ((add_le_add ((d2_comm ..).trans_le up) down).trans (by gcongr <;> exact load)))

theorem load_le_norm (M : Coefs ℓ) (B K : ℝ) : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N → ∃ j : ℕ, N + 2 * √n ≤ j ∧ j ≤ n ∧
    ∀ A : Style M Z, A.Fits B N → A.shift = 0 → ∀ t z,
      T.load A z / √M.s - (C + pair (T.narrow c N n A t z) (R.low M.s j n)) / √N ≤ ‖T.narrow c N n A t z‖ := by
  refine ⟨4 * B ^ 2 * (√K + 1 + c.C * √K), ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (M.slack ^ 2)] with N p big n l top
  obtain ⟨g, g1, g2⟩ : ∃ g : ℕ, 2 * √n ≤ g ∧ g < 2 * √n + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have le : N + g ≤ n := by rify at l p ⊢; linarith [show √n ≤ n / 3 from (sqrt_le_left (by positivity)).2 (by nlinarith)]
  have room : N + M.slack ≤ N + g := by rify; linarith [le_sqrt_of_sq_le (show (M.slack : ℝ) ^ 2 ≤ n from mod_cast by omega), sqrt_nonneg n]
  refine ⟨N + g, by simpa, le, fun A f e t z => ?_⟩
  have m := marked T c A p (room.trans le)
  have := A.narrow.confined
  have C0 := c.C_pos
  have s1 : 1 ≤ √M.s := by simpa using le_trans (by simp) M.independent.fintype_card_le_finrank
  have root : √n ≤ √K * √N := by rw [← sqrt_mul' _ (by positivity)]; gcongr
  have one (ζ) : A.strength ζ * (√N - c.C * √K * √M.s) ≤ pair (A.marks c N n T.galois ζ) (low R 0 M.s 0 n) := by
    rw [Style.marks, pair_smul_left _ _ (A.nonneg ζ)]
    refine mul_le_mul_of_nonneg_left ?_ (A.nonneg ζ)
    simp only [Lead.mark, e, Pi.zero_apply, add_zero]
    have v : IsVariable N (coefficient 0 n _) := (M.ample p room (A.type ζ) (T.galois ζ)).variesOn le fun _ _ _ => rfl
    have := (abs_pair_sub_le _ _ (low R 0 M.s 0 n)).trans (mul_le_mul_of_nonneg_right (c.near v) (by simp))
    grw [pair_smul_left _ _ (by positivity), R.norm_ones, card_block, Nat.sub_zero, Nat.cast_mul, sqrt_mul (by positivity), root] at this
    nth_rw 2 [low] at this
    rw [← R.flag_digits, R.pair_flag_of_factors v.reads_lead (.digits _) fun _ _ e => congrArg _ (dependsOn_coefficient _ _ _ (restrict_eq_iff_eqOn.1 e)),
      inv_mul_eq_div, div_sqrt, show c.C / √N * (√M.s * (√K * √N)) = c.C * √K * √M.s by field_simp] at this
    linarith [neg_le_of_abs_le this]
  have all : T.load A z * _ ≤ _ := (T.total_mul_const ..).ge.trans ((T.total_mono (A.narrow.confined.mul (.const (√N - c.C * √K * √M.s))) (m.pair (.const (low R 0 M.s 0 n))) one z).trans (T.le_pair_avg m t z (R.neutral_q _)))
  have near : d2 (low R 0 M.s 0 n) (R.low M.s (N + g) n) ≤ √M.s * (√N + (√K + 1)) := by
    rw [Digits.low, ← block, R.d2_q, show _ - _ = ones (block 0 M.s 0 (N + g)) by ext (⟨_, _, _⟩ | _) <;> simp [ones_apply]; clear * - le; grind,
      R.norm_ones, card_block, Nat.sub_zero, Nat.cast_mul, sqrt_mul (by positivity)]
    gcongr; rw [sqrt_le_left (by positivity)]; push_cast
    linarith [sq_sqrt N.cast_nonneg, sqrt_nonneg N, sqrt_nonneg K, sq_nonneg √K]
  have d := le_of_abs_le ((abs_pair_sub_le _ _ (T.narrow c N n A t z)).trans (mul_le_mul_of_nonneg_right near (by simp)))
  simp only [Flag.pair_comm _ (T.narrow c N n A t z)] at d
  have a := mul_le_mul_of_nonneg_right ((norm_le_load T c A p (room.trans le) t z).trans (load_le T f z)) (show 0 ≤ √M.s * (√K + 1) by positivity)
  have b := mul_le_mul_of_nonneg_right (load_le T f z) (show 0 ≤ c.C * √K * √M.s by positivity)
  rw [sub_le_iff_le_add, add_div' _ _ _ (by positivity), div_le_div_iff₀ (by linarith) (by positivity)]
  linarith [le_mul_of_one_le_right (pair_narrow T c A p room le t z) s1]

variable [Values T] (I : M.Integral)
include I

theorem pair_narrow_low_le (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A : Style M Z, A.Fits B j →
    ∀ t z, High n (Z.pos z) → pair (T.narrow c N n A t z) (R.low M.s j n) ≤ ε j := by
  obtain ⟨α, hα, flat⟩ := pair_narrowAverage_low_le T c I B
  obtain ⟨ε, hε, above⟩ := exists_tiny_above hα
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 flat, above, eventually_room M] with j flat above room N p l n hn A f t z high
  exact (flat n hn.1 N p j ((room N l).2 n hn.2) hn.1 A (f.mono le_rfl hn.1) t z high).trans (above.2 n hn.1)

theorem lower (big : 4 * B ^ 2 ≤ κ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A : Style M Z, A.Fits B j →
    ∀ t z, High n (Z.pos z) → d2 (T.narrow c N n A t z + κ • R.low M.s j n) (T.narrow c N j A t z + κ • R.low M.s j n) ≤ ε j := by
  obtain ⟨α, hα, flat⟩ := pair_narrow_low_le T c I B
  obtain ⟨β, hβ, small⟩ := exists_tiny_slip_le c
  have : 0 ≤ κ := le_trans (by positivity) big
  refine ⟨fun j => √(2 * κ * α j) + κ * β j, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [flat, small, eventually_log_pow_le 4 3, eventually_ge_atTop (4 * M.slack + 4)] with j flat small a b N p l n hn A f t z high
  grw [d2_narrow_low T c (k := j / 2) p (by omega) hn.1 t ((load_le T f z).trans big), flat N p l n hn A f t z high,
    small _ (by linarith [show (j : ℝ) ≤ 4 * (j / 2 : ℕ) from mod_cast by omega])]

theorem norm_step (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A : Style M Z, A.Fits B j →
    ∀ t z, High n (Z.pos z) → |‖T.narrow c N n A t z‖ ^ 2 - ‖T.narrow c N j A t z‖ ^ 2| ≤ ε j := by
  obtain ⟨κ, big⟩ := exists_ge_ge (4 * B ^ 2) 0
  obtain ⟨big, κ0⟩ := big
  obtain ⟨α, hα, flat⟩ := pair_narrow_low_le T c I B
  obtain ⟨β, hβ, down⟩ := lower T c I big
  refine ⟨fun j => 2 * (κ + κ * √(M.s * j)) * β j + 2 * κ * α j, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [flat, down, eventually_room M] with j flat down room N p l n hn A f t z high
  replace room := (room N l).1
  have size (m) (k : j ≤ m) : ‖T.narrow c N m A t z + κ • R.low M.s j n‖ ≤ κ + κ * √(M.s * j) := by
    have := d2_add_add_le (T.narrow c N m A t z) 0 (κ • R.low M.s j n) 0
    simp only [add_zero, d2_zero] at this
    grw [this, norm_le_load T c A p (room.trans k), load_le T f, big, Flag.norm_smul _ κ0, Digits.low, ← block, R.norm_ones, card_block,
      show n - j ≤ j by grind, Nat.cast_mul]
  have d : |‖T.narrow c N n A t z + κ • R.low M.s j n‖ ^ 2 - ‖T.narrow c N j A t z + κ • R.low M.s j n‖ ^ 2| ≤ 2 * (κ + κ * √(M.s * j)) * β j := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (by simp) (by simp))]
    exact mul_le_mul (by linarith [size n hn.1, size j le_rfl])
      (le_trans (by simpa using abs_dist_sub_le (Sq.mk _) (Sq.mk _) (Sq.mk 0)) (down N p l n hn A f t z high)) (abs_nonneg _) (by positivity)
  have o := centred_narrow T c A p room t z
  rw [Flag.norm_add_sq, Flag.norm_add_sq, (factors_on disjoint_compl_right).pair_eq o.on (on_low _ κ), o.mean, pair_smul_right _ _ κ0, abs_le] at d
  rw [abs_le]; constructor <;>
    linarith [mul_le_mul_of_nonneg_left (flat N p l n hn A f t z high) κ0, mul_nonneg κ0 (pair_narrow T c A p room hn.1 t z), d.1, d.2]

theorem ramp_level_bound (B : ℝ) : ∃ κ > (0 : ℝ), ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ∈ Icc j (2 * j), ∀ A A' : Style M Z, A.Fits B j →
    A'.Fits B j → ∀ t z z', High n (Z.pos z) → High n (Z.pos z') → ∀ v a η, ∀ s > 0,
      let δ (l) := rampDist v a (T.narrow c N l A t z) (T.narrow c N l A' t z')
      (midRampPairing v a (T.narrow c N n A t z) (T.narrow c N n A' t z') (R.low M.s j n) ≤ η → |δ n - δ j| ≤ 2 * κ / s * η + (s + |ε j|)) ∧
      (response v a (T.narrow c N n A t z) (R.low M.s j n) ≤ η → response v a (T.narrow c N n A' t z') (R.low M.s j n) ≤ η →
        δ j ≤ δ n + (2 * κ / s * η + (s + |ε j|))) := by
  obtain ⟨κ, big⟩ := exists_gt (4 * B ^ 2)
  have κ0 : 0 < κ := lt_of_le_of_lt (by positivity) big
  obtain ⟨ε, hε, down⟩ := lower T c I big.le
  refine ⟨κ, κ0, fun j => 2 * ε j, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [down, eventually_room M] with j down room N p l n hn A A' f f' t z z' high high' v a η s s0
  replace room := (room N l).1
  have d := (rampDist_le_l2Dist v a ..).trans (down N p l n hn A f t z high)
  have d' := (rampDist_le_l2Dist v a ..).trans (down N p l n hn A' f' t z' high')
  have e := rampDist_add_apart v a (centred_narrow T c A p room t z).on (centred_narrow T c A' p room t z').on (on_low (n := n) _ κ)
  have q := mul_nonneg κ0.le (pair_narrow T c A p room hn.1 t z)
  have q' := mul_nonneg κ0.le (pair_narrow T c A' p room hn.1 t z')
  rw [← pair_smul_right _ _ κ0.le] at q q'
  have root {x} (h : x ^ 2 ≤ 8 * (κ * η)) : |x| ≤ 2 * κ / s * η + s := by
    rw [div_mul_eq_mul_div, div_add' _ _ _ s0.ne', le_div_iff₀ s0]; linarith [sq_nonneg (|x| - 2 * s), sq_abs x]
  simp only [← mul_le_mul_iff_right₀ (c := η) κ0, ← midRampPairing_smul_right _ _ _ _ _ κ0.le, ← rampPairing_smul_right _ _ _ _ κ0.le]
  generalize T.narrow c N n A t z = y, T.narrow c N n A' t z' = y', T.narrow c N j A t z = w, T.narrow c N j A' t z' = w', κ • R.low M.s j n = r at *
  have k (y y' w w' : L.SubspaceFlag) : rampDist v a y y' ≤ rampDist v a y w + (rampDist v a w w' + rampDist v a y' w') := by
    grw [rampDist_comm v a y', ← rampDist_triangle, ← rampDist_triangle]
  have up := k (y + r) (y' + r) (w + r) (w' + r)
  replace down := k (w + r) (w' + r) (y + r) (y' + r)
  rw [rampDist_comm v a (w + r) (y + r), rampDist_comm v a (w' + r)] at down
  have := le_abs_self (2 * ε j)
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · have := abs_le.1 (root ((sq_rampDist_sub_le v a q q').trans (by linarith)))
    rw [abs_le]; constructor <;> linarith
  · have one {y} (q : 0 ≤ pair y r) (h : response v a y r ≤ κ * η) := le_of_abs_le <| root (x := 2 * √(2 * (response v a y r - pair y r))) <| by
      rw [mul_pow, sq_sqrt (by linarith [pair_le_rampPairing v a y r])]; linarith
    linarith [one q h, one q' h', rampDist_add_le v a y y' r]

theorem ladder_window (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ h ∈ Icc ((j : ℝ) ^ C)⁻¹ (j ^ C), ∀ t z P,
    High n (Z.pos z) → High n P → InMean (window D 1 P) (ε j) fun ω η => ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
      let δ (l) := rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.narrow c N l A t z) (T.narrow c N l A' t (z * T.θ ω)); |δ n - δ j| ≤ η := by
  obtain ⟨κ, κ0, ε, hε, step⟩ := ramp_level_bound T c I B
  obtain ⟨α, hα, flat⟩ := narrow_mul_theta_low_le T c I B C
  obtain ⟨β, hβ, above⟩ := exists_tiny_above hα
  obtain ⟨s, hs, sq⟩ := Boxes.exists_tiny_sq hβ
  obtain ⟨η, hη, sum⟩ := Tiny.levels (f := fun j => 2 * κ * s j + 4 * (s j + |ε j|)) (by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)))
  refine ⟨η, hη, ?_⟩
  filter_upwards [sum, eventually_forall_ge_atTop.2 flat, eventually_forall_ge_atTop.2 ((eventually_room M).and (step.and (above.and sq))), eventually_gt_atTop 0]
    with j sum flat H j0 N p hN n hn h hh t z P high hP
  let δ (A A' : Style M Z) (ω : PrimePlace L) (l) := rampDist ω.2 (D.thick h (Z.pos z - t) ω) (T.narrow c N l A t z) (T.narrow c N l A' t (z * T.θ ω))
  let Q (l m ω η) := ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j → |δ A A' ω m - δ A A' ω l| ≤ η
  refine sum n hn (fun l x => InMean (window D 1 P) x (Q l n)) (fun x h => .zero h (by simp [Q])) fun l a m b c d x y ih le => ?_
  obtain ⟨room, step, ⟨-, above⟩, s0, sq⟩ := H l a
  have jm := a.trans b
  refine InMean.add (Q := Q l m) ?_ ih le fun ω x y h k A A' f f' => by grw [abs_sub_le _ (δ A A' ω m), h A A' f f', k A A' f f', add_comm]
  refine (flat m jm N p l ((room N (hN.trans a)).2 m c) b h (Icc_subset_Icc (by gcongr) (by gcongr) hh) t z P (high_of_le high d) (high_of_le hP d)).affine
    (2 * κ / s l) (s l + |ε l|) (by positivity) (by grw [above m b, sq, window_mass]; apply le_of_eq; field_simp) (.of_forall fun ω η k A A' f f' => ?_)
  exact (step N p (hN.trans a) m ⟨b, c⟩ A A' (f.mono le_rfl a) (f'.mono le_rfl a) t z _ (high_of_le high d)
    ((high_of_le high d).trans (by simp [Z.pos_mul, T.pos_θ, log_natCast_nonneg])) _ _ η _ s0).1 (k A A' (f.mono le_rfl jm) (f'.mono le_rfl jm))

theorem ladder_prime (B : ℝ) (C : ℕ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ (t ξ) (p : Nat.Primes), M.Good p → High n ξ →
    2 * log p ≤ ξ → WithError D p (ε j) fun v η => ∀ a ≥ exp (ξ - t) / j ^ C * D.ord p v, ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
      ∀ z z', Z.pos z = ξ ∨ Z.pos z = ξ + log p → Z.pos z' = ξ ∨ Z.pos z' = ξ + log p →
        let δ (l) := rampDist v a (T.narrow c N l A t z) (T.narrow c N l A' t z')
        δ j ≤ δ n + η ∧ (z = z' → δ n ≤ δ j + η) := by
  obtain ⟨κ, κ0, ε, hε, step⟩ := ramp_level_bound T c I B
  obtain ⟨α, hα, flat⟩ := midRampPairing_narrow_low_le T c I B C
  obtain ⟨β, hβ, above⟩ := exists_tiny_above hα
  obtain ⟨s, hs, sq⟩ := Boxes.exists_tiny_sq hβ
  obtain ⟨η, hη, sum⟩ := Tiny.levels (f := fun j => 2 * κ * s j + (s j + |ε j|)) (by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)))
  refine ⟨η, hη, ?_⟩
  filter_upwards [sum, eventually_forall_ge_atTop.2 flat, eventually_forall_ge_atTop.2 ((eventually_room M).and (step.and (above.and sq))), eventually_gt_atTop 0]
    with j sum flat H j0 N N0 hN n hn t ξ p g high hp
  let Q (l m v η) := ∀ a ≥ exp (ξ - t) / j ^ C * D.ord p v, ∀ A A' : Style M Z, A.Fits B j → A'.Fits B j →
    ∀ z z', Z.pos z = ξ ∨ Z.pos z = ξ + log p → Z.pos z' = ξ ∨ Z.pos z' = ξ + log p →
      let δ (l) := rampDist v a (T.narrow c N l A t z) (T.narrow c N l A' t z'); δ l ≤ δ m + η ∧ (z = z' → δ m ≤ δ l + η)
  refine sum n hn (fun l x => InMean (placesOver D p) x (Q l n)) (fun x h => .zero h (by simp [Q])) fun l a m b c d x y ih le => ?_
  obtain ⟨room, step, ⟨-, above⟩, s0, sq⟩ := H l a
  have jm := a.trans b
  refine InMean.add (Q := Q l m) ?_ ih le fun v x y h k r hr A A' f f' z z' e e' => ?_
  swap
  · obtain ⟨h, h'⟩ := h r hr A A' f f' z z' e e'; obtain ⟨k, k'⟩ := k r hr A A' f f' z z' e e'
    dsimp only at h h' k k' ⊢; exact ⟨by linarith, fun e => by linarith [h' e, k' e]⟩
  refine (flat m jm N N0 l ((room N (hN.trans a)).2 m c) b t ξ p g (high_of_le high d) hp).affine
    (2 * κ / s l) (s l + |ε l|) (by positivity) (by grw [above m b, sq, probReal_univ]; apply le_of_eq; field_simp) ?_
  filter_upwards [ae_ord_pos D p] with v o η k r hr A A' f f' z z' e e'
  replace k {A A'} (f : Style.Fits A B j) (f' : Style.Fits A' B j) := k r (le_trans (by gcongr) hr) A A' (f.mono le_rfl jm) (f'.mono le_rfl jm)
  have far {z} (e : Z.pos z = ξ ∨ Z.pos z = ξ + log p) : High m (Z.pos z) :=
    (high_of_le high d).trans (by obtain e | e := e <;> simp [e, log_natCast_nonneg])
  obtain ⟨h, h'⟩ := step N N0 (hN.trans a) m ⟨b, c⟩ A A' (f.mono le_rfl a) (f'.mono le_rfl a) t z z' (far e) (far e') v r η _ s0
  refine ⟨h' (by simpa using k f f z e) (by simpa using k f' f' z' e'), ?_⟩
  rintro rfl
  exact sub_le_iff_le_add'.1 (le_of_abs_le (h (k f f' z e)))

theorem ladder_norm (B : ℝ) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ N > 0, 10 * N ≤ j → ∀ n ≥ j, ∀ A : Style M Z, A.Fits B j → ∀ t z, High n (Z.pos z) →
    |‖T.narrow c N n A t z‖ ^ 2 - ‖T.narrow c N j A t z‖ ^ 2| ≤ ε j := by
  obtain ⟨ε, hε, step⟩ := norm_step T c I B
  obtain ⟨η, hη, sum⟩ := hε.levels
  refine ⟨η, hη, ?_⟩
  filter_upwards [sum, eventually_forall_ge_atTop.2 step] with j sum step N p hN n hn A f t z high
  refine sum n hn (fun l x => |‖T.narrow c N n A t z‖ ^ 2 - ‖T.narrow c N l A t z‖ ^ 2| ≤ x) (by simp) fun l a m b b' d x y ih le => ?_
  grw [abs_sub_le _ (‖T.narrow c N m A t z‖ ^ 2), ih, step l a N p (hN.trans a) m ⟨b, b'⟩ A (f.mono le_rfl a) t z (high_of_le high d), add_comm, le]

theorem le_norm (B : ℝ) : ∃ C, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ A : Style M Z, A.Fits B N → A.shift = 0 → ∀ t z, High n (Z.pos z) →
    T.load A z / √M.s - C / √N ≤ ‖T.narrow c N n A t z‖ := by
  obtain ⟨C, bound⟩ := load_le_norm T c M B 10
  obtain ⟨α, hα, flat⟩ := pair_narrowAverage_low_le T c I B
  obtain ⟨β, hβ, down⟩ := ladder_norm T c I B
  refine ⟨C + 1 + 1, ?_⟩
  filter_upwards [bound, eventually_forall_ge_atTop.2 (flat.and (down.and ((hα.eventually_le one_pos).and (hβ 1)))), eventually_gt_atTop 0]
    with N bound H p n l A f e t z high
  have ten : N ≤ 10 * N := by omega
  obtain ⟨flat, down, a, b⟩ := H _ ten
  obtain ⟨j, gap, le, bound⟩ := bound _ le_rfl (by simp)
  specialize bound A f e t z
  grw [flat N p j gap le A (f.mono le_rfl ten) t z (high_of_le high l), a] at bound
  have := neg_le_of_abs_le ((down N p le_rfl n l A (f.mono le_rfl ten) t z high).trans ((le_of_abs_le b).trans
    (show _ ≤ (1 / √N) ^ 2 by rw [one_div, inv_pow, sq_sqrt (by positivity), pow_one]; gcongr)))
  have n0 := (T.narrow c N n A t z).norm_nonneg
  have : ‖T.narrow c N (10 * N) A t z‖ ≤ ‖T.narrow c N n A t z‖ + 1 / √N :=
    le_of_sq_le_sq (by linarith [show 0 ≤ ‖T.narrow c N n A t z‖ * (1 / √N) by positivity]) (by positivity)
  rw [add_div]; linarith

end BlindLevelPairingComparison

open BlindLevelPairingComparison
variable [Values T]

theorem ladder (I : M.Integral) : Ladder T c M where
  lower B := ⟨4 * B ^ 2 + 1, by positivity, lower T c I (by simp)⟩
  norm := ladder_norm T c I
  window B C := (ladder_window T c I B C).imp fun _ h => ⟨h.1, h.2.mono fun _ h N p l n k A A' f f' b hb t z P high hP =>
    (h N p l n k b hb t z P high hP).integral_le (fun _ => abs_nonneg _) fun _ _ h => h A A' f f'⟩
  prime := ladder_prime T c I
  le_norm := le_norm T c I

theorem weakBound (I : T.MostlyIntegral M) : WeakBound T c M := by
  refine ⟨fun B K ε p => ?_⟩
  obtain ⟨C, bound⟩ := load_le_norm T c M B K
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos p) K
  filter_upwards [bound, eventually_forall_ge_atTop.2 (eventually_pair_narrow_low_le T c I B δ0), eventually_gt_atTop 0,
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (C + 1)).eventually_le_const (half_pos p)]
    with N bound flat N0 (big : _ / √N ≤ _) n l top A f e t z high
  obtain ⟨j, gap, le, bound⟩ := bound n l top
  grw [← bound A f e t z, flat n (by omega) N N0 j gap le A (f.mono le_rfl (by omega)) t z high, top, ← add_assoc, add_div, big, div_div,
    mul_self_sqrt N.cast_nonneg, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  linarith

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/FunctionSpace/Shift.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {N n : ℕ} {x : Fin M.s → ℤ_[ℓ]}

namespace Space

theorem ae_small (h : M.IsIntegral x) : ∃ (C : ℕ) (P : ℝ), ∀ᵐ ω ∂weights D, P ≤ log ω.1 → M.Small x (T.galois (T.θ ω)) (ω.1 ^ C) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨P, g⟩ := eventually_atTop.1 (M.unramified.and (eventually_ne_atTop ℓ))
  refine ⟨C, P, ae_weights.2 fun p => (T.isFrobenius p).mono fun v ⟨σ, f, i⟩ l => ?_⟩
  obtain ⟨u, n⟩ := g p (mod_cast l.trans (log_le_self (by simp)))
  have : M.act (T.galois (T.θ (p, v))) = M.act σ := by rw [← mul_one (M.act σ), ← u p.2 _ i, ← map_mul, mul_inv_cancel_left]
  unfold Coefs.Small Coefs.int Coefs.form
  rw [this]; exact h p σ ⟨p.2, n, u p.2⟩ f

variable [Averaging L]

theorem exists_push (h : M.IsIntegral x) (p : 0 < N) (n : ℕ) (W : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ z in comap Z.pos atTop, ∃ k ≥ n, High k (Z.pos z) ∧
    ∀ (A A' : Style M Z) (u : Controls ℓ → ℝ), (∀ ζ, A.strength ζ ≠ 0 → |Z.pos ζ| ≤ W) → Finitary u →
      A.Shifted A' (fun i ζ y => u y * M.int x i (T.galois (ζ * z))) →
        ∃ γ, ∀ t, d2 (T.narrow c N k A' t z) (R.gate γ • T.narrow c N k A t z) ≤ T.total A.strength z * ε := by
  obtain ⟨C, P, small⟩ := ae_small T h
  obtain ⟨η, q, near⟩ := c.exists_d2_mark_le N e
  have o : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  have : ∀ᶠ j : ℕ in atTop, n + (N + M.slack) ≤ j ^ 2 ∧ P + W ≤ j ∧ exp (C * (j + 1 + W)) / ℓ ^ j ^ 2 ≤ η := by
    filter_upwards [eventually_ge_atTop (n + (N + M.slack)), eventually_cast_ge (P + W), eventually_cast_ge ((C + 1) / log ℓ),
      eventually_cast_ge (C * (1 + W) - log η)] with j a b c d
    refine ⟨by nlinarith, b, ?_⟩
    rw [← log_le_log_iff (by positivity) q, log_div (by positivity) (by positivity), log_exp, log_pow, Nat.cast_pow]
    nlinarith [(div_le_iff₀ (log_pos o)).1 c, j.cast_nonneg (α := ℝ)]
  filter_upwards [((tendsto_nat_floor_atTop.eventually this).and (eventually_ge_atTop 0)).comap Z.pos] with z ⟨⟨l, a, b⟩, z0⟩
  refine ⟨⌊Z.pos z⌋₊ ^ 2, by omega, le_trans ?_ (Nat.floor_le z0), fun A A' u w f s => ?_⟩
  · rw [one_div, rpow_inv_le_iff_of_pos (by simp) (by simp) (by simp)]
    exact_mod_cast (Nat.le_self_pow two_ne_zero _).trans (pow_mul ⌊Z.pos z⌋₊ 2 2).ge
  generalize ⌊Z.pos z⌋₊ ^ 2 = k at *
  have m (A : Style M Z) : Marked (A.marks c N k T.galois) := let ⟨_, _, h⟩ := A.exists_isMarking c p (by omega) (map_continuous T.galois); h.marked
  let v (a : ℝ) := (⌊a * ℓ ^ k⌋ : ℤ_[ℓ]) • (M.act (T.galois z) *ᵥ x)
  refine ⟨SlidingFunctions.push 0 k fun y => v (u y), fun t => ?_⟩
  rw [Tower.narrow, Tower.narrow, ← T.avg_aut (m A), ← T.total_mul_const]
  refine (T.d2_avg_le (m A') ((m A).aut _) t z).trans (integral_mono_of_nonneg (.of_forall fun _ => d2_nonneg ..)
    ((T.integrable_total A.narrow.confined z).mul_const ε) (small.mono fun ω small => ?_))
  simp only [Style.marks, s.1, s.2, aut_smul, c.push_mark (f.map v), d2_smul _ _ (A.nonneg _)]
  by_cases n : A.strength (T.θ ω * z⁻¹) = 0
  · simp [n]
  have w := abs_le.1 (T.pos_θ_mul_inv z ω ▸ w _ n)
  obtain ⟨i, size⟩ := small (by linarith [Nat.floor_le z0]) (A.type (T.θ ω * z⁻¹))
  refine mul_le_mul_of_nonneg_left (near (M.ample p (by omega) ..) (A'.finitary_shift _)
    (((A.finitary_shift (T.θ ω * z⁻¹)).pair f).of_factors fun _ _ e => by simp_all only [Prod.mk.injEq]) fun y => ?_) (A.nonneg _)
  have : M.form (A.type (T.θ ω * z⁻¹)) (T.galois (T.θ ω * z⁻¹)) ⬝ᵥ v (u y) =
      (⌊u y * ℓ ^ k⌋ * M.int x (A.type (T.θ ω * z⁻¹)) (T.galois (T.θ ω)) : ℤ) := by
    rw [Int.cast_mul, ← i, dotProduct_smul, dotProduct_mulVec, Coefs.form, vecMul_vecMul, ← map_mul, ← map_mul, inv_mul_cancel_right]; rfl
  rw [this, s.3, dist_add_left, fracPow_intCast, inv_mul_cancel_right, dist_eq_norm, ← AddCircle.coe_sub, Int.cast_mul]
  generalize (M.int .. : ℝ) = r at size
  grw [QuotientAddGroup.norm_mk_le_norm, ← b, show u y * r - ⌊u y * ℓ ^ k⌋ * r / ℓ ^ k = Int.fract (u y * ℓ ^ k) * r / ℓ ^ k by
    rw [Int.fract]; field_simp, norm_eq_abs, abs_div, abs_mul, size, Int.abs_fract, Int.fract_lt_one, one_mul, abs_of_pos (by positivity)]
  gcongr
  refine le_exp_of_log_le ?_
  rw [log_pow]; gcongr; linarith [Nat.lt_floor_add_one (Z.pos z)]

end Space

theorem Tower.push_integral [Averaging L] [Ladder T c M] (B : ℝ) (h : M.IsIntegral x) : ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n →
    ∀ᶠ z in comap Z.pos atTop, ∀ (A A' : Style M Z) (u : Controls ℓ → ℝ) (t), A.Fits B n → Finitary u →
      A.Shifted A' (fun i ζ y => u y * M.int x i (T.galois (ζ * z))) → |‖T.narrow c N n A' t z‖ ^ 2 - ‖T.narrow c N n A t z‖ ^ 2| ≤ ε n := by
  obtain ⟨ε, _, ladder⟩ := Ladder.norm (T := T) (c := c) (M := M) B
  obtain ⟨η, _, pos⟩ := exists_tiny (P := fun _ _ => True) (by simp)
  refine ⟨fun n => 2 * ε n + η n, by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done)), ?_⟩
  filter_upwards [ladder, pos, M.eventually_slack] with n ladder ⟨pos, _⟩ slack N p l
  let Λ := B * (8 * (n : ℝ) ^ (1 / 20 : ℝ) + 4)
  filter_upwards [Space.exists_push T c h p n (n ^ (1 / 20 : ℝ)) (ε := η n / (2 * Λ ^ 2 + 1)) (by positivity)] with z ⟨k, nk, high, push⟩ A A' u t f fin s
  obtain ⟨γ, d⟩ := push A A' u @f.near fin s
  have tot {A : Style M Z} (f : A.Fits B n) : T.total A.strength z ≤ Λ :=
    T.total_le (fun ζ => (abs_of_nonneg (A.nonneg ζ)).trans_le (f.le ζ)) (by positivity) @f.near z
  have bd {A : Style M Z} (f : A.Fits B n) : ‖T.narrow c N k A t z‖ ≤ Λ :=
    let ⟨_, _, m⟩ := A.exists_isMarking c p ((slack N l).trans nk) (map_continuous T.galois)
    (T.norm_avg_le m.marked t z).trans ((T.total_mono m.marked.norm A.narrow.confined (A.norm_marks_le c N k _) z).trans (tot f))
  have : 0 ≤ Λ := (bd f).trans' (by simp)
  have : |‖T.narrow c N k A' t z‖ ^ 2 - ‖T.narrow c N k A t z‖ ^ 2| ≤ η n := by
    have d := (Flag.abs_norm_sub_le ..).trans (d t)
    rw [norm_aut] at d
    grw [sq_sub_sq, abs_mul, d, tot f, abs_of_nonneg (add_nonneg (by simp) (by simp)), bd f, bd (s.fits f)]
    field_simp; linarith
  have a := ladder N p l k nk A f t z high
  have b := ladder N p l k nk A' (s.fits f) t z high
  rw [abs_le] at *
  constructor <;> linarith

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Values/Crossing/Surjectivity.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Crossing
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window log_prime_pos)
open Rules (IsOpenProfile mass)
open Marks (MeanLE)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h a τ r ξ e e' ι P : ℝ}
  {p : Nat.Primes} {X : L.Sub Unit}

theorem half_le_log (p : Nat.Primes) : 1 / 2 ≤ log p := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast p.2.two_le))

theorem integral_of_tiles {G : Type} [Fintype G] [Nonempty G] {u : Z → ℝ} {x : ℕ × G → Z} (b : BddReal u) (low : ∀ z, -1 ≤ u z) (i : ι ∈ Ioc 0 (1 / 4))
    (l : 1 / 2 ≤ P) (pe : 0 ≤ e') (pos : ∀ i, Z.pos (x i) = i.1 * ι) (n : ∀ s ≥ ξ - 1, Nearly (onBand Z s) e (0 ≤ u ·))
    (k : ∀ z, ξ - 1 ≤ Z.pos z → ∑ i ∈ .range ⌊P / ι⌋₊ ×ˢ .univ, u (z * x i) ≤ ⌊P / ι⌋₊ * Fintype.card G * e') :
    ∫ z in unitBand Z ξ, u z ≤ 8 * P * (e + e') := by
  have := (n ξ (by simp)).nonneg; have pι := i.1
  let U s := ∫ z in unitBand Z s, max (u z) 0
  have int s : IntegrableOn (fun z => max (u z) 0) (unitBand Z s) := (b.max (.const 0)).integrable
  have sum (s) (m : ξ - 1 ≤ s) : ∑ i ∈ .range ⌊1 / 2 / ι⌋₊, U (s + i * ι) ≤ P / ι * (e + e') := by
    have v := setIntegral_mono_on (μ := volume) (integrable_finsetSum _ fun i _ => (b.comp (measurable_mul_const (x i))).integrable) (integrable_const _)
      (band_measurableSet Z s) fun z j => k z (m.trans j.1)
    have t (i) : ∫ z in unitBand Z s, u (z * x i) = ∫ z in unitBand Z (s + i.1 * ι), u z :=
      pos i ▸ (preserving_mul (x i) s).integral_comp (measurableEmbedding_mulRight _) u
    rw [integral_finsetSum _ fun i _ => (b.comp (measurable_mul_const (x i))).integrable] at v
    replace v : ∑ i ∈ .range ⌊P / ι⌋₊, ∫ z in unitBand Z (s + i * ι), u z ≤ ⌊P / ι⌋₊ * e' := le_of_mul_le_mul_left (a := (Fintype.card G : ℝ))
      (by simp [t, Finset.sum_product, ← Finset.mul_sum] at v; linarith) (by positivity)
    have w (i : ℕ) : U (s + i * ι) ≤ (∫ z in unitBand Z (s + i * ι), u z) + e := by
      have := ((n (s + i * ι) (m.trans (by simp; positivity))).imp (Q := fun z => max (u z) 0 - u z ≤ 0) (by simp)).integral_le le_rfl zero_le_one
        fun z => by grind
      rw [integral_sub (int _) b.integrable] at this; linarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := .range ⌊P / ι⌋₊) (by gcongr) fun _ _ _ => by positivity).trans ?_
    grw [Finset.sum_le_sum fun i _ => w i, Finset.sum_add_distrib, v, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.floor_le (by positivity)]; linarith
  have two (i) (m : i ∈ Finset.range ⌊1 / 2 / ι⌋₊) : U ξ ≤ U (ξ - 1 + i * ι) + U (ξ + i * ι) := by
    have a : i * ι ≤ 1 / 2 := (le_div_iff₀ pι).1 (Nat.lt_of_lt_floor (Finset.mem_range.1 m)).le
    have b : 0 ≤ i * ι := by positivity
    exact (setIntegral_mono_set ((int _).union (int _)) (.of_forall fun _ => le_max_right ..) (.of_forall fun z (m : z ∈ unitBand Z ξ) =>
      show z ∈ unitBand Z _ ∪ unitBand Z _ by simp only [unitBand] at m ⊢; grind)).trans
      (setIntegral_union (by simp only [unitBand]; grind) (band_measurableSet ..) (int (ξ - 1 + i * ι)) (int (ξ + i * ι))).le
  replace two := Finset.sum_le_sum two
  have q : 1 / 4 / ι ≤ ⌊1 / 2 / ι⌋₊ := le_trans (by field_simp; linarith [i.2]) (Nat.sub_one_lt_floor _).le
  have : 0 ≤ U ξ := by positivity
  grw [Finset.sum_add_distrib, sum _ le_rfl, sum ξ (by simp), Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← q] at two
  exact (integral_mono b.integrable (int ξ) fun _ => le_max_left ..).trans (by field_simp at two; linarith)

variable (A) in
def Apart (h : ℝ) (p : Nat.Primes) (v : L.Place) (a : ℝ) : Prop := ∀ (I : Type) (ξ) (z : I → Z) (s : Finset I),
  (∀ i j x, 0 < A.outer (x * (z i)⁻¹) → 0 < A.outer (x * (z j)⁻¹) → i = j) → (∀ i ∈ s, Z.pos (z i) ∈ Icc ξ (ξ + log p - A.ι)) →
    rk (s.inf fun i => redAt v a (A.K h (z i))) = 1 - s.card * (h * A.μ)

theorem ae_apart (g : p ∈ A.C.good) (ph : 0 < h) (l : h ≤ A.R) (w : h * log p < A.w) : ∀ᵐ v ∂placesOver D p, ∀ a > 0, Apart A h p v a := by
  filter_upwards [A.C.apart_all p g, ae_liesOver D p] with v apart o a pa I ξ z s d m
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    let V := Z.pos ⁻¹' Ioo (ξ - A.t) (ξ - A.t + log p)
    let U := ⋃ j ∈ s, {x | 0 < A.outer (x * (z j)⁻¹)}
    have mem {j x} (k : j ∈ s.cons i n) (q : 0 < A.outer (x * (z j)⁻¹)) : x ∈ V := by
      have := A.pos_mem q; simp at this; constructor <;> linarith [(m j k).1, (m j k).2]
    have sub : U ⊆ V := iUnion₂_subset fun j k _ => mem (by simp [k])
    have oV := Local.isOpenProfile_constIndicatorProfile_Icc (U := V) ph.le (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
    have oU := Local.isOpenProfile_constIndicatorProfile_Icc (U := U) ph.le (isOpen_biUnion fun j _ => (A.open_outer.shift (z j)).lsc.isOpen_preimage 0)
      (sub.trans (preimage_mono Ioo_subset_Icc_self))
    have le {W : Set Z} (j) (k : ∀ x, 0 < A.outer (x * (z j)⁻¹) → x ∈ W) : Z.shift (z j) (h • A.outer) ≤ constIndicatorProfile h W :=
      le_indicator (fun _ _ => mul_le_of_le_one_right ph.le (A.outer_le _)) fun x n => mul_nonpos_of_nonneg_of_nonpos ph.le (not_lt.1 (mt (k x) n))
    have top : _ ⊔ constIndicatorProfile h U ≤ constIndicatorProfile h V := sup_le (le i fun _ => mem (by simp)) (indicator_le_indicator_of_subset sub fun _ => ph.le)
    have f := A.isOpen_outer ph.le (z i)
    have fits : _ < (A.w : ℝ) := (Rules.mass_mono (f.sup oU).profile oV.profile top).trans_lt (by
      simpa [V, Motives.Values.mass_constIndicatorProfile_preimage, (log_prime_pos p).le, mul_comm] using w)
    have e := o.regular.sup_eq_top pa <| apart A.w _ _ _ f oU fits (le_antisymm (fun x => not_lt.1 fun k => by
      obtain ⟨j, m, q⟩ := mem_iUnion₂.1 (mem_of_indicator_ne_zero (s := U) (a := x) (f := fun _ => h) (lt_min_iff.1 k).2.ne')
      exact n (d i j x (pos_of_mul_pos_right (lt_min_iff.1 k).1 ph.le) q ▸ m)) (f.inf oU).nonneg)
      fun x k => mem_of_indicator_ne_zero (s := V) (k.trans_le (top x)).ne'
    have k : redAt v a (A.K h (z i)) ⊔ (s.inf fun i => redAt v a (A.K h (z i))) = ⊤ := top_unique <| e.ge.trans <| sup_le_sup_left (Finset.le_inf fun j m =>
      (redAt v a).mono (A.C.K_anti (A.isOpen_outer ph.le _) oU (Curves.masses f oU fits).2 (le j fun _ k => mem_iUnion₂.2 ⟨j, m, k⟩))) _
    have := rk_sup_add_inf (redAt v a (A.K h (z i))) (s.inf fun i => redAt v a (A.K h (z i)))
    rw [k, ih fun j k => m j (by simp [k]), Spec.rk_eq, A.rk_K ph.le l] at this
    simp at this ⊢; linarith

theorem tiles_disjoint (t : A.Tiles) (z x : Z) (i j : ℕ × Z.ker) (a : 0 < A.outer (x * (z * (Z.real (i.1 * A.ι) * i.2))⁻¹))
    (b : 0 < A.outer (x * (z * (Z.real (j.1 * A.ι) * j.2))⁻¹)) : i = j := by
  have zero (g : Z.ker) : Z.pos g = 0 := g.2
  have one (s) : Z.phase (Z.real s) = 1 := by simp [Z.phase_apply, Z.real_neg]
  have same (g : Z.ker) : Z.phase g = g := by simp [Z.phase_apply, zero]
  ext
  · have u := A.pos_mem a; have v := A.pos_mem b; simp [zero] at u v
    have : (i.1 : ℝ) < j.1 + 1 ∧ (j.1 : ℝ) < i.1 + 1 := by constructor <;> nlinarith [A.ι_pos]
    norm_cast at this; omega
  · have := ((congrArg Z.phase (t.eq_real a)).trans (one _)).trans ((congrArg Z.phase (t.eq_real b)).trans (one _)).symm
    simpa [one, same] using this

variable (A) in
def filled (h : ℝ) (X : L.Sub Unit) (v : L.Place) (a : ℝ) (z : Z) : ℝ := share (redAt v a (A.K h z)) (redAt v a X)

theorem filled_eq (ph : 0 < h) (l : h ≤ A.R) (v a z) : filled A h X v a z = exc (redAt v a X) (redAt v a (A.K h z)) / (h * A.μ) := by
  simp [filled, share, A.rk_K ph.le l]

set_option maxHeartbeats 1800000 in
theorem integrable_filled (ph : 0 < h) (l : h ≤ A.R) :
    Integrable (fun x => filled A h X x.1 (D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1)) x.2) ((placesOver D p).prod (onBand Z ξ)) := by
  simp only [filled_eq ph l, exc, Spec.rk_eq, A.rk_K ph.le l]
  refine (Integrable.sub ?_ (integrable_const _)).div_const _
  exact Meas.integrable_rk (v := Prod.fst) (a := fun x : L.Place × Z => D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1))
    (Families.sup _ (Meas.redAt _) (Meas.redAt_of ((A.uniformContinuous_K ph.le l).continuous.stronglyMeasurable.comp_measurable measurable_snd)))
    measurable_fst (measurable_thick_comp (D := D) (measurable_const (a := h / 4)) ((Z.measurable_pos.comp measurable_snd).sub_const A.t) ((measurable_prodMk_left (x := p)).comp measurable_fst)) (Measure.quasiMeasurePreserving_fst.ae (ae_liesOver D p) |>.mono fun x o => Marks.thick_pos (ω := (p, x.1)) o (by positivity) _)

variable (A) in
def Fills (h ξ : ℝ) (p : Nat.Primes) (τ r e : ℝ) : Prop := ∃ F Ξ, A.Low F τ Ξ ∧
  r - e ≤ ∫ x, filled A h Ξ x.1 (D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1)) x.2 ∂(placesOver D p).prod (onBand Z ξ)

theorem Fills.mono (f : Fills A h ξ p τ r e) (l : e ≤ e') : Fills A h ξ p τ r e' := let ⟨F, Ξ, a, b⟩ := f; ⟨F, Ξ, a, by linarith⟩

theorem fills_large (x : A.Level τ r X) (m : h ∈ Icc A.R⁻¹ A.R) (f : A.R ≤ exp ξ) (big : A.R ^ 6 ≤ log p) : Fills A h ξ p τ r (12 * A.ε / h + 2 * A.ε) := by
  have pR := A.R_pos; have ph := (inv_pos.2 pR).trans_le m.1; have := A.μ_pos; have := A.ε_pos; have := log_prime_pos p
  have i := integrable_filled (X := X) (p := p) (ξ := ξ) ph m.2
  refine ⟨0, X, x.toLow, ?_⟩
  suffices k : Nearly (onBand Z ξ) A.ε fun z => r - ∫ v, filled A h X v (D.thick (h / 4) (Z.pos z - A.t) (p, v)) z ∂placesOver D p ≤ 12 * A.ε / h + A.ε by
    have := k.integral_le (by positivity) zero_le_one fun z => (sub_le_self _ (integral_nonneg fun _ => share_nonneg ..)).trans x.mem.2
    rw [integral_sub (integrable_const _) i.integral_prod_right] at this
    rw [integral_prod_symm _ i]; simp only [integral_const, probReal_univ, smul_eq_mul] at this; linarith
  refine (x.le_share ξ m).mono_ae le_rfl ?_
  filter_upwards [i.prod_left_ae, ae_restrict_mem (band_measurableSet Z ξ)] with z i mem s
  have far := f.trans (exp_le_exp.2 mem.1)
  obtain ⟨b, t⟩ := A.ht_K ph.le m.2 z
  have c := (cost_lengthBound_sup x.trimmed.bdl b).le (K := 2 * A.R ^ 4 * exp (Z.pos z - A.t) * (h * A.μ)) (by
    grw [← ht_nonneg (Bdl.sup x.trimmed.bdl b), add_sub_right_comm, x.trimmed.ht_sub_ht_inf_le_mul_exc b, t, exc, rk_le_one (X ⊔ _), A.rk_K ph.le m.2, sub_sub_cancel,
      A.pow_le 3 4, show -A.t ≤ Z.pos z - A.t by linarith [one_le_exp_iff.1 (A.one_le_R.trans far)]]; linarith)
  have k := (((Marks.mean_over (D := D) c p (Δ := h / 4 * log p * exp (Z.pos z - A.t)) (by positivity)).div (c := h * A.μ) (by positivity)).mono
    (b := 12 * A.ε / h) (by grw [← big, ← A.inv_le]; field_simp; linarith [A.big]) (.of_forall fun v => le_of_eq (by
      simp [filled_eq ph m.2, share, A.rk_K ph.le m.2, exc, ← sub_div, PrimeDivisors.thick]))).integral_le ((integrable_const (share (A.K h z) X)).sub i)
  rw [integral_sub' (integrable_const _) i] at k
  simp only [integral_const, probReal_univ, smul_eq_mul] at k; linarith [s (A.mem_free far)]

section
variable {v : L.Place} {Q : L.Sub Unit}

theorem sum_tiles (tiles : A.Tiles) (apart : Apart A h p v a) (ph : 0 < h) (l : h ≤ A.R) (mem : r ∈ Icc 0 1) (pe : 0 ≤ e) (z)
    (vanish : ∀ y, Z.pos z ≤ Z.pos y → redAt v a Q ≤ redAt v a (A.K h y))
    (rank : A.w * (1 - rk (redAt v a X ⊔ redAt v a Q)) ≤ (1 - r) * ((1 + A.ε) * (h * log p)) + e) [Fintype Z.ker] :
    ∑ i ∈ Finset.range ⌊log p / A.ι⌋₊ ×ˢ (.univ : Finset Z.ker), (r + 13 * A.ε - filled A h X v a (z * (Z.real (i.1 * A.ι) * i.2))) ≤
      ⌊log p / A.ι⌋₊ * Fintype.card Z.ker * (18 * A.ε + 4 / h * e) := by
  have := A.μ_pos; have pε := A.ε_pos; have pP := log_prime_pos p; have pw := A.w_pos; have pι := A.ι_pos; have hP := mul_pos ph pP
  set s : Finset (ℕ × Z.ker) := .range ⌊log p / A.ι⌋₊ ×ˢ .univ
  have pos (i) (m : i ∈ s) : Z.pos (z * (Z.real (i.1 * A.ι) * i.2)) ∈ Icc (Z.pos z) (Z.pos z + log p - A.ι) := by
    have := (le_div_iff₀ pι).1 ((Nat.le_floor_iff (by positivity)).1 (Finset.mem_range.1 (Finset.mem_product.1 m).1))
    simp only [Z.pos_mul, Z.pos_real, show Z.pos i.2 = 0 from i.2.2]; push_cast at this; constructor <;> linarith [mul_nonneg i.1.cast_nonneg pι.le]
  have k := Marks.excess_inf_le_sum₇ (redAt v a X) s fun i => redAt _ _ (A.K h (z * (Z.real (i.1 * A.ι) * i.2)))
  rw [exc, apart _ _ _ s (fun i j x => tiles_disjoint tiles z x i j) pos] at k
  replace k := le_trans (sub_le_sub_right (rk_mono (sup_le_sup_left (Finset.le_inf fun i m => vanish _ (pos i m).1) _)) _) k
  have card : (⌊log p / A.ι⌋₊ : ℝ) * Fintype.card Z.ker = s.card := by simp [s]
  have full : (1 - 3 * A.ε) * (h * log p) ≤ s.card * (h * A.μ) * A.w := by
    have b := (div_lt_iff₀ pι).1 (Nat.lt_floor_add_one (log p / A.ι))
    have : (1 - 3 * A.ε) * log p ≤ ⌊log p / A.ι⌋₊ * ((1 - A.ε) * A.ι) := by nlinarith only [b, pε, pι, half_le_log p, A.small, A.ι_le_inv, A.inv_le]
    grw [mul_left_comm, this, tiles.le_mass, ← card, μ, Nat.card_eq_fintype_card]; field_simp; rfl
  simp only [filled_eq ph l, card]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  have most : 4 * (h * log p) ≤ 5 * (s.card * (h * A.μ) * A.w) := by nlinarith only [A.small, full, hP]
  have one : 1 ≤ 4 * (s.card * A.μ * A.w) := le_of_mul_le_mul_left (by nlinarith only [most, ph, half_le_log p]) ph
  grw [← k]; field_simp; refine le_of_mul_le_mul_left ?_ pw
  linarith [mul_le_mul_of_nonneg_left full (sub_nonneg.2 mem.2), mul_le_mul_of_nonneg_left most pε.le, mul_nonneg mem.1 (mul_pos pε hP).le,
    mul_le_mul_of_nonneg_right one pe]

theorem fills_place {Ξ F} (x : A.Level τ r X) (low : A.Low F τ Ξ) (tiles : A.Tiles) (apart : Apart A h p v a) (m : h ∈ Icc A.R⁻¹ (A.R / 2))
    (f : A.R⁻¹ ≤ exp (ξ - 1)) (pe : 0 ≤ e) (vanish : ∀ y, ξ - 1 ≤ Z.pos y → redAt v a Q ≤ redAt v a (A.K h y))
    (rank : A.w * (1 - rk (redAt v a Ξ ⊔ redAt v a Q)) ≤ (1 - r) * ((1 + A.ε) * (h * log p)) + e) :
    BddReal (filled A h Ξ v a) ∧ r - 8 * log p * (22 * A.ε + 4 / h * e) ≤ ∫ z in unitBand Z ξ, filled A h Ξ v a z := by
  have ph := (inv_pos.2 A.R_pos).trans_le m.1; have pε := A.ε_pos; have := tiles.finite; have := Fintype.ofFinite Z.ker
  have l : h ≤ A.R := by linarith [m.2]
  have bdd : BddReal (filled A h Ξ v a) := ⟨funext (filled_eq ph l v _) ▸ ((continuous_excess₃ continuous_const
    ((redMap v _).continuous.comp (A.uniformContinuous_K ph.le l).continuous)).div_const _).measurable,
    1, fun _ => (abs_of_nonneg (share_nonneg ..)).trans_le (share_le_one ..)⟩
  have := integral_of_tiles (u := fun z => r + 13 * A.ε - filled A h Ξ v a z) (x := fun i : ℕ × Z.ker => Z.real (i.1 * A.ι) * i.2) (ξ := ξ) ((BddReal.const _).sub bdd)
    (fun z => by linarith [x.mem.1, show filled A h Ξ v a z ≤ 1 from share_le_one ..]) ⟨A.ι_pos, by linarith [A.ι_small]⟩ (half_le_log p) (by positivity)
    (fun i => by simp [show Z.pos i.2 = 0 from i.2.2]) (fun s k => (x.share_le low m (f.trans (exp_le_exp.2 k))).imp fun z k =>
      sub_nonneg.2 (le_trans (by have := A.μ_pos; grw [filled_eq ph l, excess_redAt_le, share, A.rk_K ph.le l, sub_sub_cancel]) k))
    fun z k => sum_tiles tiles apart ph l x.mem pe z (fun y j => vanish y (k.trans j)) rank
  rw [integral_sub (integrable_const _) bdd.integrable] at this
  simp only [integral_const, probReal_univ, smul_eq_mul] at this; exact ⟨bdd, by linarith⟩

end

theorem fills_small (x : A.Level τ r X) (tiles : A.Tiles) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R ^ 10 ≤ exp (ξ - 1)) (small : log p ≤ A.ε⁻¹)
    (g : p ∈ A.C.good) (wide : 2 * h * log p + 4 * A.b ≤ A.w) : Fills A h ξ p τ r (8 * log p * (22 * A.ε + 8 * A.ε / h)) := by
  have pR := A.R_pos; have ph := (inv_pos.2 pR).trans_le m.1; have pε := A.ε_pos; have pP := log_prime_pos p; have pw := A.w_pos
  have l : h ≤ A.R := by linarith [m.2]
  have two := mul_le_mul_of_nonneg_right (show A.ε ≤ 1 by linarith [A.small]) (mul_pos ph pP).le
  have mem : (1 + A.ε) * (h * log p) ∈ Ioc (h * log p) A.w := by constructor <;> linarith [mul_pos pε (mul_pos ph pP), A.b_pos]
  obtain ⟨T, mult⟩ := A.C.chain_all p g A.w (mod_cast pw)
  obtain ⟨F, Ξ, low, rank⟩ := x.chain small mult (c := (1 + A.ε) * (h * log p)) ⟨by positivity, by linarith⟩
  rw [exc, mult.2.2.1 _ ⟨by positivity, mem.2⟩, mul_sub, mul_sub, mul_div_cancel₀ _ pw.ne'] at rank
  have nT := (mult.2.1 ((1 + A.ε) * (h * log p))).1
  have i := integrable_filled (X := Ξ) (p := p) (ξ := ξ) ph l
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = A.ε * h * log p * exp (ξ - 1 - A.t) := ⟨_, rfl⟩
  have pΔ : 0 < Δ := by rw [hΔ]; positivity
  have b := low.trimmed.bdl
  have c := (cost_lengthBound_sup b nT.1).le (K := A.R ^ 4 * exp (-A.t))
    (by linarith [low.trimmed.ht_le (by positivity), nT.2, ht_nonneg (Bdl.sup b nT.1), ht_nonneg (Bdl.inf b nT.1)])
  replace c := ((Marks.mean_over (D := D) c p pΔ).mul pw.le).le (b := A.ε) (by
    grw [hΔ, sub_eq_add_neg _ A.t, exp_add, ← f, ← half_le_log p, ← m.1, A.w_le, ← A.inv_le]; field_simp; linarith [A.gap 0 2])
  refine ⟨F, Ξ, low, ?_⟩
  suffices k : MeanLE (placesOver D p) (8 * log p * (22 * A.ε + 8 * A.ε / h))
      fun v => r - ∫ z in unitBand Z ξ, filled A h Ξ v (D.thick (h / 4) (Z.pos z - A.t) (p, v)) z by
    have := k.integral_le ((integrable_const r).sub i.integral_prod_left)
    rw [integral_sub (integrable_const _) i.integral_prod_left] at this
    rw [integral_prod _ i]; simp only [integral_const, probReal_univ, smul_eq_mul] at this; linarith
  refine (((c.mul (c := 4 / h) (by positivity)).add (.const _ (22 * A.ε + 4 / h * A.ε))).mul (c := 8 * log p) (by positivity)).mono
    (le_of_eq (by rw [probReal_univ]; ring)) ?_
  filter_upwards [i.prod_right_ae, ae_liesOver D p, mult.2.2.2, ae_apart g ph l (mem.1.trans_le mem.2)] with v i o vanish apart
  have po := o.pos; have pa := mul_pos pΔ po
  replace vanish (z) (k : ξ - 1 ≤ Z.pos z) : redAt v (Δ * D.ord p v) (T ((1 + A.ε) * (h * log p))) ≤ redAt _ _ (A.K h z) := by
    refine ((vanish _ h (Z.pos z - A.t) _ (A.isOpen_outer ph.le z) (A.fits l z) ph (le_indicator (fun _ _ => mul_le_of_le_one_right ph.le (A.outer_le _))
      fun x n => mul_nonpos_of_nonneg_of_nonpos ph.le (not_lt.1 fun q => n ?_)) mem).mono (by grw [hΔ, k]; linarith)).le o.regular pa
    have := A.pos_mem q; simp at this; constructor <;> linarith [A.ι_small]
  generalize T ((1 + A.ε) * (h * log p)) = Q at rank vanish ⊢
  have loss : 0 ≤ rk (Ξ ⊔ Q) - rk (redAt v (Δ * D.ord p v) Ξ ⊔ redAt _ _ Q) := sub_nonneg.2 ((rk_mono ((redAt _ _).sup_le ..)).trans (by simp))
  obtain ⟨bdd, k⟩ := fills_place x low tiles (apart _ pa) m (by linarith [m.1, A.le_pow 10]) (add_nonneg pε.le (mul_nonneg pw.le loss)) vanish (by linarith)
  have deeper := setIntegral_mono_on bdd.integrable i (band_measurableSet Z ξ) fun z k => by
    simp only [filled_eq ph l]
    exact div_le_div_of_nonneg_right (exc_redAt_le_exc_redAt_of_le o.regular pa (hΔ ▸ Marks.thick_le (ω := (p, v)) o (by positivity) (by nlinarith only [A.small, ph])
      (by linarith only [k.1])) ..) (mul_pos ph A.μ_pos).le
  linarith only [k, deeper]

end GaussianFoundations.SlidingFunctions.Cells.Crossing
end
end

