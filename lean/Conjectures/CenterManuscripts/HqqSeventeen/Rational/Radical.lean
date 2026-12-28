import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Poles
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveHeightRadical.Unbounded_ProjectiveRadical
import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFromForms.Unbounded_LinearForms_LocalLoss
import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFromForms.Unbounded_LinearForms_UniformBound
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcUniformLinearForms
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Probe2

-- Rational.Marks.Forms
section

/-!
The two families of marks in the height argument for Sun, arXiv:2612.05565v1,
Lemma 2.3. We use homogeneous coordinates and include the constant coordinate.
For any two independently chosen marks the transition to the unshifted triple
is an integral translation of determinant one.
-/

namespace Hqq17.Marks

abbrev Coord (k : ℕ) := Option (Fin 2 × Fin k)
abbrev Pair (k : ℕ) := Fin k × Fin k

def coords (k : ℕ) (t : Fin 2 → ℚ) : Coord k → ℚ
  | none => 1
  | some (i, a) => t i - (a.val : ℚ)

variable {k : ℕ}

def idx (s : Pair k) : Fin 3 → Coord k :=
  ![some (0, s.1), some (1, s.2), none]

theorem coords_ne {t : Fin 2 → ℚ}
    (ht : ∀ i : Fin 2, ∀ a : Fin k, t i ≠ (a.val : ℚ)) :
    ∀ c, coords k t c ≠ 0 := by
  rintro (_ | ⟨i, a⟩)
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (ht i a)

def translate (a b : ℤ) : (Matrix (Fin 3) (Fin 3) ℤ)ˣ where
  val := !![1, 0, a; 0, 1, b; 0, 0, 1]
  inv := !![1, 0, -a; 0, 1, -b; 0, 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

def changeBasis (s : Pair k) := translate s.1.val s.2.val

theorem base_eq [NeZero k] (t : Fin 2 → ℚ) :
    coords k t ∘ idx (0, 0) = ![t 0, t 1, 1] := by
  funext i
  fin_cases i <;> simp [idx, coords]

theorem change_eq [NeZero k] (t : Fin 2 → ℚ) (s : Pair k) :
    ((changeBasis s).val.map (Int.castRingHom ℚ)).mulVec (coords k t ∘ idx s) =
      coords k t ∘ idx (0, 0) := by
  rw [base_eq]
  funext i
  fin_cases i <;>
    simp [changeBasis, translate, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, idx, coords]

end Hqq17.Marks

end

-- Rational.Marks.Radical
section

/-!
We use the projective radical from the higher ABC theorem. Over ℚ there is
at most one finite place above each rational prime, of residue degree one.
Only the two original denominators need to be added to the marked numerators.
-/

namespace Hqq17.Marks

open Height NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded

private theorem good_place (v : FinPlace ℚ) {x : ℚ} (hx : x ≠ 0)
    (hn : v.resPrime.val ∉ x.num.natAbs.primeFactors)
    (hd : v.resPrime.val ∉ x.den.primeFactors) :
    v.valuation ℚ x = 1 := by
  have hnum : v.valuation ℚ (x.num : ℚ) = 1 := by
    rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ), HeightOneSpectrum.valuation_eq_one_iff_notMem,
      v.intCast_mem, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact fun h => hn (Nat.mem_primeFactors.mpr
      ⟨v.resPrime.property, h, Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)⟩)
  have hden : v.valuation ℚ (x.den : ℚ) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), HeightOneSpectrum.valuation_eq_one_iff_notMem,
      v.natCast_mem]
    exact fun h => hd (Nat.mem_primeFactors.mpr ⟨v.resPrime.property, h, x.den_nz⟩)
  calc
    _ = v.valuation ℚ ((x.num : ℚ) / x.den) := by rw [Rat.num_div_den]
    _ = 1 := by rw [map_div₀, hnum, hden, div_one]

private theorem radical_support {ι : Type} (u : ι → ℚ) (S : Finset ℕ)
    (hu : ∀ v : FinPlace ℚ, v.resPrime.val ∉ S → ∀ i, v.valuation ℚ (u i) = 1) :
    radical u ≤ ∑ p ∈ S, Real.log p := by
  classical
  let r : FinPlace ℚ → ℕ := fun v => v.resPrime.val
  have hinj : Function.Injective r :=
    fun _ _ h => FinPlace.rat_resPrime_injective (Subtype.ext h)
  let T := S.preimage r hinj.injOn
  unfold radical
  rw [finsum_eq_sum_of_support_subset _ (s := T) (by
    intro v hv
    apply Finset.mem_preimage.mpr
    by_contra h
    exact hv (ite_eq_left (fun i j => (hu v h i).trans (hu v h j).symm)))]
  calc
    _ ≤ ∑ v ∈ T, Real.log (r v) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hdeg : v.e * v.f = 1 := Place.rat_deg (.fin v)
      have hf : v.f = 1 := by
        rw [← Nat.dvd_one, ← hdeg]
        exact dvd_mul_left _ _
      split
      · exact Real.log_natCast_nonneg _
      · simp [v.absNorm_eq, hf, r]
    _ = ∑ p ∈ T.image r, Real.log p := by rw [Finset.sum_image hinj.injOn]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.image_subset_iff.mpr fun _ h => Finset.mem_preimage.mp h
      · exact fun p _ _ => Real.log_natCast_nonneg p

private theorem den_bound (x : ℚ) :
    (∑ p ∈ x.den.primeFactors, Real.log p) ≤ logHeight₁ x := by
  have hp (p : ℕ) (h : p ∈ x.den.primeFactors) : (p : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero
  rw [← Real.log_prod hp, ← Nat.cast_prod, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log
  · exact Nat.cast_pos.mpr (Finset.prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos)
  · exact Nat.cast_le.mpr ((Nat.le_of_dvd x.den_pos x.den.prod_primeFactors_dvd).trans
      (le_max_right _ _))

private theorem union_bound (S T : Finset ℕ) :
    (∑ p ∈ S ∪ T, Real.log p) ≤ (∑ p ∈ S, Real.log p) + ∑ p ∈ T, Real.log p := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)

theorem radical_bound {k : ℕ} {t : Fin 2 → ℚ}
    (ht : ∀ i : Fin 2, ∀ a : Fin k, t i ≠ (a.val : ℚ)) :
    radical (coords k t) ≤
      logHeight₁ (t 0) + logHeight₁ (t 1) + ∑ p ∈ markSupport k t, Real.log p := by
  let D := (t 0).den.primeFactors ∪ (t 1).den.primeFactors
  refine (radical_support (coords k t) (D ∪ markSupport k t) ?_).trans ?_
  · intro v hv c
    simp only [D, Finset.mem_union, not_or] at hv
    rcases c with _ | ⟨i, a⟩
    · exact map_one _
    · apply good_place v (sub_ne_zero.mpr (ht i a))
      · intro h
        exact hv.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, h⟩⟩)
      · rw [Rat.sub_natCast_den]
        fin_cases i
        · exact hv.1.1
        · exact hv.1.2
  · exact (union_bound D _).trans (add_le_add
      ((union_bound _ _).trans (add_le_add (den_bound _) (den_bound _))) le_rfl)

end Hqq17.Marks

end

-- Rational.Marks.Local
section

/-!
Local estimates for the marked points. All losses are charged to a fixed
function of the place with finite support, independent of the rational point.
At a finite prime not dividing any nonzero mark or difference of marks, the
ultrametric inequality gives the estimates without loss.
-/

noncomputable section

namespace Hqq17.Marks

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Real (log exp)

abbrev lv (v : Place ℚ) (x : ℚ) := log (v.abv x)

def localHeight (v : Place ℚ) (x : ℚ) := log (max (v.abv x) 1)

variable {k : ℕ}

/-- A single allowance works for all marks, including collisions modulo
small primes. The diagonal differences cause no problem since log 0 = 0. -/
structure Allowance (k : ℕ) (w : Place ℚ → ℝ) : Prop where
  light : Light w
  arch_le : ∀ v, arch v (log 2) ≤ w v
  mark : ∀ v (a : Fin k), lv v a.val ≤ w v
  diff : ∀ v (a b : Fin k), -w v ≤ lv v (a.val - (b.val : ℚ))

theorem allowance_exists (k : ℕ) : ∃ w, Allowance k w := by
  let f (s : Pair k) (v : Place ℚ) :=
    |lv v s.1.val| + |lv v (s.1.val - (s.2.val : ℚ))|
  have hf (s : Pair k) : Light (f s) :=
    (light_log (P := Place ℚ) (s.1.val : ℚ)).abs.add
      (light_log (P := Place ℚ) (s.1.val - (s.2.val : ℚ))).abs
  obtain ⟨g, hg, hpos, hbound⟩ := exists_light_bound hf
  have harch (v : Place ℚ) : 0 ≤ arch v (log 2) :=
    arch_nonneg v (Real.log_nonneg (by norm_num))
  refine ⟨fun v => g v + arch v (log 2), hg.add (light_arch _),
    fun v => le_add_of_nonneg_left (hpos v), ?_, ?_⟩
  · intro v a
    exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
      ((hbound v (a, a)).trans (le_add_of_nonneg_right (harch v))))
  · intro v a b
    refine (abs_le.mp ?_).1
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((hbound v (a, b)).trans (le_add_of_nonneg_right (harch v)))

variable {w : Place ℚ → ℝ}

theorem Allowance.nonneg (hw : Allowance k w) (v : Place ℚ) : 0 ≤ w v :=
  (arch_nonneg v (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans (hw.arch_le v)

private theorem log_add (hw : Allowance k w) (v : Place ℚ) {x y : ℚ}
    (hne : x + y ≠ 0) : lv v (x + y) ≤ max (lv v x) (lv v y) + w v := by
  let m := max (lv v x) (lv v y)
  have hx : v.abv x ≤ exp m := (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (le_max_left _ _))
  have hy : v.abv y ≤ exp m := (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (le_max_right _ _))
  refine le_trans ?_ (add_le_add le_rfl (hw.arch_le v))
  rw [lv, Real.log_le_iff_le_exp (v.abv.pos hne), Real.exp_add]
  by_cases h : IsArch v
  · rw [arch_eq h, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_two]
    exact (v.abv.add_le x y).trans (add_le_add hx hy)
  · rw [arch_eq_zero h, Real.exp_zero, mul_one]
    exact (v.isNonarchimedean h x y).trans (max_le hx hy)

theorem local_nonneg (v : Place ℚ) (x : ℚ) : 0 ≤ localHeight v x :=
  Real.log_nonneg (le_max_right _ _)

theorem mark_upper (hw : Allowance k w) (v : Place ℚ) (x : ℚ) (a : Fin k)
    (hx : x ≠ (a.val : ℚ)) : lv v (x - a.val) ≤ localHeight v x + 2 * w v := by
  have h := log_add hw v (x := x) (y := -(a.val : ℚ)) (by rwa [← sub_eq_add_neg, sub_ne_zero])
  rw [← sub_eq_add_neg, show lv v (-(a.val : ℚ)) = lv v a.val by rw [lv, v.abv.map_neg]] at h
  have hl : lv v x ≤ localHeight v x := by
    by_cases hx0 : x = 0
    · simpa [hx0, lv] using local_nonneg v x
    exact Real.log_le_log (v.abv.pos hx0) (le_max_left _ _)
  have hm : max (lv v x) (lv v a.val) ≤ localHeight v x + w v :=
    max_le (hl.trans (le_add_of_nonneg_right (hw.nonneg v)))
      ((hw.mark v a).trans (le_add_of_nonneg_left (local_nonneg v x)))
  linarith only [h, hm]

/-- If b is closest and a is different, the triangle inequality for b - a
bounds the distance to a from below. Translate back by a to recover the
local contribution to the height of x. -/
private theorem other_mark (hw : Allowance k w) (v : Place ℚ) (x : ℚ)
    {a b : Fin k} (hab : a ≠ b)
    (hmin : lv v (x - b.val) ≤ lv v (x - a.val)) :
    localHeight v x - 4 * w v ≤ lv v (x - a.val) := by
  have hd : (b.val : ℚ) - a.val ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show b.val ≠ a.val from fun h => hab (Fin.ext h.symm)))
  have he : x - (a.val : ℚ) + -(x - b.val) = b.val - (a.val : ℚ) := by ring
  have h := log_add hw v (x := x - a.val) (y := -(x - b.val)) (by rwa [he])
  rw [he, show lv v (-(x - b.val)) = lv v (x - b.val) by rw [lv, v.abv.map_neg],
    max_eq_left hmin] at h
  have hlow : -2 * w v ≤ lv v (x - a.val) := by linarith only [hw.diff v b a, h]
  have hw0 := hw.nonneg v
  rcases le_total (v.abv x) 1 with hx | hx
  · rw [localHeight, max_eq_right hx, Real.log_one]
    linarith
  have hx0 := v.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  have h' := log_add hw v (x := x - a.val) (y := a.val) (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at h'
  rw [localHeight, max_eq_left hx]
  change lv v x - _ ≤ _
  rcases max_choice (lv v (x - a.val)) (lv v a.val) with heq | heq <;>
    rw [heq] at h' <;> linarith only [h', hw.mark v a, hlow, hw0]

def rowLower (k : ℕ) (w : Place ℚ → ℝ) (x : ℚ) (v : Place ℚ) : ℝ :=
  ((k : ℝ) - 1) * (localHeight v x - 4 * w v) - ∑ a : Fin k, lv v (x - a.val)

/-- Erase precisely one nearest mark. In the global mean the sum over all k
marks vanishes by the product formula, leaving k - 1 height contributions. -/
theorem select_row [NeZero k] (hw : Allowance k w) (x : ℚ) :
    ∃ s : Place ℚ → Fin k, ∀ v, rowLower k w x v ≤ -lv v (x - (s v).val) := by
  have hsel (v : Place ℚ) : ∃ b : Fin k, ∀ a : Fin k, lv v (x - b.val) ≤ lv v (x - a.val) := by
    obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ
      (fun a : Fin k => lv v (x - a.val)) Finset.univ_nonempty
    exact ⟨b, fun a => hb a (Finset.mem_univ _)⟩
  choose s hs using hsel
  refine ⟨s, fun v => ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ.erase (s v))
    (fun a ha => other_mark hw v x (Finset.mem_erase.mp ha).1 (hs v a))
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)), Nat.cast_one] at hsum
  unfold rowLower
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (s v))]
  linarith only [hsum]

end Hqq17.Marks
end

end

-- Rational.Marks.Proximity
section

/-!
Globalize the estimates by the product formula, using the mean and height
identities of OAI.NumberTheory.ABC and the finite-support lemma for selected
linear forms. The allowance depends on k alone.
-/

noncomputable section

namespace Hqq17.Marks

open Height OAI.NumberTheory.ABC OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

variable {k : ℕ} {w : Place ℚ → ℝ}

private theorem local_mean (x : ℚ) :
    HasMean (fun v => localHeight v x) (logHeight₁ x) := by
  simpa [localHeight, OAI.NumberTheory.Transcendence.Arith.height_eq] using
    hasMean_height_div x (1 : ℚ)

private theorem row_mean (hw : Allowance k w) (x : ℚ) :
    HasMean (rowLower k w x) (((k : ℝ) - 1) * (logHeight₁ x - 4 * mean w)) := by
  have hz : HasMean (fun v : Place ℚ => ∑ a : Fin k, lv v (x - a.val)) 0 := by
    simpa only [Finset.sum_const_zero, abv_place, lv] using
      hasMean_sum (s := Finset.univ) (fun (a : Fin k) _ => hasMean_log (P := Place ℚ) (x - a.val))
  simpa only [sub_zero] using!
    (((local_mean x).sub (hw.light.hasMean.const_mul 4)).const_mul ((k : ℝ) - 1)).sub hz

/-- No shifted coordinate has height locally larger than the sum of the two
affine contributions plus the fixed allowance for translation. -/
theorem height_upper (hw : Allowance k w) {t : Fin 2 → ℚ}
    (ht : ∀ i : Fin 2, ∀ a : Fin k, t i ≠ (a.val : ℚ)) :
    projectiveHeight (coords k t) ≤ logHeight₁ (t 0) + logHeight₁ (t 1) + 2 * mean w := by
  apply (hasMean_projectiveHeight (Set.finite_range (coords k t))).le
    (((local_mean (t 0)).add (local_mean (t 1))).add (hw.light.hasMean.const_mul 2))
  intro v
  obtain ⟨c, hc⟩ := v.exists_eq_abvMax (Set.finite_range (coords k t))
  rw [← hc]
  have h0 := local_nonneg v (t 0)
  have h1 := local_nonneg v (t 1)
  rcases c with _ | ⟨i, a⟩
  · simp only [coords, map_one, Real.log_one]
    linarith only [h0, h1, hw.nonneg v]
  · refine (mark_upper hw v (t i) a (ht i a)).trans (add_le_add ?_ le_rfl)
    fin_cases i
    · exact le_add_of_nonneg_right h1
    · exact le_add_of_nonneg_left h0

/-- For each direction choose a mark minimizing the local logarithm. The
third coordinate contributes another full copy of projective height. -/
theorem proximity_lower [NeZero k] (hw : Allowance k w) (t : Fin 2 → ℚ) :
    ∃ sel : Place ℚ → Pair k,
      3 * projectiveHeight (coords k t) +
        ((k : ℝ) - 1) * (logHeight₁ (t 0) - 4 * mean w) +
        ((k : ℝ) - 1) * (logHeight₁ (t 1) - 4 * mean w) ≤
      mean (fun v => ∑ i : Fin 3, lam (coords k t) v (idx (sel v) i)) := by
  obtain ⟨s₀, h₀⟩ := select_row hw (t 0)
  obtain ⟨s₁, h₁⟩ := select_row hw (t 1)
  let sel : Place ℚ → Pair k := fun v => (s₀ v, s₁ v)
  have hm := hasMean_projectiveHeight (Set.finite_range (coords k t))
  refine ⟨sel, (((hm.const_mul 3).add (row_mean hw (t 0))).add (row_mean hw (t 1))).le
    (light_sum_lam (coords k t) (fun v => idx (sel v))).hasMean ?_⟩
  intro v
  simp [Fin.sum_univ_succ, lam, idx, coords, sel]
  linarith only [h₀ v, h₁ v]

end Hqq17.Marks
end

end

-- Rational.Marks.Bound
section

/-!
Specialization of the uniform linear forms bound to two marked coordinates.
Taking E = 1800 times the number of coordinates makes the excess over the
dimension exactly 1/2. The affine chart is evaluated at the unshifted basis,
so the exceptional polynomial is already in the requested variables.
-/

namespace Hqq17.Marks

open Height MvPolynomial OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms

private theorem factor_eq (k : ℕ) :
    factor (Fin 3) (Coord k) (1800 * Fintype.card (Coord k)) = 7 / 2 := by
  have h : (Fintype.card (Coord k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [factor, Fintype.card_fin, Nat.cast_mul]
  push_cast
  field_simp
  ring

/-- The only given Diophantine input is the uniform forms inequality. -/
theorem of_forms {deg : ℕ → ℕ → ℕ → ℕ} (hforms : UniformFormsBound deg)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ (P : MvPolynomial (Fin 3) ℚ) (d : ℕ) (C : ℝ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ t : Fin 2 → ℚ, (∀ i : Fin 2, ∀ a : Fin k, t i ≠ (a.val : ℚ)) →
        eval ![t 0,t 1,1] P ≠ 0 →
        ((k:ℝ) - 5/2) * (logHeight₁ (t 0) + logHeight₁ (t 1)) ≤
          C + ∑ p ∈ markSupport k t, Real.log p := by
  let _ : NeZero k := ⟨by omega⟩
  let _ : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  let E := 1800 * Fintype.card (Coord k)
  have hE : 10 * Fintype.card (Fin 3) ≤ E := by
    have h := Fintype.card_pos (α := Coord k)
    rw [Fintype.card_fin]
    unfold E
    omega
  obtain ⟨P, hP, hhom, hbound⟩ := (hforms (Fin 3) (Pair k)).2
    (Coord k) idx (0, 0) changeBasis E hE
  obtain ⟨C, hC⟩ := hbound 1 zero_lt_one
  obtain ⟨w, hw⟩ := allowance_exists k
  refine ⟨P, _, C * cost 1 ℚ + (8 * ((k : ℝ) - 1) + 1) * Gauge.mean w, hP, hhom, ?_⟩
  intro t ht heval
  have hbase : aeval (coords k t ∘ idx (0, 0)) P ≠ 0 := by
    rw [base_eq]
    exact heval
  obtain ⟨sel, hlow⟩ := proximity_lower hw t
  have h := hlow.trans (hC ℚ (coords k t) hbase (coords_ne ht) (change_eq t) sel)
  rw [show factor (Fin 3) (Coord k) E = 7 / 2 from factor_eq k] at h
  linarith only [h, height_upper hw ht, radical_bound ht]

end Hqq17.Marks

end

-- Rational.Marks
section

/-!
A joint numerator radical estimate for the two families of integer marks in
Sun, arXiv:2612.05565v1, Lemma 2.3. The proof here uses the trusted uniform
higher ABC theorem of EmberEdisonNumberTheory directly on the marked forms.
-/

namespace Hqq17

open Height MvPolynomial

theorem marks_radical {k : ℕ} (hk : 2 ≤ k) :
    ∃ (P : MvPolynomial (Fin 3) ℚ) (d : ℕ) (C : ℝ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ t : Fin 2 → ℚ, (∀ i : Fin 2, ∀ a : Fin k, t i ≠ (a.val : ℚ)) →
        eval ![t 0,t 1,1] P ≠ 0 →
        ((k:ℝ) - 5/2) * (logHeight₁ (t 0) + logHeight₁ (t 1)) ≤
          C + ∑ p ∈ markSupport k t, Real.log p := by
  exact Marks.of_forms
    (deg := OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.exceptionalDegree)
    Conjectures.EmberEdisonNumberTheory.OaiHigherAbcUniformLinearForms hk

end Hqq17

end

-- Rational.Apex
section

namespace Hqq17

theorem of_triangles (tri : Probe.Triangles) : ¬ ComputablePred (Soluble 17) := by
  obtain ⟨P,d,C,hp,hh,h⟩ := marks_radical (k := 12) (by decide)
  refine of_triangles_and_radical tri hp hh (C := C) ?_
  intro t ht he
  have hs := h t ht he
  norm_num at hs ⊢
  exact hs

end Hqq17

end
