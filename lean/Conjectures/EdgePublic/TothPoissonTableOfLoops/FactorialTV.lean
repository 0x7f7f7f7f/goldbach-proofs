import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiNash
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiHeatKernel
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision2
import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling
import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling2
import Conjectures.EdgePublic.TothPoissonTableOfLoops.PathLaws
import Conjectures.EdgePublic.TothPoissonTableOfLoops.Bonferroni

/-!
# Cycle Combinatorics, Integrality of `countAt`, & Factorial-Moment Identities

Establishes the exact bridge between the frozen definitions in `proof.lean` and the
`r`-particle path-law comparison:
1. Exact definitions `orbitI`, `hitI`, `freeI`, `recXI`, `recYR`, `hitsB`, `shiftA`,
   `countAtI`, `countAtLeI`, `rateR`, `rateLeR`.
2. Orbit partition & shift-invariance (`shiftA_recXI_eq`, `recXI_eq_stitch`):
   proves that on `PathOK I`, `countAtI` and `countAtLeI` take exact `ℕ` values
   `countNat` and `countNatLe`.
3. Exact factorial-moment identities:
   - `integral_ordCount_countNatLe`: expresses `∫ ω, ordCount (countNatLe l ω) c ∂I.μ` as a
     weighted sum over `k : Fin p → Fin l` and injective `z : Xr d (totalLen k)`.
   - `prod_rateLeR_eq_sum`: expresses `∏ a, rateLeR l (c a)` as the exact same weighted sum over
     all `z : Fin (totalLen k) → Lat d` using `rw_multi_segment_law` and product-measure Fubini.
4. Uniform Poisson rate bounds: `rateR_sum_bound` and `rateR_sub_rateLeR_sum_le`.
-/

namespace TothPTL

open Classical
open MeasureTheory

noncomputable section

/-! ## Section 1: Exact frozen definitions matching `proof.lean` -/

def orbitI {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) (n : ℕ) (x : Lat d) : Lat d :=
  Nat.iterate (I.π β ω : Lat d → Lat d) n x

def hitI {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) (T : Finset (Lat d)) (x y : Lat d)
    (j : ℕ) : Prop :=
  0 < j ∧ orbitI I ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbitI I ω k x ∉ T

def freeI {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) (x : Lat d) : Prop :=
  ∀ k : ℕ, 0 < k → orbitI I ω k x ≠ x

def recXI {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) (x : Lat d) (j : ℕ) :
    ℕ × (ℚ → Lat d) :=
  (j, fun u : ℚ =>
    let t := min (j : ℝ) (max 0 (u : ℝ))
    I.π ((t - (⌊t⌋₊ : ℝ)) * β) ω (orbitI I ω ⌊t⌋₊ x))

def recYR {d : ℕ} (R : RWData d) (β : ℝ) (ξ : R.Ξ) (x : Lat d) (j : ℕ) : ℕ × (ℚ → Lat d) :=
  (j, fun u : ℚ => rwPos R x ξ (min (j : ℝ) (max 0 (u : ℝ)) * β))

def hitsB {d : ℕ} (B : Finset (Lat d)) (a : ℕ × (ℚ → Lat d)) : ℕ :=
  ((Finset.range a.1).filter (fun i : ℕ => a.2 (i : ℚ) ∈ B)).card

def shiftA {d : ℕ} (a : ℕ × (ℚ → Lat d)) (j : ℕ) : ℕ × (ℚ → Lat d) :=
  (a.1, fun t : ℚ =>
    let u := min (a.1 : ℚ) (max 0 t) + j
    a.2 (u - (⌊u / (a.1 : ℚ)⌋₊ : ℚ) * a.1))

def countAtI {d m : ℕ} {β : ℝ} (I : InterchangeData d β) (B : Finset (Lat d))
    (D : Fin m → Set (ℕ × (ℚ → Lat d))) (ω : I.Ω) (i : Fin m) : ℝ :=
  ∑ x ∈ B, ∑' n : ℕ,
    if hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i
    then (1 : ℝ) / (hitsB B (recXI I ω x (n + 1)) : ℝ) else 0

def countAtLeI {d m : ℕ} {β : ℝ} (I : InterchangeData d β) (B : Finset (Lat d))
    (D : Fin m → Set (ℕ × (ℚ → Lat d))) (l : ℕ) (ω : I.Ω) (i : Fin m) : ℝ :=
  ∑ x ∈ B, ∑ n ∈ Finset.range l,
    if hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i
    then (1 : ℝ) / (hitsB B (recXI I ω x (n + 1)) : ℝ) else 0

def rateR {d m : ℕ} (R : RWData d) (β : ℝ) (B : Finset (Lat d))
    (D : Fin m → Set (ℕ × (ℚ → Lat d))) (i : Fin m) : ℝ :=
  ∑ x ∈ B, ∑' n : ℕ, ∫ ξ,
    if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D i
    then (1 : ℝ) / (hitsB B (recYR R β ξ x (n + 1)) : ℝ) else 0 ∂R.ν

def rateLeR {d m : ℕ} (R : RWData d) (β : ℝ) (B : Finset (Lat d))
    (D : Fin m → Set (ℕ × (ℚ → Lat d))) (l : ℕ) (i : Fin m) : ℝ :=
  ∑ x ∈ B, ∑ n ∈ Finset.range l, ∫ ξ,
    if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D i
    then (1 : ℝ) / (hitsB B (recYR R β ξ x (n + 1)) : ℝ) else 0 ∂R.ν

lemma measurable_hitsB {d : ℕ} (B : Finset (Lat d)) : Measurable (@hitsB d B) := by
  intro s _
  have heq : hitsB B ⁻¹' s =
      ⋃ L : ℕ, ({a : ℕ × (ℚ → Lat d) | a.1 = L} ∩
        (fun a : ℕ × (ℚ → Lat d) => ∑ i ∈ Finset.range L, if a.2 (i : ℚ) ∈ B then (1 : ℕ) else 0) ⁻¹' s) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, hitsB, Finset.card_filter]
    exact ⟨fun h => ⟨a.1, rfl, h⟩, fun ⟨L, hL, h⟩ => hL ▸ h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun L => MeasurableSet.inter (measurable_fst (MeasurableSet.singleton L)) ?_
  have hfin : Measurable (fun a : ℕ × (ℚ → Lat d) => ∑ i ∈ Finset.range L, if a.2 (i : ℚ) ∈ B then (1 : ℕ) else 0) :=
    Finset.measurable_sum _ fun i _ =>
      Measurable.ite (((measurable_pi_apply (i : ℚ)).comp measurable_snd) MeasurableSet.of_discrete)
        measurable_const measurable_const
  exact hfin MeasurableSet.of_discrete

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq ι] (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq ι] (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma nat_floor_ratCast (u : ℚ) : ⌊(u : ℝ)⌋₊ = ⌊u⌋₊ := by
  by_cases hu : 0 ≤ u
  · refine (Nat.floor_eq_iff (by exact_mod_cast hu : (0 : ℝ) ≤ (u : ℝ))).mpr ⟨?_, ?_⟩
    · exact_mod_cast Nat.floor_le hu
    · exact_mod_cast Nat.lt_floor_add_one u
  · have hu' : (u : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hu
    rw [Nat.floor_of_nonpos hu', Nat.floor_of_nonpos (le_of_not_ge hu)]

/-! ## Section 2: Orbit combinatorics, `shiftA_recXI_eq`, and exact integrality of `countAtI` -/

lemma orbitI_add {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) (a b : ℕ) (x : Lat d) :
    orbitI I ω (a + b) x = orbitI I ω a (orbitI I ω b x) :=
  Function.iterate_add_apply (I.π β ω) a b x

lemma orbitI_injective {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) (n : ℕ) :
    Function.Injective (orbitI I ω n) :=
  (I.π β ω).injective.iterate n

lemma orbitI_mod {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) {x : Lat d} {L : ℕ}
    (hper : orbitI I ω L x = x) : ∀ m : ℕ, orbitI I ω (m % L) x = orbitI I ω m x := by
  intro m
  by_cases hL : L = 0
  · subst hL; simp
  have hmul : ∀ q : ℕ, orbitI I ω (q * L) x = x := fun q => by
    induction q with
    | zero => simp [orbitI]
    | succ q ih => rw [Nat.succ_mul, add_comm, orbitI_add, ih, hper]
  have hdiv := (Nat.div_add_mod m L).symm
  conv_rhs => rw [hdiv, add_comm, orbitI_add, mul_comm, hmul (m / L)]

lemma hitI_unique {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) {x : Lat d} {j₁ j₂ : ℕ}
    (h1 : hitI I ω {x} x x j₁) (h2 : hitI I ω {x} x x j₂) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exfalso; exact h2.2.2 j₁ h1.1 hlt (Finset.mem_singleton.mpr h1.2.1)
  · exact heq
  · exfalso; exact h1.2.2 j₂ h2.1 hgt (Finset.mem_singleton.mpr h2.2.1)

lemma hitI_orbit_inj {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) {x : Lat d} {L : ℕ}
    (h : hitI I ω {x} x x L) {a b : ℕ} (ha : a < L) (hb : b < L)
    (heq : orbitI I ω a x = orbitI I ω b x) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hdiff : orbitI I ω (b - a) x = x := by
      apply orbitI_injective I ω a
      rw [← orbitI_add, Nat.add_sub_of_le hlt.le, heq]
    exact h.2.2 (b - a) (by omega) (by omega) (Finset.mem_singleton.mpr hdiff)
  · rfl
  · exfalso
    have hdiff : orbitI I ω (a - b) x = x := by
      apply orbitI_injective I ω b
      rw [← orbitI_add, Nat.add_sub_of_le hgt.le, heq]
    exact h.2.2 (a - b) (by omega) (by omega) (Finset.mem_singleton.mpr hdiff)

lemma hitI_shift {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) {x : Lat d} {L : ℕ}
    (h : hitI I ω {x} x x L) (j : ℕ) : hitI I ω {orbitI I ω j x} (orbitI I ω j x) (orbitI I ω j x) L := by
  refine ⟨h.1, ?_, fun k hk0 hkL hmem => ?_⟩
  · rw [← orbitI_add, add_comm, orbitI_add, h.2.1]
  · have heq : orbitI I ω k (orbitI I ω j x) = orbitI I ω j x := Finset.mem_singleton.mp hmem
    rw [← orbitI_add, add_comm, orbitI_add] at heq
    have hkx : orbitI I ω k x = x := orbitI_injective I ω j heq
    exact h.2.2 k hk0 hkL (Finset.mem_singleton.mpr hkx)

lemma recXI_at_nat {d : ℕ} {β : ℝ} (I : InterchangeData d β) {ω : I.Ω} (hOK : ω ∈ PathOK I)
    (x : Lat d) {L k : ℕ} (hk : k ≤ L) :
    (recXI I ω x L).2 (k : ℚ) = orbitI I ω k x := by
  unfold recXI
  have h0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hL : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk
  simp only [Rat.cast_natCast, max_eq_right h0, min_eq_right hL, Nat.floor_natCast, sub_self, zero_mul]
  exact π_zero_eq_self_of_PathOK I hOK _

lemma shiftA_recXI_eq {d : ℕ} {β : ℝ} (I : InterchangeData d β) {ω : I.Ω} (hOK : ω ∈ PathOK I)
    {x : Lat d} {L : ℕ} (h : hitI I ω {x} x x L) (j : ℕ) :
    shiftA (recXI I ω x L) j = recXI I ω (orbitI I ω j x) L := by
  refine Prod.ext rfl (funext fun t => ?_)
  have hL_pos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr h.1
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr h.1
  let t' : ℚ := min (L : ℚ) (max 0 t)
  have ht'0 : 0 ≤ t' := le_min (Nat.cast_nonneg L) (le_max_left 0 t)
  have ht'L : t' ≤ (L : ℚ) := min_le_left _ _
  have ht'_r : (t' : ℝ) = min (L : ℝ) (max 0 (t : ℝ)) := by dsimp only [t']; push_cast; rfl
  let u : ℚ := t' + (j : ℚ)
  have hu0 : 0 ≤ u := by positivity
  let q : ℕ := ⌊u / (L : ℚ)⌋₊
  let r : ℚ := u - (q : ℚ) * (L : ℚ)
  have hq_le : (q : ℚ) ≤ u / (L : ℚ) := Nat.floor_le (div_nonneg hu0 hL_pos.le)
  have hq_gt : u / (L : ℚ) < (q : ℚ) + 1 := Nat.lt_floor_add_one (u / (L : ℚ))
  have hr0 : 0 ≤ r := by
    have h1 : (q : ℚ) * (L : ℚ) ≤ u := (le_div_iff₀ hL_pos).mp hq_le
    dsimp only [r]; linarith
  have hrL : r < (L : ℚ) := by
    have h1 : u < ((q : ℚ) + 1) * (L : ℚ) := (div_lt_iff₀ hL_pos).mp hq_gt
    dsimp only [r]; linarith
  -- Evaluate `(shiftA (recXI I ω x L) j).2 t = (recXI I ω x L).2 r`!
  change (recXI I ω x L).2 r = (recXI I ω (orbitI I ω j x) L).2 t
  have hr_clamp : min (L : ℝ) (max 0 (r : ℝ)) = (r : ℝ) := by
    have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
    have hrL' : (r : ℝ) ≤ (L : ℝ) := by exact_mod_cast hrL.le
    rw [max_eq_right hr0', min_eq_right hrL']
  have hr_fl : ⌊(r : ℝ)⌋₊ = ⌊r⌋₊ := nat_floor_ratCast r
  have ht'_fl : ⌊(t' : ℝ)⌋₊ = ⌊t'⌋₊ := nat_floor_ratCast t'
  by_cases ht_eq : t' = (L : ℚ)
  · -- At the right endpoint `t' = L`: `r = ((L + j) % L : ℚ)` is a natural number!
    have hu_nat : u = ((L + j : ℕ) : ℚ) := by dsimp only [u]; rw [ht_eq]; push_cast; ring
    have hq_eq : q = (L + j) / L := by
      dsimp only [q]; rw [hu_nat]
      refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
      · rw [le_div_iff₀ hL_pos]; exact_mod_cast Nat.div_mul_le_self (L + j) L
      · rw [div_lt_iff₀ hL_pos]
        have : L + j < ((L + j) / L + 1) * L := by
          have := Nat.lt_div_mul_add h.1 (a := L + j); linarith
        exact_mod_cast this
    have hr_nat : r = (((L + j) % L : ℕ) : ℚ) := by
      dsimp only [r]; rw [hu_nat, hq_eq]
      have hdm : (L + j) / L * L + (L + j) % L = L + j := by
        rw [mul_comm]; exact Nat.div_add_mod (L + j) L
      have hdm_q : (((L + j) / L : ℕ) : ℚ) * (L : ℚ) + (((L + j) % L : ℕ) : ℚ) = ((L + j : ℕ) : ℚ) := by
        exact_mod_cast hdm
      linarith
    have hr_leL : (L + j) % L ≤ L := (Nat.mod_lt _ h.1).le
    rw [hr_nat, recXI_at_nat I hOK x hr_leL, orbitI_mod I ω h.2.1 (L + j), Nat.add_comm L j, orbitI_add, h.2.1]
    unfold recXI; dsimp only
    rw [← ht'_r, ht_eq]; simp only [Rat.cast_natCast, Nat.floor_natCast, sub_self, zero_mul]
    rw [π_zero_eq_self_of_PathOK I hOK, ← orbitI_add, add_comm, orbitI_add, h.2.1]
  · -- Interior `0 ≤ t' < L`: fractional parts of `r` and `t'` agree, and `⌊r⌋₊ + q * L = ⌊t'⌋₊ + j`!
    have ht'_lt : t' < (L : ℚ) := lt_of_le_of_ne ht'L ht_eq
    have hfl_rel : ⌊r⌋₊ + q * L = ⌊t'⌋₊ + j ∧ r - (⌊r⌋₊ : ℚ) = t' - (⌊t'⌋₊ : ℚ) := by
      have h1 : (⌊t'⌋₊ : ℚ) ≤ t' := Nat.floor_le ht'0
      have h2 : t' < (⌊t'⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one t'
      have hsum_q : r + ((q * L : ℕ) : ℚ) = t' + (j : ℚ) := by dsimp only [r, u]; push_cast; ring
      have hfl_u : ⌊r⌋₊ + q * L = ⌊t'⌋₊ + j := by
        have hlo : (⌊r⌋₊ : ℚ) + (q : ℚ) * (L : ℚ) ≤ t' + (j : ℚ) := by
          have : r + (q : ℚ) * (L : ℚ) = t' + (j : ℚ) := by simpa using hsum_q
          linarith [Nat.floor_le hr0]
        have hhi : t' + (j : ℚ) < (⌊r⌋₊ : ℚ) + (q : ℚ) * (L : ℚ) + 1 := by
          have : r + (q : ℚ) * (L : ℚ) = t' + (j : ℚ) := by simpa using hsum_q
          linarith [Nat.lt_floor_add_one r]
        have hle1 : ⌊r⌋₊ + q * L < ⌊t'⌋₊ + j + 1 := by
          have : ((⌊r⌋₊ + q * L : ℕ) : ℚ) < ((⌊t'⌋₊ + j + 1 : ℕ) : ℚ) := by push_cast; linarith
          exact_mod_cast this
        have hle2 : ⌊t'⌋₊ + j < ⌊r⌋₊ + q * L + 1 := by
          have : ((⌊t'⌋₊ + j : ℕ) : ℚ) < ((⌊r⌋₊ + q * L + 1 : ℕ) : ℚ) := by push_cast; linarith
          exact_mod_cast this
        omega
      refine ⟨hfl_u, ?_⟩
      have hfl_q : (⌊r⌋₊ : ℚ) + ((q * L : ℕ) : ℚ) = (⌊t'⌋₊ : ℚ) + (j : ℚ) := by exact_mod_cast hfl_u
      linarith
    unfold recXI; dsimp only
    rw [hr_clamp, ← ht'_r, hr_fl, ht'_fl]
    have hfrac_r : (r : ℝ) - (⌊r⌋₊ : ℝ) = (t' : ℝ) - (⌊t'⌋₊ : ℝ) := by exact_mod_cast hfl_rel.2
    have horb : orbitI I ω ⌊r⌋₊ x = orbitI I ω ⌊t'⌋₊ (orbitI I ω j x) := by
      have hmod1 : (⌊r⌋₊ + q * L) % L = ⌊r⌋₊ % L := Nat.add_mul_mod_self_right _ _ _
      rw [← orbitI_mod I ω h.2.1 ⌊r⌋₊, ← hmod1, hfl_rel.1, orbitI_mod I ω h.2.1, orbitI_add]
    rw [hfrac_r, horb]

/-- On `PathOK I`, `recXI I ω (z 0) (n + 1)` equals `stitch (n + 1) _ (pathX I z ω)` whenever
`∀ j, I.π β ω (z j) = z (cycNext _ j)`! -/
lemma recXI_eq_stitch {d n : ℕ} {β : ℝ} (I : InterchangeData d β) {ω : I.Ω} (hOK : ω ∈ PathOK I)
    (z : Fin (n + 1) → Lat d)
    (hloop : ∀ j : Fin (n + 1), I.π β ω (z j) = z (cycNext (Nat.succ_pos n) j)) :
    recXI I ω (z 0) (n + 1) = stitch (n + 1) (Nat.succ_pos n) (pathX I z ω) := by
  have horb : ∀ m : ℕ, orbitI I ω m (z 0) = z ⟨m % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := fun m => by
    induction m with
    | zero => simp [orbitI]
    | succ m ih =>
      rw [orbitI, Function.iterate_succ_apply', ← orbitI, ih, hloop]
      congr 1; ext; dsimp only [cycNext]
      rw [Nat.mod_add_mod]
  refine Prod.ext rfl (funext fun u => ?_)
  dsimp only [recXI, stitch, pathX]
  split_ifs with hu0 huL hj
  · have hu0' : (u : ℝ) ≤ 0 := by exact_mod_cast hu0
    rw [max_eq_left hu0', min_eq_right (Nat.cast_nonneg _), clamp01_eq_self le_rfl (by norm_num)]
    simp [orbitI]
  · have huL' : ((n + 1 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast huL
    have hu0' : (0 : ℝ) ≤ (u : ℝ) := le_trans (Nat.cast_nonneg _) huL'
    rw [max_eq_right hu0', min_eq_left huL', Nat.floor_natCast, sub_self, zero_mul,
      π_zero_eq_self_of_PathOK I hOK, horb (n + 1), clamp01_eq_self (by norm_num) le_rfl]
    simp only [Rat.cast_one, one_mul]
    have hlast : I.π β ω (z ⟨n + 1 - 1, by omega⟩) = z 0 := by
      have h := hloop ⟨n, Nat.lt_succ_self n⟩
      have hcyc : cycNext (Nat.succ_pos n) ⟨n, Nat.lt_succ_self n⟩ = 0 := Fin.ext (Nat.mod_self (n + 1))
      rwa [hcyc] at h
    rw [hlast]; exact congrArg z (Fin.ext (Nat.mod_self (n + 1)))
  · have hu_pos : (0 : ℚ) < u := lt_of_not_ge hu0
    have hu_lt : u < ((n + 1 : ℕ) : ℚ) := lt_of_not_ge huL
    have hu0' : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos.le
    have huL' : (u : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hu_lt.le
    rw [max_eq_right hu0', min_eq_right huL', nat_floor_ratCast u, horb ⌊u⌋₊]
    have hq0 : 0 ≤ u - (⌊u⌋₊ : ℚ) := sub_nonneg.mpr (Nat.floor_le hu_pos.le)
    have hq1 : u - (⌊u⌋₊ : ℚ) ≤ 1 := by linarith [Nat.lt_floor_add_one u]
    rw [clamp01_eq_self hq0 hq1]
    have hmod : ⌊u⌋₊ % (n + 1) = ⌊u⌋₊ := Nat.mod_eq_of_lt hj
    have hsub : ((u - (⌊u⌋₊ : ℚ) : ℚ) : ℝ) = (u : ℝ) - (⌊u⌋₊ : ℝ) := by push_cast; rfl
    rw [hsub]; congr 2; ext; exact hmod
  · exfalso
    have hu_pos : (0 : ℚ) < u := lt_of_not_ge hu0
    have hu_lt : u < ((n + 1 : ℕ) : ℚ) := lt_of_not_ge huL
    exact hj ((Nat.floor_lt hu_pos.le).mpr hu_lt)

/-! ### Exact `ℕ`-valued cycle counts `countNat` and `countNatLe` -/

/-- Canonical finite orbit set of `x` under `I.π β ω` (when `x` has a finite return period). -/
def orbitFin {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) (x : Lat d) : Finset (Lat d) :=
  if h : ∃ n : ℕ, hitI I ω {x} x x (n + 1) then
    (Finset.range (Classical.choose h + 1)).image (fun j => orbitI I ω j x)
  else ∅

lemma orbitFin_spec {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) {x : Lat d} {n : ℕ}
    (h : hitI I ω {x} x x (n + 1)) :
    orbitFin I ω x = (Finset.range (n + 1)).image (fun j => orbitI I ω j x) ∧
    (orbitFin I ω x).card = n + 1 := by
  have hex : ∃ m : ℕ, hitI I ω {x} x x (m + 1) := ⟨n, h⟩
  have huniq : Classical.choose hex = n := by
    have := hitI_unique I ω (Classical.choose_spec hex) h; omega
  have heq : orbitFin I ω x = (Finset.range (n + 1)).image (fun j => orbitI I ω j x) := by
    unfold orbitFin; simp only [hex, ↓reduceDIte, huniq]
  refine ⟨heq, ?_⟩
  rw [heq, Finset.card_image_of_injOn (fun a ha b hb h' =>
    hitI_orbit_inj I ω h (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h'), Finset.card_range]

lemma orbitFin_eq_of_mem {d : ℕ} {β : ℝ} (I : InterchangeData d β) (ω : I.Ω) {x y : Lat d} {n : ℕ}
    (h : hitI I ω {x} x x (n + 1)) (hy : y ∈ orbitFin I ω x) :
    hitI I ω {y} y y (n + 1) ∧ orbitFin I ω y = orbitFin I ω x := by
  rw [(orbitFin_spec I ω h).1, Finset.mem_image] at hy
  obtain ⟨j, _, rfl⟩ := hy
  have hy_hit : hitI I ω {orbitI I ω j x} (orbitI I ω j x) (orbitI I ω j x) (n + 1) := hitI_shift I ω h j
  refine ⟨hy_hit, ?_⟩
  rw [(orbitFin_spec I ω hy_hit).1, (orbitFin_spec I ω h).1]
  ext z; simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, _, rfl⟩
    refine ⟨(a + j) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n), ?_⟩
    rw [orbitI_mod I ω h.2.1, orbitI_add]
  · rintro ⟨a, _, rfl⟩
    let b : ℕ := (a + (n + 1) - j % (n + 1)) % (n + 1)
    refine ⟨b, Nat.mod_lt _ (Nat.succ_pos n), ?_⟩
    rw [← orbitI_add, ← orbitI_mod I ω h.2.1 (b + j)]
    have hmod : (b + j) % (n + 1) = a % (n + 1) := by
      dsimp only [b]
      have hjlt : j % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
      have h1 : (a + (n + 1) - j % (n + 1) + j % (n + 1)) = a + (n + 1) := by omega
      calc ((a + (n + 1) - j % (n + 1)) % (n + 1) + j) % (n + 1)
          = ((a + (n + 1) - j % (n + 1)) + j % (n + 1)) % (n + 1) := by
              rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod (a + (n + 1) - j % (n + 1)) (j % (n + 1)), Nat.mod_mod]
        _ = (a + (n + 1)) % (n + 1) := by rw [h1]
        _ = a % (n + 1) := Nat.add_mod_right a (n + 1)
    rw [hmod, orbitI_mod I ω h.2.1]

/-- Distinct finite cycles intersecting `B` of length `≤ l` (or all finite lengths). -/
def cyclesFin {d : ℕ} {β : ℝ} (I : InterchangeData d β) (B : Finset (Lat d)) (ω : I.Ω) :
    Finset (Finset (Lat d)) :=
  (B.filter (fun x => ∃ n : ℕ, hitI I ω {x} x x (n + 1))).image (orbitFin I ω)

def orbitInD {d : ℕ} {β : ℝ} (I : InterchangeData d β) (D : Set (ℕ × (ℚ → Lat d)))
    (ω : I.Ω) (C : Finset (Lat d)) : Prop :=
  ∃ x ∈ C, ∃ n : ℕ, hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D

def countNat {d m : ℕ} {β : ℝ} (I : InterchangeData d β) (B : Finset (Lat d))
    (D : Fin m → Set (ℕ × (ℚ → Lat d))) (ω : I.Ω) (i : Fin m) : ℕ :=
  ((cyclesFin I B ω).filter (fun C => orbitInD I (D i) ω C)).card

def countNatLe {d m : ℕ} {β : ℝ} (I : InterchangeData d β) (B : Finset (Lat d))
    (D : Fin m → Set (ℕ × (ℚ → Lat d))) (l : ℕ) (ω : I.Ω) (i : Fin m) : ℕ :=
  ((cyclesFin I B ω).filter (fun C => C.card ≤ l ∧ orbitInD I (D i) ω C)).card

lemma hitsB_recXI_eq_card_inter {d : ℕ} {β : ℝ} (I : InterchangeData d β) (B : Finset (Lat d))
    {ω : I.Ω} (hOK : ω ∈ PathOK I) {x : Lat d} {n : ℕ} (h : hitI I ω {x} x x (n + 1)) :
    hitsB B (recXI I ω x (n + 1)) = (orbitFin I ω x ∩ B).card := by
  unfold hitsB
  have heq : (orbitFin I ω x ∩ B) =
      ((Finset.range (n + 1)).filter (fun i : ℕ => (recXI I ω x (n + 1)).2 (i : ℚ) ∈ B)).image
        (fun i => orbitI I ω i x) := by
    rw [(orbitFin_spec I ω h).1]
    ext y; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hyB⟩
      exact ⟨j, ⟨hj, by rw [recXI_at_nat I hOK x hj.le]; exact hyB⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hmem⟩, rfl⟩
      rw [recXI_at_nat I hOK x hj.le] at hmem
      exact ⟨⟨j, hj, rfl⟩, hmem⟩
  change ((Finset.range (n + 1)).filter (fun i : ℕ => (recXI I ω x (n + 1)).2 (i : ℚ) ∈ B)).card = (orbitFin I ω x ∩ B).card
  rw [heq, Finset.card_image_of_injOn (fun a ha b hb h' =>
    hitI_orbit_inj I ω h (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) h')]

/-- **Exact integrality on `PathOK`**: `countAtI I B D ω i = (countNat I B D ω i : ℝ)` and
`countAtLeI I B D l ω i = (countNatLe I B D l ω i : ℝ)`! -/
lemma countAtI_eq_countNat {d m : ℕ} {β : ℝ} (I : InterchangeData d β) (B : Finset (Lat d))
    (D : Fin m → Set (ℕ × (ℚ → Lat d)))
    (hshift : ∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ shiftA a j ∈ D i))
    {ω : I.Ω} (hOK : ω ∈ PathOK I) (i : Fin m) :
    countAtI I B D ω i = (countNat I B D ω i : ℝ) ∧
    ∀ l : ℕ, countAtLeI I B D l ω i = (countNatLe I B D l ω i : ℝ) := by
  have horb_D_iff : ∀ {x : Lat d} {n : ℕ}, hitI I ω {x} x x (n + 1) →
      (recXI I ω x (n + 1) ∈ D i ↔ orbitInD I (D i) ω (orbitFin I ω x)) := fun {x} {n} hx => by
    constructor
    · intro hD
      have hx_mem : x ∈ orbitFin I ω x := by
        rw [(orbitFin_spec I ω hx).1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩
      exact ⟨x, hx_mem, n, hx, hD⟩
    · rintro ⟨y, hy_mem, n', hy_hit, hyD⟩
      have hsame := orbitFin_eq_of_mem I ω hx hy_mem
      have hn' : n' = n := by have := hitI_unique I ω hy_hit hsame.1; omega
      subst n'
      rw [(orbitFin_spec I ω hx).1, Finset.mem_image] at hy_mem
      obtain ⟨j, _, rfl⟩ := hy_mem
      have h0eq : (recXI I ω x (n + 1)).2 0 = (recXI I ω x (n + 1)).2 ((n + 1 : ℕ) : ℚ) := by
        have h0 := recXI_at_nat I hOK x (L := n + 1) (k := 0) (Nat.zero_le _)
        have hL := recXI_at_nat I hOK x (L := n + 1) (k := n + 1) le_rfl
        rw [Nat.cast_zero] at h0; rw [h0, hL, hx.2.1]; rfl
      rw [hshift i (recXI I ω x (n + 1)) j (Nat.succ_pos n) h0eq, shiftA_recXI_eq I hOK hx j]
      exact hyD
  -- General fiber-sum over `C ∈ cyclesFin I B ω` with length predicate `P : ℕ → Prop`!
  have hgen : ∀ (P : ℕ → Prop),
      (∑ x ∈ B.filter (fun x => ∃ n, P (n + 1) ∧ hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i),
        (1 : ℝ) / ((orbitFin I ω x ∩ B).card : ℝ)) =
      (((cyclesFin I B ω).filter (fun C => P C.card ∧ orbitInD I (D i) ω C)).card : ℝ) := by
    intro P
    let S := B.filter (fun x => ∃ n, P (n + 1) ∧ hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i)
    let T := (cyclesFin I B ω).filter (fun C => P C.card ∧ orbitInD I (D i) ω C)
    have hmaps : ∀ x ∈ S, orbitFin I ω x ∈ T := fun x hx => by
      obtain ⟨hxB, n, hP, hhit, hD⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, ⟨n, hhit⟩⟩, rfl⟩, ?_, (horb_D_iff hhit).mp hD⟩
      rw [(orbitFin_spec I ω hhit).2]; exact hP
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ C ∈ T,
        (∑ x ∈ S.filter (fun x => orbitFin I ω x = C), (1 : ℝ) / ((orbitFin I ω x ∩ B).card : ℝ)) = 1 := fun C hC => by
      obtain ⟨hC_cyc, hPC, hCD⟩ := Finset.mem_filter.mp hC
      obtain ⟨x₀, hx₀_flt, rfl⟩ := Finset.mem_image.mp hC_cyc
      obtain ⟨hx₀B, n₀, hx₀_hit⟩ := Finset.mem_filter.mp hx₀_flt
      have hflt_eq : S.filter (fun x => orbitFin I ω x = orbitFin I ω x₀) = orbitFin I ω x₀ ∩ B := by
        ext y; simp only [S, Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨⟨hyB, n, _, hy_hit, _⟩, horb_eq⟩
          refine ⟨?_, hyB⟩
          rw [← horb_eq, (orbitFin_spec I ω hy_hit).1]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), rfl⟩
        · rintro ⟨hy_orb, hyB⟩
          have ⟨hy_hit, hy_eq⟩ := orbitFin_eq_of_mem I ω hx₀_hit hy_orb
          refine ⟨⟨hyB, n₀, ?_, hy_hit, ?_⟩, hy_eq⟩
          · rwa [(orbitFin_spec I ω hx₀_hit).2] at hPC
          · exact (horb_D_iff hy_hit).mpr (by rwa [hy_eq])
      rw [hflt_eq]
      have hpos : 0 < (orbitFin I ω x₀ ∩ B).card := Finset.card_pos.mpr ⟨x₀, Finset.mem_inter.mpr
        ⟨by rw [(orbitFin_spec I ω hx₀_hit).1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n₀), rfl⟩, hx₀B⟩⟩
      have hconst : ∀ y ∈ orbitFin I ω x₀ ∩ B,
          (1 : ℝ) / ((orbitFin I ω y ∩ B).card : ℝ) = (1 : ℝ) / ((orbitFin I ω x₀ ∩ B).card : ℝ) := fun y hy => by
        rw [(orbitFin_eq_of_mem I ω hx₀_hit (Finset.mem_inter.mp hy).1).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hpos.ne')]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul, mul_one]
  constructor
  · -- Full `countAtI` (`P := fun _ => True`)
    unfold countAtI countNat
    have h1 : (∑ x ∈ B, ∑' n : ℕ,
        if hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i
        then (1 : ℝ) / (hitsB B (recXI I ω x (n + 1)) : ℝ) else 0) =
        ∑ x ∈ B.filter (fun x => ∃ n, True ∧ hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i),
          (1 : ℝ) / ((orbitFin I ω x ∩ B).card : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hex : ∃ n, True ∧ hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i
      · simp only [hex, ↓reduceIte]
        obtain ⟨n₀, _, hhit, hD⟩ := hex
        rw [tsum_eq_single n₀ (fun n hne => by
          have hnot : ¬ (hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i) := fun hc =>
            hne (by have := hitI_unique I ω hc.1 hhit; omega)
          simp only [hnot, ↓reduceIte])]
        simp only [hhit, hD, and_self, ↓reduceIte, hitsB_recXI_eq_card_inter I B hOK hhit]
      · simp only [hex, ↓reduceIte]
        have hzero : (fun n : ℕ => if hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i
            then (1 : ℝ) / (hitsB B (recXI I ω x (n + 1)) : ℝ) else 0) = fun _ => 0 := funext fun n => by
          have hnot : ¬ (hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i) := fun hc => hex ⟨n, trivial, hc.1, hc.2⟩
          simp only [hnot, ↓reduceIte]
        rw [hzero, tsum_zero]
    rw [h1, hgen (fun _ => True)]; simp
  · -- Truncated `countAtLeI l` (`P := fun len => len ≤ l`)
    intro l; unfold countAtLeI countNatLe
    have h1 : (∑ x ∈ B, ∑ n ∈ Finset.range l,
        if hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i
        then (1 : ℝ) / (hitsB B (recXI I ω x (n + 1)) : ℝ) else 0) =
        ∑ x ∈ B.filter (fun x => ∃ n, n + 1 ≤ l ∧ hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i),
          (1 : ℝ) / ((orbitFin I ω x ∩ B).card : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hex : ∃ n, n + 1 ≤ l ∧ hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i
      · simp only [hex, ↓reduceIte]
        obtain ⟨n₀, hn₀, hhit, hD⟩ := hex
        rw [Finset.sum_eq_single n₀ (fun n _ hne => by
          have hnot : ¬ (hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i) := fun hc =>
            hne (by have := hitI_unique I ω hc.1 hhit; omega)
          simp only [hnot, ↓reduceIte])
          (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot)]
        simp only [hhit, hD, and_self, ↓reduceIte, hitsB_recXI_eq_card_inter I B hOK hhit]
      · simp only [hex, ↓reduceIte]
        exact Finset.sum_eq_zero fun n hn => by
          have hnot : ¬ (hitI I ω {x} x x (n + 1) ∧ recXI I ω x (n + 1) ∈ D i) := fun hc =>
            hex ⟨n, by have := Finset.mem_range.mp hn; omega, hc.1, hc.2⟩
          simp only [hnot, ↓reduceIte]
    rw [h1, hgen (fun len => len ≤ l)]; congr 2; ext C; simp

/-! ## Section 3: Block indexing and exact factorial-moment identities -/

/-- Total number of particles across `p` cycles of lengths `k a + 1`. -/
def totalLen {p l : ℕ} (k : Fin p → Fin l) : ℕ :=
  ∑ a : Fin p, ((k a).1 + 1)

lemma totalLen_pos {p l : ℕ} (hp : 1 ≤ p) (k : Fin p → Fin l) : 1 ≤ totalLen k := by
  unfold totalLen
  have h0 : 1 ≤ (k ⟨0, by omega⟩).1 + 1 := Nat.succ_pos _
  exact h0.trans (Finset.single_le_sum (f := fun a : Fin p => (k a).1 + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

abbrev BlockIdx {p l : ℕ} (k : Fin p → Fin l) := (a : Fin p) × Fin ((k a).1 + 1)

lemma card_BlockIdx {p l : ℕ} (k : Fin p → Fin l) :
    Fintype.card (BlockIdx k) = totalLen k := by
  simp [BlockIdx, totalLen, Fintype.card_sigma]

def blockEquiv {p l : ℕ} (k : Fin p → Fin l) : BlockIdx k ≃ Fin (totalLen k) :=
  Fintype.equivFinOfCardEq (card_BlockIdx k)

/-- Permutation on `Fin (totalLen k)` advancing each cycle block by `cycNext`. -/
def cycPerm {p l : ℕ} (k : Fin p → Fin l) : Equiv.Perm (Fin (totalLen k)) :=
  let e : Equiv.Perm (BlockIdx k) :=
    { toFun := fun s => ⟨s.1, cycNext (Nat.succ_pos (k s.1).1) s.2⟩
      invFun := fun s => ⟨s.1, ⟨(s.2.1 + (k s.1).1) % ((k s.1).1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩
      left_inv := fun s => by
        rcases s with ⟨a, ⟨jv, hjv⟩⟩
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        dsimp only [cycNext]
        have h : ((jv + 1) % ((k a).1 + 1) + (k a).1) % ((k a).1 + 1) = jv := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show jv + 1 + (k a).1 = jv + ((k a).1 + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjv]
        exact h
      right_inv := fun s => by
        rcases s with ⟨a, ⟨jv, hjv⟩⟩
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        dsimp only [cycNext]
        have h : ((jv + (k a).1) % ((k a).1 + 1) + 1) % ((k a).1 + 1) = jv := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show jv + (k a).1 + 1 = jv + ((k a).1 + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjv]
        exact h }
  (blockEquiv k).symm.trans (e.trans (blockEquiv k))

lemma cycPerm_apply {p l : ℕ} (k : Fin p → Fin l) (a : Fin p) (j : Fin ((k a).1 + 1)) :
    cycPerm k (blockEquiv k ⟨a, j⟩) = blockEquiv k ⟨a, cycNext (Nat.succ_pos _) j⟩ := by
  simp [cycPerm]

def blockPath {d p l : ℕ} (k : Fin p → Fin l) (g : Fin (totalLen k) → ℚ → Lat d)
    (a : Fin p) : Fin ((k a).1 + 1) → ℚ → Lat d :=
  fun j => g (blockEquiv k ⟨a, j⟩)

def blockSites {d p l : ℕ} (k : Fin p → Fin l) (z : Fin (totalLen k) → Lat d)
    (a : Fin p) : Fin ((k a).1 + 1) → Lat d :=
  fun j => z (blockEquiv k ⟨a, j⟩)

def hitsOfZ {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l)
    (z : Fin (totalLen k) → Lat d) (a : Fin p) : ℕ :=
  ((Finset.univ : Finset (Fin ((k a).1 + 1))).filter (fun j => z (blockEquiv k ⟨a, j⟩) ∈ B)).card

def weightOfZ {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l)
    (z : Fin (totalLen k) → Lat d) : ℝ :=
  ∏ a : Fin p, (1 : ℝ) / (hitsOfZ B k z a : ℝ)

lemma weightOfZ_nonneg {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l)
    (z : Fin (totalLen k) → Lat d) : 0 ≤ weightOfZ B k z :=
  Finset.prod_nonneg fun _ _ => by positivity

lemma weightOfZ_le_one {d p l : ℕ} (B : Finset (Lat d)) (k : Fin p → Fin l)
    (z : Fin (totalLen k) → Lat d) (hB : ∀ a : Fin p, z (blockEquiv k ⟨a, 0⟩) ∈ B) :
    weightOfZ B k z ≤ 1 := by
  refine prod_le_one_nonneg (fun _ _ => by positivity) fun a _ => ?_
  have hpos : 1 ≤ hitsOfZ B k z a := Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB a⟩⟩
  have hge1 : (1 : ℝ) ≤ (hitsOfZ B k z a : ℝ) := by exact_mod_cast hpos
  exact div_le_one_of_le₀ hge1 (by positivity)

/-- Color-matching path event `E_{k, c}` on `Fin (totalLen k) → ℚ → Lat d`. -/
def colorEvent {d m p l : ℕ} (D : Fin m → Set (ℕ × (ℚ → Lat d))) (k : Fin p → Fin l)
    (c : Fin p → Fin m) : Set (Fin (totalLen k) → ℚ → Lat d) :=
  {g | ∀ a : Fin p, stitch ((k a).1 + 1) (Nat.succ_pos _) (blockPath k g a) ∈ D (c a)}

lemma measurableSet_colorEvent {d m p l : ℕ} {D : Fin m → Set (ℕ × (ℚ → Lat d))}
    (hDm : ∀ i, MeasurableSet (D i)) (k : Fin p → Fin l) (c : Fin p → Fin m) :
    MeasurableSet (colorEvent D k c) := by
  have heq : colorEvent D k c =
      ⋂ a : Fin p, (fun g => stitch ((k a).1 + 1) (Nat.succ_pos _) (blockPath k g a)) ⁻¹' D (c a) := by
    ext g; simp [colorEvent]
  rw [heq]
  refine MeasurableSet.iInter fun a => ?_
  have hbp : Measurable (fun g : Fin (totalLen k) → ℚ → Lat d => blockPath k g a) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (blockEquiv k ⟨a, j⟩)
  exact ((measurable_stitch _ _).comp hbp) (hDm (c a))

lemma pairwiseDisjoint_colorEvent {d m p l : ℕ} {D : Fin m → Set (ℕ × (ℚ → Lat d))}
    (hDdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (k : Fin p → Fin l) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin p → Fin m)) (colorEvent D k) := by
  intro c1 _ c2 _ hne
  have hex : ∃ a : Fin p, c1 a ≠ c2 a := by by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨a, ha⟩ := hex
  rw [Function.onFun, Set.disjoint_left]
  intro g h1 h2
  exact Set.disjoint_left.mp (hDdisj (c1 a) (c2 a) ha) (h1 a) (h2 a)

/-- Helper: counting injective maps `Fin p → S` landing in pairwise disjoint buckets `B_i`
equals `∏ i, descFact (B i).card (colorHist c i) = ordCount (fun i => (B i).card) c`! -/
lemma card_inj_bucket_maps {α : Type*} [DecidableEq α] {m : ℕ} (bucket : Fin m → Finset α)
    (hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (bucket i) (bucket j)) :
    ∀ {p : ℕ} (c : Fin p → Fin m),
      ((Fintype.piFinset (fun a : Fin p => bucket (c a))).filter (fun γ => Function.Injective γ)).card =
      ordCount (fun i => (bucket i).card) c := by
  intro p
  induction p with
  | zero =>
    intro c
    have h1 : (Fintype.piFinset (fun a : Fin 0 => bucket (c a))).filter (fun γ => Function.Injective γ) =
        {fun a => Fin.elim0 a} := by
      ext γ; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; funext a; exact Fin.elim0 a
      · rintro rfl; exact ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    rw [h1, Finset.card_singleton]
    unfold ordCount; refine (Finset.prod_eq_one fun i _ => ?_).symm
    have h0 : colorHist c i = 0 := by unfold colorHist; simp
    rw [h0, descFact_zero]
  | succ p ih =>
    intro c
    let c' : Fin p → Fin m := fun a => c a.castSucc
    let i₀ : Fin m := c (Fin.last p)
    let S_succ := (Fintype.piFinset (fun a : Fin (p + 1) => bucket (c a))).filter (fun γ => Function.Injective γ)
    let S_prev := (Fintype.piFinset (fun a : Fin p => bucket (c' a))).filter (fun γ => Function.Injective γ)
    -- Map `γ ∈ S_succ` to `γ' := fun a => γ a.castSucc ∈ S_prev`!
    have hmaps : ∀ γ ∈ S_succ, (fun a : Fin p => γ a.castSucc) ∈ S_prev := fun γ hγ => by
      obtain ⟨hmem, hinj⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => Fintype.mem_piFinset.mp hmem a.castSucc,
        fun a b h' => Fin.castSucc_injective p (hinj h')⟩
    have hcard_split : S_succ.card = ∑ γ' ∈ S_prev, (S_succ.filter (fun γ => (fun a : Fin p => γ a.castSucc) = γ')).card := by
      rw [← Finset.card_biUnion (fun a _ b _ hne => Finset.disjoint_left.mpr fun γ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext γ; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun h => ⟨fun a => γ a.castSucc, hmaps γ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    have hfiber : ∀ γ' ∈ S_prev,
        (S_succ.filter (fun γ => (fun a : Fin p => γ a.castSucc) = γ')).card =
          (bucket i₀).card - colorHist c' i₀ := by
      intro γ' hγ'
      obtain ⟨hγ'_mem, hγ'_inj⟩ := Finset.mem_filter.mp hγ'
      let used : Finset α := (Finset.univ.filter (fun a : Fin p => c' a = i₀)).image γ'
      have hused_sub : used ⊆ bucket i₀ := fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have := Fintype.mem_piFinset.mp hγ'_mem a
        rwa [(Finset.mem_filter.mp ha).2] at this
      have hused_card : used.card = colorHist c' i₀ := by
        rw [Finset.card_image_of_injective _ hγ'_inj]; rfl
      -- Bijection between the fiber and `bucket i₀ \ used`!
      have hbij : (S_succ.filter (fun γ => (fun a : Fin p => γ a.castSucc) = γ')).card = (bucket i₀ \ used).card := by
        refine Finset.card_bij (fun γ _ => γ (Fin.last p)) (fun γ hγ => ?_) (fun γ1 h1 γ2 h2 heq => ?_) (fun x hx => ?_)
        · obtain ⟨hγ_s, hγ_eq⟩ := Finset.mem_filter.mp hγ
          obtain ⟨hγ_pi, hγ_inj⟩ := Finset.mem_filter.mp hγ_s
          refine Finset.mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hγ_pi (Fin.last p), fun hmem => ?_⟩
          obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hmem
          have h1 : γ a.castSucc = γ (Fin.last p) := by rw [← ha_eq, ← hγ_eq]
          exact Fin.castSucc_ne_last a (hγ_inj h1)
        · obtain ⟨_, h1_eq⟩ := Finset.mem_filter.mp h1
          obtain ⟨_, h2_eq⟩ := Finset.mem_filter.mp h2
          funext a; refine Fin.lastCases heq (fun j => ?_) a
          have := congrFun (h1_eq.trans h2_eq.symm) j; exact this
        · obtain ⟨hx_b, hx_not⟩ := Finset.mem_sdiff.mp hx
          refine ⟨Fin.snoc γ' x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, funext fun a => Fin.snoc_castSucc _ _ _⟩, Fin.snoc_last _ _⟩
          · refine Fintype.mem_piFinset.mpr fun a => Fin.lastCases (by simpa [i₀] using hx_b) (fun j => ?_) a
            simpa [Fin.snoc_castSucc, c'] using Fintype.mem_piFinset.mp hγ'_mem j
          · intro a1 a2 heq
            refine Fin.lastCases (Fin.lastCases (fun _ => rfl) (fun j2 heq' => ?_) a2)
              (fun j1 => Fin.lastCases (fun heq' => ?_) (fun j2 heq' => ?_) a2) a1 heq
            · exfalso; simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq'
              have hj2_b : γ' j2 ∈ bucket (c' j2) := Fintype.mem_piFinset.mp hγ'_mem j2
              have hci : c' j2 = i₀ := by
                by_contra hne
                exact Finset.disjoint_left.mp (hdisj _ _ hne) hj2_b (heq' ▸ hx_b)
              exact hx_not (Finset.mem_image.mpr ⟨j2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, heq'.symm⟩)
            · exfalso; simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq'
              have hj1_b : γ' j1 ∈ bucket (c' j1) := Fintype.mem_piFinset.mp hγ'_mem j1
              have hci : c' j1 = i₀ := by
                by_contra hne
                exact Finset.disjoint_left.mp (hdisj _ _ hne) hj1_b (heq' ▸ hx_b)
              exact hx_not (Finset.mem_image.mpr ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, heq'⟩)
            · simp only [Fin.snoc_castSucc] at heq'
              exact congrArg Fin.castSucc (hγ'_inj heq')
      rw [hbij, Finset.card_sdiff_of_subset hused_sub, hused_card]
    rw [hcard_split, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ih c']
    -- Match `ordCount N c' * (N i₀ - colorHist c' i₀) = ordCount N c`!
    unfold ordCount
    have hhist : ∀ i : Fin m, colorHist c i = colorHist c' i + if i = i₀ then 1 else 0 := fun i => by
      unfold colorHist
      have hcard_f : (Finset.univ.filter (fun a : Fin (p + 1) => c a = i)).card =
          (Finset.univ.filter (fun a : Fin p => c' a = i)).card + if c (Fin.last p) = i then 1 else 0 := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      rw [hcard_f]; by_cases hi : i = i₀ <;> simp [hi, i₀, eq_comm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => descFact (bucket i).card (colorHist c i)) (Finset.mem_univ i₀)]
    have hother : ∏ i ∈ Finset.univ.erase i₀, descFact (bucket i).card (colorHist c i) =
        ∏ i ∈ Finset.univ.erase i₀, descFact (bucket i).card (colorHist c' i) :=
      Finset.prod_congr rfl fun i hi => by rw [hhist i]; simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte, add_zero]
    rw [hother, hhist i₀]; simp only [↓reduceIte, descFact_succ]
    ring

/-- **Exact deterministic identity for `(ordCount (countNatLe I B D l ω) c : ℝ)` on `PathOK I`**! -/
lemma ordCount_countNatLe_eq_sum {d m p l : ℕ} {β : ℝ} (I : InterchangeData d β) (B : Finset (Lat d))
    (D : Fin m → Set (ℕ × (ℚ → Lat d)))
    (hDdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hshift : ∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ shiftA a j ∈ D i))
    {ω : I.Ω} (hOK : ω ∈ PathOK I) (c : Fin p → Fin m) :
    (ordCount (countNatLe I B D l ω) c : ℝ) =
      ∑ k : Fin p → Fin l,
        ∑' z : {z : Xr d (totalLen k) // ∀ a : Fin p, z.1 (blockEquiv k ⟨a, 0⟩) ∈ B},
          if ω ∈ End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∧ pathX I z.1.1 ω ∈ colorEvent D k c
          then weightOfZ B k z.1.1 else 0 := by
  let bucket : Fin m → Finset (Finset (Lat d)) := fun i =>
    (cyclesFin I B ω).filter (fun C => C.card ≤ l ∧ orbitInD I (D i) ω C)
  have hdisj_b : ∀ i j : Fin m, i ≠ j → Disjoint (bucket i) (bucket j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro C h1 h2
    obtain ⟨hC, _, x1, hx1, n1, h1_hit, h1_D⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, x2, hx2, n2, h2_hit, h2_D⟩ := Finset.mem_filter.mp h2
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨_, n₀, hx₀_hit⟩ := Finset.mem_filter.mp hx₀
    have ⟨h1', heq1⟩ := orbitFin_eq_of_mem I ω hx₀_hit hx1
    have ⟨h2', heq2⟩ := orbitFin_eq_of_mem I ω hx₀_hit hx2
    have hn1 : n1 = n₀ := by have := hitI_unique I ω h1_hit h1'; omega
    have hn2 : n2 = n₀ := by have := hitI_unique I ω h2_hit h2'; omega
    subst n1; subst n2
    have hx2_in1 : x2 ∈ orbitFin I ω x1 := by rw [heq1]; exact hx2
    rw [(orbitFin_spec I ω h1_hit).1, Finset.mem_image] at hx2_in1
    obtain ⟨j₀, _, rfl⟩ := hx2_in1
    have h0eq : (recXI I ω x1 (n₀ + 1)).2 0 = (recXI I ω x1 (n₀ + 1)).2 ((n₀ + 1 : ℕ) : ℚ) := by
      have h0 := recXI_at_nat I hOK x1 (L := n₀ + 1) (k := 0) (Nat.zero_le _)
      have hL := recXI_at_nat I hOK x1 (L := n₀ + 1) (k := n₀ + 1) le_rfl
      rw [Nat.cast_zero] at h0; rw [h0, hL, h1_hit.2.1]; rfl
    have h1_D' : recXI I ω (orbitI I ω j₀ x1) (n₀ + 1) ∈ D i := by
      rw [← shiftA_recXI_eq I hOK h1_hit j₀]; exact (hshift i _ j₀ (Nat.succ_pos _) h0eq).mp h1_D
    exact Set.disjoint_left.mp (hDdisj i j hij) h1_D' h2_D
  let Γ := (Fintype.piFinset (fun a : Fin p => bucket (c a))).filter (fun γ => Function.Injective γ)
  have hord_eq : (ordCount (countNatLe I B D l ω) c : ℝ) = (Γ.card : ℝ) := by
    exact_mod_cast (card_inj_bucket_maps bucket hdisj_b c).symm
  rw [hord_eq]
  -- Express `Γ.card` as weighted sum over `(γ, x)` with `x a ∈ γ a ∩ B`, then biject to `(k, z)`!
  have hΓ_sum : (Γ.card : ℝ) =
      ∑ γ ∈ Γ, ∑ x ∈ Fintype.piFinset (fun a : Fin p => γ a ∩ B), ∏ a : Fin p, (1 : ℝ) / ((γ a ∩ B).card : ℝ) := by
    have hinner : ∀ γ ∈ Γ,
        (∑ _x ∈ Fintype.piFinset (fun a : Fin p => γ a ∩ B), ∏ a : Fin p, (1 : ℝ) / ((γ a ∩ B).card : ℝ)) = 1 := fun γ hγ => by
      rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun a _ => ?_
      have hγa := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 a
      obtain ⟨x₀, hx₀_flt, hγa_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hγa).1
      obtain ⟨hx₀B, n₀, hx₀_hit⟩ := Finset.mem_filter.mp hx₀_flt
      have hpos : 0 < (γ a ∩ B).card := Finset.card_pos.mpr ⟨x₀, Finset.mem_inter.mpr ⟨by
        rw [← hγa_eq, (orbitFin_spec I ω hx₀_hit).1]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩, hx₀B⟩⟩
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hpos.ne')
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hΓ_sum]
  -- For fixed `k`, collect the FINITE set of active `z` for `ω`!
  let Zk (k : Fin p → Fin l) := {z : Xr d (totalLen k) // ∀ a : Fin p, z.1 (blockEquiv k ⟨a, 0⟩) ∈ B}
  let active (k : Fin p → Fin l) : Finset (Zk k) :=
    (Fintype.piFinset (fun _a : Fin p => B)).attach.filterMap (fun x =>
      let f : Fin (totalLen k) → Lat d := fun u => orbitI I ω ((blockEquiv k).symm u).2.1 (x.1 ((blockEquiv k).symm u).1)
      if h : Function.Injective f ∧ (∀ a : Fin p, orbitI I ω ((k a).1 + 1) (x.1 a) = x.1 a) ∧
          (∀ a : Fin p, recXI I ω (x.1 a) ((k a).1 + 1) ∈ D (c a))
      then some ⟨⟨f, h.1⟩, fun a => by
        dsimp only [f]; rw [Equiv.symm_apply_apply]; simp [orbitI, Fintype.mem_piFinset.mp x.2 a]⟩
      else none)
      (by
        intro x1 x2 z hz1 hz2
        simp only [Option.mem_def] at hz1 hz2
        split_ifs at hz1 with h1
        · split_ifs at hz2 with h2
          · have heq : (⟨⟨_, h1.1⟩, _⟩ : Zk k) = ⟨⟨_, h2.1⟩, _⟩ := (Option.some.inj hz1).trans (Option.some.inj hz2).symm
            apply Subtype.ext; funext a
            have hu := congrFun (congrArg Subtype.val (congrArg Subtype.val heq)) (blockEquiv k ⟨a, 0⟩)
            dsimp only at hu
            rw [Equiv.symm_apply_apply] at hu
            exact hu)
  have htsum_eq : ∀ k : Fin p → Fin l,
      (∑' z : Zk k, if ω ∈ End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∧ pathX I z.1.1 ω ∈ colorEvent D k c
        then weightOfZ B k z.1.1 else 0) =
      ∑ z ∈ active k, weightOfZ B k z.1.1 := by
    intro k
    have hsupp : ∀ z : Zk k,
        (ω ∈ End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∧ pathX I z.1.1 ω ∈ colorEvent D k c) ↔ z ∈ active k := by
      intro z; constructor
      · rintro ⟨hend, hcol⟩
        have hloop_a : ∀ (a : Fin p) (j : Fin ((k a).1 + 1)),
            I.π β ω (blockSites k z.1.1 a j) = blockSites k z.1.1 a (cycNext (Nat.succ_pos _) j) := fun a j => by
          dsimp only [blockSites]; rw [hend (blockEquiv k ⟨a, j⟩)]; dsimp only; rw [cycPerm_apply]
        have horb_z : ∀ (a : Fin p) (m : ℕ),
            orbitI I ω m (z.1.1 (blockEquiv k ⟨a, 0⟩)) = z.1.1 (blockEquiv k ⟨a, ⟨m % ((k a).1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩) := fun a m => by
          induction m with
          | zero => simp [orbitI]
          | succ m ih =>
            rw [orbitI, Function.iterate_succ_apply', ← orbitI, ih]
            have h1 := hloop_a a ⟨m % ((k a).1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
            dsimp only [blockSites, cycNext] at h1
            rw [h1]
            exact congrArg (fun j' : Fin ((k a).1 + 1) => z.1.1 (blockEquiv k ⟨a, j'⟩)) (Fin.ext (Nat.mod_add_mod _ _ _))
        have hper_a : ∀ a : Fin p, orbitI I ω ((k a).1 + 1) (z.1.1 (blockEquiv k ⟨a, 0⟩)) = z.1.1 (blockEquiv k ⟨a, 0⟩) := fun a => by
          rw [horb_z a ((k a).1 + 1)]
          exact congrArg (fun j' : Fin ((k a).1 + 1) => z.1.1 (blockEquiv k ⟨a, j'⟩)) (Fin.ext (Nat.mod_self _))
        have hf_eq : (fun u : Fin (totalLen k) => orbitI I ω ((blockEquiv k).symm u).2.1
            (z.1.1 (blockEquiv k ⟨((blockEquiv k).symm u).1, 0⟩))) = z.1.1 := by
          funext u
          rw [horb_z]
          conv_rhs => rw [← Equiv.apply_symm_apply (blockEquiv k) u]
          rcases h : (blockEquiv k).symm u with ⟨a, ⟨jv, hjv⟩⟩
          exact congrArg (fun s : BlockIdx k => z.1.1 (blockEquiv k s))
            (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.mod_eq_of_lt hjv))))
        have hD_a : ∀ a : Fin p, recXI I ω (z.1.1 (blockEquiv k ⟨a, 0⟩)) ((k a).1 + 1) ∈ D (c a) := fun a => by
          have hst := recXI_eq_stitch I hOK (blockSites k z.1.1 a) (hloop_a a)
          have hbp : pathX I (blockSites k z.1.1 a) ω = blockPath k (pathX I z.1.1 ω) a := rfl
          rw [hbp] at hst
          change recXI I ω (blockSites k z.1.1 a 0) ((k a).1 + 1) ∈ D (c a)
          rw [hst]; exact hcol a
        rw [Finset.mem_filterMap]
        refine ⟨⟨fun a => z.1.1 (blockEquiv k ⟨a, 0⟩), Fintype.mem_piFinset.mpr z.2⟩, Finset.mem_attach _ _, ?_⟩
        have hcond : Function.Injective (fun u : Fin (totalLen k) => orbitI I ω ((blockEquiv k).symm u).2.1
            (z.1.1 (blockEquiv k ⟨((blockEquiv k).symm u).1, 0⟩))) ∧
            (∀ a : Fin p, orbitI I ω ((k a).1 + 1) (z.1.1 (blockEquiv k ⟨a, 0⟩)) = z.1.1 (blockEquiv k ⟨a, 0⟩)) ∧
            (∀ a : Fin p, recXI I ω (z.1.1 (blockEquiv k ⟨a, 0⟩)) ((k a).1 + 1) ∈ D (c a)) :=
          ⟨hf_eq.symm ▸ z.1.2, hper_a, hD_a⟩
        dsimp only
        split_ifs
        exact congrArg some (Subtype.ext (Subtype.ext hf_eq))
      · intro hmem
        rw [Finset.mem_filterMap] at hmem
        obtain ⟨x, _, hx_eq⟩ := hmem
        dsimp only at hx_eq
        split_ifs at hx_eq with hcond
        · have hz_val : z.1.1 = fun u => orbitI I ω ((blockEquiv k).symm u).2.1 (x.1 ((blockEquiv k).symm u).1) :=
            congrArg Subtype.val (congrArg Subtype.val (Option.some.inj hx_eq)).symm
          have hend : ω ∈ End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) := fun u => by
            rw [hz_val]
            have hu : ∃ s : BlockIdx k, blockEquiv k s = u := ⟨(blockEquiv k).symm u, Equiv.apply_symm_apply _ _⟩
            obtain ⟨⟨a, j⟩, rfl⟩ := hu
            dsimp only
            rw [cycPerm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            change I.π β ω (orbitI I ω j.1 (x.1 a)) = orbitI I ω ((j.1 + 1) % ((k a).1 + 1)) (x.1 a)
            rw [orbitI_mod I ω (hcond.2.1 a)]
            unfold orbitI; exact (Function.iterate_succ_apply' (I.π β ω) j.1 (x.1 a)).symm
          refine ⟨hend, fun a => ?_⟩
          have hloop_a : ∀ j : Fin ((k a).1 + 1),
              I.π β ω (blockSites k z.1.1 a j) = blockSites k z.1.1 a (cycNext (Nat.succ_pos _) j) := fun j => by
            dsimp only [blockSites]; rw [hend (blockEquiv k ⟨a, j⟩)]; dsimp only; rw [cycPerm_apply]
          have hst := recXI_eq_stitch I hOK (blockSites k z.1.1 a) hloop_a
          have hbp : pathX I (blockSites k z.1.1 a) ω = blockPath k (pathX I z.1.1 ω) a := rfl
          rw [hbp] at hst; rw [← hst]
          have hz0 : blockSites k z.1.1 a 0 = x.1 a := by
            dsimp only [blockSites]; rw [hz_val]; dsimp only; rw [Equiv.symm_apply_apply]; rfl
          rw [hz0]; exact hcond.2.2 a
    rw [tsum_eq_sum (s := active k) (fun z hz => by
      have hnot : ¬ (ω ∈ End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∧ pathX I z.1.1 ω ∈ colorEvent D k c) :=
        fun h => hz ((hsupp z).mp h)
      simp only [hnot, ↓reduceIte])]
    exact Finset.sum_congr rfl fun z hz => by simp only [(hsupp z).mpr hz, and_self, ↓reduceIte]
  dsimp only [Zk] at htsum_eq
  simp_rw [htsum_eq]
  -- Biject `Σ γ ∈ Γ, piFinset (fun a => γ a ∩ B)` with `Σ k : Fin p → Fin l, active k`!
  rw [Finset.sum_sigma' Γ (fun γ => Fintype.piFinset fun a => γ a ∩ B)
      (fun γ _ => ∏ a : Fin p, (1 : ℝ) / ((γ a ∩ B).card : ℝ)),
    Finset.sum_sigma' Finset.univ active (fun k z => weightOfZ B k z.1.1)]
  refine Finset.sum_bij
    (fun s hs =>
      let γ := s.1; let x := s.2
      have hγ := (Finset.mem_sigma.mp hs).1
      have hx := (Finset.mem_sigma.mp hs).2
      have hlen : ∀ a : Fin p, 0 < (γ a).card ∧ (γ a).card ≤ l := fun a => by
        have hγa := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 a
        obtain ⟨hcyc, hle, _⟩ := Finset.mem_filter.mp hγa
        obtain ⟨y, hy_flt, hy_eq⟩ := Finset.mem_image.mp hcyc
        obtain ⟨_, n, hhit⟩ := Finset.mem_filter.mp hy_flt
        dsimp only [γ]
        rw [← hy_eq, (orbitFin_spec I ω hhit).2] at hle ⊢
        exact ⟨Nat.succ_pos n, hle⟩
      let k : Fin p → Fin l := fun a => ⟨(γ a).card - 1, by have := hlen a; omega⟩
      have hka : ∀ a : Fin p, (k a).1 + 1 = (γ a).card := fun a => by have := hlen a; dsimp only [k]; omega
      have hx_hit : ∀ a : Fin p, hitI I ω {x a} (x a) (x a) ((k a).1 + 1) ∧ orbitFin I ω (x a) = γ a := fun a => by
        have hγa := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 a
        obtain ⟨y, hy_flt, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hγa).1
        obtain ⟨_, n, hhit⟩ := Finset.mem_filter.mp hy_flt
        have hx_in : x a ∈ orbitFin I ω y := by rw [hy_eq]; exact (Finset.mem_inter.mp (Fintype.mem_piFinset.mp hx a)).1
        have ⟨hh, he⟩ := orbitFin_eq_of_mem I ω hhit hx_in
        have hn_eq : n + 1 = (k a).1 + 1 := by rw [hka a]; dsimp only [γ]; rw [← hy_eq, (orbitFin_spec I ω hhit).2]
        exact ⟨hn_eq ▸ hh, he.trans hy_eq⟩
      let f : Fin (totalLen k) → Lat d := fun u => orbitI I ω ((blockEquiv k).symm u).2.1 (x ((blockEquiv k).symm u).1)
      have hf_inj : Function.Injective f := fun u1 u2 heq => by
        apply (blockEquiv k).symm.injective
        set s1 := (blockEquiv k).symm u1; set s2 := (blockEquiv k).symm u2
        have heq' : orbitI I ω s1.2.1 (x s1.1) = orbitI I ω s2.2.1 (x s2.1) := heq
        have hmem1 : f u1 ∈ γ s1.1 := by
          rw [← (hx_hit s1.1).2, (orbitFin_spec I ω (hx_hit s1.1).1).1]
          exact Finset.mem_image.mpr ⟨s1.2.1, Finset.mem_range.mpr s1.2.2, rfl⟩
        have hmem2 : f u2 ∈ γ s2.1 := by
          rw [← (hx_hit s2.1).2, (orbitFin_spec I ω (hx_hit s2.1).1).1]
          exact Finset.mem_image.mpr ⟨s2.2.1, Finset.mem_range.mpr s2.2.2, rfl⟩
        have ha_eq : s1.1 = s2.1 := by
          have h1 := (orbitFin_eq_of_mem I ω (hx_hit s1.1).1 (by rw [(hx_hit s1.1).2]; exact hmem1)).2
          have h2 := (orbitFin_eq_of_mem I ω (hx_hit s2.1).1 (by rw [(hx_hit s2.1).2]; exact hmem2)).2
          have hγeq : γ s1.1 = γ s2.1 := by
            rw [← (hx_hit s1.1).2, ← (hx_hit s2.1).2, ← h1, ← h2, heq]
          exact (Finset.mem_filter.mp hγ).2 hγeq
        rcases s1 with ⟨a1, j1⟩; rcases s2 with ⟨a2, j2⟩
        dsimp only at ha_eq heq'; subst ha_eq
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        exact hitI_orbit_inj I ω (hx_hit a1).1 j1.2 j2.2 heq'
      ⟨k, ⟨⟨f, hf_inj⟩, fun a => by
        dsimp only [f]; rw [Equiv.symm_apply_apply]; simp [orbitI]
        exact (Finset.mem_inter.mp (Fintype.mem_piFinset.mp hx a)).2⟩⟩)
    (fun s hs => ?_) (fun s1 hs1 s2 hs2 heq => ?_) (fun t ht => ?_) (fun s hs => ?_)
  · -- Maps into `Σ k, active k`
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
    have hγ := (Finset.mem_sigma.mp hs).1
    have hx := (Finset.mem_sigma.mp hs).2
    rw [Finset.mem_filterMap]
    refine ⟨⟨s.2, Fintype.mem_piFinset.mpr fun a => (Finset.mem_inter.mp (Fintype.mem_piFinset.mp hx a)).2⟩,
      Finset.mem_attach _ _, ?_⟩
    have hlen : ∀ a : Fin p, 0 < (s.1 a).card ∧ (s.1 a).card ≤ l := fun a => by
      have hγa := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 a
      obtain ⟨hcyc, hle, _⟩ := Finset.mem_filter.mp hγa
      obtain ⟨y, hy_flt, hy_eq⟩ := Finset.mem_image.mp hcyc
      obtain ⟨_, n, hhit⟩ := Finset.mem_filter.mp hy_flt
      rw [← hy_eq, (orbitFin_spec I ω hhit).2] at hle ⊢
      exact ⟨Nat.succ_pos n, hle⟩
    let k : Fin p → Fin l := fun a => ⟨(s.1 a).card - 1, by have := hlen a; omega⟩
    have hka : ∀ a : Fin p, (k a).1 + 1 = (s.1 a).card := fun a => by have := hlen a; dsimp only [k]; omega
    have hx_hit : ∀ a : Fin p, hitI I ω {s.2 a} (s.2 a) (s.2 a) ((k a).1 + 1) ∧ orbitFin I ω (s.2 a) = s.1 a := fun a => by
      have hγa := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 a
      obtain ⟨y, hy_flt, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hγa).1
      obtain ⟨_, n, hhit⟩ := Finset.mem_filter.mp hy_flt
      have hx_in : s.2 a ∈ orbitFin I ω y := by rw [hy_eq]; exact (Finset.mem_inter.mp (Fintype.mem_piFinset.mp hx a)).1
      have ⟨hh, he⟩ := orbitFin_eq_of_mem I ω hhit hx_in
      have hn_eq : n + 1 = (k a).1 + 1 := by rw [hka a, ← hy_eq, (orbitFin_spec I ω hhit).2]
      exact ⟨hn_eq ▸ hh, he.trans hy_eq⟩
    have hD_a : ∀ a : Fin p, recXI I ω (s.2 a) ((k a).1 + 1) ∈ D (c a) := fun a => by
      have hγa := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 a
      obtain ⟨_, _, y, hy_mem, n', hy_hit, hyD⟩ := Finset.mem_filter.mp hγa
      rw [← (hx_hit a).2] at hy_mem
      have ⟨hy_h2, _⟩ := orbitFin_eq_of_mem I ω (hx_hit a).1 hy_mem
      have hn' : n' = (k a).1 := by have := hitI_unique I ω hy_hit hy_h2; omega
      subst hn'
      rw [(orbitFin_spec I ω (hx_hit a).1).1, Finset.mem_image] at hy_mem
      obtain ⟨j, _, rfl⟩ := hy_mem
      have h0eq : (recXI I ω (s.2 a) ((k a).1 + 1)).2 0 = (recXI I ω (s.2 a) ((k a).1 + 1)).2 (((k a).1 + 1 : ℕ) : ℚ) := by
        have h0 := recXI_at_nat I hOK (s.2 a) (L := (k a).1 + 1) (k := 0) (Nat.zero_le _)
        have hL := recXI_at_nat I hOK (s.2 a) (L := (k a).1 + 1) (k := (k a).1 + 1) le_rfl
        rw [Nat.cast_zero] at h0; rw [h0, hL, (hx_hit a).1.2.1]; rfl
      rw [hshift (c a) (recXI I ω (s.2 a) ((k a).1 + 1)) j (Nat.succ_pos _) h0eq, shiftA_recXI_eq I hOK (hx_hit a).1 j]
      exact hyD
    have hcond : Function.Injective (fun u : Fin (totalLen k) => orbitI I ω ((blockEquiv k).symm u).2.1 (s.2 ((blockEquiv k).symm u).1)) ∧
        (∀ a : Fin p, orbitI I ω ((k a).1 + 1) (s.2 a) = s.2 a) ∧
        (∀ a : Fin p, recXI I ω (s.2 a) ((k a).1 + 1) ∈ D (c a)) := by
      refine ⟨?_, fun a => (hx_hit a).1.2.1, hD_a⟩
      intro u1 u2 heq; apply (blockEquiv k).symm.injective
      set p1 := (blockEquiv k).symm u1; set p2 := (blockEquiv k).symm u2
      have heq' : orbitI I ω p1.2.1 (s.2 p1.1) = orbitI I ω p2.2.1 (s.2 p2.1) := heq
      have hm1 : orbitI I ω p1.2.1 (s.2 p1.1) ∈ orbitFin I ω (s.2 p1.1) := by
        rw [(orbitFin_spec I ω (hx_hit p1.1).1).1]; exact Finset.mem_image.mpr ⟨p1.2.1, Finset.mem_range.mpr p1.2.2, rfl⟩
      have hm2 : orbitI I ω p2.2.1 (s.2 p2.1) ∈ orbitFin I ω (s.2 p2.1) := by
        rw [(orbitFin_spec I ω (hx_hit p2.1).1).1]; exact Finset.mem_image.mpr ⟨p2.2.1, Finset.mem_range.mpr p2.2.2, rfl⟩
      have ha_eq : p1.1 = p2.1 := by
        have h1 := (orbitFin_eq_of_mem I ω (hx_hit p1.1).1 hm1).2
        have h2 := (orbitFin_eq_of_mem I ω (hx_hit p2.1).1 hm2).2
        have hγeq : s.1 p1.1 = s.1 p2.1 := by rw [← (hx_hit p1.1).2, ← (hx_hit p2.1).2, ← h1, ← h2, heq']
        exact (Finset.mem_filter.mp hγ).2 hγeq
      rcases p1 with ⟨a1, j1⟩; rcases p2 with ⟨a2, j2⟩
      dsimp only at ha_eq heq'; subst ha_eq
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (hitI_orbit_inj I ω (hx_hit a1).1 j1.2 j2.2 heq')))
    dsimp only
    split_ifs with h'
    · rfl
    · exact absurd hcond h'
  · -- Injectivity of the bijection!
    dsimp only at heq
    have hx_eq : s1.2 = s2.2 := by
      have hgen : ∀ (k1 k2 : Fin p → Fin l) (z1 : Zk k1) (z2 : Zk k2),
          (⟨k1, z1⟩ : Σ k, Zk k) = ⟨k2, z2⟩ →
          (∀ a, z1.1.1 (blockEquiv k1 ⟨a, 0⟩) = s1.2 a) →
          (∀ a, z2.1.1 (blockEquiv k2 ⟨a, 0⟩) = s2.2 a) →
          s1.2 = s2.2 := by
        rintro k1 k2 z1 z2 h h1 h2
        rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hz⟩
        have hz' := eq_of_heq hz; subst hz'
        funext a; rw [← h1 a, h2 a]
      exact hgen _ _ _ _ heq
        (fun a => by dsimp only; rw [Equiv.symm_apply_apply]; rfl)
        (fun a => by dsimp only; rw [Equiv.symm_apply_apply]; rfl)
    have hγ_eq : s1.1 = s2.1 := by
      funext a
      have h1 : orbitFin I ω (s1.2 a) = s1.1 a := by
        have hγa := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hs1).1).1 a
        obtain ⟨y, hy_flt, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hγa).1
        obtain ⟨_, n, hhit⟩ := Finset.mem_filter.mp hy_flt
        have hx_in : s1.2 a ∈ orbitFin I ω y := by rw [hy_eq]; exact (Finset.mem_inter.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hs1).2 a)).1
        exact (orbitFin_eq_of_mem I ω hhit hx_in).2.trans hy_eq
      have h2 : orbitFin I ω (s2.2 a) = s2.1 a := by
        have hγa := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hs2).1).1 a
        obtain ⟨y, hy_flt, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hγa).1
        obtain ⟨_, n, hhit⟩ := Finset.mem_filter.mp hy_flt
        have hx_in : s2.2 a ∈ orbitFin I ω y := by rw [hy_eq]; exact (Finset.mem_inter.mp (Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hs2).2 a)).1
        exact (orbitFin_eq_of_mem I ω hhit hx_in).2.trans hy_eq
      rw [← h1, ← h2, hx_eq]
    exact Sigma.ext hγ_eq (heq_of_eq hx_eq)
  · -- Surjectivity onto `Σ k, active k`!
    rcases t with ⟨k, z⟩
    have hz_act := (Finset.mem_sigma.mp ht).2
    rw [Finset.mem_filterMap] at hz_act
    obtain ⟨x, _, hx_eq⟩ := hz_act
    dsimp only at hx_eq
    split_ifs at hx_eq with hcond
    · have hz_val : z.1.1 = fun u => orbitI I ω ((blockEquiv k).symm u).2.1 (x.1 ((blockEquiv k).symm u).1) :=
        congrArg Subtype.val (congrArg Subtype.val (Option.some.inj hx_eq)).symm
      have hx_hit : ∀ a : Fin p, hitI I ω {x.1 a} (x.1 a) (x.1 a) ((k a).1 + 1) := fun a => by
        refine ⟨Nat.succ_pos _, hcond.2.1 a, fun m hm0 hmlt hmem => ?_⟩
        have heq : orbitI I ω m (x.1 a) = orbitI I ω 0 (x.1 a) := Finset.mem_singleton.mp hmem
        have h1 : (blockEquiv k) ⟨a, ⟨m, hmlt⟩⟩ = (blockEquiv k) ⟨a, 0⟩ := by
          apply hcond.1
          change orbitI I ω ((blockEquiv k).symm ((blockEquiv k) ⟨a, ⟨m, hmlt⟩⟩)).2.1
              (x.1 ((blockEquiv k).symm ((blockEquiv k) ⟨a, ⟨m, hmlt⟩⟩)).1) =
            orbitI I ω ((blockEquiv k).symm ((blockEquiv k) ⟨a, 0⟩)).2.1
              (x.1 ((blockEquiv k).symm ((blockEquiv k) ⟨a, 0⟩)).1)
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact heq
        have h2 := (blockEquiv k).injective h1
        have h3 : (⟨m, hmlt⟩ : Fin ((k a).1 + 1)) = 0 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
        have : m = 0 := congrArg Fin.val h3
        omega
      let γ : Fin p → Finset (Lat d) := fun a => orbitFin I ω (x.1 a)
      have hγ_card : ∀ a : Fin p, (γ a).card = (k a).1 + 1 := fun a => (orbitFin_spec I ω (hx_hit a)).2
      have hγ_mem : γ ∈ Γ := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a => ?_, fun a1 a2 hγeq => ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x.1 a,
              Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp x.2 a, ⟨(k a).1, hx_hit a⟩⟩, rfl⟩,
            by rw [hγ_card a]; exact (k a).2,
            ⟨x.1 a, by change x.1 a ∈ orbitFin I ω (x.1 a); rw [(orbitFin_spec I ω (hx_hit a)).1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩,
              (k a).1, hx_hit a, hcond.2.2 a⟩⟩
        · have hx1_in2 : x.1 a1 ∈ orbitFin I ω (x.1 a2) := by
            change x.1 a1 ∈ γ a2; rw [← hγeq]; change x.1 a1 ∈ orbitFin I ω (x.1 a1)
            rw [(orbitFin_spec I ω (hx_hit a1)).1]
            exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩
          rw [(orbitFin_spec I ω (hx_hit a2)).1, Finset.mem_image] at hx1_in2
          obtain ⟨j, hj, hj_eq⟩ := hx1_in2
          have h1 : (blockEquiv k) ⟨a2, ⟨j, Finset.mem_range.mp hj⟩⟩ = (blockEquiv k) ⟨a1, 0⟩ := by
            apply hcond.1
            change orbitI I ω ((blockEquiv k).symm ((blockEquiv k) ⟨a2, ⟨j, Finset.mem_range.mp hj⟩⟩)).2.1
                (x.1 ((blockEquiv k).symm ((blockEquiv k) ⟨a2, ⟨j, Finset.mem_range.mp hj⟩⟩)).1) =
              orbitI I ω ((blockEquiv k).symm ((blockEquiv k) ⟨a1, 0⟩)).2.1
                (x.1 ((blockEquiv k).symm ((blockEquiv k) ⟨a1, 0⟩)).1)
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            exact hj_eq
          exact (congrArg Sigma.fst ((blockEquiv k).injective h1)).symm
      have hx_mem : x.1 ∈ Fintype.piFinset (fun a : Fin p => γ a ∩ B) :=
        Fintype.mem_piFinset.mpr fun a => Finset.mem_inter.mpr
          ⟨by change x.1 a ∈ orbitFin I ω (x.1 a); rw [(orbitFin_spec I ω (hx_hit a)).1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩,
           Fintype.mem_piFinset.mp x.2 a⟩
      refine ⟨⟨γ, x.1⟩, Finset.mem_sigma.mpr ⟨hγ_mem, hx_mem⟩, ?_⟩
      have hk_eq : (fun a : Fin p => (⟨(γ a).card - 1, by have := hγ_card a; have := (k a).2; omega⟩ : Fin l)) = k := by
        funext a; ext; dsimp only; rw [hγ_card a]; omega
      refine Sigma.ext hk_eq ?_
      have hcast : ∀ (k' : Fin p → Fin l) (hk' : k' = k) (z' : Zk k')
          (hval : ∀ a (j : Fin ((k' a).1 + 1)), z'.1.1 (blockEquiv k' ⟨a, j⟩) = orbitI I ω j.1 (x.1 a)),
          HEq z' z := by
        intro k' hk' z' hval; subst hk'
        refine heq_of_eq (Subtype.ext (Subtype.ext (funext fun u => ?_)))
        rw [hz_val]
        conv_lhs => rw [← Equiv.apply_symm_apply (blockEquiv k') u]
        exact hval ((blockEquiv k').symm u).1 ((blockEquiv k').symm u).2
      exact hcast _ hk_eq _ fun a j => by dsimp only; rw [Equiv.symm_apply_apply]
  · -- Weights match identically!
    have hγ := (Finset.mem_sigma.mp hs).1
    have hx := (Finset.mem_sigma.mp hs).2
    unfold weightOfZ
    refine Finset.prod_congr rfl fun a _ => ?_
    congr 2
    have hγa := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγ).1 a
    obtain ⟨y, hy_flt, hy_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hγa).1
    obtain ⟨_, n, hhit⟩ := Finset.mem_filter.mp hy_flt
    have hx_in : s.2 a ∈ orbitFin I ω y := by rw [hy_eq]; exact (Finset.mem_inter.mp (Fintype.mem_piFinset.mp hx a)).1
    have ⟨hxa_hit, hxa_eq⟩ := orbitFin_eq_of_mem I ω hhit hx_in
    have hka : (s.1 a).card - 1 + 1 = n + 1 := by
      have := (orbitFin_spec I ω hhit).2; rw [← hy_eq, this]; omega
    have hxa_hit' : hitI I ω {s.2 a} (s.2 a) (s.2 a) ((s.1 a).card - 1 + 1) := hka.symm ▸ hxa_hit
    unfold hitsOfZ
    have hcard_eq : ((s.1 a) ∩ B).card =
        ((Finset.univ : Finset (Fin ((s.1 a).card - 1 + 1))).filter
          (fun j => orbitI I ω j.1 (s.2 a) ∈ B)).card := by
      have hset_eq : (s.1 a ∩ B) =
          ((Finset.univ : Finset (Fin ((s.1 a).card - 1 + 1))).filter
            (fun j => orbitI I ω j.1 (s.2 a) ∈ B)).image (fun j => orbitI I ω j.1 (s.2 a)) := by
        conv_lhs => rw [← hy_eq, ← hxa_eq, (orbitFin_spec I ω hxa_hit').1]
        ext w; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, hwB⟩; exact ⟨⟨j, hj⟩, hwB, rfl⟩
        · rintro ⟨j, hwB, rfl⟩; exact ⟨⟨j.1, j.2, rfl⟩, hwB⟩
      rw [hset_eq, Finset.card_image_of_injOn (fun j1 _ j2 _ h' =>
        Fin.ext (hitI_orbit_inj I ω hxa_hit' j1.2 j2.2 h'))]
    rw [hcard_eq]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize hq : (blockEquiv (fun a : Fin p => (⟨(s.1 a).card - 1, _⟩ : Fin l))).symm
      ((blockEquiv (fun a : Fin p => (⟨(s.1 a).card - 1, _⟩ : Fin l))) ⟨a, j⟩) = q
    have hq_eq : q = ⟨a, j⟩ := hq.symm.trans (Equiv.symm_apply_apply _ _)
    subst hq_eq; rfl

/-- **Expected factorial moment of `countNatLe`** (integrating `ordCount_countNatLe_eq_sum` via `lintegral_tsum`)! -/
theorem integral_ordCount_countNatLe {d m p l : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β)
    (B : Finset (Lat d)) (D : Fin m → Set (ℕ × (ℚ → Lat d)))
    (hDm : ∀ i, MeasurableSet (D i))
    (hDdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hshift : ∀ i a j, 0 < a.1 → a.2 0 = a.2 a.1 → (a ∈ D i ↔ shiftA a j ∈ D i))
    (c : Fin p → Fin m) :
    (∫ ω, (ordCount (countNatLe I B D l ω) c : ℝ) ∂I.μ) =
      ∑ k : Fin p → Fin l,
        ∑' z : {z : Xr d (totalLen k) // ∀ a : Fin p, z.1 (blockEquiv k ⟨a, 0⟩) ∈ B},
          weightOfZ B k z.1.1 *
            (I.μ (End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c)).toReal := by
  -- Use `lintegral_tsum` over countable `z` on the nonnegative bounded integrand (bounded by `B.card ^ p`!)!
  let Fk (k : Fin p → Fin l) (z : {z : Xr d (totalLen k) // ∀ a : Fin p, z.1 (blockEquiv k ⟨a, 0⟩) ∈ B}) (ω : I.Ω) : ℝ :=
    if ω ∈ End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∧ pathX I z.1.1 ω ∈ colorEvent D k c
    then weightOfZ B k z.1.1 else 0
  have hFk_meas : ∀ k z, Measurable (Fk k z) := fun k z =>
    Measurable.ite ((measurableSet_End_int I z.1.1 _).inter ((measurable_pathX I z.1.1) (measurableSet_colorEvent hDm k c)))
      measurable_const measurable_const
  have hFk_nn : ∀ k z ω, 0 ≤ Fk k z ω := fun k z ω => by
    dsimp only [Fk]; split_ifs
    · exact weightOfZ_nonneg B k z.1.1
    · exact le_rfl
  -- Boundedness: for EVERY `ω ∈ PathOK I`, `ordCount (countNatLe) c ≤ B.card ^ p`!
  have hord_le : ∀ ω, (ordCount (countNatLe I B D l ω) c : ℝ) ≤ ((B.card ^ p : ℕ) : ℝ) := fun ω => by
    have hsum_le : ∀ i : Fin m, countNatLe I B D l ω i ≤ B.card := fun i =>
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have h1 : ordCount (countNatLe I B D l ω) c ≤ B.card ^ p := by
      unfold ordCount
      have hdf : ∀ i : Fin m, descFact (countNatLe I B D l ω i) (colorHist c i) ≤ B.card ^ (colorHist c i) := fun i => by
        have hle : ∀ n r : ℕ, descFact n r ≤ n ^ r := fun n r => by
          induction r with
          | zero => simp [descFact_zero]
          | succ r ih => rw [descFact_succ, pow_succ]; exact Nat.mul_le_mul ih (Nat.sub_le n r)
        exact (hle _ _).trans (Nat.pow_le_pow_left (hsum_le i) _)
      calc ∏ i : Fin m, descFact (countNatLe I B D l ω i) (colorHist c i)
          ≤ ∏ i : Fin m, B.card ^ (colorHist c i) := Finset.prod_le_prod fun i _ => hdf i
        _ = B.card ^ (∑ i : Fin m, colorHist c i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = B.card ^ p := by rw [sum_colorHist]
    exact_mod_cast h1
  have hae_eq : (fun ω => (ordCount (countNatLe I B D l ω) c : ℝ)) =ᵐ[I.μ]
      (fun ω => ∑ k : Fin p → Fin l, ∑' z, Fk k z ω) := by
    filter_upwards [compl_mem_ae_iff.mpr (PathOK_compl_null hβ.le I)] with ω hOK
    exact ordCount_countNatLe_eq_sum I B D hDdisj hshift (by simpa using hOK) c
  have hRHS_meas : ∀ k, Measurable (fun ω => ∑' z, Fk k z ω) := fun k => by
    have h1 : ∀ ω, (∑' z, Fk k z ω) = (∑' z, ENNReal.ofReal (Fk k z ω)).toReal := fun ω => by
      -- Only finitely many `z` have `Fk k z ω ≠ 0` (at most `B.card ^ p`!)
      have hfin_supp : (Function.support (fun z => Fk k z ω)).Finite := by
        let toAnc : {z : Xr d (totalLen k) // ∀ a : Fin p, z.1 (blockEquiv k ⟨a, 0⟩) ∈ B} → (Fin p → Lat d) :=
          fun z a => z.1.1 (blockEquiv k ⟨a, 0⟩)
        have hinj : Set.InjOn toAnc (Function.support (fun z => Fk k z ω)) := by
          intro z1 hz1 z2 hz2 heq
          have h1 : ω ∈ End_int I z1.1.1 (fun u => z1.1.1 (cycPerm k u)) := by
            by_contra hnot; exact hz1 (by simp [Fk, hnot])
          have h2 : ω ∈ End_int I z2.1.1 (fun u => z2.1.1 (cycPerm k u)) := by
            by_contra hnot; exact hz2 (by simp [Fk, hnot])
          apply Subtype.ext; apply Subtype.ext; funext u
          conv_lhs => rw [← Equiv.apply_symm_apply (blockEquiv k) u]
          conv_rhs => rw [← Equiv.apply_symm_apply (blockEquiv k) u]
          rcases (blockEquiv k).symm u with ⟨a, ⟨jv, hjv⟩⟩
          induction jv with
          | zero => exact congrFun heq a
          | succ jv ih =>
            have hjv' : jv < (k a).1 + 1 := by omega
            have hstep1 := h1 (blockEquiv k ⟨a, ⟨jv, hjv'⟩⟩)
            have hstep2 := h2 (blockEquiv k ⟨a, ⟨jv, hjv'⟩⟩)
            dsimp only at hstep1 hstep2
            rw [cycPerm_apply] at hstep1 hstep2
            have hmod : cycNext (Nat.succ_pos (k a).1) ⟨jv, hjv'⟩ = ⟨jv + 1, hjv⟩ := Fin.ext (Nat.mod_eq_of_lt hjv)
            rw [hmod] at hstep1 hstep2
            rw [← hstep1, ← hstep2, ih hjv']
        refine Set.Finite.of_finite_image (f := toAnc) ?_ hinj
        refine ((Fintype.piFinset (fun _ : Fin p => B)).finite_toSet).subset ?_
        rintro _ ⟨z, _, rfl⟩; exact Fintype.mem_piFinset.mpr z.2
      have hsumm : Summable (fun z => Fk k z ω) := summable_of_ne_finset_zero (s := hfin_supp.toFinset)
        fun z hz => by by_contra hne; exact hz (hfin_supp.mem_toFinset.mpr hne)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => hFk_nn k z ω) hsumm, ENNReal.toReal_ofReal (tsum_nonneg fun z => hFk_nn k z ω)]
    simp_rw [h1]
    exact Measurable.ennreal_toReal (Measurable.tsum fun z => (hFk_meas k z).ennreal_ofReal)
  -- Convert integral via `integral_congr_ae` + `integral_eq_lintegral_of_nonneg_ae` + `lintegral_tsum`!
  rw [integral_congr_ae hae_eq]
  have hRHS_nn : ∀ k ω, 0 ≤ ∑' z, Fk k z ω := fun k ω => tsum_nonneg fun z => hFk_nn k z ω
  have hRHS_int : ∀ k, Integrable (fun ω => ∑' z, Fk k z ω) I.μ := fun k => by
    refine Integrable.of_bound (hRHS_meas k).aestronglyMeasurable ((B.card ^ p : ℕ) : ℝ) ?_
    filter_upwards [hae_eq] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hRHS_nn k ω)]
    have hle := Finset.single_le_sum (f := fun k' => ∑' z, Fk k' z ω) (fun k' _ => hRHS_nn k' ω) (Finset.mem_univ k)
    linarith [hord_le ω]
  rw [integral_sum_finset _ fun k _ => hRHS_int k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hRHS_nn k)) (hRHS_meas k).aestronglyMeasurable]
  have hofReal : ∀ ω, ENNReal.ofReal (∑' z, Fk k z ω) = ∑' z, ENNReal.ofReal (Fk k z ω) := fun ω => by
    have hfin_supp : (Function.support (fun z => Fk k z ω)).Finite := by
      let toAnc : {z : Xr d (totalLen k) // ∀ a : Fin p, z.1 (blockEquiv k ⟨a, 0⟩) ∈ B} → (Fin p → Lat d) :=
        fun z a => z.1.1 (blockEquiv k ⟨a, 0⟩)
      have hinj : Set.InjOn toAnc (Function.support (fun z => Fk k z ω)) := by
        intro z1 hz1 z2 hz2 heq
        have h1 : ω ∈ End_int I z1.1.1 (fun u => z1.1.1 (cycPerm k u)) := by by_contra hnot; exact hz1 (by simp [Fk, hnot])
        have h2 : ω ∈ End_int I z2.1.1 (fun u => z2.1.1 (cycPerm k u)) := by by_contra hnot; exact hz2 (by simp [Fk, hnot])
        apply Subtype.ext; apply Subtype.ext; funext u
        conv_lhs => rw [← Equiv.apply_symm_apply (blockEquiv k) u]
        conv_rhs => rw [← Equiv.apply_symm_apply (blockEquiv k) u]
        rcases (blockEquiv k).symm u with ⟨a, ⟨jv, hjv⟩⟩
        induction jv with
        | zero => exact congrFun heq a
        | succ jv ih =>
          have hjv' : jv < (k a).1 + 1 := by omega
          have hstep1 := h1 (blockEquiv k ⟨a, ⟨jv, hjv'⟩⟩)
          have hstep2 := h2 (blockEquiv k ⟨a, ⟨jv, hjv'⟩⟩)
          dsimp only at hstep1 hstep2
          rw [cycPerm_apply] at hstep1 hstep2
          have hmod : cycNext (Nat.succ_pos (k a).1) ⟨jv, hjv'⟩ = ⟨jv + 1, hjv⟩ := Fin.ext (Nat.mod_eq_of_lt hjv)
          rw [hmod] at hstep1 hstep2
          rw [← hstep1, ← hstep2, ih hjv']
      refine Set.Finite.of_finite_image (f := toAnc) ?_ hinj
      refine ((Fintype.piFinset (fun _ : Fin p => B)).finite_toSet).subset ?_
      rintro _ ⟨z, _, rfl⟩; exact Fintype.mem_piFinset.mpr z.2
    have hsumm : Summable (fun z => Fk k z ω) := summable_of_ne_finset_zero (s := hfin_supp.toFinset)
      fun z hz => by by_contra hne; exact hz (hfin_supp.mem_toFinset.mpr hne)
    exact ENNReal.ofReal_tsum_of_nonneg (fun z => hFk_nn k z ω) hsumm
  simp_rw [hofReal]
  rw [lintegral_tsum fun z => (hFk_meas k z).ennreal_ofReal.aemeasurable]
  have hfin_tot : (∑' z, ∫⁻ ω, ENNReal.ofReal (Fk k z ω) ∂I.μ) ≠ ⊤ := by
    rw [← lintegral_tsum fun z => (hFk_meas k z).ennreal_ofReal.aemeasurable]
    simp_rw [← hofReal]
    have hnorm : (∫⁻ ω, ENNReal.ofReal (∑' z, Fk k z ω) ∂I.μ) = ∫⁻ ω, ‖∑' z, Fk k z ω‖ₑ ∂I.μ :=
      lintegral_congr fun ω => (Real.eNorm_eq_ofReal (hRHS_nn k ω)).symm
    rw [hnorm]; exact (hRHS_int k).2.ne
  have hterm_l : ∀ z, (∫⁻ ω, ENNReal.ofReal (Fk k z ω) ∂I.μ).toReal =
      weightOfZ B k z.1.1 *
        (I.μ (End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c)).toReal := fun z => by
    let E := End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∩ (pathX I z.1.1) ⁻¹' colorEvent D k c
    have hE_meas : MeasurableSet E :=
      (measurableSet_End_int I z.1.1 _).inter ((measurable_pathX I z.1.1) (measurableSet_colorEvent hDm k c))
    have hfn : (fun ω => ENNReal.ofReal (Fk k z ω)) = E.indicator (fun _ => ENNReal.ofReal (weightOfZ B k z.1.1)) := by
      funext ω; by_cases h : ω ∈ E
      · have h1 : ω ∈ End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) := h.1
        have h2 : pathX I z.1.1 ω ∈ colorEvent D k c := h.2
        simp only [Fk, Set.indicator_of_mem h, h1, h2, and_self, ↓reduceIte]
      · have hnot : ¬ (ω ∈ End_int I z.1.1 (fun u => z.1.1 (cycPerm k u)) ∧ pathX I z.1.1 ω ∈ colorEvent D k c) := h
        simp only [Fk, Set.indicator_of_notMem h, hnot, ↓reduceIte, ENNReal.ofReal_zero]
    rw [hfn, lintegral_indicator hE_meas, setLIntegral_const, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (weightOfZ_nonneg B k z.1.1)]
  rw [ENNReal.tsum_toReal_eq fun z => ne_top_of_le_ne_top hfin_tot (le_tsum _ z)]
  exact tsum_congr hterm_l

/-! ## Section 4: Product-rate identity `prod_rateLeR_eq_sum` & uniform rate bounds -/

/-- Helper: product of `p` `Measure.pi` measures over blocks equals `Measure.pi` over `Fin (totalLen k)`. -/
lemma measure_pi_blockEquiv {d p l : ℕ} (R : RWData d) (k : Fin p → Fin l)
    (A : ∀ a : Fin p, Set (Fin ((k a).1 + 1) → R.Ξ)) (hAm : ∀ a, MeasurableSet (A a)) :
    (Measure.pi (fun _ : Fin (totalLen k) => R.ν))
      {ξ | ∀ a : Fin p, (fun j : Fin ((k a).1 + 1) => ξ (blockEquiv k ⟨a, j⟩)) ∈ A a} =
    ∏ a : Fin p, (Measure.pi (fun _ : Fin ((k a).1 + 1) => R.ν)) (A a) := by
  let e : (Fin (totalLen k) → R.Ξ) ≃ᵐ (∀ a : Fin p, Fin ((k a).1 + 1) → R.Ξ) :=
    { toFun := fun ξ a j => ξ (blockEquiv k ⟨a, j⟩)
      invFun := fun η u => η ((blockEquiv k).symm u).1 ((blockEquiv k).symm u).2
      left_inv := fun ξ => funext fun u => by simp
      right_inv := fun η => funext fun a => funext fun j => by
        dsimp only
        generalize hs : (blockEquiv k).symm (blockEquiv k ⟨a, j⟩) = s
        have h : s = ⟨a, j⟩ := hs.symm.trans (Equiv.symm_apply_apply _ _)
        subst h; rfl
      measurable_toFun := measurable_pi_iff.mpr fun a =>
        measurable_pi_iff.mpr fun j => measurable_pi_apply (blockEquiv k ⟨a, j⟩)
      measurable_invFun := measurable_pi_iff.mpr fun u =>
        (measurable_pi_apply ((blockEquiv k).symm u).2).comp (measurable_pi_apply ((blockEquiv k).symm u).1) }
  let μ_in := Measure.pi (fun _ : Fin (totalLen k) => R.ν)
  let μ_out := Measure.pi (fun a : Fin p => Measure.pi (fun _ : Fin ((k a).1 + 1) => R.ν))
  have hsymm : μ_out.map e.symm = μ_in := by
    symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun a : Fin p => Set.univ.pi (fun j : Fin ((k a).1 + 1) => s (blockEquiv k ⟨a, j⟩))) := by
      ext η; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e]
      constructor
      · intro h a j
        have h' : η ((blockEquiv k).symm (blockEquiv k ⟨a, j⟩)).1
            ((blockEquiv k).symm (blockEquiv k ⟨a, j⟩)).2 ∈ s (blockEquiv k ⟨a, j⟩) :=
          h (blockEquiv k ⟨a, j⟩)
        generalize hs : (blockEquiv k).symm (blockEquiv k ⟨a, j⟩) = p at h'
        have heq : p = ⟨a, j⟩ := hs.symm.trans (Equiv.symm_apply_apply _ _)
        subst heq; exact h'
      · intro h u
        change η ((blockEquiv k).symm u).1 ((blockEquiv k).symm u).2 ∈ s u
        have h' := h ((blockEquiv k).symm u).1 ((blockEquiv k).symm u).2
        rwa [Sigma.eta, Equiv.apply_symm_apply] at h'
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [← Fintype.prod_sigma']
    exact Equiv.prod_comp (blockEquiv k) (fun u => R.ν (s u))
  have hmap : μ_in.map e = μ_out := by
    rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]
    have hcomp : (e : _ → _) ∘ e.symm = id := funext e.right_inv
    rw [hcomp, Measure.map_id]
  have hrect_meas : MeasurableSet (Set.univ.pi A) := MeasurableSet.univ_pi hAm
  have h1 := congrArg (fun μ' => μ' (Set.univ.pi A)) hmap
  rw [Measure.map_apply e.measurable hrect_meas, Measure.pi_pi] at h1
  dsimp only [μ_in, μ_out, e] at h1
  convert h1 using 2
  ext ξ; simp [Set.mem_pi]

private lemma ennreal_prod_tsum_pi : ∀ {p : ℕ} {α : Fin p → Type*} (F : ∀ a : Fin p, α a → ENNReal),
    (∏ a : Fin p, ∑' x : α a, F a x) = ∑' (x : ∀ a : Fin p, α a), ∏ a : Fin p, F a (x a) := by
  intro p
  induction p with
  | zero =>
    intro α F
    have : Unique (∀ a : Fin 0, α a) := ⟨⟨fun a => Fin.elim0 a⟩, fun f => funext fun a => Fin.elim0 a⟩
    have : Fintype (∀ a : Fin 0, α a) := Unique.fintype
    rw [tsum_fintype]; simp
  | succ p ih =>
    intro α F
    rw [Fin.prod_univ_castSucc, ih (fun a => F a.castSucc), ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod' (f := fun q : ((∀ a : Fin p, α a.castSucc) × α (Fin.last p)) =>
      (∏ a : Fin p, F a.castSucc (q.1 a)) * F (Fin.last p) q.2)]
    let e : ((∀ a : Fin p, α a.castSucc) × α (Fin.last p)) ≃ (∀ a : Fin (p + 1), α a) :=
      { toFun := fun q a => Fin.lastCases q.2 (fun j => q.1 j) a
        invFun := fun f => (fun j => f j.castSucc, f (Fin.last p))
        left_inv := fun ⟨g, x⟩ => Prod.ext (funext fun j => by simp) (by simp)
        right_inv := fun f => funext fun a => Fin.lastCases (by simp) (fun j => by simp) a }
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun ⟨g, x⟩ => ?_
    rw [Fin.prod_univ_castSucc]; simp [e]

/-- `hitsB` on `stitch L hL (pathY R β z ξ')` depends only on the starting sites `z`. -/
lemma hitsB_stitch_pathY {d L : ℕ} (hL : 0 < L) (R : RWData d) (β : ℝ) (B : Finset (Lat d))
    (z : Fin L → Lat d) (ξ' : Fin L → R.Ξ) :
    hitsB B (stitch L hL (pathY R β z ξ')) =
      ((Finset.univ : Finset (Fin L)).filter (fun j => z j ∈ B)).card := by
  unfold hitsB
  have hval : ∀ (j : ℕ) (hj : j < L), (stitch L hL (pathY R β z ξ')).2 (j : ℚ) = z ⟨j, hj⟩ := fun j hj => by
    dsimp only [stitch]
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.cast_zero, le_refl, pathY]
      rw [clamp01_eq_self le_rfl (by norm_num)]; simp [rwPos_zero]
    · have hj_pos : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hj_lt : (j : ℚ) < (L : ℚ) := by exact_mod_cast hj
      have hfl : ⌊(j : ℚ)⌋₊ = j := Nat.floor_natCast j
      simp only [not_le.mpr hj_pos, not_le.mpr hj_lt, hfl, hj, ↓reduceDIte, sub_self, pathY]
      rw [clamp01_eq_self le_rfl (by norm_num)]; simp [rwPos_zero]
  refine Finset.card_bij (fun (j : ℕ) hj => (⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩ : Fin L))
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h1 := (Finset.mem_filter.mp hj).2
      rwa [hval j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)] at h1⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun j hj => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, by
      rw [hval j.1 j.2]; exact (Finset.mem_filter.mp hj).2⟩, rfl⟩)

/-- Single-length sum over `x ∈ B` in `rateLeR`, expanded via `rw_multi_segment_law`. -/
lemma rateLeR_layer_eq_tsum {d m : ℕ} {β : ℝ} (hβ : 0 < β) (R : RWData d)
    (B : Finset (Lat d)) (D : Fin m → Set (ℕ × (ℚ → Lat d))) (hDm : ∀ i, MeasurableSet (D i))
    (n : ℕ) (i : Fin m) :
    (∑ x ∈ B, ∫ ξ,
      if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D i
      then (1 : ℝ) / (hitsB B (recYR R β ξ x (n + 1)) : ℝ) else 0 ∂R.ν) =
    ∑' z : {z : Fin (n + 1) → Lat d // z 0 ∈ B},
      ((1 : ℝ) / (((Finset.univ : Finset (Fin (n + 1))).filter (fun j => z.1 j ∈ B)).card : ℝ)) *
      ((Measure.pi (fun _ : Fin (n + 1) => R.ν))
        {ξ' | (∀ j : Fin (n + 1), rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos n) j)) ∧
          stitch (n + 1) (Nat.succ_pos n) (pathY R β z.1 ξ') ∈ D i}).toReal := by
  let L : ℕ := n + 1
  have hL : 0 < L := Nat.succ_pos n
  let νL := Measure.pi (fun _ : Fin L => R.ν)
  let f : (ℕ × (ℚ → Lat d)) → ℝ := fun a => if a ∈ D i then (1 : ℝ) / ((max 1 (hitsB B a) : ℕ) : ℝ) else 0
  have hf_meas : Measurable f :=
    Measurable.ite (hDm i)
      (measurable_const.div (Measurable.comp (g := (Nat.cast : ℕ → ℝ)) measurable_from_top
        (measurable_const.max (measurable_hitsB B))))
      measurable_const
  have hf0 : ∀ a, 0 ≤ f a := fun a => by dsimp only [f]; split_ifs <;> positivity
  have hf1 : ∀ a, f a ≤ 1 := fun a => by
    dsimp only [f]; split_ifs
    · exact div_le_one_of_le₀ (by exact_mod_cast le_max_left 1 (hitsB B a)) (by positivity)
    · norm_num
  -- Apply `rw_multi_segment_law` to each `x ∈ B`!
  have hterm_x : ∀ x ∈ B,
      (∫ ξ, (if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x L ∈ D i
          then (1 : ℝ) / (hitsB B (recYR R β ξ x L) : ℝ) else 0) ∂R.ν) =
      ∑' z : {z : Fin L → Lat d // z 0 = x},
        ((1 : ℝ) / (((Finset.univ : Finset (Fin L)).filter (fun j => z.1 j ∈ B)).card : ℝ)) *
        (νL {ξ' | (∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)) ∧
          stitch L hL (pathY R β z.1 ξ') ∈ D i}).toReal := fun x hxB => by
    have hfun_eq : ∀ ξ : R.Ξ,
        (if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x L ∈ D i
         then (1 : ℝ) / (hitsB B (recYR R β ξ x L) : ℝ) else 0) =
        (if rwPos R x ξ (((n : ℝ) + 1) * β) = x
         then f (L, fun u : ℚ => rwPos R x ξ (min (L : ℝ) (max 0 (u : ℝ)) * β)) else 0) := fun ξ => by
      have hpos_hits : 1 ≤ hitsB B (recYR R β ξ x L) := by
        unfold hitsB
        refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hL, ?_⟩⟩
        dsimp only [recYR]; rw [Nat.cast_zero, Rat.cast_zero, max_self, min_eq_right (Nat.cast_nonneg L), zero_mul, rwPos_zero]
        exact hxB
      by_cases h1 : rwPos R x ξ (((n : ℝ) + 1) * β) = x <;> by_cases h2 : recYR R β ξ x L ∈ D i
      · unfold recYR at h2 hpos_hits ⊢
        simp only [h1, h2, and_self, ↓reduceIte, f, max_eq_right hpos_hits]
      · unfold recYR at h2 ⊢
        simp only [h1, h2, and_false, ↓reduceIte, f]
      · simp only [h1, h2, false_and, ↓reduceIte]
      · simp only [h1, h2, false_and, ↓reduceIte]
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun_eq), rw_multi_segment_law R hβ n x hf_meas hf0 hf1]
    refine tsum_congr fun z => ?_
    have hz0B : z.1 0 ∈ B := z.2.symm ▸ hxB
    have hpos_card : 1 ≤ ((Finset.univ : Finset (Fin L)).filter (fun j => z.1 j ∈ B)).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0B⟩⟩
    let E : Set (Fin L → R.Ξ) :=
      {ξ' | (∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)) ∧
        stitch L hL (pathY R β z.1 ξ') ∈ D i}
    have hE_meas : MeasurableSet E :=
      (measurableSet_End_rw R β z.1 (fun j => z.1 (cycNext hL j))).inter
        (((measurable_stitch L hL).comp (measurable_pathY R β z.1)) (hDm i))
    have hind : (fun ξ' : Fin L → R.Ξ =>
        if ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)
        then f (stitch L hL (pathY R β z.1 ξ')) else 0) =
        E.indicator (fun _ => (1 : ℝ) / (((Finset.univ : Finset (Fin L)).filter (fun j => z.1 j ∈ B)).card : ℝ)) := by
      funext ξ'; simp only [Set.indicator, E, Set.mem_ofPred_eq, f]
      by_cases h1 : ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j) <;>
      by_cases h2 : stitch L hL (pathY R β z.1 ξ') ∈ D i <;>
      simp only [h1, h2, forall_const, and_self, and_false, false_and, ↓reduceIte]
      rw [hitsB_stitch_pathY hL R β B z.1 ξ', max_eq_right hpos_card]
    rw [hind, integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm, Measure.real]
  -- Combine finite sum over `x ∈ B` and `tsum` over `{z // z 0 = x}` via `ENNReal`!
  let T (z : {z : Fin L → Lat d // z 0 ∈ B}) : ℝ :=
    ((1 : ℝ) / (((Finset.univ : Finset (Fin L)).filter (fun j => z.1 j ∈ B)).card : ℝ)) *
    (νL {ξ' | (∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)) ∧
      stitch L hL (pathY R β z.1 ξ') ∈ D i}).toReal
  have hT_nn : ∀ z, 0 ≤ T z := fun z => by dsimp only [T]; positivity
  -- Summability of each fiber `{z // z 0 = x}` (since `∑' z, T z ≤ 1`)!
  have hfib_le1 : ∀ (x : Lat d) (hxB : x ∈ B),
      (∑' z : {z : Fin L → Lat d // z 0 = x}, ENNReal.ofReal (T ⟨z.1, z.2.symm ▸ hxB⟩)) ≤ 1 := fun x hxB => by
    have hle_meas : ∀ z : {z : Fin L → Lat d // z 0 = x},
        ENNReal.ofReal (T ⟨z.1, z.2.symm ▸ hxB⟩) ≤
          νL {ξ' | ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)} := fun z => by
      have hcard_ge1 : (1 : ℝ) ≤ (((Finset.univ : Finset (Fin L)).filter (fun j => z.1 j ∈ B)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2.symm ▸ hxB⟩⟩
      have hT_le : T ⟨z.1, z.2.symm ▸ hxB⟩ ≤
          (νL {ξ' | ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)}).toReal := by
        calc T ⟨z.1, z.2.symm ▸ hxB⟩
            ≤ 1 * (νL {ξ' | (∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)) ∧
                stitch L hL (pathY R β z.1 ξ') ∈ D i}).toReal :=
              mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hcard_ge1 (by positivity)) ENNReal.toReal_nonneg
          _ ≤ (νL {ξ' | ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)}).toReal := by
              rw [one_mul]; exact ENNReal.toReal_mono (measure_ne_top νL _) (measure_mono fun _ h => h.1)
      exact (ENNReal.ofReal_le_ofReal hT_le).trans_eq (ENNReal.ofReal_toReal (measure_ne_top νL _))
    have hdisj : Pairwise (Function.onFun Disjoint fun z : {z : Fin L → Lat d // z 0 = x} =>
        {ξ' : Fin L → R.Ξ | ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)}) := fun z1 z2 hne => by
      rw [Function.onFun, Set.disjoint_left]; intro ξ' h1 h2
      apply hne; apply Subtype.ext; funext j
      rcases j with ⟨jv, hjv⟩
      induction jv with
      | zero => exact z1.2.trans z2.2.symm
      | succ jv ih =>
        have hjv' : jv < L := by omega
        have hcyc : cycNext hL ⟨jv, hjv'⟩ = ⟨jv + 1, hjv⟩ := Fin.ext (Nat.mod_eq_of_lt hjv)
        have ha := h1 ⟨jv, hjv'⟩; have hb := h2 ⟨jv, hjv'⟩
        rw [hcyc] at ha hb
        rw [← ha, ← hb, ih hjv']
    calc ∑' z : {z : Fin L → Lat d // z 0 = x}, ENNReal.ofReal (T ⟨z.1, z.2.symm ▸ hxB⟩)
        ≤ ∑' z : {z : Fin L → Lat d // z 0 = x}, νL {ξ' | ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)} :=
          tsum_le_tsum hle_meas
      _ = νL (⋃ z : {z : Fin L → Lat d // z 0 = x}, {ξ' | ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)}) :=
          (measure_iUnion hdisj fun z => measurableSet_End_rw R β z.1 _).symm
      _ ≤ νL Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hsumm_fib : ∀ (x : Lat d) (hxB : x ∈ B),
      Summable (fun z : {z : Fin L → Lat d // z 0 = x} => T ⟨z.1, z.2.symm ▸ hxB⟩) := fun x hxB =>
    ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hfib_le1 x hxB)) |>.congr fun z =>
      ENNReal.toReal_ofReal (hT_nn _)
  -- Reindex `Σ x : B, {z // z 0 = x} ≃ {z // z 0 ∈ B}` via `ENNReal`!
  let e : (Σ x : {x // x ∈ B}, {z : Fin L → Lat d // z 0 = x.1}) ≃ {z : Fin L → Lat d // z 0 ∈ B} :=
    { toFun := fun ⟨x, z⟩ => ⟨z.1, z.2.symm ▸ x.2⟩
      invFun := fun z => ⟨⟨z.1 0, z.2⟩, ⟨z.1, rfl⟩⟩
      left_inv := fun p => by rcases p with ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; dsimp only at hz; cases hz; rfl
      right_inv := fun ⟨z, hz⟩ => rfl }
  have htot_ne_top : (∑' z : {z : Fin L → Lat d // z 0 ∈ B}, ENNReal.ofReal (T z)) ≠ ⊤ := by
    rw [← Equiv.tsum_eq e, tsum_sigma', tsum_fintype]
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top B.card)
      ((Finset.sum_le_sum fun x _ => hfib_le1 x.1 x.2).trans_eq (by simp))
  have hsum_eq_enn : (∑ x : {x // x ∈ B}, ∑' z : {z : Fin L → Lat d // z 0 = x.1}, ENNReal.ofReal (T ⟨z.1, z.2.symm ▸ x.2⟩)) =
      ∑' z : {z : Fin L → Lat d // z 0 ∈ B}, ENNReal.ofReal (T z) := by
    rw [← Equiv.tsum_eq e, tsum_sigma', tsum_fintype]; rfl
  rw [Finset.sum_congr rfl hterm_x, ← Finset.sum_coe_sort B]
  have hlhs_toReal : (∑ x : {x // x ∈ B}, ∑' z : {z : Fin L → Lat d // z 0 = x.1}, T ⟨z.1, z.2.symm ▸ x.2⟩) =
      (∑ x : {x // x ∈ B}, ∑' z : {z : Fin L → Lat d // z 0 = x.1}, ENNReal.ofReal (T ⟨z.1, z.2.symm ▸ x.2⟩)).toReal := by
    rw [ENNReal.toReal_sum fun x _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hfib_le1 x.1 x.2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => hT_nn _) (hsumm_fib x.1 x.2),
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => hT_nn _)]
  rw [hlhs_toReal, hsum_eq_enn, ENNReal.tsum_toReal_eq fun z => ne_top_of_le_ne_top htot_ne_top (le_tsum _ z)]
  exact tsum_congr fun z => ENNReal.toReal_ofReal (hT_nn z)

/-- **Exact Poisson product-rate identity (`prod_rateLeR_eq_sum`)**! -/
theorem prod_rateLeR_eq_sum {d m p l : ℕ} {β : ℝ} (hβ : 0 < β) (R : RWData d)
    (B : Finset (Lat d)) (D : Fin m → Set (ℕ × (ℚ → Lat d)))
    (hDm : ∀ i, MeasurableSet (D i)) (c : Fin p → Fin m) :
    (∏ a : Fin p, rateLeR R β B D l (c a)) =
      ∑ k : Fin p → Fin l,
        ∑' z : {z : Fin (totalLen k) → Lat d // ∀ a : Fin p, z (blockEquiv k ⟨a, 0⟩) ∈ B},
          weightOfZ B k z.1 *
            ((Measure.pi (fun _ : Fin (totalLen k) => R.ν))
              (End_rw R β z.1 (fun u => z.1 (cycPerm k u)) ∩ (pathY R β z.1) ⁻¹' colorEvent D k c)).toReal := by
  -- Step 1: Rewrite `rateLeR R β B D l (c a)` as `∑ k₀ : Fin l, ...`!
  have hrate_fin : ∀ a : Fin p, rateLeR R β B D l (c a) =
      ∑ k₀ : Fin l,
        ∑' z : {z : Fin (k₀.1 + 1) → Lat d // z 0 ∈ B},
          ((1 : ℝ) / (((Finset.univ : Finset (Fin (k₀.1 + 1))).filter (fun j => z.1 j ∈ B)).card : ℝ)) *
          ((Measure.pi (fun _ : Fin (k₀.1 + 1) => R.ν))
            {ξ' | (∀ j : Fin (k₀.1 + 1), rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos k₀.1) j)) ∧
              stitch (k₀.1 + 1) (Nat.succ_pos k₀.1) (pathY R β z.1 ξ') ∈ D (c a)}).toReal := fun a => by
    unfold rateLeR
    rw [Finset.sum_comm, Fin.sum_univ_eq_sum_range (fun n => ∑ x ∈ B, ∫ ξ,
      if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D (c a)
      then (1 : ℝ) / (hitsB B (recYR R β ξ x (n + 1)) : ℝ) else 0 ∂R.ν) l |>.symm]
    exact Finset.sum_congr rfl fun k₀ _ => rateLeR_layer_eq_tsum hβ R B D hDm k₀.1 (c a)
  simp_rw [hrate_fin]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Step 2: Merge `∏ a : Fin p, ∑' z_a, ...` using `ennreal_prod_tsum_pi` + `measure_pi_blockEquiv`!
  let Z1 (a : Fin p) := {z : Fin ((k a).1 + 1) → Lat d // z 0 ∈ B}
  let E1 (a : Fin p) (z : Z1 a) : Set (Fin ((k a).1 + 1) → R.Ξ) :=
    {ξ' | (∀ j : Fin ((k a).1 + 1), rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos (k a).1) j)) ∧
      stitch ((k a).1 + 1) (Nat.succ_pos (k a).1) (pathY R β z.1 ξ') ∈ D (c a)}
  have hE1_meas : ∀ a z, MeasurableSet (E1 a z) := fun a z =>
    (measurableSet_End_rw R β z.1 _).inter
      (((measurable_stitch _ (Nat.succ_pos _)).comp (measurable_pathY R β z.1)) (hDm (c a)))
  let F1 (a : Fin p) (z : Z1 a) : ℝ :=
    ((1 : ℝ) / (((Finset.univ : Finset (Fin ((k a).1 + 1))).filter (fun j => z.1 j ∈ B)).card : ℝ)) *
    ((Measure.pi (fun _ : Fin ((k a).1 + 1) => R.ν)) (E1 a z)).toReal
  have hF1_nn : ∀ a z, 0 ≤ F1 a z := fun a z => by dsimp only [F1]; positivity
  -- Show each `∑' z, ENNReal.ofReal (F1 a z) ≤ B.card < ⊤`!
  have hF1_le_B : ∀ a : Fin p, (∑' z : Z1 a, ENNReal.ofReal (F1 a z)) ≤ (B.card : ENNReal) := fun a => by
    let νa := Measure.pi (fun _ : Fin ((k a).1 + 1) => R.ν)
    have hle : ∀ z : Z1 a, ENNReal.ofReal (F1 a z) ≤
        νa {ξ' | ∀ j : Fin ((k a).1 + 1), rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos (k a).1) j)} := fun z => by
      have hcard_ge1 : (1 : ℝ) ≤ (((Finset.univ : Finset (Fin ((k a).1 + 1))).filter (fun j => z.1 j ∈ B)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
      have h1 : F1 a z ≤ (νa {ξ' | ∀ j, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos (k a).1) j)}).toReal := by
        calc F1 a z ≤ 1 * (νa (E1 a z)).toReal :=
              mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hcard_ge1 (by positivity)) ENNReal.toReal_nonneg
          _ ≤ _ := by rw [one_mul]; exact ENNReal.toReal_mono (measure_ne_top νa _) (measure_mono fun _ h => h.1)
      exact (ENNReal.ofReal_le_ofReal h1).trans_eq (ENNReal.ofReal_toReal (measure_ne_top νa _))
    let e0 : (Σ x : {x // x ∈ B}, {z : Fin ((k a).1 + 1) → Lat d // z 0 = x.1}) ≃ Z1 a :=
      { toFun := fun ⟨x, z⟩ => ⟨z.1, z.2.symm ▸ x.2⟩
        invFun := fun z => ⟨⟨z.1 0, z.2⟩, ⟨z.1, rfl⟩⟩
        left_inv := fun p => by rcases p with ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; dsimp only at hz; cases hz; rfl
        right_inv := fun ⟨z, hz⟩ => rfl }
    rw [← Equiv.tsum_eq e0, tsum_sigma', tsum_fintype]
    calc ∑ x : {x // x ∈ B}, ∑' z : {z : Fin ((k a).1 + 1) → Lat d // z 0 = x.1}, ENNReal.ofReal (F1 a (e0 ⟨x, z⟩))
        ≤ ∑ x : {x // x ∈ B}, (1 : ENNReal) := Finset.sum_le_sum fun x _ => by
          have hdisj : Pairwise (Function.onFun Disjoint fun z : {z : Fin ((k a).1 + 1) → Lat d // z 0 = x.1} =>
              {ξ' : Fin ((k a).1 + 1) → R.Ξ | ∀ j, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos (k a).1) j)}) :=
            fun z1 z2 hne => by
              rw [Function.onFun, Set.disjoint_left]; intro ξ' h1 h2
              apply hne; apply Subtype.ext; funext j; rcases j with ⟨jv, hjv⟩
              induction jv with
              | zero => exact z1.2.trans z2.2.symm
              | succ jv ih =>
                have hjv' : jv < (k a).1 + 1 := by omega
                have hcyc : cycNext (Nat.succ_pos (k a).1) ⟨jv, hjv'⟩ = ⟨jv + 1, hjv⟩ := Fin.ext (Nat.mod_eq_of_lt hjv)
                have ha := h1 ⟨jv, hjv'⟩; have hb := h2 ⟨jv, hjv'⟩
                rw [hcyc] at ha hb; rw [← ha, ← hb, ih hjv']
          calc ∑' z : {z : Fin ((k a).1 + 1) → Lat d // z 0 = x.1}, ENNReal.ofReal (F1 a (e0 ⟨x, z⟩))
              ≤ ∑' z : {z : Fin ((k a).1 + 1) → Lat d // z 0 = x.1},
                  νa {ξ' | ∀ j, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos (k a).1) j)} :=
                tsum_le_tsum fun z => hle (e0 ⟨x, z⟩)
            _ = νa (⋃ z : {z : Fin ((k a).1 + 1) → Lat d // z 0 = x.1},
                  {ξ' | ∀ j, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos (k a).1) j)}) :=
                (measure_iUnion hdisj fun z => measurableSet_End_rw R β z.1 _).symm
            _ ≤ νa Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
      _ = (B.card : ENNReal) := by simp
  have hF1_ne_top : ∀ a : Fin p, (∑' z : Z1 a, ENNReal.ofReal (F1 a z)) ≠ ⊤ := fun a =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top B.card) (hF1_le_B a)
  have hF1_summ : ∀ a : Fin p, Summable (F1 a) := fun a =>
    (ENNReal.summable_toReal (hF1_ne_top a)).congr fun z => ENNReal.toReal_ofReal (hF1_nn a z)
  -- Reindex `(∀ a : Fin p, Z1 a) ≃ {z : Fin (totalLen k) → Lat d // ∀ a, z (blockEquiv k ⟨a, 0⟩) ∈ B}`!
  let Zall := {z : Fin (totalLen k) → Lat d // ∀ a : Fin p, z (blockEquiv k ⟨a, 0⟩) ∈ B}
  let eZ : (∀ a : Fin p, Z1 a) ≃ Zall :=
    { toFun := fun g => ⟨fun u => (g ((blockEquiv k).symm u).1).1 ((blockEquiv k).symm u).2,
        fun a => by
          dsimp only
          generalize hs : (blockEquiv k).symm (blockEquiv k ⟨a, 0⟩) = s
          have h : s = ⟨a, 0⟩ := hs.symm.trans (Equiv.symm_apply_apply _ _)
          subst h; exact (g a).2⟩
      invFun := fun z a => ⟨fun j => z.1 (blockEquiv k ⟨a, j⟩), z.2 a⟩
      left_inv := fun g => funext fun a => Subtype.ext (funext fun j => by
        dsimp only
        generalize hs : (blockEquiv k).symm (blockEquiv k ⟨a, j⟩) = s
        have h : s = ⟨a, j⟩ := hs.symm.trans (Equiv.symm_apply_apply _ _)
        subst h; rfl)
      right_inv := fun z => Subtype.ext (funext fun u => by
        conv_rhs => rw [← Equiv.apply_symm_apply (blockEquiv k) u]) }
  have hprod_toReal : (∏ a : Fin p, ∑' z : Z1 a, F1 a z) =
      (∏ a : Fin p, ∑' z : Z1 a, ENNReal.ofReal (F1 a z)).toReal := by
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (hF1_nn a) (hF1_summ a), ENNReal.toReal_ofReal (tsum_nonneg (hF1_nn a))]
  have htot_ne_top : (∑' g : (∀ a : Fin p, Z1 a), ∏ a : Fin p, ENNReal.ofReal (F1 a (g a))) ≠ ⊤ := by
    rw [← ennreal_prod_tsum_pi (F := fun a z => ENNReal.ofReal (F1 a z))]
    exact ENNReal.prod_ne_top fun a _ => hF1_ne_top a
  rw [hprod_toReal, ennreal_prod_tsum_pi (F := fun a z => ENNReal.ofReal (F1 a z)),
    ENNReal.tsum_toReal_eq (fun g => ne_top_of_le_ne_top htot_ne_top (le_tsum _ g)), ← Equiv.tsum_eq eZ.symm]
  refine tsum_congr fun z => ?_
  rw [ENNReal.toReal_prod]
  have hterm_eq : (∏ a : Fin p, (ENNReal.ofReal (F1 a (eZ.symm z a))).toReal) =
      (∏ a : Fin p, (1 : ℝ) / (hitsOfZ B k z.1 a : ℝ)) *
      (∏ a : Fin p, ((Measure.pi (fun _ : Fin ((k a).1 + 1) => R.ν)) (E1 a (eZ.symm z a))).toReal) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_ofReal (hF1_nn a _)]
    rfl
  rw [hterm_eq]; unfold weightOfZ; congr 1
  rw [← ENNReal.toReal_prod, ← measure_pi_blockEquiv R k (fun a => E1 a (eZ.symm z a)) (fun a => hE1_meas a _)]
  congr 2
  ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, End_rw, colorEvent, E1, eZ]
  constructor
  · intro h
    refine ⟨fun u => ?_, fun a => (h a).2⟩
    have hu : ∃ s : BlockIdx k, blockEquiv k s = u := ⟨(blockEquiv k).symm u, Equiv.apply_symm_apply _ _⟩
    obtain ⟨⟨a, j⟩, rfl⟩ := hu
    rw [cycPerm_apply]; exact (h a).1 j
  · rintro ⟨hend, hcol⟩ a
    refine ⟨fun j => ?_, hcol a⟩
    have h1 := hend (blockEquiv k ⟨a, j⟩)
    rw [cycPerm_apply] at h1; exact h1

/-- Uniform total Poisson rate bound `∑ i, rateR R β B D i ≤ C_rate` for `|B| ≤ C β^(d/2)`. -/
theorem rateR_sum_bound (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (hC : 0 < C) :
    ∃ C_rate : ℝ, 0 < C_rate ∧ ∀ (β : ℝ), 1 ≤ β → ∀ (R : RWData d) (B : Finset (Lat d)),
      (B.card : ℝ) ≤ C * β ^ ((d : ℝ) / 2) →
      ∀ (m : ℕ) (D : Fin m → Set (ℕ × (ℚ → Lat d))),
        (∀ i, MeasurableSet (D i)) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
        (∀ i, 0 ≤ rateR R β B D i) ∧ ∑ i : Fin m, rateR R β B D i ≤ C_rate := by
  obtain ⟨C₁, _, hC₁, _, hrw⟩ := rw_heat_bound d hd
  obtain ⟨C_tail, hCt, htail⟩ := rw_tail_sum_bound d hd
  let C_rate : ℝ := C * (C₁ + C_tail)
  have hCr_pos : 0 < C_rate := by positivity
  refine ⟨C_rate, hCr_pos, fun β hβ R B hB m D hDm hDdisj => ?_⟩
  have hβ0 : 0 < β := by linarith
  let g (x : Lat d) (n : ℕ) (i : Fin m) (ξ : R.Ξ) : ℝ :=
    if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D i
    then (1 : ℝ) / (hitsB B (recYR R β ξ x (n + 1)) : ℝ) else 0
  have hg_nn : ∀ x n i ξ, 0 ≤ g x n i ξ := fun x n i ξ => by dsimp only [g]; split_ifs <;> positivity
  have hg_meas : ∀ x n i, Measurable (g x n i) := fun x n i => by
    have hrec_meas : Measurable (fun ξ => recYR R β ξ x (n + 1)) :=
      measurable_const.prodMk (measurable_pi_iff.mpr fun u => measurable_rwPos R x _)
    have hset : MeasurableSet {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D i} :=
      (measurable_rwPos R x (((n : ℝ) + 1) * β) (MeasurableSet.singleton x)).inter (hrec_meas (hDm i))
    exact Measurable.ite hset (measurable_const.div (Measurable.comp (g := (Nat.cast : ℕ → ℝ)) measurable_from_top
      ((measurable_hitsB B).comp hrec_meas))) measurable_const
  have hg_le1 : ∀ x ∈ B, ∀ n i ξ, g x n i ξ ≤ if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D i then 1 else 0 :=
    fun x hxB n i ξ => by
      dsimp only [g]; split_ifs with h
      · have hpos : 1 ≤ hitsB B (recYR R β ξ x (n + 1)) := by
          unfold hitsB; refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩⟩
          dsimp only [recYR]; rw [Nat.cast_zero, Rat.cast_zero, max_self, min_eq_right (Nat.cast_nonneg _), zero_mul, rwPos_zero]
          exact hxB
        exact div_le_one_of_le₀ (by exact_mod_cast hpos) (by positivity)
      · exact le_rfl
  have hg_int : ∀ x ∈ B, ∀ n i, Integrable (g x n i) R.ν := fun x hxB n i =>
    Integrable.of_bound (hg_meas x n i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x n i ξ)]
      exact (hg_le1 x hxB n i ξ).trans (by split_ifs <;> norm_num))
  have hsum_i_le : ∀ x ∈ B, ∀ n,
      (∑ i : Fin m, ∫ ξ, g x n i ξ ∂R.ν) ≤ (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal := fun x hxB n => by
    rw [← integral_sum_finset _ fun i _ => hg_int x hxB n i]
    have hpt : ∀ ξ, (∑ i : Fin m, g x n i ξ) ≤
        ({ξ' | rwPos R x ξ' (((n : ℝ) + 1) * β) = x}).indicator (fun _ => (1 : ℝ)) ξ := fun ξ => by
      simp only [Set.indicator, Set.mem_ofPred_eq]
      by_cases hret : rwPos R x ξ (((n : ℝ) + 1) * β) = x
      · simp only [hret, ↓reduceIte]
        by_cases hex : ∃ i₀ : Fin m, recYR R β ξ x (n + 1) ∈ D i₀
        · obtain ⟨i₀, hi₀⟩ := hex
          rw [Finset.sum_eq_single i₀
            (fun j _ hj => by
              have hnot : recYR R β ξ x (n + 1) ∉ D j := fun hmem => Set.disjoint_left.mp (hDdisj i₀ j (Ne.symm hj)) hi₀ hmem
              simp [g, hnot])
            (fun h => absurd (Finset.mem_univ _) h)]
          exact (hg_le1 x hxB n i₀ ξ).trans (by split_ifs <;> norm_num)
        · push Not at hex
          have h0 : ∑ i : Fin m, g x n i ξ = 0 := Finset.sum_eq_zero fun i _ => by simp [g, hex i]
          linarith
      · simp only [hret, ↓reduceIte]
        have h0 : ∑ i : Fin m, g x n i ξ = 0 := Finset.sum_eq_zero fun i _ => by simp [g, hret]
        linarith
    have hmeas_ret : MeasurableSet {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x} :=
      measurable_rwPos R x (((n : ℝ) + 1) * β) (MeasurableSet.singleton x)
    have hind_int : Integrable (({ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).indicator (fun _ => (1 : ℝ))) R.ν :=
      (integrable_const (1 : ℝ)).indicator hmeas_ret
    calc ∫ ξ, ∑ i : Fin m, g x n i ξ ∂R.ν
        ≤ ∫ ξ, ({ξ' | rwPos R x ξ' (((n : ℝ) + 1) * β) = x}).indicator (fun _ => (1 : ℝ)) ξ ∂R.ν :=
          integral_mono (integrable_sum_finset _ fun i _ => hg_int x hxB n i) hind_int hpt
      _ = (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal := by
          rw [integral_indicator_const _ hmeas_ret, smul_eq_mul, mul_one, Measure.real]
  have hret_sum : ∀ x : Lat d,
      Summable (fun n : ℕ => (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal) ∧
      (∑' n : ℕ, (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal) ≤ (C₁ + C_tail) * β ^ (-((d : ℝ) / 2)) := fun x => by
    obtain ⟨hsumm, htail1⟩ := htail R x hβ 1 le_rfl
    refine ⟨hsumm, ?_⟩
    rw [← hsumm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have h0 : (R.ν {ξ | rwPos R x ξ ((((0 : ℕ) : ℝ) + 1) * β) = x}).toReal ≤ C₁ * β ^ (-((d : ℝ) / 2)) := by
      have h1 := (hrw R x x hβ0).1
      have h2 : (1 + β) ^ (-((d : ℝ) / 2)) ≤ β ^ (-((d : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_nonpos hβ0 (by linarith) (neg_nonpos.mpr (by positivity))
      simpa using h1.trans (mul_le_mul_of_nonneg_left h2 hC₁.le)
    have htail1' : (∑' n : ℕ, (R.ν {ξ | rwPos R x ξ ((((n + 1 : ℕ) : ℝ) + 1) * β) = x}).toReal) ≤
        C_tail * β ^ (-((d : ℝ) / 2)) := by simpa using htail1
    linarith
  have hterm_summ : ∀ x ∈ B, ∀ i : Fin m, Summable (fun n : ℕ => ∫ ξ, g x n i ξ ∂R.ν) := fun x hxB i =>
    (hret_sum x).1.of_nonneg_of_le
      (fun n => integral_nonneg (hg_nn x n i))
      (fun n => (Finset.single_le_sum (f := fun j => ∫ ξ, g x n j ξ ∂R.ν)
        (fun j _ => integral_nonneg (hg_nn x n j)) (Finset.mem_univ i)).trans (hsum_i_le x hxB n))
  refine ⟨fun i => Finset.sum_nonneg fun x _ => tsum_nonneg fun n => integral_nonneg (hg_nn x n i), ?_⟩
  unfold rateR
  rw [Finset.sum_comm]
  calc ∑ x ∈ B, ∑ i : Fin m, ∑' n : ℕ, ∫ ξ, g x n i ξ ∂R.ν
      = ∑ x ∈ B, ∑' n : ℕ, ∑ i : Fin m, ∫ ξ, g x n i ξ ∂R.ν :=
        Finset.sum_congr rfl fun x hx => (Summable.tsum_finsetSum fun i _ => hterm_summ x hx i).symm
    _ ≤ ∑ x ∈ B, ∑' n : ℕ, (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal :=
        Finset.sum_le_sum fun x hx =>
          ((summable_sum fun i _ => hterm_summ x hx i).tsum_le_tsum (hsum_i_le x hx) (hret_sum x).1)
    _ ≤ ∑ _x ∈ B, (C₁ + C_tail) * β ^ (-((d : ℝ) / 2)) :=
        Finset.sum_le_sum fun x _ => (hret_sum x).2
    _ = (B.card : ℝ) * ((C₁ + C_tail) * β ^ (-((d : ℝ) / 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * β ^ ((d : ℝ) / 2)) * ((C₁ + C_tail) * β ^ (-((d : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
    _ = C_rate := by
        have hcancel : β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2)) = 1 := by
          rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero]
        dsimp only [C_rate]; linear_combination C * (C₁ + C_tail) * hcancel

/-- Uniform Poisson rate truncation error `∑ i, (rateR i - rateLeR l i) ≤ C_tr * l^(1 - d/2)`. -/
theorem rateR_sub_rateLeR_sum_le (d : ℕ) (hd : 3 ≤ d) (C : ℝ) (hC : 0 < C) :
    ∃ C_tr : ℝ, 0 < C_tr ∧ ∀ (β : ℝ), 1 ≤ β → ∀ (R : RWData d) (B : Finset (Lat d)),
      (B.card : ℝ) ≤ C * β ^ ((d : ℝ) / 2) →
      ∀ (m : ℕ) (D : Fin m → Set (ℕ × (ℚ → Lat d))),
        (∀ i, MeasurableSet (D i)) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
        ∀ (l : ℕ), 1 ≤ l →
          (∀ i, 0 ≤ rateLeR R β B D l i ∧ rateLeR R β B D l i ≤ rateR R β B D i) ∧
          ∑ i : Fin m, (rateR R β B D i - rateLeR R β B D l i) ≤
            C_tr * (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2) := by
  obtain ⟨C_tail, hCt, htail⟩ := rw_tail_sum_bound d hd
  let C_tr : ℝ := C * C_tail
  have hCtr_pos : 0 < C_tr := by positivity
  refine ⟨C_tr, hCtr_pos, fun β hβ R B hB m D hDm hDdisj l hl => ?_⟩
  have hβ0 : 0 < β := by linarith
  let g (x : Lat d) (n : ℕ) (i : Fin m) (ξ : R.Ξ) : ℝ :=
    if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D i
    then (1 : ℝ) / (hitsB B (recYR R β ξ x (n + 1)) : ℝ) else 0
  have hg_nn : ∀ x n i ξ, 0 ≤ g x n i ξ := fun x n i ξ => by dsimp only [g]; split_ifs <;> positivity
  have hg_meas : ∀ x n i, Measurable (g x n i) := fun x n i => by
    have hrec_meas : Measurable (fun ξ => recYR R β ξ x (n + 1)) :=
      measurable_const.prodMk (measurable_pi_iff.mpr fun u => measurable_rwPos R x _)
    have hset : MeasurableSet {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D i} :=
      (measurable_rwPos R x (((n : ℝ) + 1) * β) (MeasurableSet.singleton x)).inter (hrec_meas (hDm i))
    exact Measurable.ite hset (measurable_const.div (Measurable.comp (g := (Nat.cast : ℕ → ℝ)) measurable_from_top
      ((measurable_hitsB B).comp hrec_meas))) measurable_const
  have hg_le1 : ∀ x ∈ B, ∀ n i ξ, g x n i ξ ≤ if rwPos R x ξ (((n : ℝ) + 1) * β) = x ∧ recYR R β ξ x (n + 1) ∈ D i then 1 else 0 :=
    fun x hxB n i ξ => by
      dsimp only [g]; split_ifs with h
      · have hpos : 1 ≤ hitsB B (recYR R β ξ x (n + 1)) := by
          unfold hitsB; refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩⟩
          dsimp only [recYR]; rw [Nat.cast_zero, Rat.cast_zero, max_self, min_eq_right (Nat.cast_nonneg _), zero_mul, rwPos_zero]
          exact hxB
        exact div_le_one_of_le₀ (by exact_mod_cast hpos) (by positivity)
      · exact le_rfl
  have hg_int : ∀ x ∈ B, ∀ n i, Integrable (g x n i) R.ν := fun x hxB n i =>
    Integrable.of_bound (hg_meas x n i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x n i ξ)]
      exact (hg_le1 x hxB n i ξ).trans (by split_ifs <;> norm_num))
  have hsum_i_le : ∀ x ∈ B, ∀ n,
      (∑ i : Fin m, ∫ ξ, g x n i ξ ∂R.ν) ≤ (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal := fun x hxB n => by
    rw [← integral_sum_finset _ fun i _ => hg_int x hxB n i]
    have hpt : ∀ ξ, (∑ i : Fin m, g x n i ξ) ≤
        ({ξ' | rwPos R x ξ' (((n : ℝ) + 1) * β) = x}).indicator (fun _ => (1 : ℝ)) ξ := fun ξ => by
      simp only [Set.indicator, Set.mem_ofPred_eq]
      by_cases hret : rwPos R x ξ (((n : ℝ) + 1) * β) = x
      · simp only [hret, ↓reduceIte]
        by_cases hex : ∃ i₀ : Fin m, recYR R β ξ x (n + 1) ∈ D i₀
        · obtain ⟨i₀, hi₀⟩ := hex
          rw [Finset.sum_eq_single i₀
            (fun j _ hj => by
              have hnot : recYR R β ξ x (n + 1) ∉ D j := fun hmem => Set.disjoint_left.mp (hDdisj i₀ j (Ne.symm hj)) hi₀ hmem
              simp [g, hnot])
            (fun h => absurd (Finset.mem_univ _) h)]
          exact (hg_le1 x hxB n i₀ ξ).trans (by split_ifs <;> norm_num)
        · push Not at hex
          have h0 : ∑ i : Fin m, g x n i ξ = 0 := Finset.sum_eq_zero fun i _ => by simp [g, hex i]
          linarith
      · simp only [hret, ↓reduceIte]
        have h0 : ∑ i : Fin m, g x n i ξ = 0 := Finset.sum_eq_zero fun i _ => by simp [g, hret]
        linarith
    have hmeas_ret : MeasurableSet {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x} :=
      measurable_rwPos R x (((n : ℝ) + 1) * β) (MeasurableSet.singleton x)
    have hind_int : Integrable (({ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).indicator (fun _ => (1 : ℝ))) R.ν :=
      (integrable_const (1 : ℝ)).indicator hmeas_ret
    calc ∫ ξ, ∑ i : Fin m, g x n i ξ ∂R.ν
        ≤ ∫ ξ, ({ξ' | rwPos R x ξ' (((n : ℝ) + 1) * β) = x}).indicator (fun _ => (1 : ℝ)) ξ ∂R.ν :=
          integral_mono (integrable_sum_finset _ fun i _ => hg_int x hxB n i) hind_int hpt
      _ = (R.ν {ξ | rwPos R x ξ (((n : ℝ) + 1) * β) = x}).toReal := by
          rw [integral_indicator_const _ hmeas_ret, smul_eq_mul, mul_one, Measure.real]
  have hterm_summ : ∀ x ∈ B, ∀ i : Fin m, Summable (fun n : ℕ => ∫ ξ, g x n i ξ ∂R.ν) := fun x hxB i =>
    (htail R x hβ l hl).1.of_nonneg_of_le
      (fun n => integral_nonneg (hg_nn x n i))
      (fun n => (Finset.single_le_sum (f := fun j => ∫ ξ, g x n j ξ ∂R.ν)
        (fun j _ => integral_nonneg (hg_nn x n j)) (Finset.mem_univ i)).trans (hsum_i_le x hxB n))
  have hdiff_i : ∀ i : Fin m, rateR R β B D i - rateLeR R β B D l i =
      ∑ x ∈ B, ∑' n : ℕ, ∫ ξ, g x (n + l) i ξ ∂R.ν := fun i => by
    unfold rateR rateLeR
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsplit := (hterm_summ x hx i).sum_add_tsum_nat_add l
    linarith
  refine ⟨fun i => ⟨Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun n _ => integral_nonneg (hg_nn x n i), ?_⟩, ?_⟩
  · have hnn : 0 ≤ rateR R β B D i - rateLeR R β B D l i := by
      rw [hdiff_i i]; exact Finset.sum_nonneg fun x _ => tsum_nonneg fun n => integral_nonneg (hg_nn x (n + l) i)
    linarith
  · simp_rw [hdiff_i]
    rw [Finset.sum_comm]
    calc ∑ x ∈ B, ∑ i : Fin m, ∑' n : ℕ, ∫ ξ, g x (n + l) i ξ ∂R.ν
        = ∑ x ∈ B, ∑' n : ℕ, ∑ i : Fin m, ∫ ξ, g x (n + l) i ξ ∂R.ν :=
          Finset.sum_congr rfl fun x hx =>
            (Summable.tsum_finsetSum fun i _ => (summable_nat_add_iff l).mpr (hterm_summ x hx i)).symm
      _ ≤ ∑ x ∈ B, ∑' n : ℕ, (R.ν {ξ | rwPos R x ξ ((((n + l : ℕ) : ℝ) + 1) * β) = x}).toReal :=
          Finset.sum_le_sum fun x hx =>
            ((summable_sum fun i _ => (summable_nat_add_iff l).mpr (hterm_summ x hx i)).tsum_le_tsum
              (fun n => hsum_i_le x hx (n + l))
              ((summable_nat_add_iff l).mpr (htail R x hβ l hl).1))
      _ ≤ ∑ _x ∈ B, C_tail * β ^ (-((d : ℝ) / 2)) * (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2) :=
          Finset.sum_le_sum fun x _ => (htail R x hβ l hl).2
      _ = (B.card : ℝ) * (C_tail * β ^ (-((d : ℝ) / 2)) * (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * β ^ ((d : ℝ) / 2)) * (C_tail * β ^ (-((d : ℝ) / 2)) * (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = C_tr * (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2) := by
          have hcancel : β ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2)) = 1 := by
            rw [← Real.rpow_add hβ0, add_neg_cancel, Real.rpow_zero]
          dsimp only [C_tr]; linear_combination C * C_tail * (l : ℝ) ^ ((1 : ℝ) - (d : ℝ) / 2) * hcancel

end
end TothPTL
