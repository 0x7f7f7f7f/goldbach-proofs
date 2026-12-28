import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdMellin
import Conjectures.EmberEdisonNumberTheory.OaiDickmanMertensInputs.PrimeNumberTheoremAnd.Erdos970.MertensClassical

section FileOrdClass

/-
Adapted from UnitParseval.lean of Michał Wroński on the formal proof and exact computations
for the binary Goldbach exceptional set bound with exponent 0.1169,
HG-1169-Full, finite1169, https://doi.org/10.5281/zenodo.25476577.
Developed with ChatGPT (Codex, OpenAI). Licensed under CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/ .
Changes here: specialized the transform to the centered residue masses.
-/

/-
Portions adapted from Goldbach Frontier authors, copyright 2026,
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier ,
Apache 2.0, https://www.apache.org/licenses/LICENSE-2.0 .
Files in the Goldbach Proofs snapshot:
DoubleSieveVarianceReindex, DoubleSieveVarianceClasses, DoubleSieveVarianceAtoms
(v0.2.0), DoubleSieve3VarianceClasses and DoubleSieve5VarianceAuxStep.
The interval-counting lemma is by Andrew D. Droll and contributors, from
Conjectures.Cuts.Taskd7633dd858178f9bdbc49612, upstream c4d6a49c122f7540282d9234887f505c7c3e7476.
We use the unit transform below, the elementary totient bound and integer windows.
-/

namespace AdjacentPair.Ord
open Finset
open scoped Classical ComplexConjugate
noncomputable section

section Orthogonality
abbrev DC (q : ℕ) := DirichletCharacter ℂ q
variable {q r f : ℕ}

theorem inv_arg (χ : DC q) {x : ZMod q} (hx : IsUnit x) :
    χ x⁻¹ = χ⁻¹ x := by
  obtain ⟨u,rfl⟩ := hx
  rw [ZMod.inv_coe_unit,MulChar.inv_apply,Ring.inverse_unit]

theorem conj_dc (χ : DC q) (x : ZMod q) : conj (χ x) = χ⁻¹ x := by
  change star (χ x) = _
  rw [MulChar.star_apply']

variable [NeZero q]
theorem dc_orthogonal {x : ZMod q} (hx : IsUnit x) (y : ZMod q) :
    (∑ χ : DC q, conj (χ⁻¹ x) * χ⁻¹ y) = if x=y then (q.totient:ℂ) else 0 := by
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx y]
  refine Fintype.sum_bijective (fun χ : DC q => χ⁻¹) inv_bijective _ _ (fun χ => ?_)
  rw [conj_dc,inv_arg χ⁻¹ hx]

def unitClasses (q : ℕ) [NeZero q] := (univ : Finset (ZMod q)).filter IsUnit
def unitTransform (F : ZMod q → ℂ) (χ : DC q) := ∑ x : ZMod q, χ⁻¹ x * F x

theorem unit_transform_eq (F : ZMod q → ℂ) (χ : DC q) :
    unitTransform F χ = ∑ x ∈ unitClasses q, F x * χ⁻¹ x := by
  rw [unitTransform,unitClasses,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx,mul_comm]
  rw [ite_eq_right hx,MulChar.map_nonunit _ hx,zero_mul]

theorem unit_parseval (F : ZMod q → ℂ) :
    (∑ χ : DC q, ‖unitTransform F χ‖^2) =
      (q.totient:ℝ) * (∑ x ∈ unitClasses q, ‖F x‖^2) := by
  let U := unitClasses q
  have point (χ : DC q) :
      (↑(‖unitTransform F χ‖^2):ℂ) =
      ∑ z ∈ U ×ˢ U, (conj (F z.1) * F z.2) * (conj (χ⁻¹ z.1)*χ⁻¹ z.2) := by
    rw [unit_transform_eq,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,map_sum,
      sum_mul,sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by rw [map_mul]; ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp only [point]
  rw [sum_comm,sum_product,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have he (y : ZMod q) :
      ∑ χ : DC q, (conj (F x) * F y) * (conj (χ⁻¹ x)*χ⁻¹ y) =
      if x=y then (q.totient:ℂ) * ↑(‖F x‖^2) else 0 := by
    rw [← mul_sum,dc_orthogonal (mem_filter.mp hx).2]
    split
    · subst y
      rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]
    rw [mul_zero]
  simp only [he]
  simp [U,hx]

end Orthogonality

lemma card_modEq_Ioc_sub_abs_le (A B L v : ℕ) (hL : 0 < L) (hAB : A ≤ B) :
    |((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℝ) - ((B : ℝ) - A) / L| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card A B hL v
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hABq : (A : ℚ) ≤ B := by exact_mod_cast hAB
  have h1 := Int.floor_le (((B : ℚ) - v) / L)
  have h2 := Int.lt_floor_add_one (((B : ℚ) - v) / L)
  have h3 := Int.floor_le (((A : ℚ) - v) / L)
  have h4 := Int.lt_floor_add_one (((A : ℚ) - v) / L)
  obtain ⟨fx, hfx⟩ : ∃ fx : ℤ, fx = ⌊((B : ℚ) - v) / L⌋ := ⟨_, rfl⟩
  obtain ⟨fy, hfy⟩ : ∃ fy : ℤ, fy = ⌊((A : ℚ) - v) / L⌋ := ⟨_, rfl⟩
  rw [← hfx, ← hfy] at h
  rw [← hfx] at h1 h2
  rw [← hfy] at h3 h4
  have hxy : ((B : ℚ) - v) / L - ((A : ℚ) - v) / L = ((B : ℚ) - A) / L := by ring
  have hnn : (0 : ℚ) ≤ ((B : ℚ) - A) / L := div_nonneg (sub_nonneg.mpr hABq) hLq.le
  have hcq : ((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) = max ((fx : ℚ) - (fy : ℚ)) 0 := by
    exact_mod_cast h
  have hub : ((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) ≤ ((B : ℚ) - A) / L + 1 := by
    rw [hcq]; exact max_le (by linarith) (by linarith)
  have hlb : ((B : ℚ) - A) / L - 1 ≤ ((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) := by
    rw [hcq]; exact le_trans (by linarith) (le_max_left _ _)
  have hub' : (((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) : ℝ) ≤
      ((((B : ℚ) - A) / L + 1 : ℚ) : ℝ) := by exact_mod_cast hub
  have hlb' : ((((B : ℚ) - A) / L - 1 : ℚ) : ℝ) ≤
      (((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) : ℝ) := by exact_mod_cast hlb
  push_cast at hub' hlb'
  rw [abs_le]
  constructor <;> linarith

theorem card_dvd_window (u m e : ℕ) (he : 0 < e) :
    (((Ioc u (u + m)).filter (fun n => e ∣ n)).card : ℝ) ≤ (m : ℝ) / e + 1 := by
  have h := card_modEq_Ioc_sub_abs_le u (u + m) e 0 he (Nat.le_add_right u m)
  have hf : (Ioc u (u + m)).filter (fun n => n ≡ 0 [MOD e]) =
      (Ioc u (u + m)).filter (fun n => e ∣ n) :=
    Finset.filter_congr fun n _ => Nat.modEq_zero_iff_dvd
  rw [hf] at h
  have h2 := (abs_le.mp h).2
  push_cast at h2
  have h3 : ((u : ℝ) + m - u) / e = (m : ℝ) / e := by ring
  rw [h3] at h2
  linarith

def unitDensity (d n : ℕ) : ℂ := if n.Coprime d then (d : ℂ) / d.totient else 0

def Y (X : ℕ) := 2 * X

def cWin (hi h s : ℕ) : Finset ℕ := Ioc (min hi (s - h)) (min hi s)

def classSumW {d : ℕ} (a : ℕ → ℂ) (hi h s : ℕ) (z : ZMod d) : ℂ :=
  ∑ n ∈ (cWin hi h s).filter (fun n : ℕ => (n : ZMod d) = z), a n

private theorem sum_units_filter {m : ℕ} [NeZero m] {M : Type*}
    [AddCommMonoid M] (f : ZMod m → M) :
    ∑ u : (ZMod m)ˣ, f u = ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, f z := by
  refine sum_bij (fun (u : (ZMod m)ˣ) _ => (u : ZMod m)) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ u.val, u.isUnit⟩
  · intro _ _ _ _ e
    exact Units.ext e
  · intro z hz
    obtain ⟨u, rfl⟩ := (mem_filter.mp hz).2
    exact ⟨u, mem_univ u, rfl⟩
  · intros
    rfl

private theorem sum_char_units {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    ∑ z : (ZMod m)ˣ, χ z = if χ = 1 then (m.totient : ℂ) else 0 := by
  rw [sum_units_filter (fun z : ZMod m => χ z)]
  have h : ∑ z ∈ (univ : Finset (ZMod m)).filter IsUnit, χ z = ∑ z : ZMod m, χ z := by
    rw [Finset.sum_filter]
    exact sum_congr rfl fun z _ => by
      by_cases hz : IsUnit z
      · simp [hz]
      · simp [hz, MulChar.map_nonunit χ hz]
  rw [h]
  split_ifs with hc
  · subst χ
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one hc

def resMass (d : ℕ) (r : ℕ → ℝ) (W : Finset ℕ) (z : ZMod d) : ℝ :=
  ∑ n ∈ W.filter (fun n : ℕ => (n : ZMod d) = z), r n

def resErr (d : ℕ) (r : ℕ → ℝ) (c : ℝ) (W : Finset ℕ) (z : ZMod d) : ℝ :=
  resMass d r W z - if IsUnit z then c / d.totient else 0

theorem res_parseval {d : ℕ} [NeZero d] (r : ℕ → ℝ) (c : ℝ) (W : Finset ℕ) :
    (d.totient : ℝ) * ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit, (resErr d r c W z) ^ 2 =
      ∑ χ : DirichletCharacter ℂ d,
        ‖(∑ n ∈ W, ((r n : ℝ) : ℂ) * χ (n : ZMod d)) -
          (if χ = 1 then ((c : ℝ) : ℂ) else 0)‖ ^ 2 := by
  let F := fun z => (resErr d r c W z : ℂ)
  have hP := unit_parseval F
  have hreal (z : ZMod d) : ‖F z‖ ^ 2 = (resErr d r c W z) ^ 2 := by
    simp [F, Complex.norm_real, sq_abs]
  rw [sum_congr rfl (fun z _ => hreal z)] at hP
  unfold unitClasses at hP
  rw [← hP]
  refine sum_congr rfl fun χ _ => ?_
  have hχ : (starRingEnd ℂ) (unitTransform F χ) =
      (∑ n ∈ W, ((r n : ℝ) : ℂ) * χ (n : ZMod d)) - (if χ = 1 then ((c : ℝ) : ℂ) else 0) := by
    have hconj : (starRingEnd ℂ) (unitTransform F χ) =
        ∑ z : (ZMod d)ˣ, χ (z : ZMod d) * (starRingEnd ℂ) (F (z : ZMod d)) := by
      rw [unit_transform_eq, map_sum, sum_units_filter (fun z => χ z * (starRingEnd ℂ) (F z))]
      exact sum_congr rfl fun z _ => by rw [map_mul, conj_dc, inv_inv, mul_comm]
    rw [hconj]
    have hterm (z : (ZMod d)ˣ) :
        χ z * (starRingEnd ℂ) (F z) =
          χ z * (resMass d r W z : ℂ) - χ z * ((c : ℂ) / (d.totient : ℂ)) := by
      simp [F, resErr, z.isUnit, Complex.ofReal_sub, Complex.ofReal_div, mul_sub]
    rw [sum_congr rfl (fun z _ => hterm z), sum_sub_distrib, ← sum_mul, sum_char_units]
    congr 1
    · have hfull : ∑ z : (ZMod d)ˣ, χ z * (resMass d r W z : ℂ) =
          ∑ z : ZMod d, χ z * (resMass d r W z : ℂ) := by
        rw [sum_units_filter (fun z => χ z * (resMass d r W z : ℂ)), sum_filter]
        exact sum_congr rfl fun z _ => by
          by_cases hz : IsUnit z
          · simp [hz]
          · simp [hz, MulChar.map_nonunit χ hz]
      rw [hfull, ← sum_fiberwise_of_maps_to (g := fun n : ℕ => (n : ZMod d))
        (t := univ) (fun n _ => mem_univ (n : ZMod d))]
      refine sum_congr rfl fun z _ => ?_
      unfold resMass
      rw [Complex.ofReal_sum, mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [(mem_filter.mp hn).2, mul_comm]
    · split_ifs
      · have ht : (d.totient : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
        field_simp
      · simp
  rw [← hχ, Complex.norm_conj]

theorem abel_bv (ρ c : ℕ → ℝ) (a : ℕ) : ∀ j : ℕ,
    ∑ n ∈ Ioc a (a + j), ρ n * c n =
      ρ (a + j + 1) * (∑ m ∈ Ioc a (a + j), c m) -
        ∑ n ∈ Ioc a (a + j), (ρ (n + 1) - ρ n) * ∑ m ∈ Ioc a n, c m := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have e : a + (j + 1) = a + j + 1 := by omega
    rw [e]
    simp only [Finset.sum_Ioc_succ_top (Nat.le_add_right a j)]
    rw [ih]
    ring

theorem partial_count_abs_le {d : ℕ} (hd : 0 < d) (r a n : ℕ) (han : a ≤ n) :
    |∑ m ∈ Ioc a n, ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))| ≤ d := by
  have h := card_modEq_Ioc_sub_abs_le a n d r hd han
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole, Nat.card_Ioc,
    nsmul_eq_mul, mul_one, Nat.cast_sub han]
  have e : (n : ℝ) - a - d * (((Ioc a n).filter (fun m => m ≡ r [MOD d])).card : ℝ) =
      -(d : ℝ) * ((((Ioc a n).filter (fun m => m ≡ r [MOD d])).card : ℝ) - ((n : ℝ) - a) / d) := by
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos hd']
  calc (d : ℝ) * _ ≤ d * 1 := mul_le_mul_of_nonneg_left h hd'.le
    _ = d := mul_one _

theorem lattice_le {d : ℕ} (hd : 0 < d) (ρ : ℕ → ℝ) (r a j : ℕ) {M V : ℝ} (hM : ∀ n, |ρ n| ≤ M)
    (hV : ∑ n ∈ Ioc a (a + j), |ρ (n + 1) - ρ n| ≤ V) :
    |(∑ n ∈ Ioc a (a + j), ρ n) -
        d * ∑ n ∈ (Ioc a (a + j)).filter (fun n => n ≡ r [MOD d]), ρ n| ≤ d * (M + V) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (∑ n ∈ Ioc a (a + j), ρ n) -
      d * ∑ n ∈ (Ioc a (a + j)).filter (fun n => n ≡ r [MOD d]), ρ n =
      ∑ n ∈ Ioc a (a + j), ρ n * ((1 : ℝ) - d * (if n ≡ r [MOD d] then 1 else 0)) := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [e, abel_bv]
  have hD : ∀ n ∈ Ioc a (a + j),
      |∑ m ∈ Ioc a n, ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))| ≤ d :=
    fun n hn => partial_count_abs_le hd r a n (mem_Ioc.mp hn).1.le
  have hD0 := partial_count_abs_le hd r a (a + j) (Nat.le_add_right a j)
  calc |ρ (a + j + 1) * (∑ m ∈ Ioc a (a + j), ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))) -
        ∑ n ∈ Ioc a (a + j), (ρ (n + 1) - ρ n) *
          ∑ m ∈ Ioc a n, ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))|
      ≤ |ρ (a + j + 1) * (∑ m ∈ Ioc a (a + j), ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0)))| +
        |∑ n ∈ Ioc a (a + j), (ρ (n + 1) - ρ n) *
          ∑ m ∈ Ioc a n, ((1 : ℝ) - d * (if m ≡ r [MOD d] then 1 else 0))| := abs_sub _ _
    _ ≤ M * d + ∑ n ∈ Ioc a (a + j), |ρ (n + 1) - ρ n| * d := by
        apply add_le_add
        · rw [abs_mul]
          exact mul_le_mul (hM _) hD0 (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hD n hn) (abs_nonneg _)
    _ = (d : ℝ) * (M + ∑ n ∈ Ioc a (a + j), |ρ (n + 1) - ρ n|) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ d * (M + V) := by
        apply mul_le_mul_of_nonneg_left _ hd'.le
        linarith

theorem cWin_eq (N h s : ℕ) :
    ∃ a j : ℕ, cWin N h s = Ioc a (a + j) ∧ j ≤ h ∧ a + j ≤ N := by
  refine ⟨min N (s - h), min N s - min N (s - h), ?_, by omega, by omega⟩
  unfold cWin
  congr 1
  omega

theorem filter_zmod_eq {d : ℕ} [NeZero d] (W : Finset ℕ) (z : ZMod d) :
    W.filter (fun n : ℕ => (n : ZMod d) = z) = W.filter (fun n => n ≡ z.val [MOD d]) := by
  ext n
  simp only [mem_filter, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

theorem beta_le {d : ℕ} [NeZero d] (ρ : ℕ → ℝ) {N h s : ℕ} {M V : ℝ} (hM : ∀ n, |ρ n| ≤ M)
    (hV : ∑ n ∈ Icc 1 N, |ρ (n + 1) - ρ n| ≤ V) (z : ZMod d) :
    |(∑ n ∈ cWin N h s, ρ n) / d - resMass d ρ (cWin N h s) z| ≤ M + V := by
  have hd : 0 < d := NeZero.pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨a, j, hW, -, hN⟩ := cWin_eq N h s
  unfold resMass
  rw [filter_zmod_eq, hW]
  have hV' : ∑ n ∈ Ioc a (a + j), |ρ (n + 1) - ρ n| ≤ V := by
    refine le_trans ?_ hV
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n _ _
      exact abs_nonneg _
  have h := lattice_le hd ρ z.val a j hM hV'
  have e : (∑ n ∈ Ioc a (a + j), ρ n) / d -
      ∑ n ∈ (Ioc a (a + j)).filter (fun n => n ≡ z.val [MOD d]), ρ n =
      ((∑ n ∈ Ioc a (a + j), ρ n) -
        d * ∑ n ∈ (Ioc a (a + j)).filter (fun n => n ≡ z.val [MOD d]), ρ n) / d := by
    field_simp
  rw [e, abs_div, abs_of_pos hd', div_le_iff₀ hd']
  linarith

theorem nonunit_window_le (r : ℕ → ℝ) {d H : ℕ} [NeZero d] (N s : ℕ) (hH : 1 ≤ H) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        (resMass d r (cWin N (d * H) s) z) ^ 2 ≤
      2 * (H : ℝ) * ∑ n ∈ (cWin N (d * H) s).filter (fun n => ¬ n.Coprime d), (r n) ^ 2 := by
  have hd : 0 < d := NeZero.pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨a, j, hW, hj, -⟩ := cWin_eq N (d * H) s
  have hcard : ∀ z : ZMod d,
      ((((cWin N (d * H) s).filter (fun n : ℕ => (n : ZMod d) = z)).card : ℕ) : ℝ) ≤ 2 * H := by
    intro z
    rw [filter_zmod_eq, hW]
    have h := card_modEq_Ioc_sub_abs_le a (a + j) d z.val hd (Nat.le_add_right a j)
    have h2 := (abs_le.mp h).2
    have hjr : ((a + j : ℕ) : ℝ) - a = j := by push_cast; ring
    rw [hjr] at h2
    have hjd : (j : ℝ) / d ≤ H := by
      rw [div_le_iff₀ hd']
      have : (j : ℝ) ≤ ((d * H : ℕ) : ℝ) := by exact_mod_cast hj
      push_cast at this
      linarith
    linarith
  have hpt : ∀ z : ZMod d, (resMass d r (cWin N (d * H) s) z) ^ 2 ≤
      2 * (H : ℝ) * ∑ n ∈ (cWin N (d * H) s).filter (fun n : ℕ => (n : ZMod d) = z), (r n) ^ 2 := by
    intro z
    unfold resMass
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul_of_nonneg_right (hcard z) (Finset.sum_nonneg fun n _ => sq_nonneg _)
  calc ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        (resMass d r (cWin N (d * H) s) z) ^ 2
      ≤ ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z), 2 * (H : ℝ) *
          ∑ n ∈ (cWin N (d * H) s).filter (fun n : ℕ => (n : ZMod d) = z), (r n) ^ 2 :=
        Finset.sum_le_sum fun z _ => hpt z
    _ = 2 * (H : ℝ) * ∑ n ∈ (cWin N (d * H) s).filter (fun n => ¬ n.Coprime d), (r n) ^ 2 := by
        rw [← Finset.mul_sum, sum_fiberwise_eq_sum_filter]
        congr 1
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n
        simp [ZMod.isUnit_iff_coprime]

theorem sum_windows_le (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (N h : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    ∑ s ∈ range (h + N), ∑ n ∈ (cWin N h s).filter P, g n ≤
      (h : ℝ) * ∑ n ∈ (Icc 1 N).filter P, g n := by
  have hsub : ∀ s : ℕ, (cWin N h s).filter P =
      ((Icc 1 N).filter P).filter (fun n => n ∈ cWin N h s) := by
    intro s
    ext n
    simp only [mem_filter, mem_Icc, cWin, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hP⟩
      exact ⟨⟨⟨by omega, by omega⟩, hP⟩, h1, h2⟩
    · rintro ⟨⟨-, hP⟩, h1, h2⟩
      exact ⟨⟨h1, h2⟩, hP⟩
  simp_rw [hsub, Finset.sum_filter (fun n => n ∈ cWin N h _)]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hg n)
  have hsubset : (range (h + N)).filter (fun s => n ∈ cWin N h s) ⊆ Ico n (n + h) := by
    intro s hs
    have := (mem_filter.mp hs).2
    simp only [cWin, mem_Ioc] at this
    rw [mem_Ico]
    omega
  have hc := Finset.card_le_card hsubset
  rw [Nat.card_Ico] at hc
  have : n + h - n = h := by omega
  rw [this] at hc
  exact_mod_cast hc

def seqG (R ρ : ℕ → ℝ) (d : ℕ) (n : ℕ) : ℂ :=
  ((R n : ℝ) : ℂ) - ((ρ n : ℝ) : ℂ) * unitDensity d n

lemma classSum_unit (R ρ : ℕ → ℝ) {d : ℕ} [NeZero d] (N h s : ℕ) {z : ZMod d}
    (hz : IsUnit z) :
    classSumW (seqG R ρ d) N h s z =
      ((resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z +
        (d : ℝ) / d.totient * ((∑ n ∈ cWin N h s, ρ n) / d -
          resMass d ρ (cWin N h s) z) : ℝ) : ℂ) := by
  have hφ : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hterm : ∀ n ∈ (cWin N h s).filter (fun n : ℕ => (n : ZMod d) = z),
      seqG R ρ d n = ((R n : ℝ) : ℂ) - ((ρ n : ℝ) : ℂ) * ((d : ℂ) / d.totient) := by
    intro n hn
    have hcop : n.Coprime d :=
      (ZMod.isUnit_iff_coprime n d).mp (by rw [(mem_filter.mp hn).2]; exact hz)
    unfold seqG unitDensity
    rw [ite_eq_left hcop]
  unfold classSumW
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold resErr resMass
  rw [ite_eq_left hz]
  have e : resMass d R (cWin N h s) z - (∑ n ∈ cWin N h s, ρ n) / d.totient +
      (d : ℝ) / d.totient * ((∑ n ∈ cWin N h s, ρ n) / d -
        resMass d ρ (cWin N h s) z) =
      resMass d R (cWin N h s) z -
        resMass d ρ (cWin N h s) z * ((d : ℝ) / d.totient) := by
    field_simp
    ring
  unfold resMass at e
  rw [e]
  push_cast
  rfl

lemma classSum_nonunit (R ρ : ℕ → ℝ) {d : ℕ} [NeZero d] (N h s : ℕ) {z : ZMod d}
    (hz : ¬ IsUnit z) :
    classSumW (seqG R ρ d) N h s z = ((resMass d R (cWin N h s) z : ℝ) : ℂ) := by
  have hterm : ∀ n ∈ (cWin N h s).filter (fun n : ℕ => (n : ZMod d) = z),
      seqG R ρ d n = ((R n : ℝ) : ℂ) := by
    intro n hn
    have hcop : ¬ n.Coprime d := fun hc =>
      hz (by rw [← (mem_filter.mp hn).2]; exact (ZMod.isUnit_iff_coprime n d).mpr hc)
    unfold seqG unitDensity
    rw [ite_eq_right hcop, mul_zero, sub_zero]
  unfold classSumW resMass
  rw [Finset.sum_congr rfl hterm, Complex.ofReal_sum]



lemma unit_window_le (R ρ : ℕ → ℝ) {d : ℕ} [NeZero d] (N h s : ℕ) {Cρ : ℝ}
    (hρ1 : ∀ n, |ρ n| ≤ Cρ) (hρ2 : ∑ n ∈ Icc 1 N, |ρ (n + 1) - ρ n| ≤ Cρ) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit, ‖classSumW (seqG R ρ d) N h s z‖ ^ 2 ≤
      2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2) +
      (d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) := by
  have hq0 : 0 ≤ (d : ℝ) / d.totient := by positivity
  have hUcard : (((univ : Finset (ZMod d)).filter IsUnit).card : ℝ) ≤ d := by
    have : ((univ : Finset (ZMod d)).filter IsUnit).card ≤ d :=
      (card_filter_le _ _).trans_eq (by rw [card_univ, ZMod.card])
    exact_mod_cast this
  have hpt : ∀ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
      ‖classSumW (seqG R ρ d) N h s z‖ ^ 2 ≤
        2 * (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2 +
          2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2 := by
    intro z hz
    have hzu : IsUnit z := (mem_filter.mp hz).2
    rw [classSum_unit R ρ N h s hzu, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hβ := beta_le ρ (N := N) (h := h) (s := s) hρ1 hρ2 z
    generalize (∑ n ∈ cWin N h s, ρ n) / d - resMass d ρ (cWin N h s) z = β at hβ ⊢
    generalize resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z = t
    generalize (d : ℝ) / d.totient = q at hq0 ⊢
    have hβ2 : (q * β) ^ 2 ≤ (q * (2 * Cρ)) ^ 2 := by
      rw [← sq_abs (q * β), abs_mul, abs_of_nonneg hq0]
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hq0
      linarith
    nlinarith [sq_nonneg (t - q * β)]
  calc ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit, ‖classSumW (seqG R ρ d) N h s z‖ ^ 2
      ≤ ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
          (2 * (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2 +
            2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) := Finset.sum_le_sum hpt
    _ = 2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
          (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2) +
        (((univ : Finset (ZMod d)).filter IsUnit).card : ℝ) *
          (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hUcard
          (show (0 : ℝ) ≤ 2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2 by positivity)
        linarith

/-- Nonunit classes of one window. -/
lemma nonunit_window_classes (R ρ : ℕ → ℝ) {d H : ℕ} [NeZero d] (N s : ℕ) (hH : 1 ≤ H) :
    ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        ‖classSumW (seqG R ρ d) N (d * H) s z‖ ^ 2 ≤
      2 * (H : ℝ) * ∑ n ∈ (cWin N (d * H) s).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 := by
  have e : ∀ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
      ‖classSumW (seqG R ρ d) N (d * H) s z‖ ^ 2 = (resMass d R (cWin N (d * H) s) z) ^ 2 := by
    intro z hz
    rw [classSum_nonunit R ρ N (d * H) s (mem_filter.mp hz).2, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl e]
  exact nonunit_window_le R N s hH

/-- Orthogonality for one window. -/
lemma pars_window (R ρ : ℕ → ℝ) {d : ℕ} [NeZero d] (N h s : ℕ) :
    (d.totient : ℝ) * ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin N h s, ρ n) (cWin N h s) z) ^ 2 =
      ∑ χ : DirichletCharacter ℂ d, ‖∑ n ∈ cWin N h s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 := by
  rw [res_parseval]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.sum_sub_distrib]
  by_cases hχ : χ = 1
  · simp only [ite_eq_left hχ]
    rw [Complex.ofReal_sum]
  · simp only [ite_eq_right hχ, Finset.sum_const_zero]

lemma totient_ratio_le {X d : ℕ} (hd : 0 < d) (hdX : d ≤ X) : (d : ℝ) / d.totient ≤ 3 * L X := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := totient_bound hd
  have h2 : Real.log (d : ℝ) ≤ Real.log (2 * (X:ℝ)) := by
    apply Real.log_le_log hd0
    have : (d : ℝ) ≤ (X:ℝ) := by exact_mod_cast hdX
    linarith
  have h3 : (1 : ℝ) + Real.log d ≤ L X := by unfold L; linarith
  linarith [one_le_L X (by omega)]

def CT (CW Cρ B : ℝ) : ℝ := 6 * CW + 216 * Cρ ^ 2 + 8 * B ^ 2

lemma CT_pos {CW : ℝ} (hCW : 0 < CW) (Cρ B : ℝ) : 0 < CT CW Cρ B := by
  unfold CT
  positivity

/-- The final arithmetic of `class_variance_gen`. -/
lemma class_arith (CWc Cρ B : ℝ) {x L Z D Hr : ℝ} (K : ℕ) (hx : 0 < x) (hL : 1 ≤ L)
    (hZ : 0 < Z) (hD : 0 < D) (hH : 1 ≤ Hr) :
    2 * (D * (3 * CWc * L ^ (K + 3) * (x * Hr + x * Hr ^ 2 / Z))) +
        3 * x * (D * (2 * (3 * L * (2 * Cρ)) ^ 2)) +
        2 * Hr * (D * Hr * (4 * B ^ 2 * L ^ 3 * (x / Z))) ≤
      D * ((6 * CWc + 216 * Cρ ^ 2 + 8 * B ^ 2) * x * L ^ (K + 3) * (Hr + Hr ^ 2 / Z)) := by
  have hLK2 : L ^ 2 ≤ L ^ (K + 3) := pow_le_pow_right₀ hL (by omega)
  have hLK3 : L ^ 3 ≤ L ^ (K + 3) := pow_le_pow_right₀ hL (by omega)
  have hLpos : 0 ≤ L ^ (K + 3) := by positivity
  set A : ℝ := x * Hr with hA
  set Bq : ℝ := x * Hr ^ 2 / Z with hBq
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bq := by positivity
  have hxA : x ≤ A := by rw [hA]; exact le_mul_of_one_le_right hx.le hH
  have e1 : 2 * (D * (3 * CWc * L ^ (K + 3) * (A + Bq))) +
      3 * x * (D * (2 * (3 * L * (2 * Cρ)) ^ 2)) +
      2 * Hr * (D * Hr * (4 * B ^ 2 * L ^ 3 * (x / Z))) =
      D * (6 * CWc * (L ^ (K + 3) * (A + Bq)) + 216 * Cρ ^ 2 * (L ^ 2 * x) +
        8 * B ^ 2 * (L ^ 3 * Bq)) := by
    rw [hBq]
    field_simp
    ring
  have e2 : D * ((6 * CWc + 216 * Cρ ^ 2 + 8 * B ^ 2) * x * L ^ (K + 3) * (Hr + Hr ^ 2 / Z)) =
      D * (6 * CWc * (L ^ (K + 3) * (A + Bq)) + 216 * Cρ ^ 2 * (L ^ (K + 3) * (A + Bq)) +
        8 * B ^ 2 * (L ^ (K + 3) * (A + Bq))) := by
    rw [hA, hBq]
    ring
  rw [e1, e2]
  apply mul_le_mul_of_nonneg_left _ hD.le
  have t1 : L ^ 2 * x ≤ L ^ (K + 3) * (A + Bq) :=
    mul_le_mul hLK2 (by linarith) hx.le hLpos
  have t2 : L ^ 3 * Bq ≤ L ^ (K + 3) * (A + Bq) :=
    mul_le_mul hLK3 (by linarith) hB0 hLpos
  have c1 : 0 ≤ 216 * Cρ ^ 2 := by positivity
  have c2 : (0 : ℝ) ≤ 8 * B ^ 2 := by positivity
  have u1 := mul_le_mul_of_nonneg_left t1 c1
  have u2 := mul_le_mul_of_nonneg_left t2 c2
  linarith

private theorem card_bigprimes_le {X d : ℕ} (Z : ℝ) (hd : 0 < d) (hdX : d ≤ X) :
    (((d.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ))).card : ℕ) : ℝ) ≤ 2 * L X := by
  set S : Finset ℕ := d.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ)) with hS
  have hX : 0 < X := lt_of_lt_of_le hd hdX
  have h1 : 2 ^ S.card ≤ ∏ p ∈ S, p :=
    Finset.pow_card_le_prod S (fun p => p) 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have h2 : ∏ p ∈ S, p ≤ ∏ p ∈ d.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  have h3 : ∏ p ∈ d.primeFactors, p ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
  have h4 : (2 : ℝ) ^ S.card ≤ (X : ℝ) := by
    exact_mod_cast (h1.trans (h2.trans (h3.trans hdX)))
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at h5
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h6 : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log hXr (by linarith)
  have h7 : (S.card : ℝ) * (1 / 2) ≤ (S.card : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
  unfold L
  linarith

/-- Step 7 (c): `∑_{(n,d)>1} R(n)^2 ≤ 4 B² L³ x / Z`. -/
private theorem nonunit_energy_le (R : ℕ → ℝ) {B Z : ℝ} {X d : ℕ}
    (hX : 16 ≤ X) (hZ0 : 0 < Z) (hZx : Z ≤ (X:ℝ)) (hd : 0 < d)
    (hdX : d ≤ X) (hRle : ∀ n, |R n| ≤ B * L X)
    (hRsupp : ∀ n, R n ≠ 0 → 0 < n ∧ n ≤ Y X ∧ ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ (p : ℝ)) :
    ∑ n ∈ (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 ≤
      16 * B ^ 2 * L X ^ 3 * ((X:ℝ) / Z) := by
  have hx0 : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L X := one_le_L X (by omega)
  set S : Finset ℕ := d.primeFactors.filter (fun p : ℕ => Z ≤ (p : ℝ)) with hS
  set F := (Icc 1 (Y X)).filter (fun n => ¬ n.Coprime d) with hF
  set F' := F.filter (fun n => R n ≠ 0) with hF'
  have hsq : ∀ n : ℕ, (R n) ^ 2 ≤ (B * L X) ^ 2 := by
    intro n
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hRle n) 2
  have hsub : F' ⊆ S.biUnion (fun p => (Ioc 0 (0 + Y X)).filter (fun n => p ∣ n)) := by
    intro n hn
    obtain ⟨hnF, hne⟩ := mem_filter.mp hn
    obtain ⟨-, hcop⟩ := mem_filter.mp hnF
    obtain ⟨hn0, hnX, hfac⟩ := hRsupp n hne
    obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    rw [Finset.mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩, hfac p hp hpn⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, by omega⟩, hpn⟩
  have hcardp : ∀ p ∈ S, ((((Ioc 0 (0 + Y X)).filter (fun n => p ∣ n)).card : ℕ) : ℝ) ≤
      8 * ((X:ℝ) / Z) := by
    intro p hp
    have hpZ : Z ≤ (p : ℝ) := (mem_filter.mp hp).2
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    have hc := card_dvd_window 0 (Y X) p hp0
    have hYr : (Y X : ℝ) = 2 * (X:ℝ) := by simp [Y]
    have h1 : (Y X : ℝ) / p ≤ 2 * ((X:ℝ) / Z) := by
      rw [hYr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hx0.le hZ0 hpZ) (by norm_num)
    have h2 : (1 : ℝ) ≤ (X:ℝ) / Z := (le_div_iff₀ hZ0).mpr (by simpa using hZx)
    linarith
  have hcardF : ((F'.card : ℕ) : ℝ) ≤ 2 * L X * (8 * ((X:ℝ) / Z)) := by
    have h1 : F'.card ≤ ∑ p ∈ S, ((Ioc 0 (0 + Y X)).filter (fun n => p ∣ n)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((F'.card : ℕ) : ℝ) ≤
        ∑ p ∈ S, ((((Ioc 0 (0 + Y X)).filter (fun n => p ∣ n)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    calc ((F'.card : ℕ) : ℝ) ≤ ∑ p ∈ S, 8 * ((X:ℝ) / Z) :=
          h2.trans (Finset.sum_le_sum hcardp)
      _ = (S.card : ℝ) * (8 * ((X:ℝ) / Z)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * L X * (8 * ((X:ℝ) / Z)) :=
          mul_le_mul_of_nonneg_right (card_bigprimes_le Z hd hdX) (by positivity)
  calc ∑ n ∈ F, (R n) ^ 2 = ∑ n ∈ F', (R n) ^ 2 :=
        (Finset.sum_filter_of_ne fun n _ hne => by
          intro h0
          apply hne
          rw [h0]
          norm_num).symm
    _ ≤ ∑ _n ∈ F', (B * L X) ^ 2 := Finset.sum_le_sum fun n _ => hsq n
    _ = ((F'.card : ℕ) : ℝ) * (B * L X) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * L X * (8 * ((X:ℝ) / Z)) * (B * L X) ^ 2 :=
        mul_le_mul_of_nonneg_right hcardF (sq_nonneg _)
    _ = 16 * B ^ 2 * L X ^ 3 * ((X:ℝ) / Z) := by ring

/-- Step 7 (a): the centred unit class sums over all windows. -/
private theorem unit_T_sum_le (R ρ : ℕ → ℝ) {CW Z : ℝ} {K : ℕ} (hCW : 0 < CW) {X d H : ℕ} [NeZero d]
    (hX : 16 ≤ X) (hZ0 : 0 < Z) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    (hchar : ∀ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X),
      ‖∑ n ∈ cWin (Y X) (d * H) s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      CW * L X ^ (K + 2) * ((X:ℝ) * ((d * H : ℕ) : ℝ) + (if χ = 1 then
        (X:ℝ) * ((d * H : ℕ) : ℝ) ^ 2 / Z else 0))) :
    ∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2 ≤
      (d : ℝ) * (3 * CW * L X ^ (K + 3) *
        ((X:ℝ) * H + (X:ℝ) * (H : ℝ) ^ 2 / Z)) := by
  have hx0 : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L X := one_le_L X (by omega)
  have hd : 0 < d := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hqL := totient_ratio_le hd hdX
  have hhr : ((d * H : ℕ) : ℝ) = (d : ℝ) * H := by push_cast; ring
  have hcharacterCard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hchar' : (d.totient : ℝ) * ∑ s ∈ range (d * H + Y X),
      ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2 ≤
      CW * L X ^ (K + 2) * (d.totient * ((X:ℝ) * ((d * H : ℕ) : ℝ)) +
        (X:ℝ) * ((d * H : ℕ) : ℝ) ^ 2 / Z) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ => pars_window R ρ (Y X) (d * H) s,
      Finset.sum_comm]
    calc ∑ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X), ‖∑ n ∈ cWin (Y X) (d * H) s,
          (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2
        ≤ ∑ χ : DirichletCharacter ℂ d, CW * L X ^ (K + 2) *
            ((X:ℝ) * ((d * H : ℕ) : ℝ) + (if χ = 1 then
              (X:ℝ) * (((d * H : ℕ) : ℝ)) ^ 2 / Z else 0)) :=
          Finset.sum_le_sum fun χ _ => hchar χ
      _ = CW * L X ^ (K + 2) * (d.totient * ((X:ℝ) * ((d * H : ℕ) : ℝ)) +
            (X:ℝ) * ((d * H : ℕ) : ℝ) ^ 2 / Z) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_univ,
            hcharacterCard, nsmul_eq_mul]
          have hone : ∑ χ : DirichletCharacter ℂ d, (if χ = 1 then
              (X:ℝ) * (((d * H : ℕ) : ℝ)) ^ 2 / Z else 0) =
              (X:ℝ) * ((d * H : ℕ) : ℝ) ^ 2 / Z := by
            rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
            · rw [ite_eq_left rfl]
            · intro χ _ hne
              rw [ite_eq_right hne]
            · intro h1
              exact absurd (Finset.mem_univ _) h1
          rw [hone]
  have h1 : ∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2 ≤
      CW * L X ^ (K + 2) * (d.totient * ((X:ℝ) * ((d * H : ℕ) : ℝ)) +
        (X:ℝ) * ((d * H : ℕ) : ℝ) ^ 2 / Z) / d.totient := by
    rw [le_div_iff₀ hφ, mul_comm]
    exact hchar'
  refine h1.trans ?_
  have e : CW * L X ^ (K + 2) * (d.totient * ((X:ℝ) * ((d * H : ℕ) : ℝ)) +
      (X:ℝ) * ((d * H : ℕ) : ℝ) ^ 2 / Z) / d.totient =
      (d : ℝ) * (CW * L X ^ (K + 2) * ((X:ℝ) * H + (d : ℝ) / d.totient *
        ((X:ℝ) * (H : ℝ) ^ 2 / Z))) := by
    rw [hhr]
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hd0.le
  have hA : 0 ≤ (X:ℝ) * (H : ℝ) := by positivity
  have hB : 0 ≤ (X:ℝ) * (H : ℝ) ^ 2 / Z := by positivity
  have h3L : 1 ≤ 3 * L X := by linarith
  have hinner : (X:ℝ) * H + (d : ℝ) / d.totient * ((X:ℝ) * (H : ℝ) ^ 2 / Z) ≤
      3 * L X * ((X:ℝ) * H + (X:ℝ) * (H : ℝ) ^ 2 / Z) := by
    have t1 : (X:ℝ) * (H : ℝ) ≤ 3 * L X * ((X:ℝ) * H) := le_mul_of_one_le_left hA h3L
    have t2 : (d : ℝ) / d.totient * ((X:ℝ) * (H : ℝ) ^ 2 / Z) ≤
        3 * L X * ((X:ℝ) * (H : ℝ) ^ 2 / Z) :=
      mul_le_mul_of_nonneg_right hqL hB
    linarith
  calc CW * L X ^ (K + 2) * ((X:ℝ) * H + (d : ℝ) / d.totient *
        ((X:ℝ) * (H : ℝ) ^ 2 / Z))
      ≤ CW * L X ^ (K + 2) * (3 * L X * ((X:ℝ) * H + (X:ℝ) * (H : ℝ) ^ 2 /
          Z)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 3 * CW * L X ^ (K + 3) * ((X:ℝ) * H + (X:ℝ) * (H : ℝ) ^ 2 /
          Z) := by ring

/-- Step 7, for an arbitrary pair `(R, ρ)`: the class sums of
`R - ρ · unitDensity d` over all clipped windows of length `d · H` and all residue classes. -/
theorem class_variance (R ρ : ℕ → ℝ) {CW B Z : ℝ} {K : ℕ} (hCW : 0 < CW) {X d H : ℕ}
    [NeZero d] (hX : 16 ≤ X) (hZ0 : 0 < Z) (hZx : Z ≤ (X:ℝ)) (hH : 1 ≤ H) (hspan : d * H ≤ X)
    (hRle : ∀ n, |R n| ≤ B * L X)
    (hRsupp : ∀ n, R n ≠ 0 → 0 < n ∧ n ≤ Y X ∧ ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ (p : ℝ))
    (hchar : ∀ χ : DirichletCharacter ℂ d, ∑ s ∈ range (d * H + Y X),
      ‖∑ n ∈ cWin (Y X) (d * H) s,
        (((R n : ℝ) : ℂ) * χ (n : ZMod d) - (if χ = 1 then ((ρ n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
      CW * L X ^ (K + 2) * ((X:ℝ) * ((d * H : ℕ) : ℝ) + (if χ = 1 then
        (X:ℝ) * ((d * H : ℕ) : ℝ) ^ 2 / Z else 0)))
    {Cρ : ℝ} (hρ1 : ∀ n, |ρ n| ≤ Cρ)
    (hρ2 : ∑ n ∈ Icc 1 (Y X), |ρ (n + 1) - ρ n| ≤ Cρ) :
    ∑ s ∈ range (d * H + Y X), ∑ z : ZMod d, ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2 ≤
      (d : ℝ) * (CT CW Cρ (2 * B) * (X:ℝ) * L X ^ (K + 3) *
        (H + (H : ℝ) ^ 2 / Z)) := by
  have hx0 : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L X := one_le_L X (by omega)
  have hd : 0 < d := NeZero.pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hspan
  have hCρ : 0 ≤ Cρ := (abs_nonneg _).trans (hρ1 0)
  have hqL := totient_ratio_le hd hdX
  have hq0 : 0 ≤ (d : ℝ) / d.totient := by positivity
  have hhr : ((d * H : ℕ) : ℝ) = (d : ℝ) * H := by push_cast; ring
  have hU1 := unit_T_sum_le R ρ hCW hX hZ0 hH hspan hchar
  have hN1 : ∑ s ∈ range (d * H + Y X),
      ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 ≤
      ((d * H : ℕ) : ℝ) * (16 * B ^ 2 * L X ^ 3 * ((X:ℝ) / Z)) :=
    (sum_windows_le (fun n => (R n) ^ 2) (fun n => sq_nonneg _) (Y X) (d * H) _).trans
      (mul_le_mul_of_nonneg_left (nonunit_energy_le R hX hZ0 hZx hd hdX hRle hRsupp) (Nat.cast_nonneg _))
  have hcount : ((d * H + Y X : ℕ) : ℝ) ≤ 3 * (X:ℝ) := by
    have : d * H + Y X ≤ 3 * X := by unfold Y; omega

    exact_mod_cast this
  have hsplit : ∀ s : ℕ, ∑ z : ZMod d, ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2 =
      (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
        ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2) +
      ∑ z ∈ (univ : Finset (ZMod d)).filter (fun z => ¬ IsUnit z),
        ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2 := fun s =>
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hlat : (d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2) ≤
      (d : ℝ) * (2 * (3 * L X * (2 * Cρ)) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hd0.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right hqL (by positivity)
  calc ∑ s ∈ range (d * H + Y X), ∑ z : ZMod d,
        ‖classSumW (seqG R ρ d) (Y X) (d * H) s z‖ ^ 2
      ≤ ∑ s ∈ range (d * H + Y X),
          ((2 * (∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
            (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2) +
            (d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d),
            (R n) ^ 2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [hsplit s]
        exact add_le_add (unit_window_le R ρ (Y X) (d * H) s hρ1 hρ2)
          (nonunit_window_classes R ρ (Y X) s hH)
    _ = 2 * (∑ s ∈ range (d * H + Y X), ∑ z ∈ (univ : Finset (ZMod d)).filter IsUnit,
            (resErr d R (∑ n ∈ cWin (Y X) (d * H) s, ρ n) (cWin (Y X) (d * H) s) z) ^ 2) +
          ((d * H + Y X : ℕ) : ℝ) * ((d : ℝ) * (2 * ((d : ℝ) / d.totient * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ∑ s ∈ range (d * H + Y X),
            ∑ n ∈ (cWin (Y X) (d * H) s).filter (fun n => ¬ n.Coprime d), (R n) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ((d : ℝ) * (3 * CW * L X ^ (K + 3) *
            ((X:ℝ) * H + (X:ℝ) * (H : ℝ) ^ 2 / Z))) +
          3 * (X:ℝ) * ((d : ℝ) * (2 * (3 * L X * (2 * Cρ)) ^ 2)) +
          2 * (H : ℝ) * ((d : ℝ) * H *
            (16 * B ^ 2 * L X ^ 3 * ((X:ℝ) / Z))) := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul_of_nonneg_left hU1 (by norm_num)
          · exact mul_le_mul hcount hlat (by positivity) (by positivity)
        · rw [← hhr]
          exact mul_le_mul_of_nonneg_left hN1 (by positivity)
    _ ≤ (d : ℝ) * (CT CW Cρ (2 * B) * (X:ℝ) * L X ^ (K + 3) *
          (H + (H : ℝ) ^ 2 / Z)) := by
        unfold CT
        have h := class_arith CW Cρ (2 * B) K hx0 hL hZ0 hd0 hHr
        convert h using 1; ring

end
end AdjacentPair.Ord

end FileOrdClass

section FileOrdPrime

/-! Prime intervals used by the ordinary columns. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Erdos970.Mertens
open scoped Classical Topology
noncomputable section


def recip (a b : ℝ) := ∑ p ∈ primesIn a b, 1 / (p:ℝ)

theorem recip_eq {a b : ℝ} (hab : a ≤ b) :
    recip a b = Real.log (Real.log b) - Real.log (Real.log a) + (E₂p b - E₂p a) := by
  have h (x : ℝ) : recip 0 x = Real.log (Real.log x) + M + E₂p x := by
    rw [recip, primesIn_eq_filter le_rfl, Nat.floor_zero]
    exact sum_prime_div_eq x
  have hs : primesIn 0 a ⊆ primesIn 0 b := by
    intro p hp
    obtain ⟨hp, hp0, hp1⟩ := mem_primesIn.mp hp
    exact mem_primesIn.mpr ⟨hp,hp0,hp1.trans hab⟩
  have he : primesIn a b = primesIn 0 b \ primesIn 0 a := by
    ext p
    simp only [Finset.mem_sdiff, mem_primesIn]
    exact ⟨fun ⟨hp,ha,hb⟩ => ⟨⟨hp,by exact_mod_cast hp.pos,hb⟩,fun h => ha.not_ge h.2.2⟩,
      fun ⟨⟨hp,hp0,hb⟩,hn⟩ => ⟨hp,lt_of_not_ge fun h => hn ⟨hp,hp0,h⟩,hb⟩⟩
  have hd : recip a b = recip 0 b - recip 0 a := by
    unfold recip
    rw [he, sum_sdiff_eq_sub hs]
  rw [hd, h, h]
  ring

theorem mertens_error : Tendsto E₂p atTop (𝓝 0) :=
  (Asymptotics.isLittleO_one_iff ℝ).mp E₂p.bound'

theorem recip_rpow {x a b : ℝ} (hx : 1 < x) (ha : 0 < a) (hab : a ≤ b) :
    recip (x^a) (x^b) = Real.log b - Real.log a + (E₂p (x^b) - E₂p (x^a)) := by
  have hb := ha.trans_le hab
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  rw [recip_eq (Real.rpow_le_rpow_of_exponent_le hx.le hab), Real.log_rpow hx0,
    Real.log_rpow hx0, Real.log_mul hb.ne' hlog.ne', Real.log_mul ha.ne' hlog.ne']
  ring

theorem recip_tendsto {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℝ => recip (x^a) (x^b)) atTop (𝓝 (Real.log b - Real.log a)) := by
  have h := (mertens_error.comp (tendsto_rpow_atTop (ha.trans_le hab))).sub
    (mertens_error.comp (tendsto_rpow_atTop ha))
  simpa using (tendsto_const_nhds (x := Real.log b - Real.log a) |>.add h).congr'
    (by filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx using (recip_rpow hx ha hab).symm)

/-- The integral main term, taken between two positive endpoints greater than one. -/
def primeInt (a b : ℝ) : ℝ := ∫ t in a..b, (Real.log t)⁻¹

theorem primeInt_bounds {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b - a) / Real.log b ≤ primeInt a b ∧ primeInt a b ≤ (b - a) / Real.log a := by
  have hi : IntervalIntegrable (fun t => (Real.log t)⁻¹) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.inv₀
    · exact Real.continuousOn_log.mono fun t ht => (by simp; linarith [ht.1])
    · exact fun t ht => (Real.log_pos (ha.trans_le ht.1)).ne'
  constructor
  · have h := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_const (c := (Real.log b)⁻¹)) hi (fun t ht =>
          inv_anti₀ (Real.log_pos (ha.trans_le ht.1))
            (Real.log_le_log (by linarith [ht.1]) ht.2))
    simpa [primeInt,intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv] using h
  · have h := intervalIntegral.integral_mono_on hab hi
        (intervalIntegrable_const (c := (Real.log a)⁻¹)) (fun t ht =>
          inv_anti₀ (Real.log_pos ha) (Real.log_le_log (by linarith) ht.1))
    simpa [primeInt,intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv] using h

theorem prime_class_bound {K : ℝ} (hK : 0 < K) (hT : TwistBound K)
    {q : ℕ} [NeZero q] {z : ZMod q} (hz : IsUnit z)
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) :
    |(((primesIn a b).filter fun p : ℕ => (p : ZMod q) = z).card : ℝ) -
      primeInt a b / q.totient| ≤ (9*K+5)*Real.sqrt a*Real.log (8*q*a)^2 := by
  let B := (9*K+5)*Real.sqrt a*Real.log (8*q*a)^2
  have hb0 : 0 ≤ B := by unfold B; positivity
  have hmain : mainInt a b 0 = (primeInt a b : ℂ) := by
    simp only [mainInt,primeInt,gl,osc,zero_mul,neg_zero,Complex.ofReal_zero,
      Complex.exp_zero,mul_one]
    exact intervalIntegral.integral_ofReal
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DC q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hh (χ : DC q) :
      ‖(∑ n ∈ primesIn a b, (((1:ℝ)) : ℂ) * χ ↑n) -
          (if χ = 1 then ((primeInt a b : ℝ) : ℂ) else 0)‖ ^ 2 ≤ B^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := primePoly_bound hK hT χ ha hab hb 0
    rw [hmain,abs_zero,zero_add,show (4:ℝ)*q*a*2 = 8*q*a by ring] at h
    simpa [B,primePoly,osc,ite_mul] using h
  have htotal : (q.totient:ℝ) * ∑ y ∈ (univ : Finset (ZMod q)).filter IsUnit,
      (resErr q (fun _ => 1) (primeInt a b) (primesIn a b) y)^2 ≤
      (q.totient:ℝ) * B^2 := by
    rw [res_parseval]
    apply le_trans (sum_le_sum (fun χ _ => hh χ))
    rw [sum_const,card_univ,nsmul_eq_mul,hcard]
  have hs := single_le_sum
    (f := fun y => (resErr q (fun _ => 1) (primeInt a b) (primesIn a b) y)^2)
    (fun y _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ z,hz⟩)
  have ht := hs.trans ((mul_le_mul_iff_right₀ hφ).mp htotal)
  rw [← sq_abs] at ht
  simpa [resErr,resMass,hz] using (sq_le_sq₀ (abs_nonneg _) hb0).mp ht

theorem log_div_log_sq_atTop :
    Tendsto (fun t : ℝ => t / (Real.log t)^2) atTop atTop := by
  have h : Tendsto (fun t : ℝ => (Real.log t)^2 / t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
      (show 0 < (1:ℝ) by norm_num)).tendsto_div_nhds_zero
  have hp : Tendsto (fun t : ℝ => (Real.log t)^2 / t) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h, ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    change 0 < (Real.log t)^2 / t
    exact div_pos (pow_pos (Real.log_pos ht) _) (by linarith)
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hp

theorem wheel_recip :
    Tendsto (fun t : ℝ => recip (t / (Real.log t)^2) t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (show 0 < (1:ℝ) by norm_num)).tendsto_div_nhds_zero
  have hu : Tendsto (fun t : ℝ => Real.log (t / (Real.log t)^2) / Real.log t) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_const_nhds (x := (2:ℝ)) |>.mul (h.comp Real.tendsto_log_atTop))
    simp only [mul_zero,sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    have ht0 : t ≠ 0 := by linarith
    have hh := (Real.log_pos ht).ne'
    rw [Real.log_div ht0 (pow_ne_zero _ hh),Real.log_pow]
    simp only [Function.comp_apply,Nat.cast_ofNat]
    field_simp
  have hmain := (tendsto_const_nhds (x := (0:ℝ)) |>.sub (hu.log one_ne_zero)).add
    (mertens_error.sub (mertens_error.comp log_div_log_sq_atTop))
  simp only [Real.log_one,sub_zero,add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [log_div_log_sq_atTop.eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1:ℝ)] with t hgt ht ht1
  have hle : t / (Real.log t)^2 ≤ t := by
    apply div_le_self (by linarith)
    exact one_le_pow₀ ht
  rw [recip_eq hle,Real.log_div (Real.log_pos hgt).ne' (Real.log_pos ht1).ne']
  simp only [Function.comp_apply]
  ring

end
end AdjacentPair.Ord

end FileOrdPrime
